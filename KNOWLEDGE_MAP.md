# Mayuzin — Knowledge Map for New Contributors

> **Mayuzin** is a multi-stage programming (MSP) language that unifies *runtime code generation* and *runtime code analysis* (via pattern matching on code values) while preserving ML-style let-polymorphism and static type safety.
> Author: Ya Mone Zin. Supervisor: Yukiyoshi Kameyama (University of Tsukuba).

> **Note on file availability:** internal design notes and superseded working
> drafts (e.g. `Master_Thesis/memo-2025-01-01.txt`, `My_Research_Documentations/`)
> live in the author's local copy and are intentionally **not** part of this
> public repository. All sources needed to read, build, and verify the
> published work are present.

This document is a guided map of the repository. It is written so that a new PhD student can orient themselves in a day and start contributing.

---

## 0. Read-order for a new student (1-day onboarding)

1. `README.md` — one-page overview + version history (2 implementation generations).
2. `Master_Thesis/abstract.tex` → `introduction.tex` → `background.tex` — the pitch and the gap being filled (analytical metaprogramming at runtime).
3. `Master_Thesis/mayuzin.tex` — the calculus: syntax, **pattern-matching semantics** (the heart of the language), operational semantics.
4. `Master_Thesis/type.tex` → `properties.tex` — the type system and the **type-safety proof** (progress + subject reduction).
5. `Implementations/MayuzinSyntax.ml` + `Mayuzin.ml` + `MayuzinTypeChecker.ml` — the multi-stage reference implementation in OCaml (the thesis’s model).
6. `Implementations/Syntax.ml` + `MMOCaml.ml` + `TypeChecker.ml` — the earlier 2-stage implementation (matches the IPSJ paper calculus).
7. `IPSJ-PRO/` — the shorter conference-style paper (environment-classifier presentation, 2-level, `run` primitive).
8. `My_Research_Documentations/version3.tex` — the working draft the thesis was polished from (most up-to-date formal rules with all cases).

Skip on first pass: the `.cmi/.cmo`/extension-less files in `Implementations/` (OCaml build artifacts), the `memo-2025-01-01.txt` (resolved design note about `fix`).

---

## 1. The big picture: what problem does Mayuzin solve?

| | Generative MSP | **Mayuzin (this work)** |
|---|---|---|
| Build code at runtime | ✅ (MetaOCaml, MetaML) | ✅ |
| Inspect/decompose generated code at runtime | ❌ (compile-time only: Scala 3, MacoCaml) | ✅ via **pattern matching on code values** |
| Open-code manipulation (free vars under binders) | limited | ✅ via **higher-order pattern variables (HOV)** `$f(x₁..xₙ)` |
| ML let-polymorphism across stages | partial | ✅ Hindley–Milner + staging |
| Static type safety | ✅ | ✅ proven (progress + subject reduction) |
| `run` (execute generated code) | ✅ in MetaOCaml | ✅ in the IPSJ paper; omitted from the thesis calculus |

The thesis’s headline example is a one-line code optimizer:
```ocaml
let rec opt expr1 =
  match expr1 with
  | <!x * 0>  -> <0>
  | <0 * !x>  -> <0>
  | <!x * 1>  -> opt x
  | <1 * !x>  -> opt x
  | <!x * !y> -> <~(opt x) * ~(opt y)>
  | _         -> expr1
```
This is **analytical** (it pattern-matches the structure of a code value) **and generative** (it returns a new code value), **and open** (it works on `<x>` which has a free variable). Existing MSP languages cannot express this without leaving the typed core.

---

## 2. Repository layout

```
mayuzin/
├── README.md                      # Overview + version history
├── Implementations/                # OCaml interpreter + type checker
│   ├── (Version 1 — 2-stage, matches IPSJ paper)
│   │   ├── Syntax.ml               # exp0/exp1, value0/value1, patterns (2 levels)
│   │   ├── MMOCaml.ml              # env utils, insert_splice, eval0/eval1, match0/match1
│   │   └── TypeChecker.ml          # HM unification, tcheck0/tcheck1, tcheckpat0/pat1
│   ├── (Version 2 — multi-stage, matches Master Thesis)
│   │   ├── MayuzinSyntax.ml        # unified exp, value0/value1/valuei (i≥2), patterns w/ PSplice,PHOV
│   │   ├── MayuSyntax.ml           # near-identical variant: env is `env ref` (closures mutable)
│   │   ├── Mayuzin.ml              # evaluator: eval0/eval1/evali + match0/match1/matchi
│   │   ├── Mayuzin1.ml             # evaluator variant built against MayuSyntax (env ref)
│   │   └── MayuzinTypeChecker.ml   # stage-indexed tcheck/tcheckpat with explicit `i` parameter
│   └── *.cmi *.cmo + extension-less files  # OCaml build artifacts (ignore)
├── Master_Thesis/                  # Full master thesis (March 2025, the canonical artifact)
│   ├── main.tex, macro.tex         # macros define notation: \bracket, \escape, \hop, \match, \renamelift…
│   ├── abstract/introduction/background/mayuzin/type/properties/implementation/relatedwork/conclusion.tex
│   ├── bibliography.bib
│   └── Master_Thesis.pdf
├── IPSJ-PRO/                       # Conference paper draft (IPSJ style)
│   ├── main.tex, macro.tex
│   ├── abstract/introduction/calculus/type/property/example/implementation/relatedwork/conclusion.tex
│   ├── semantics.tex, proof.tex    # full proofs — currently NOT \included in main.tex (commented out)
│   ├── main.pdf, main.bib, Makefile, ipsj-style/
│   └── memo-2025-01-01.txt is in Master_Thesis/ — design note about fix; resolved
└── My_Research_Documentations/     # Evolving formal drafts (the "lab notebook")
    ├── version1.tex (2-level: separate level-0/level-1 syntax)
    ├── version2.tex (multi-level i≥2, intermediate)
    └── version3.tex (final multi-level — direct precursor of the thesis chapters)
```

---

## 3. Architecture of the language

Mayuzin is a staged λ-calculus with integers, products, general recursion (`fix`), `let`, and `match`, extended with two staging constructs:

| Construct | Surface | AST | Meaning |
|---|---|---|---|
| **Bracket / quotation** | `<e>` | `Code(e)` | Build a code value; inner expression is at the *next* stage |
| **Escape / splice** | `~e` | `Splice(e)` | Splice a code value into the surrounding bracket; inner expression is at the *previous* stage |
| **Code pattern** | `<p>` | `PCode(p)` | Match a code value and decompose its body |
| **Splice pattern** | `~p` | `PSplice(p)` | Match a splice inside a code pattern (multi-level only) |
| **Higher-order pattern var** | `$f(x₁,…,xₙ)` | `PHOV(f, [x₁;…;xₙ])` | Match an open code body whose free vars are among `x₁…xₙ`; binds `f` to a level-0 function |

### Staging hierarchy (Master Thesis — multi-level)
- `v⁰` — ordinary runtime values (ints, closures, pairs, code values `⟨v¹⟩`).
- `v¹` — level-1 values: an unevaluated term that may contain applications, arithmetic, `fix`, `match`, nested code `⟨v²⟩`, and `let`.
- `vⁱ` (i ≥ 2) — generalizes `v¹` to also contain `⟨v^{i+1}⟩` and `~v^{i-1}` (escapes), enabling arbitrarily deep staging.

In the IPSJ paper the hierarchy is truncated to two levels (`v⁰`, `v¹`) and a `run` primitive is added to execute level-1 code.

### Pattern matching: the core mechanism
`match vⁱ with p` returns either a substitution `θ` (pattern vars → values) or fails. The interesting part is the **renaming `ρ`** threaded through matching:
- `θ` maps pattern variables → values.
- `ρ` maps *ordinary bound variables* → *pattern variables* (opposite direction).
- When descending under `λx.p`, we record `(a/x) ∈ ρ` (the value’s bound var `a` corresponds to the pattern’s `x`).
- For the HOV case `$f(x⃗)`, the **side condition** `ρ(FV(v) ∩ Dom(ρ)) ⊆ {x⃗}` prevents **scope extrusion**: a bound variable may only appear in the matched body if it is listed as a parameter of `f`.
- The **`vⁱ ↓ ρ`** (renaming-lift, `\renamelift`) operation turns a matched value into a syntactic expression, replacing each in-scope bound var `a` with `~x` (a splice of the corresponding pattern var). This is what makes HOV produce a *function* `λx⃗.⟨vⁱ ↓ ρ⟩`.

This is precisely the technique of Stucki et al. (Scala 3, GPCE 2021) lifted into a *runtime*, *let-polymorphic* setting.

---

## 4. Type system

### Types
```
t  ::= int | t → t | (t,t) | ⟨t⟩ | α       (monotypes)
τ  ::= t | ∀α. τ                            (polytypes, HM-style)
```
Code type `⟨t⟩` classifies code values whose body has type `t` *at the next stage*.

### Judgments (thesis)
- Expressions: `Γ ⊢ⁱ e : t` — `e` has type `t` at stage `i` under `Γ`.
- Patterns: `Γ ⊢ⁱ p : t ⊣ Γ_p` — pattern `p` matches values of type `t` and binds the pattern vars in `Γ_p`.
- `Γ` entries are *stage-tagged*: `a :ⁱ τ`.

### Key typing rules
- **T-Var / T-Let** — standard HM let-polymorphism: `let a = e₁ in e₂` generalizes `e₁`’s type to `∀α̂.t₁` for `α̂ = free(t₁) − free(Γ)` before adding `a` to `Γ` for `e₂`.
- **T-Code**: `Γ ⊢^{i+1} e : t  ⟹  Γ ⊢ⁱ ⟨e⟩ : ⟨t⟩`.
- **T-Splice**: `Γ ⊢^{i−1} e : ⟨t⟩, i>0  ⟹  Γ ⊢ⁱ ~e : t`.
- **T-Match**: each case `pⱼ → eⱼ` requires `Γ ⊢ⁱ pⱼ : t₁ ⊣ Γ_{pⱼ}` and `Γ,Γ_{pⱼ} ⊢ⁱ eⱼ : t`; the default case types directly.
- **T-Pat-Var-0** vs **T-Pat-Var-Plus**: a stage-0 pattern variable *binds* (`x :⁰ t` goes into `Γ_p`); a stage-i (i>0) pattern variable must already be in `Γ` and binds nothing (it is being *checked*, not introduced — because level-i vars are bound by an enclosing `λ`/`let` inside the code).
- **T-Pat-Hop**: `$f(x₁,…,xₙ)` is well-typed iff every `xⱼ :ⁱ tⱼ ∈ Γ`; it binds `f :⁰ ⟨t₁⟩ → … → ⟨tₙ⟩ → ⟨t⟩` in `Γ_p`. This is where the HOV side condition is reflected in the types.

### IPSJ paper variant
Uses **environment classifiers** `γ` instead of integer stages; types carry a classifier: `⟨t⟩ᵞ`. Adds **T-Run**: `Γ ⊢• e : ⟨t⟩ᵞ, γ ∉ FC(Γ,t) ⟹ Γ ⊢• run e : t`. This presentation is based on Calcagno–Moggi–Taha’s λ_i^⟨·⟩ (implicit classifiers), a subset of Taha–Nielsen’s environment-classifier calculus that retains principal types.

### Type-safety proof (Master Thesis, Chapter 5)
- **Canonical Forms** (Lemma 1): value shapes determined by their type.
- **Progress (auxiliary)** (Lemma 2): for `Γ^{≥1} ⊢ⁱ e : t`, `e` is a value or steps. Proved by induction on the typing derivation, case-splitting per typing rule. The main **Progress** theorem takes `Γ^{≥1}=∅`.
- **Substitution Lemma** (Lemma 4) and **Extended Substitution** (Lemma 5) — polymorphism-aware substitution (the `i=j` vs `i≠j` cases, and the `∀α̂` generalization condition).
- **Replacement / Renaming-lift Lemma** (Lemma `replacement`) — `vⁱ ↓ ρ` preserves type under `ρ`.
- **Pattern-Matching Lemmas** (`pattern_matching` for i>0 and `pattern_matching_0` for i=0) — successful pattern matching yields values typed exactly by `Γ_p`.
- **Subject Reduction** (Theorem `preservation`) — by induction on typing, using the lemmas above for the `E-Beta`, `E-Fix-Red`, `E-Let-Red`, and `E-Match-Succ` cases.

The IPSJ `proof.tex`/`property.tex` contains the *statements*; the full case-by-case proofs live only in the thesis.

---

## 5. Compiler / interpreter pipeline

There is **no production parser in the repo**. (The thesis’s `implementation.tex` claims a combinator-parser front end, but no `parser.ml`/`lexer.ml` is checked in. Programs are constructed directly as OCaml AST values — see the `Let("p_apply", …)` test in `implementation.tex`.) The actual pipeline is:

```
       (OCaml literal)          AST = exp            AST = exp
  Source-as-OCaml-value  ──────────────────►  MayuzinTypeChecker.tcheck
   (Implementations/*.ml)                      (HM unification, stage i)
                                                       │
                                                       ▼  well-typed exp
                                            Mayuzin.eval0  (small-step, env-based)
                                                       │
                                                       ▼
                                             value0  (ValInt0 | ValFun0 | ValPair0 | ValCode0 …)
```

### Evaluator structure (`Mayuzin.ml`, `MMOCaml.ml`)
Three mutually recursive evaluators, one per stage tier:
- `eval0 exp env` — stage 0: performs β-reduction, arithmetic, `let` substitution, `fix` unrolling, and dispatches `Match` through `find_cases`. For `Code(e₁)` it calls `eval1`; for `Splice` it errors (splices are illegal at stage 0).
- `eval1 exp env` — stage 1: builds code values (`ValFun1`, `ValPlus1`, …) without reducing under binders; `Splice(e₀)` calls back to `eval0` and unwraps the resulting `ValCode0`.
- `evali exp env i` (i ≥ 2) — general stage: like `eval1` but for nested code `Code` increments `i`, and `Splice` decrements `i` (calling `eval1` when `i=2`, `evali … (i−1)` otherwise).

### Pattern-matching engine (`match0`, `match1`, `matchi`)
- `match0 v⁰ p` — ordinary value patterns (`PVar`, `PIntCons`, `PPair`) plus `PCode(p₁)` which descends into `match1`.
- `match1 v¹ p ρ` — code-structure patterns. `ρ` is the *reverse* environment `a ↦ x` (term-var → pattern-var). `PFun(x,p)` extends `ρ` with `(a/x)`; `PHOV(f, x⃗)` checks the side condition `subset (intersect fv (range ρ)) x⃗` and, if it holds, builds `f ↦ λx⃗.⟨insert_splice v¹ ρ⟩` via the `insert_splice` (the `↓ρ` operation) and `construct` helpers.
- `matchi` (i ≥ 2) mirrors `match1` but handles `ValCodei`/`ValSplice1`/`ValSplicei`.

### Helpers (`Mayuzin.ml` / `MMOCaml.ml`)
- `emptyenv`, `ext`, `union`, `intersect`, `lookup`, `range`, `subset` — env & set utilities.
- `apply env v list` — apply `ρ` to a value (rename free vars), skipping bound vars in `list`.
- `freeVar` / `freeVari` — free variables of a value.
- `insert_splice` / `insert_splicei` — the `vⁱ ↓ ρ` operation: replace each in-`ρ` var with `Splice(Var x)`.
- `construct xlist e` — build `λx₁…λxₙ.⟨e⟩` (used by the HOV rule).
- `exp_to_value0/1/i` — reify an `exp` into a `value` (used when the HOV result must be packaged as a level-0 closure).

### Type checker (`MayuzinTypeChecker.ml`, `TypeChecker.ml`)
- `ty`/`poly`/`tyenv` mirror the formal `t`/`τ`/`Γ`; `decompose`/`compose` move between poly/mono forms.
- `unify eql` — Robinson unification over `TInt`, `TArrow`, `TPair`, `TCode`, `TVar` with occurs-check (`occurs`) and substitution composition (`compose_subst`).
- `tcheck te e i` / `tcheckpat te p i` — stage-indexed typing; `Code` recurses at `i+1`, `Splice`/`PSplice` at `i−1` and reject stage 0.
- `tcheckargs` — type the argument list of an HOV pattern against `f`’s function type.

---

## 6. Two implementation generations (per `README.md`)

| Generation | Files | Stages | Matches | Env representation | Notes |
|---|---|---|---|---|---|
| **Version 1** | `Syntax.ml`, `MMOCaml.ml`, `TypeChecker.ml` | 0 and 1 only | IPSJ paper calculus | `env ref` for closures (in `MayuSyntax`-based variant) | Two separate ASTs `exp0`/`exp1`; `tcheck0`/`tcheck1` |
| **Version 2** | `MayuzinSyntax.ml`, `Mayuzin.ml`, `MayuzinTypeChecker.ml` | arbitrary `i` | Master thesis calculus | plain `env` (immutable) | Unified `exp`; `evali`/`matchi`/`tcheckpat` carry `i`; adds `ValFix0`, `PSplice`, `ValSplice1/i` |

`MayuSyntax.ml` + `Mayuzin1.ml` are a **third, intermediate variant**: multi-stage (like Version 2) but with **mutable `env ref`** closures (a fixpoint-recursion experiment). Treat `Mayuzin.ml` + `MayuzinSyntax.ml` as the canonical Version 2; use `Mayuzin1.ml` only when investigating the `fix`/`env ref` design space (cf. `memo-2025-01-01.txt`).

---

## 7. Relationship: thesis ↔ paper ↔ code ↔ drafts

```
   My_Research_Documentations/version1.tex  ─┐
                                              │  (iterative refinement of rules & proofs)
   My_Research_Documentations/version2.tex  ─┤
                                              │
   My_Research_Documentations/version3.tex  ─┴──►  Master_Thesis/mayuzin.tex, type.tex, properties.tex
   (multi-level, full proofs)                      (polished, multi-level, full proofs, no `run`)
                                                          │
                                                          │  simplified, 2-level, environment classifiers
                                                          ▼
                                                  IPSJ-PRO/calculus.tex, type.tex, property.tex
                                                  (statements only; full proofs in proof.tex,
                                                   currently NOT \included in main.tex)

   IPSJ-PRO calculus (2-level)            ──►  Implementations/Syntax.ml + MMOCaml.ml + TypeChecker.ml
   Master Thesis calculus (multi-level)  ──►  Implementations/MayuzinSyntax.ml + Mayuzin.ml + MayuzinTypeChecker.ml
```

Key cross-document correspondences:
- **Notation** is defined identically in `Master_Thesis/macro.tex` and `IPSJ-PRO/macro.tex` (`\bracket`, `\escape`, `\hop`, `\match`, `\renamelift`, `\renameapp`).
- **Syntax figure** (`Master_Thesis/mayuzin.tex` Fig. 1) ↔ `MayuzinSyntax.ml` (constructors are 1:1: `Code`=`⟨·⟩`, `Splice`=`~`, `PHOV`=`$f(…)`).
- **Pattern-matching semantics** (`mayuzin.tex` Fig. 2) ↔ `Mayuzin.ml::match0/match1/matchi`.
- **Renaming-lift `vⁱ ↓ ρ`** (`mayuzin.tex` Fig. 3) ↔ `Mayuzin.ml::insert_splice/insert_splicei`.
- **Typing rules** (`type.tex` Figs. 4–5) ↔ `MayuzinTypeChecker.ml::tcheck/tcheckpat`, including the `i=0` rejection in `Splice`/`PSplice` and the `i=1` restriction for `PHOV`.
- **Subject-reduction proof** (`properties.tex`) — the `E-Match-Succ` case uses `pattern_matching_0` + `extended_substitution`; the HOV case of `pattern_matching` uses the `replacement` lemma. These three lemmas are the **novel** proof obligations introduced by analytical metaprogramming.

### Known discrepancies a contributor must be aware of
1. **No parser/lexer in the repo.** `implementation.tex` claims a combinator parser; none is checked in. Examples are written as OCaml AST literals. → *Low-hanging task: implement the front end.*
2. **`fix` semantics.** `memo-2025-01-01.txt` records that the old `fix (λf.λx.e) v` rule broke progress (`fix(λf.λx.e)` is neither a value nor reducible). The thesis adopts **Solution 1**: `fix(λf.e) → e[f ↦ fix(λf.e)]`, and `Mayuzin.ml::eval0` for `Fix` builds a `ValFix0(a,b,body,env)` unrolled on application. The IPSJ paper uses the two-level `fix` form.
3. **`run` is in the paper, not the thesis.** The thesis calculus drops `run` and uses an integer stage index `i`; the IPSJ paper keeps `run` and uses environment classifiers `γ`. The implementation follows the thesis (no `run`, stage-indexed `i`).
4. **`MayuSyntax.ml` vs `MayuzinSyntax.ml`.** The two differ only in `env ref` vs `env` and the presence of `ValFix0`. `Mayuzin.ml` opens `MayuzinSyntax`; `Mayuzin1.ml` opens `MayuSyntax`. Keep them in sync if you edit syntax.
5. **IPSJ `proof.tex` is unused.** `IPSJ-PRO/main.tex` has `\input{semantics}` and `\input{proof}` commented out, so the paper currently shows only lemma/theorem *statements* in `property.tex`. To submit a full version, uncomment those includes.
6. **Bibliography mismatch.** `Master_Thesis/bibliography.bib` contains many crypto/SMT entries (alamic, lyubashevsky, …) that appear unrelated to MSP; the MSP-relevant keys are `DBLP:conf/esop/CalcagnoMT04`, `DBLP:conf/popl/TahaN03`, `DBLP:conf/gpce/StuckiBO21`, `DBLP:conf/dsl/SheardBP99`, `DBLP:journals/jcss/Milner78`, `DBLP:journals/pacmpl/XieWNY23`, `DBLP:journals/ftpl/Kiselyov18`.

---

## 8. Where to start contributing

| You want to… | Start here | Then |
|---|---|---|
| Add a front end (parser/lexer) | `implementation.tex` §1 (claims combinator parsing) | write `parser.mly`/`lexer.mll` producing `MayuzinSyntax.exp` |
| Add a new code pattern | `MayuzinSyntax.ml::pattern` + `Mayuzin.ml::match1`/`matchi` + `MayuzinTypeChecker.ml::tcheckpat` + thesis Fig. 2 | extend the `pattern_matching` lemma case in `properties.tex` |
| Add `run` to the thesis calculus | `IPSJ-PRO/type.tex` T-Run + `IPSJ-PRO/proof.tex` lem:run | port to `Master_Thesis/type.tex` + add a stage-0 `Run` eval rule |
| Extend to a 3rd stage cleanly | already supported (`evali`, `valuei`); audit `tcheckpat` for the `i+1`/`i−1` arithmetic | add cases to the `replacement`/`pattern_matching` lemmas |
| Prove a new optimization (e.g. `curry` in `type.tex` trailing comment) | `Master_Thesis/type.tex` typing-derivation example | mirror the derivation style of Fig. 5–6 |
| Rebuild the artifacts | `cd Implementations && ocamlfind ocamlopt -package … MayuzinSyntax.ml MayuzinTypeChecker.ml Mayuzin.ml` (no Makefile checked in) | or restore an `ocamlbuild`/`dune` file |
| Submit the IPSJ paper with full proofs | uncomment `\input{semantics}`/`\input{proof}` in `IPSJ-PRO/main.tex` | reconcile `proof.tex`’s older 2-level statements with the multi-level lemmas in the thesis |

### Foundational references to read first
- Taha & Nielsen, *Environment Classifiers*, POPL 2003 (`DBLP:conf/popl/TahaN03`) — the MSP base calculus.
- Calcagno, Moggi, Taha, *ML-like inference for classifiers*, ESOP 2004 (`DBLP:conf/esop/CalcagnoMT04`) — the implicit-classifier / principal-type basis the IPSJ type system extends.
- Stucki, Biboudi, Odersky, *Macro-level staged compilation (Scala 3)*, GPCE 2021 (`DBLP:conf/gpce/StuckiBO21`) — source of the HOV `$f(x⃗)` surface syntax and scope-extrusion-avoidance idea.
- Milner, *A theory of type polymorphism in programming*, JCSS 1978 (`DBLP:journals/jcss/Milner78`) — HM let-polymorphism.
- Sheard, Benaissa, Linger, *Multi-stage programming*, DSL 1999 — generative MSP background.

---

## 9. Notation cheat sheet (for reading the .tex)

| LaTeX macro | Meaning |
|---|---|
| `\bracket{e}` | `⟨e⟩` code/bracket |
| `\escape{e}` | `~e` splice/escape |
| `\hop{f}` / `\hop{f(x)}` | `$f` / `$f(x)` higher-order pattern variable |
| `\match{v}{p}{ρ}` | `M^i(v,p,ρ)` pattern matching |
| `\renamelift{ρ}{v}` | `v ↓ ρ` renaming-lift (the `insert_splice` function) |
| `\rename{a}{x}` / `\renameapp{ρ}{a}` | `(a/x)` / `ρ(a)` renaming |
| `\fun{a}{e}`, `\app{e₁}{e₂}`, `\add`, `\mul`, `\pair`, `\fix` | λ, application, +, *, pair, fix |
| `\Let{a}{e₁}{e₂}` | `let a = e₁ in e₂` |
| `\ematch{e}{…}` | `match e with …` |
| `\instOf{t}{τ}` | `t ≤ τ` instance-of (HM instantiation) |
| `\mayu` | "Mayuzin" |

## 10. File-by-file index (quick lookup)

| File | Role |
|---|---|
| `Implementations/Syntax.ml` | V1 2-level AST: `exp0`/`exp1`/`value0`/`value1`/patterns |
| `Implementations/MMOCaml.ml` | V1 evaluator + matching + env utils + `insert_splice` + `construct` |
| `Implementations/TypeChecker.ml` | V1 HM type checker (`tcheck0/tcheck1`, `tcheckpat0/pat1`, `unify`) |
| `Implementations/MayuzinSyntax.ml` | V2 multi-level AST (unified `exp`, `value0/1/i`, `PSplice`, `PHOV`, `ValFix0`) |
| `Implementations/MayuSyntax.ml` | V2 variant: `env ref` closures (used by `Mayuzin1.ml`) |
| `Implementations/Mayuzin.ml` | V2 multi-level evaluator (`eval0/eval1/evali`, `match0/match1/matchi`) — canonical |
| `Implementations/Mayuzin1.ml` | V2 variant evaluator over `MayuSyntax` (env-ref; recursion-design experiment) |
| `Implementations/MayuzinTypeChecker.ml` | V2 stage-indexed type checker (`tcheck/tcheckpat` with `i`) |
| `Master_Thesis/*.tex` | The canonical thesis (March 2025); full proofs in `properties.tex` |
| `IPSJ-PRO/*.tex` | Conference draft; 2-level + classifiers + `run`; `proof.tex` has full proofs (unincluded) |
| `My_Research_Documentations/version{1,2,3}.tex` | Working drafts; `version3.tex` ≈ thesis content pre-polish |
| `Master_Thesis/memo-2025-01-01.txt` | Resolved design note: chose `fix(λf.e) → e[f↦fix(λf.e)]` |
