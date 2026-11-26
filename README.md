<div align="center">

# Mayuzin

**Build code ⟨ · ⟩ and inspect code ⟨ · ⟩ — both at runtime, both type-safe.**

A multi-stage programming language that unifies *runtime code generation*
with *runtime code analysis*, keeping Hindley–Milner let-polymorphism and a
proved static type-safety guarantee.

[![Language](https://img.shields.io/badge/language-OCaml-EF8B17?logo=ocaml&logoColor=white)](#build--run)
[![Type system](https://img.shields.io/badge/type%20system-Hindley%E2%80%93Milner%20%2B%20staging-5B2D8E)](#what-it-contributes)
[![Type safety](https://img.shields.io/badge/type%20safety-progress%20%26%20subject%20reduction-0074AD)](#type-safety)
[![Staging](https://img.shields.io/badge/staging-multi--level%20i%20%E2%89%A5%200-009688)](#what-it-contributes)
[![DOI](https://img.shields.io/badge/DOI-10.2197%2Fipsjjip.33.461-9146FF)](https://doi.org/10.2197/ipsjjip.33.461)
[![Journal](https://img.shields.io/badge/Journal%20of%20Information%20Processing-33%3A461%E2%80%93470%2C%202025-0074AD)](https://doi.org/10.2197/ipsjjip.33.461)

*Ya Mone Zin* · Master's Program in Computer Science, University of Tsukuba
*Supervised by Prof. Yukiyoshi Kameyama*

</div>

---

## Motivation

Existing multi-stage programming (MSP) languages fall into two camps.

*Generative* languages (MetaOCaml, MetaML) build code values at runtime but
cannot take one apart. *Analytical* frameworks (Scala 3 macros, MacoCaml) can
pattern-match on the structure of code — but only at compile time. In both
camps, a programmer who wants to inspect and rewrite a code value at runtime
must leave the statically typed core.

Mayuzin closes that gap: pattern matching **on code values at runtime**,
inside a typed staged calculus, without giving up let-polymorphism or type
safety.

## What it contributes

| Capability | Generative MSP | Analytical MSP | **Mayuzin** |
|---|:---:|:---:|:---:|
| Build code at runtime | ✔ | ✘ | ✔ |
| Pattern-match code at runtime | ✘ | compile-time only | ✔ |
| Match *open* code (free variables under binders) | limited | ✔ | ✔ via **higher-order pattern variables** `$f(x₁,…,xₙ)` |
| ML let-polymorphism across stages | partial | ✘ | ✔ |
| Static type safety | ✔ | ✔ | ✔ proved |

The headline capability is a one-line code optimizer written as an ordinary
`match` over code values — simultaneously *analytical* (it destructures the
code), *generative* (it produces new code), and *open* (it matches code with
free variables). Higher-order pattern variables carry a side condition that
prevents scope extrusion, so open-code matching stays sound.

**Type safety** is the formal core of the thesis: canonical forms,
polymorphism-aware (extended) substitution, a renaming-lift lemma for matched
open values, and pattern-matching lemmas combine into **progress** and
**subject reduction** for the staged calculus.

Two presentations of the calculus exist:

- **Multi-level** (master's thesis) — integer stage indices, arbitrarily deep
  nesting; the reference implementation follows this.
- **Two-level** (JIP paper) — environment classifiers in the tradition of
  Taha–Nielsen, with a `run` primitive for executing generated code.

## Implementation

The reference implementation is a staged evaluator and type checker in OCaml.
The pipeline:

```
 program (OCaml AST value)
       │
       ▼
 MayuzinTypeChecker.tcheck          HM unification, stage i
       │ well-typed
       ▼
 Mayuzin.eval0                      staged small-step evaluator
       │                            (eval0 / eval1 / evali per tier)
       ▼
 code value ──► match0 / match1 / matchi
                code patterns, HOV side condition,
                renaming-lift (vⁱ ↓ ρ)
```

Notable machinery lives in the pattern-matching engine: a renaming
environment threaded under binders (bound variable ↔ pattern variable), the
HOV side condition, and the renaming-lift that turns a matched open value
into a `λx⃗.⟨…⟩` closure.

## Repository structure

```
Implementations/               OCaml reference implementation
├── MayuzinSyntax.ml           multi-level AST (constructs: ⟨e⟩, ~e, $f(x⃗), …)
├── Mayuzin.ml                 evaluator + pattern-matching engine   ← canonical V2
├── MayuzinTypeChecker.ml      stage-indexed type checker             ← canonical V2
├── Syntax.ml, MMOCaml.ml, TypeChecker.ml     Version 1 (two-stage, JIP calculus)
Master_Thesis/                 thesis (2025): calculus, type system, full proofs
IPSJ-PRO/                      JIP paper sources (two-level + classifiers + run)
KNOWLEDGE_MAP.md               guided tour for new contributors
```

*Internal design notes and superseded working drafts are kept in the author's
local copy and are not distributed with this repository.*

## Build & run

Verified with **OCaml 5.5.2** (Homebrew, macOS). The modules are plain
stdlib-only OCaml; compile them in dependency order and link your driver:

```bash
cd Implementations
ocamlopt -c MayuzinSyntax.ml
ocamlopt -c Mayuzin.ml          # requires MayuzinSyntax.cmi
ocamlopt -c MayuzinTypeChecker.ml
ocamlopt -o demo MayuzinSyntax.cmx Mayuzin.cmx MayuzinTypeChecker.cmx driver.ml
./demo
```

Prefer the interactive toplevel? Load the modules as real modules and work in
`utop`/`ocaml`:

```ocaml
#mod_use "MayuzinSyntax.ml";;
#mod_use "Mayuzin.ml";;
#mod_use "MayuzinTypeChecker.ml";;
```

> **Note:** `ocaml a.ml b.ml c.ml` does **not** chain files — only the first
> file is executed. Use the `#mod_use` script above instead.
>
> The type checker resolves *every* variable — including lambda-bound
> binders inside code — through its type environment, so a binder's type must
> be declared (e.g. `tcheck [("x", TMono TInt)] (Code (Fun ("x", Plus (Var "x", IntCons 1)))) 0`).

Known limitation: there is no parser/lexer front end yet — programs are
constructed directly as OCaml AST values (see the thesis's `implementation`
chapter). Adding `parser.mly` / `lexer.mll` over `MayuzinSyntax.exp` is the
natural first contribution.

Version 1 (`Syntax.ml` / `MMOCaml.ml` / `TypeChecker.ml`) is retained as the
historical two-stage implementation matching the JIP paper; it does **not**
currently compile as checked in (a missing `and` keyword before `match_cases`
in `Syntax.ml`, present since 2024-10-28).

## Publications

**MAYUZIN: Runtime Generative and Analytical Metaprogramming**
*Ya Mone Zin and Yukiyoshi Kameyama.*
Journal of Information Processing (JIP), IPSJ, Vol. 33, pp. 461–470, 2025.
Accepted March 19, 2025 · Published on J-STAGE August 15, 2025.
DOI: [10.2197/ipsjjip.33.461](https://doi.org/10.2197/ipsjjip.33.461)

<details>
<summary><strong>BibTeX</strong></summary>

```bibtex
@article{zin2025mayuzin,
  author  = {Zin, Ya Mone and Kameyama, Yukiyoshi},
  title   = {{MAYUZIN}: Runtime Generative and Analytical Metaprogramming},
  journal = {Journal of Information Processing},
  volume  = {33},
  pages   = {461--470},
  year    = {2025},
  doi     = {10.2197/ipsjjip.33.461},
  url     = {https://doi.org/10.2197/ipsjjip.33.461}
}
```

</details>

The full formal development — the multi-level calculus, the type system, and
the complete type-safety proofs — is in the master's thesis
(`Master_Thesis/`, University of Tsukuba, 2025).

## Attribution

- **Author & implementation** — Ya Mone Zin
- **Coauthor & supervisor** — Prof. Yukiyoshi Kameyama, Department of
  Computer Science, University of Tsukuba

Foundations this work builds on: Taha & Nielsen (POPL 2003, environment
classifiers), Calcagno–Moggi–Taha (ESOP 2004, ML-like inference for
classifiers), Stucki–Biboudi–Odersky (GPCE 2021, higher-order pattern
variables in Scala 3), Milner (JCSS 1978, let-polymorphism).

## Status

- ✔ Multi-level reference implementation (V2): evaluator, pattern-matching
  engine, stage-indexed type checker — verified on OCaml 5.5.2
- ✔ Two-level implementation generation (V1) retained as the JIP-calculus
  record (see build note above)
- ✔ Type-safety proofs: progress + subject reduction (thesis)
- ✘ Parser/lexer front end — not yet implemented
- ✘ `run` primitive in the multi-level calculus (paper-only for now)

## License

No license has been selected yet. Until a LICENSE file is added, all rights
are reserved by the author.
