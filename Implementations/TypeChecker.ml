open Syntax
open MMOCaml

type ty = TInt |TBool |TArrow of ty * ty |TPair of ty * ty |TCode of ty |TVar of string(*this is the type var alpha*)
type poly = TMono of ty |TForall of string * poly
type tyenv = (string * poly) list (*we need type environment to handle the var*)(*we need to change it to poly type env because we changed the typing rule of TVAR to tau*)

let rec compare t t' env = 
  match (t, t') with 
  | (TVar(alpha), t') ->
    begin
      try (
      let t1 = lookup alpha env in
      if t1 = t' then Some(env) else None
      ) with _ -> Some(ext env alpha t')
    end
  | (TInt, TInt) -> Some(env)
  | (TBool, TBool) -> Some(env)
  | (TArrow(t1,t2), TArrow(t11,t12)) -> 
    let res1 = compare t1 t11 env in 
    begin 
      match res1 with
      | None -> None 
      | Some(env1) -> compare t2 t12 env1
    end 
  | (TPair(t1,t2), TPair(t11,t12)) -> 
    let res1 = compare t1 t11 env in 
      begin 
        match res1 with
        | None -> None 
        | Some(env1) -> compare t2 t12 env1
      end 
  | (TCode(t1), TCode(t2)) -> compare t1 t2 env
  | _ -> None 

let rec decompose tau = (*tau is polytype*)
  match tau with 
    | (TMono(t)) -> ([],t)(* return value is pair of list and monotype, this t is mono type*)
    | (TForall(alpha, tau')) -> 
      let (tvars, t) = decompose tau' in
      (alpha::tvars,t) (*return value is pair of list of type var and monotype*)

let rec compose tvars tau = 
  match tvars with 
    | [] -> tau
    | head::tail -> TForall(head, compose tail tau)

let rec checkenv alpha env = 
  match alpha with 
    | [] -> true (*bcuz all alpha is included in env*)
    | head::tail -> 
      begin
        try 
          let _ = lookup head env in 
          checkenv tail env 
       with _ -> false
      end 

let rec freetvar t list= (*list for bound type vars*)
    match t with (*we should find unbound type vars*)
      | TInt -> []
      | TBool -> []
      | TArrow(t1,t2) -> freetvar t1 list @ freetvar t2 list 
      | TPair(t1,t2) -> freetvar t1 list @ freetvar t2 list 
      | TCode(t1) -> freetvar t1 list
      | TVar(x) ->
        if List.mem x list then [] (*if we found x in list it's not free then return emptylist*)(*List.mem is use to find var in a list*)
        else
           [x]
      
let (<<) tau tau' = 
      let (alpha, t) = decompose tau in 
      let (beta, t') = decompose tau' in
      let env = emptyenv() in
      let result = compare t t' env in 
      match result with 
        | None -> false
        | Some(env1) -> 
      let result_alpha = checkenv alpha env1 in 
      let freelist = freetvar t alpha in 
      let result_beta = not(subset beta freelist) in 
      result_alpha && result_beta

 let rec occurs tx t = (*check if tx is a part of t *)
      if tx = t then true (*if these two are equal true*)
      else 
        match t with (*if t is a fun we have to check is tx is a part of argument type or a part of return type*)
          | TArrow(t1,t2) -> (occurs tx t1) || (occurs tx t2)
          | _ -> false
(* subst_ty : tysubst -> ty -> ty *)
(* 代入thetaを型t に適用する *)
let rec subst_ty theta t = (*here will come the data with type so it will not go to subst_ty1 and will go directly to pattern matching*)
  let rec subst_ty1 theta1 s = (*here will come when the type is Var s *)
    match theta1 with (*we have to check is theta1 is empty or not if so just reply Var type s cuz we don't need to substitute*)
      |	[] -> TVar(s) 
      | (tx,t1):: theta2 ->  (*if not we will try to check all the pairs in list to know the exact type for Var type s *)
	  if tx = s then t1   (*theta is a list of pairs (type variable, the exact type for this var) so check the type var of a pair is same as Var s if so the return type for s is the exact type of this pair and we have to continue this work unitl we found it or at the end of the list*)
	  else subst_ty1 theta2 s
  in match t with (*we don't need to substitute when the type is Int or Bool but if t is fun type we need to sub argu type and return type*)
    |  TInt -> TInt
    | TBool -> TBool
    | TArrow(t2,t3) -> TArrow(subst_ty theta t2, subst_ty theta t3)
    | TVar(s) -> subst_ty1 theta s (* if t is Type var s we need to go to subst_ty1 function*)
    | TCode(t2) -> TCode(subst_ty theta t2)
    | TPair(t2,t3) -> TPair(subst_ty theta t2, subst_ty theta t3)
(* subst_tyenv  : tysubst -> tyenv -> tyenv *)
(* 代入thetaを型環境 te に適用する *)
let subst_tyenv theta te = (*substitution theta to type environment*) (*type environment is a list of pairs (var,the type of that var)*)
  List.map (fun (x,t) -> (x, subst_ty theta t)) te (*all second part of pairs elements in type environment should be substituted by theta*)
(* List.mapは OCaml における リストに対する iterator である *)

(* subst_eq : tysubst -> (ty * ty) list -> (ty * ty) list *)
(* 代入thetaを型の等式のリスト eql に適用する *)
let subst_eql theta eql = (* is substitution theta to all pairs of types in list *)
  List.map (fun (t1,t2) -> (subst_ty theta t1, subst_ty theta t2)) (*subst_ty is substitution to one type so by using this fun we can sub all types of pairs in list can be substituted one by one*)
	   eql

(* compose_subst : tysubst -> tysubst -> tysubst *)
(* 2つの代入を合成した代入を返す。theta1 が「先」でtheta2が「後」である *)
let rec compose_subst theta2 theta1 = (*we are trying to compose theta2 to theta1*)
  let theta11 =  (*first of all we nee to update theta1*)
    List.map (fun (tx,t) -> (tx, subst_ty theta2 t)) theta1 (*theta2: [('ty, t1)]
    theta1: [('tx, t2)] 
    t2 = TArrow('ty, 'ty)
     TArrow(t1,t1) because the part t in theta 1 may also include type var *)
  in
    List.fold_left (fun tau -> fun (tx,t) -> (*tau is the first argu of this whole fun and pair of (tx,t) is the second argu of whole fun*)
		      try 
			let _ = lookup tx theta11 in (*tau is like x and (tx,t) is like a1 so a1 is an element of theta2 so we need to check is (tx,t) is already have in theta 11 or not*)
			  tau (*if we found we don't need to compose this pair to tau*)
		      with Failure(_) ->
			    (tx,t) :: tau) (*if not we need to append to tau*)
                   theta11 (*tau is smiliar with theta11 in some cases*)
                   theta2
(* List.fold_left は、リストに対する iterator であり、
 * List.fold_left f x [a1;a2;a3] は  (f (f (f x a1) a2) a3) を返す
 *)
    let unify eql =   (*eql is the list of pairs of two type*)(*unify fun accepts the list of two types as argu and return the type substitution*)
      let rec solve eql theta = (*if eql is empty we don't need to unify and return the current substitution phase*)(*theta is the return type of unify same as tysub*)
        match eql with
          | [] -> theta
          | (t1,t2):: eql2 ->
	          if t1 = t2 then solve eql2 theta
	          else 
              begin
                match (t1,t2) with
	                | (TArrow(t11,t12),TArrow(t21,t22))
	                    -> solve ((t11,t21)::(t12,t22)::eql2) theta

                  | (TCode(t11),TCode(t21)) 
                       ->  solve ((t11,t21)::eql2) theta

                  | (TPair(t11,t12),TPair(t21,t22))
	                    -> solve ((t11,t21)::(t12,t22)::eql2) theta
                
	                | (TVar(s), _)
	                    -> if (occurs t1 t2) then failwith "unification failed"
	                      else solve (subst_eql [(s,t2)] eql2) (*now we are considering the situtation of t1 is var s and t1 also didn't occour in t2 so we can unify t1 and t2 that means we can substitute s with t2 in the rest of the equation *)
	                      (compose_subst [(s,t2)] theta)
	                | (_,TVar(s))
	                    -> if (occurs t2 t1) then failwith "unification failed"
	                      else solve (subst_eql [(s,t1)] eql2)
	                      (compose_subst [(s,t1)] theta) (*so we found out the type of Var s if t1 so we need to give the pair of information to theta by composing *)
	                | (_,_) -> failwith "unification failed"
                
              end
      in solve eql [] (*empty theda*)


let rec tcheckargs t_f xList te= (*check t_f(it's type) and type of xList*)
  match (t_f, xList) with (*t_f should be poly type we need to revise it*)
    | (TCode(t), []) -> t 
    | (TArrow(TCode(t1),t2), x::xl) -> (*type of f in te TCode(t1) is the type of argument *)(*t1 = TInt and t2 = TCode(TPair(TInt, TInt))*)
        let tau = lookup x te in   
        let t3 = snd(decompose tau) in
        let _ = unify [(t1,t3)] in
        tcheckargs t2 xl te
    | _ -> failwith "checking the type of arguments of xlist"
and 
     tcheckcases t1 caseList t_res te =
        match caseList with
        | [] -> t_res (*just return the result type of the first case*)
        | (p0,e0)::caseList -> 
            if t1 = tcheckpat0 te p0 && t_res = tcheck0 te e0 then 
              tcheckcases t1 caseList t_res te
          else failwith "Type of pattern or expression is not the same as type of e1 or the type of the result of first case"
and 
       tcheckcase1 e1 match_cases te = 
            let t1 = tcheck0 te e1 in (*t1 should be the same as type of pattern p0 in caselist*)
            (*assert (t1 = TCode(TArrow((TInt, TPair(TInt,TInt))))); check t1*)
            match match_cases with
            | ([],e0) -> tcheck0 te e0  (*it's means perform pattern match for no pattern*)
            | ((p0,e01)::caseList,e0) -> (*check the first case pair of pattern and result exp*)
          (*  assert(tcheckpat0 te p0 = TCode(TArrow((TInt, TPair(TInt,TInt)))));  *)
            if t1 = tcheckpat0 te p0 then 
                  tcheckcases t1 ((p0,e01)::caseList) (tcheck0 te e0) te (*the 2nd arg is list of cases 3rd arg is type of the result of whole match.*)(*match e1 with
                | p0 -> e0 e0 is the result of the whole expression so we have to check the type of e0 to get type of result t_res *)(*if type of p0 is equal t1 call other fun to check the rest of cases*)
              else failwith "Type of expression and pattern are different."
and
     tcheck0 te e = (*it takes two argus type environment and argu expression return the type of input expression *)
    match e with
      | Var0(s)    ->  snd(decompose(lookup s te))

      | IntCons0(_)    -> TInt(*if its IntLit then the type of expression is TInt*)
      
      | BoolCons0(_) -> TBool
      
      | Plus0(e1,e2) -> 
        let t1 = tcheck0 te e1 in (*t1 is the type of fun that should be TArrow(ty,ty)*)
        let t2 = tcheck0 te e2 in 
        let _  = unify [(TInt,t1);(TInt,t2)] in 
        TInt
      
      | Minus0(e1,e2) ->  tcheck0 te (Plus0(e1,e2))

      | Times0(e1,e2) ->  tcheck0 te (Plus0(e1,e2))

      | Div0(e1,e2) ->  tcheck0 te (Plus0(e1,e2))

      | Fun0(x, e1) -> (*x is argu and e1 is the body of funciton*)
        let tau1 = lookup x te in (*t1 is the type of argument*)
        let t1 = snd(decompose tau1) in 
        let t2 = tcheck0 te e1 in (*t2 is the type of return value (expression)*)
        TArrow(t1,t2)

      | App0(e1,e2) ->  (*e1 is function and e2 is argu*)
        let t1 = tcheck0 te e1 in (*t1 is the type of fun that should be TArrow(ty,ty)*)
        let t2 = tcheck0 te e2 in (*t2 is the type of argu*)
          begin
           match t1 with
            | TArrow(t10,t11) -> 
              let theta = unify [(t10,t2)] in 
              subst_ty theta t11   
            | _ -> failwith "type error in App"
          end 

      | Pair0(e1,e2) -> 
          let t1 = tcheck0 te e1 in 
          let t2 = tcheck0 te e2 in 
          TPair(t1,t2)
      
      | Match(e1,match_cases) -> 
        tcheckcase1 e1 match_cases te
 
      | Let0(x,e1,e2) -> 
        let tau1 = lookup x te in (*t1 is polytype we need to decompose this to change it to monotype*)
        let t1 = snd(decompose tau1) in (*snd for sencond element of the pair value*)
        let t2 = tcheck0 te e1 in (*t2 is monotype*)
        let _  = unify [(t1,t2)] in 
        tcheck0 te e2


      | Code(e1) -> 
         let t1 = tcheck1 te e1 in 
         TCode(t1)

and 

 tcheck1 te e = (*it takes two argus type environment and argu expression return the type of input expression *)
    match e with
      | Var1(s)    ->  snd(decompose(lookup s te))
      
      | IntCons1(_)    -> TInt (*if its IntLit then the type of expression is TInt*)
        
      | BoolCons1(_) -> TBool

      | Plus1(e1,e2) -> 
        let t1 = tcheck1 te e1 in (*t1 is the type of fun that should be TArrow(ty,ty)*)
        let t2 = tcheck1 te e2 in 
        let _  = unify [(TInt,t1);(TInt,t2)] in 
        TInt
        
      | Minus1(e1,e2) ->  tcheck1 te (Plus1(e1,e2))
  
      | Times1(e1,e2) ->  tcheck1 te (Plus1(e1,e2))
  
      | Div1(e1,e2) ->  tcheck1 te (Plus1(e1,e2))    

      | Fun1(x, e1) -> (*x is argu and e1 is the body of funciton*)
          let tau1 = lookup x te in (*t1 is the type of argument*)
          let t1 = snd(decompose tau1) in 
          let t2 = tcheck1 te e1 in (*t2 is the type of return value (expression)*)
          TArrow(t1,t2) (* the type of the whole fun is from t1 to t2*)
      | App1(e1,e2) ->  (*e1 is function and e2 is argu*)
          let t1 = tcheck1 te e1 in (*t1 is the type of fun that should be TArrow(ty,ty)*)
          let t2 = tcheck1 te e2 in (*t2 is the type of argu*)
          begin
            match t1 with
              | TArrow(t10,t11) -> 
                let theta = unify [(t10,t2)] in 
                subst_ty theta t11   
              | _ -> failwith "type error in App"
          end 

      | Pair1(e1,e2) -> 
            let t1 = tcheck1 te e1 in 
            let t2 = tcheck1 te e2 in 
            TPair(t1,t2)

      | Let1(x,e1,e2) -> 
        let tau1 = lookup x te in (*t1 is polytype we need to decompose this to change it to monotype*)
        let t1 = snd(decompose tau1) in (*snd for sencond element of the pair value*)
        let t2 = tcheck1 te e1 in (*t2 is monotype*)
        let _  = unify [(t1,t2)] in 
        tcheck1 te e2  

      | Splice(e1) -> 
            let t1 = tcheck0 te e1 in 
              begin 
                match t1 with 
                  |TCode(t2) -> t2 (*TCode(t2) is the same as t1, t2 here is just a pattern var and return t2 is the level 0 exp type because it is the result of Splice(TCode(t2)) *)
                  | _ -> failwith "type error in Splice"
              end
and
   tcheckpat0 te pattern0 = (*This is the type checker for level 0 patterns*)
      match pattern0 with
          | PVar0(s)    ->  snd(decompose(lookup s te))
          
          | PIntCons0(_)    -> TInt (*if its IntLit then the type of expression is TInt*)
          
          | PBoolCons0(_) -> TBool

          | PPair0(p1,p2) -> (*p1 and p2 are level0 patterns*)
                    let t1 = tcheckpat0 te p1 in 
                    let t2 = tcheckpat0 te p2 in 
                    TPair(t1,t2) 
                 
          | PCode(p1) -> 
                   let t1 = tcheckpat1 te p1 in (*p1 here is level1 pattern*)
                   TCode(t1)
          
and 
    tcheckpat1 te pattern1 = 
      match pattern1 with
          | PVar1(s)    ->  snd(decompose(lookup s te))
                
          | PIntCons1(_)    -> TInt (*if its IntLit then the type of expression is TInt*)
          
          | PBoolCons1(_)   -> TBool      
          
          | PPlus(e1,e2) -> 
            let t1 = tcheckpat1 te e1 in (*t1 is the type of fun that should be TArrow(ty,ty)*)
            let t2 = tcheckpat1 te e2 in 
            let _  = unify [(TInt,t1);(TInt,t2)] in 
            TInt
            
          | PMinus(e1,e2) ->  tcheckpat1 te (PPlus(e1,e2))
      
          | PTimes(e1,e2) ->  tcheckpat1 te (PPlus(e1,e2))
      
          | PDiv(e1,e2) ->  tcheckpat1 te (PPlus(e1,e2))

          | PFun(x, p1) -> (*x is argu and p1(level1 pattern) is the body of funciton*)
                    let tau1 = lookup x te in (*t1 is the type of argument*)
                    let t1 = snd(decompose tau1) in 
                    let t2 = tcheckpat1 te p1 in (*t2 is the type of return value (expression)*)
                    TArrow(t1,t2) (* the type of the whole fun is from t1 to t2*)
          | PApp(p1,p2) ->  (*p1 is function and p2 is argu both are level1 patterns*)
                    let t1 = tcheckpat1 te p1 in (*t1 is the type of fun that should be TArrow(ty,ty)*)
                    let t2 = tcheckpat1 te p2 in (*t2 is the type of argu*)
                    begin
                      match t1 with
                        | TArrow(t10,t11) -> 
                          let theta = unify [(t10,t2)] in 
                          subst_ty theta t11   
                        | _ -> failwith "type error in App"
                    end 
          
          | PPair1(p1,p2) -> 
                      let t1 = tcheckpat1 te p1 in 
                      let t2 = tcheckpat1 te p2 in 
                      TPair(t1,t2)

          | PLet1(x,e1,e2) -> 
                      let tau1 = lookup x te in (*t1 is polytype we need to decompose this to change it to monotype*)
                      let t1 = snd(decompose tau1) in (*snd for sencond element of the pair value*)
                      let t2 = tcheckpat1 te e1 in (*t2 is monotype*)
                      let _  = unify [(t1,t2)] in 
                      tcheckpat1 te e2  

          | PHOV(f, xList) ->  (*f is HOV and its argument x list*)
              let t_f = snd(decompose(lookup f te)) in  (*find type of f in type env*)        
              tcheckargs t_f xList te

  let te0 = [("x",TMono(TInt)); ("y", TMono(TInt)); ("f", TMono(TArrow(TCode(TInt), TCode(TPair(TInt,TInt)))))]
  let te1 = [("n",TMono(TInt)); ("id", TForall("y",TMono(TArrow(TVar("y"),TVar("y"))))); ("x",TForall("z",TMono(TVar("z")))); ("m",TMono(TInt)); ("f", TMono(TArrow(TCode(TInt),TCode(TPair(TInt,TBool)))))] (*By adding TForall(y,poly) free var y will be bound*)
    (*match <fun x -> (x,1)> with
| <fun y -> $f(y)> -> f <2>
result of eval0: <(2,1)>
result of tcheck0: TCode(TPair(TInt,TInt)) (te: [(x, TInt); (y, TInt); (f, TArrow(TCode(TInt), TCode(TInt)))])
let te = [("x", TInt); ("y", TInt); ("f", TArrow(TCode(TInt), TCode(TPair(TInt,TInt))))]*)