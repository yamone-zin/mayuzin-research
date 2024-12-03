open MayuzinSyntax
open Mayuzin

type ty = TInt |TArrow of ty * ty |TPair of ty * ty |TCode of ty |TVar of string(*this is the type var alpha*)
type poly = TMono of ty |TForall of string * poly
type tyenv = (string * poly) list (*we need type environment to handle the var*)(*we need to change it to poly type env because we changed the typing rule of TVAR to tau*)

let rec decompose tau = (*tau is polytype*)
  match tau with 
    | (TMono(t)) -> ([],t)(* return value is pair of list and monotype, this t is mono type*)
    | (TForall(alpha, tau')) -> 
      let (tvars, t) = decompose tau' in
      (alpha::tvars,t) (*return value is pair of list of type var and monotype*)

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
    | TArrow(t2,t3) -> TArrow(subst_ty theta t2, subst_ty theta t3)
    | TVar(s) -> subst_ty1 theta s (* if t is Type var s we need to go to subst_ty1 function*)
    | TCode(t2) -> TCode(subst_ty theta t2)
    | TPair(t2,t3) -> TPair(subst_ty theta t2, subst_ty theta t3)
(* subst_tyenv  : tysubst -> tyenv -> tyenv *)
(* 代入thetaを型環境 te に適用する *)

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

let rec tcheckcases t1 caseList t_res te i =
  match caseList with
  | [] -> t_res (*just return the result type of the first case*)
  | (p,e)::caseList -> 
      let theta = unify[(t1,tcheckpat te p i); (t_res, tcheck te e i)] in
        tcheckcases (subst_ty theta t1) caseList (subst_ty theta t_res) te i

and 
  tcheckcase e match_cases te i = 
  let t1 = tcheck te e i in (*t1 should be the same as type of pattern p0 in caselist*)
  (*assert (t1 = TCode(TArrow((TInt, TPair(TInt,TInt))))); check t1*)
  match match_cases with
  | ([],e1) -> tcheck te e1 i (*it's means perform pattern match for no pattern*)
  | ((p,e2)::caseList,e1) -> (*check the first case pair of pattern and result exp*)
        tcheckcases t1 ((p,e2)::caseList) (tcheck te e1 i) te i(*the 2nd arg is list of cases 3rd arg is type of the result of whole match.*)(*match e1 with
      | p0 -> e0 e0 is the result of the whole expression so we have to check the type of e0 to get type of result t_res *)(*if type of p0 is equal t1 call other fun to check the rest of cases*)
    
and 
  tcheck te e i = (*it takes two argus type environment and argu expression return the type of input expression *)
  match e with
  | Var(s)    ->  snd(decompose(lookup s te))

  | IntCons(_)    -> TInt(*if its IntLit then the type of expression is TInt*)
  
  | Plus(e1,e2) -> 
    let t1 = tcheck te e1 i in (*t1 is the type of fun that should be TArrow(ty,ty)*)
    let t2 = tcheck te e2 i in 
    let _  = unify [(TInt,t1);(TInt,t2)] in 
    TInt

  | Times(e1,e2) ->  tcheck te (Plus(e1,e2)) i

  | Fun(x, e1) -> (*x is argu and e1 is the body of funciton*)
    let tau1 = lookup x te in (*t1 is the type of argument*)
    let t1 = snd(decompose tau1) in 
    let t2 = tcheck te e1 i in (*t2 is the type of return value (expression)*)
    TArrow(t1,t2)

  | App(e1,e2) ->  (*e1 is function and e2 is argu*)
    let t1 = tcheck te e1 i in (*t1 is the type of fun that should be TArrow(ty,ty)*)
    let t2 = tcheck te e2 i in (*t2 is the type of argu*)
      begin
        match t1 with
          | TArrow(t10,t11) -> 
              let theta = unify [(t10,t2)] in 
              subst_ty theta t11   
          | _ -> failwith "type error in App"
      end 

  | Pair(e1,e2) -> 
      let t1 = tcheck te e1 i in 
      let t2 = tcheck te e2 i in 
      TPair(t1,t2)
  
  | Match(e1,match_cases) -> 
    tcheckcase e1 match_cases te i

  | Let(x,e1,e2) -> 
    let tau1 = lookup x te in (*t1 is polytype we need to decompose this to change it to monotype*)
    let t1 = snd(decompose tau1) in (*snd for sencond element of the pair value*)
    let t2 = tcheck te e1 i in (*t2 is monotype*)
    let _  = unify [(t1,t2)] in 
    tcheck te e2 i

  | Fix(e1) -> 
     let t1 = tcheck te e1 i in 
     begin
      match t1 with (*the type of e1 is t -> t so two t must be same and we check the equality of two types by unify*)
       | TArrow(t10,t11) -> 
         let theta = unify [(t10,t11)] in 
         subst_ty theta t11   
       | _ -> failwith "type error in Fix"
     end 
  
  | Splice(e1) -> 
    if i = 0 then failwith "Splice at stage 0 is not allowed."
    else 
      let t1 = tcheck te e1 i in 
      begin 
        match t1 with 
          |TCode(t2) -> t2 (*TCode(t2) is the same as t1, t2 here is just a pattern var and return t2 is the level 0 exp type because it is the result of Splice(TCode(t2)) *)
          | _ -> failwith "type error in Splice"
      end

  | Code(e1) -> 
     let t1 = tcheck te e1 (i+1) in 
     TCode(t1)

and 
  tcheckpat te pattern i = 
      match pattern with
          | PVar(s)    ->  snd(decompose(lookup s te))
                
          | PIntCons(_)    -> TInt (*if its IntLit then the type of expression is TInt*)      
          
          | PPlus(p1,p2) -> 
            let t1 = tcheckpat te p1 i in (*t1 is the type of fun that should be TArrow(ty,ty)*)
            let t2 = tcheckpat te p2 i in 
            let _  = unify [(TInt,t1);(TInt,t2)] in 
            TInt
      
          | PTimes(p1,p2) ->  tcheckpat te (PPlus(p1,p2)) i

          | PFun(x, p1) -> (*x is argu and p1(level1 pattern) is the body of funciton*)
                    let tau1 = lookup x te in (*t1 is the type of argument*)
                    let t1 = snd(decompose tau1) in 
                    let t2 = tcheckpat te p1 i in (*t2 is the type of return value (expression)*)
                    TArrow(t1,t2) (* the type of the whole fun is from t1 to t2*)
          
          | PApp(p1,p2) ->  (*p1 is function and p2 is argu both are level1 patterns*)
                    let t1 = tcheckpat te p1 i in (*t1 is the type of fun that should be TArrow(ty,ty)*)
                    let t2 = tcheckpat te p2 i in (*t2 is the type of argu*)
                    begin
                      match t1 with
                        | TArrow(t10,t11) -> 
                          let theta = unify [(t10,t2)] in 
                          subst_ty theta t11   
                        | _ -> failwith "type error in App"
                    end 
          
          | PPair(p1,p2) -> 
                      let t1 = tcheckpat te p1 i in 
                      let t2 = tcheckpat te p2 i in 
                      TPair(t1,t2)

          | PLet(x,p1,p2) -> 
                      let tau1 = lookup x te in (*t1 is polytype we need to decompose this to change it to monotype*)
                      let t1 = snd(decompose tau1) in (*snd for sencond element of the pair value*)
                      let t2 = tcheckpat te p1 i in (*t2 is monotype*)
                      let _  = unify [(t1,t2)] in 
                      tcheckpat te p2 i
          
          | PFix(p1) -> 
                  let t1 = tcheckpat te p1 i in 
                  match t1 with
                        | TArrow(t10,t11) -> 
                          let theta = unify [(t10,t11)] in 
                          subst_ty theta t11   
                        | _ -> failwith "type error in App"
                    end 

          | PCode(p1) -> 
                let t1 = tcheckpat te p1 (i+1) in (*p1 here is level1 pattern*)
                TCode(t1)
          
          | PSplice(p1) -> 
                if i = 0 then failwith "Splice at stage 0 is not allowed."
                else 
                  let t1 = tcheckpat te p1 (i-1) in 
                    begin 
                      match t1 with 
                        |TCode(t2) -> t2 (*TCode(t2) is the same as t1, t2 here is just a pattern var and return t2 is the level 0 exp type because it is the result of Splice(TCode(t2)) *)
                        | _ -> failwith "type error in Splice"
                   end

          | PHOV(f, xList) ->  (*f is HOV and its argument x list*)
             if i = 1 then  
                let t_f = snd(decompose(lookup f te)) in  (*find type of f in type env*)        
                tcheckargs t_f xList te
            else failwith "Pattern matcing against code function is only allowed at stage 1."