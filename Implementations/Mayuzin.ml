open MayuzinSyntax

let emptyenv () = [] (*handle environment empty environment *)

let ext(*extend*) env x v(*3 argus env variable and value*) = (x,v) :: env (*add variable x and its value v pair to env*)          

let union env1 env2 = env1@env2 (*union two env*)

let rec intersect list1 list2 =
  match list1 with
  | [] -> [] (* If the first list is empty, return an empty list *)
  | head :: tail ->
      if List.mem head list2 then
        head :: intersect tail list2 (* If `head` is in `list2`, add it to the result *)
      else
        intersect tail list2 (* Otherwise, continue with the tail of `list1` *)

let rec lookup (x) env = 
  match env with
    | [] -> failwith ("unbound variable: " ^ x)
    | (y,v)::tl -> if x = y  then v 
  else lookup x tl 

(*in match1 it use look up function so in pattern matching function it should be a map to x. So, we need range*)
let rec range env = (*this is to extract values from env*)
  match env with 
    |[] -> [] 
    |(x,v)::tail -> v::range tail

let rec subset l1 l2 = (*check if l1 is a subset of l2 or not*)
      match l1 with 
        |[] -> true (*emptyset is the subset of l2*)
        |head::tail -> 
          if List.mem head l2 
            then subset tail l2 
        else false 

let rec construct xlist e = (*constructing lambdax1...lambdaxn.codeofe1<e1>*)
  match xlist with 
  |[] -> Code(e)
  |head::tail -> Fun(head,construct tail e) (*return type is exp*)

let rec exp_to_value0 e = 
    match e with 
    | Code(e1) -> ValCode0(exp_to_value1 e1)
    | Fun(x, e1) -> ValFun0(x,e1,emptyenv())
    |_ -> failwith ("failwith changing to value")
and 

 exp_to_value1 e = 
  match e with 
   | Var(x) -> ValVar1(x)
   | IntCons(n) -> ValInt1(n)
   | Plus(e1, e2) -> ValPlus1 (exp_to_value1 e1, exp_to_value1 e2)
   | Times(e1, e2) -> ValTimes1 (exp_to_value1 e1, exp_to_value1 e2)
   | Fun(x, e1) -> ValFun1 (x, exp_to_value1 e1)
   | Fix(e1) -> ValFix1 (exp_to_value1 e1)
   | Code(e2) -> ValCode1(exp_to_valuei e2 2)
   | App(e1, e2) -> ValApp1 (exp_to_value1 e1, exp_to_value1 e2)
   | Pair(e1, e2) -> ValPair1 (exp_to_value1 e1, exp_to_value1 e2)
   | Let(x,e1,e2) -> ValLet1 (x, exp_to_value1 e1, exp_to_value1 e2) 
   | Match(e1,(caseList1,e2)) -> ValMatch1(exp_to_value1 e1,(List.map (fun(pattern,exp)-> (pattern, (exp_to_value1 exp))) caseList1,exp_to_value1 e2))
   | _ -> failwith ("fail with exp to v1")
and
  exp_to_valuei e i = 
  match e with 
    | Var(x) -> ValVari(x)
    | IntCons(n) -> ValInti(n)
    | Plus(e1, e2) -> ValPlusi (exp_to_valuei e1 i, exp_to_valuei e2 i)
    | Times(e1, e2) -> ValTimesi (exp_to_valuei e1 i, exp_to_valuei e2 i)
    | Fun(x, e1) -> ValFuni (x, exp_to_valuei e1 i)
    | Fix(e1) -> ValFixi (exp_to_valuei e1 i)
    | Code(e2) -> ValCodei(exp_to_valuei e2 (i+1))
    | Splice(e1) -> 
      if i = 2 then ValSplice1(exp_to_value1 e1) 
      else if i > 2 then ValSplicei(exp_to_valuei e1 (i-1)) 
      else failwith ("stage less than 2 is not allowed in valuei")
    | App(e1, e2) -> ValAppi (exp_to_valuei e1 i, exp_to_valuei e2 i)
    | Pair(e1, e2) -> ValPairi (exp_to_valuei e1 i, exp_to_valuei e2 i)
    | Let(x,e1,e2) -> ValLeti (x, exp_to_valuei e1 i, exp_to_valuei e2 i) 
    | Match(e1,(caseListi,e2)) -> ValMatchi(exp_to_valuei e1 i,(List.map (fun(pattern,exp)-> (pattern, (exp_to_valuei exp i))) caseListi,exp_to_valuei e2 i))

let rec insert_splice value1 env = (*env is rho*)(*downarrow function*)
  match value1 with 
    | ValVar1(a) -> 
      (try(
        let x = lookup a env in 
        Splice(Var(x))) 
      with _ -> Var(a)) 
    | ValInt1(n) -> IntCons(n) 
    | ValPlus1(v11, v12) -> Plus (insert_splice v11 env, insert_splice v12 env)
    | ValTimes1(v11, v12) -> Times (insert_splice v11 env, insert_splice v12 env)
    | ValFun1(a,v1) -> 
      (try(
        let _ = lookup a env in 
         failwith ("failwith belong to rho")) 
      with _ -> Fun(a, insert_splice v1 env)) 
    | ValFix1(v11) -> Fix(insert_splice v11 env)
    | ValCode1(v21) -> Code(insert_splicei v21 env)
    | ValApp1(v11, v12) -> App(insert_splice v11 env, insert_splice v12 env)
    | ValPair1(v11, v12) -> Pair(insert_splice v11 env, insert_splice v12 env)
    | ValLet1(a, v11, v12) -> 
      (try(
        let _ = lookup a env in 
         failwith ("failwith belong to rho")) 
      with _ -> Let(a, insert_splice v11 env, insert_splice v12 env)) 
    | ValMatch1(v11, (caseList1,v12)) -> Match(insert_splice v11 env, (List.map (fun(pattern,value1)-> (pattern, (insert_splice value1 env))) caseList1, insert_splice v12 env ))
and 
 insert_splicei value1 env = (*env is rho*)(*downarrow function*)
  match value1 with 
    | ValVari(a) -> 
      (try(
        let x = lookup a env in 
        Splice(Var(x))) 
      with _ -> Var(a)) 
    | ValInti(n) -> IntCons(n) 
    | ValPlusi(v11, v12) -> Plus (insert_splicei v11 env, insert_splicei v12 env)
    | ValTimesi(v11, v12) -> Times (insert_splicei v11 env, insert_splicei v12 env)
    | ValFuni(a,v1) -> 
      (try(
        let _ = lookup a env in 
         failwith ("failwith belong to rho")) 
      with _ -> Fun(a, insert_splicei v1 env)) 
    | ValFixi(v11) -> Fix(insert_splicei v11 env)
    | ValCodei(v21) -> Code(insert_splicei v21 env)
    | ValSplice1(v11) -> Splice(insert_splice v11 env)
    | ValSplicei(vi1) -> Splice(insert_splicei vi1 env) 
    | ValAppi(v11, v12) -> App(insert_splicei v11 env, insert_splicei v12 env)
    | ValPairi(v11, v12) -> Pair(insert_splicei v11 env, insert_splicei v12 env)
    | ValLeti(a, v11, v12) -> 
      (try(
        let _ = lookup a env in 
         failwith ("failwith belong to rho")) 
      with _ -> Let(a, insert_splicei v11 env, insert_splicei v12 env)) 
    | ValMatchi(v11, (caseListi,v12)) -> Match(insert_splicei v11 env, (List.map (fun(pattern,value1)-> (pattern, (insert_splicei value1 env))) caseListi, insert_splicei v12 env ))
    
let rec apply env v1 list = (*v1 rho*)
    match v1 with 
     | ValVar1(x) -> 
        if List.mem x list then v1 (*if we found x in list it shouldn't be replace*)(*List.mem is use to find var in a list*)
        else
          (try ValVar1(lookup x env)(*if we found x in env we replace x with value otherwise leave as x *)
          with _ -> v1) (*v1 is the value of x *)
     | ValInt1(n) -> v1
     | ValPlus1(v11,v12) -> ValPlus1(apply env v11 list, apply env v12 list)
     | ValTimes1(v11,v12) -> ValTimes1(apply env v11 list, apply env v12 list)
     | ValFun1(x,v11) -> ValFun1(x, apply env v11 (x::list))(*we should retrun function*)(*x is already bound and must not be replaced So we need a set of var which must not be replaced*)  
     | ValApp1(v11,v12) -> ValApp1(apply env v11 list,apply env v12 list)
     | ValPair1(v11,v12) -> ValPair1(apply env v11 list,apply env v12 list)
     | ValFix1(v11) -> ValFix1(apply env v11 list)
     | ValCode1(v21) -> ValCode1(apply_vi env v21 list)
     | ValMatch1(v11,(caseList1,v12)) -> ValMatch1(apply env v11 list, (List.map (fun(pattern,value1)-> (pattern, (apply env value1 list))) caseList1,apply env v12 list))
     | ValLet1(x,v11,v12) -> ValLet1(x, apply env v11 list, apply env v12 (x::list))
and 
  apply_vi env vi list  = 
  match vi with 
  | ValVari(x) -> 
     if List.mem x list then vi (*if we found x in list it shouldn't be replace*)(*List.mem is use to find var in a list*)
     else
       (try ValVari(lookup x env)(*if we found x in env we replace x with value otherwise leave as x *)
       with _ -> vi) (*v1 is the value of x *)
  | ValInti(n) -> vi
  | ValPlusi(v11,v12) -> ValPlusi(apply_vi env v11 list , apply_vi env v12 list )
  | ValTimesi(v11,v12) -> ValTimesi(apply_vi env v11 list , apply_vi env v12 list )
  | ValFuni(x,v11) -> ValFuni(x, apply_vi env v11 (x::list))(*we should retrun function*)(*x is already bound and must not be replaced So we need a set of var which must not be replaced*)  
  | ValAppi(v11,v12) -> ValAppi(apply_vi env v11 list ,apply_vi env v12 list )
  | ValPairi(v11,v12) -> ValPairi(apply_vi env v11 list ,apply_vi env v12 list )
  | ValFixi(v11) -> ValFixi(apply_vi env v11 list )
  | ValCodei(v21) -> ValCodei(apply_vi env v21 list)
  | ValSplice1(v11) -> ValSplice1 (apply env v11 list)
  | ValSplicei(vi1) -> ValSplicei (apply_vi env vi1 list)
  | ValMatchi(v11,(caseList1,v12)) -> ValMatchi(apply_vi env v11 list, (List.map (fun(pattern,value1)-> (pattern, (apply_vi env value1 list))) caseList1,apply_vi env v12 list))
  | ValLeti(x,v11,v12) -> ValLeti(x, apply_vi env v11 list, apply_vi env v12 (x::list))

let rec freeVar v1rho list= (*list for bound vars*)
     match v1rho with (*we should find unbound vars*)
     | ValVar1(x) -> 
       if List.mem x list then [] (*if we found x in list it's not free then return emptylist*)(*List.mem is use to find var in a list*)
       else
          [x] 
    | ValInt1(n) -> []
    | ValPlus1(v11,v12) -> freeVar v11 list @ freeVar v12 list  
    | ValTimes1(v11,v12) -> freeVar v11 list @ freeVar v12 list  
    | ValFun1(x,v11) -> freeVar v11 (x::list)
    | ValFix1(v11) -> freeVar v11 list
    | ValCode1(v21) -> freeVari v21 list 
    | ValMatch1(v11,(caseList1,v12)) -> freeVar v11 list @ (List.fold_left (fun var_list (pattern,value1)-> var_list @ freeVar value1 list)) [] caseList1 @ freeVar v12 list(*: (string list -> case1 -> string list) -> string list-> case1 list -> string list = <fun>*)(*list.fold_left used to traverse a list from left to right and here list is caseList1 and we will get the list of freeVar from caseList1*)
    | ValApp1(v11,v12) -> freeVar v11 list @ freeVar v12 list (*combine two list*)
    | ValPair1(v11,v12) -> freeVar v11 list @ freeVar v12 list 
    | ValLet1(x,v11,v12) -> freeVar v11 list @ freeVar v12 (x::list)
and 

  freeVari v1rho list = 
  match v1rho with (*we should find unbound vars*)
     | ValVari(x) -> 
       if List.mem x list then [] (*if we found x in list it's not free then return emptylist*)(*List.mem is use to find var in a list*)
       else
          [x] 
    | ValInti(n) -> []
    | ValPlusi(v11,v12) -> freeVari v11 list @ freeVari v12 list  
    | ValTimesi(v11,v12) -> freeVari v11 list @ freeVari v12 list  
    | ValFuni(x,v11) -> freeVari v11 (x::list)
    | ValFixi(v11) -> freeVari v11 list
    | ValCodei(v21) -> freeVari v21 list 
    | ValSplice1(v11) -> freeVar v11 list 
    | ValSplicei(vi1) -> freeVari vi1 list
    | ValMatchi(v11,(caseListi,v12)) -> freeVari v11 list @ (List.fold_left (fun var_list (pattern,value1)-> var_list @ freeVari value1 list)) [] caseListi @ freeVari v12 list (*: (string list -> case1 -> string list) -> string list-> case1 list -> string list = <fun>*)(*list.fold_left used to traverse a list from left to right and here list is caseList1 and we will get the list of freeVar from caseList1*)
    | ValAppi(v11,v12) -> freeVari v11 list @ freeVari v12 list (*combine two list*)
    | ValPairi(v11,v12) -> freeVari v11 list @ freeVari v12 list 
    | ValLeti(x,v11,v12) -> freeVari v11 list @ freeVari v12 (x::list)

let rec find_cases v0 exp_match_cases env =  
    match exp_match_cases with
      | ([], exp0) -> eval0 exp0 env
      | ((pattern,exp1)::caseList, exp0) ->  (*c is pair of pattern and term so we replace *)
         (*the pair of exp var and pattern var*)
        let env1 = match0 v0 pattern in (*the return value of match 0 can be some or none*)
          begin 
          match env1 with 
          | None -> find_cases v0 (caseList,exp0) env(*if none we need to consider the next case or pattern*)
          | Some(env2) ->  (*if some of the env then we need to combine current env and this env *)
            let env3 = union env env2 in
              eval0 exp1 env3 (*then evaluate exp1 which is matched with target pattern with this combined env*)
            end
and 

 eval0 exp env =
        match exp with
          | IntCons(n) -> ValInt0(n)

          | Var(x)    -> lookup x env

          | Plus (exp1, exp2) -> 
            (match (eval0 exp1 env, eval0 exp2 env) with
              | (ValInt0(n1), ValInt0(n2)) -> ValInt0(n1 + n2)
              | _ -> failwith "Integer values expected")

          | Times (exp1, exp2) -> 
            (match (eval0 exp1 env, eval0 exp2 env) with
              | (ValInt0(n1), ValInt0(n2)) -> ValInt0(n1 * n2)
              | _ -> failwith "Integer values expected")

          | Fun(x, exp1) -> ValFun0(x, exp1, env)

          | App(exp1,exp2) ->
            let funpart = (eval0 exp1 env) in
            let arg = (eval0 exp2 env) in
              begin
               match funpart with
               | ValFun0(x,body,env1) ->
                  let env2 = (ext env1 x arg) in
                  eval0 body env2
               | ValFix0(a,b,body,env1) -> 
                  let env2 = (ext env1 b arg) in 
                  let env3 = (ext env2 a funpart) in
                  eval0 body env3
               | _ -> failwith "eval0 application" 
              end

          | Let(x, exp1, exp2) -> 
            let val1 = (eval0 exp1 env) in 
            let env1 = (ext env x val1) in 
            eval0 exp2 env1

          | Match(exp1, exp_match_cases) ->   (*match e with
                                          | x + y ->   Not OK
                                          | (x,y) ->   OK
                                          | <$x $y> ->   OK
                                          | < $x + $y > -> OK
                                          | < fun x -> ...  OK
                                          | < ($x,$y) > ->   OK*)
            let vt = eval0 exp1 env in 
            find_cases vt exp_match_cases env 

          | Pair (exp1, exp2) -> (*here exp1, exp2 are not level 1 and 2 these are level0 expressions and 1 and 2 are just for differentiate them*)
            let v1 = eval0 exp1 env in 
            let v2 = eval0 exp2 env in
            ValPair0(v1,v2)

          | Fix (exp1) -> 
            let value1 = eval0 exp1 env in (*here value1 must be lambda a.e*)
            begin    
              match value1 with
                | ValFun0 (a, Fun(b,body), env1) ->
                  ValFix0 (a,b,body,env1)
                | _ -> failwith "Fix must be applied to a function"
              end

          | Code (exp1) -> (*the stage of Code(term) is 0 so the stage of term inside the code is only 1*)
              let value1 = eval1 exp1 env in (*here exp1 is level1 expression*)
              ValCode0(value1)
              (*we need to carry the env of stage zero to eval stage i because if we find out splice in code we need to use this env*)
              (*v1 is the value of the term inside code type of v1 is the term we need to lift v1 into value at stage 0 *)
            (*eg. let x = <1+2> in <$x * 3>*)

          | Splice (exp1) -> (* Evaluate exp1 at stage 1 and splice it into the current stage *)
              failwith "Splice is not allowed at stage 0."   
and  

  eval1 exp env =
     
  match exp with
    | IntCons(n) -> ValInt1(n)
    
    | Var(x)  ->  ValVar1(x)

    | Plus(exp1, exp2) -> (*<1 + $(<2+3>)> to eval this we need to focus on splice we need to decrease the stage*)
      let v1 = eval1 exp1 env  in
      let v2 = eval1 exp2 env  in(*we need to check the occourance of splice in term1 and 2 of plus*)
      ValPlus1(v1,v2) 

    | Times(exp1, exp2) -> (*<1 + $(<2+3>)> to eval this we need to focus on splice we need to decrease the stage*)
      let v1 = eval1 exp1 env  in
      let v2 = eval1 exp2 env  in(*we need to check the occourance of splice in term1 and 2 of plus*)
      ValTimes1(v1,v2) 

    | Fun(x, exp1) -> 
     let v1 = eval1 exp1 env in
     ValFun1(x, v1)

    | App(exp1,exp2) -> (*exp1 and 2 are level1 expressions*)
     let v1 = eval1 exp1 env  in
     let v2 = eval1 exp2 env  in
     ValApp1(v1, v2)

    | Pair (exp1, exp2) -> (*exp1 and 2 are level1 expressions*)
      let v1 = eval1 exp1 env in
      let v2 = eval1 exp2 env in 
      ValPair1 (v1, v2)

    | Let (x,exp1, exp2) -> (*exp1 and 2 are level1 expressions*)
      let v1 = eval1 exp1 env in
      let v2 = eval1 exp2 env in 
      ValLet1 (x, v1, v2)

   | Fix (exp1) -> 
      let value1 = eval1 exp1 env in 
      ValFix1 (value1)

   | Match(exp1, (caseList, default_exp)) -> 
     let value1 = eval1 exp1 env in  
     let value1_match_cases = (List.map (fun (pattern, exp2) -> (pattern, eval1 exp2 env)) caseList, eval1 default_exp env) in
     ValMatch1 (value1, value1_match_cases)

   | Code(exp1) -> 
     let valuei = evali exp1 env 2 in 
     ValCode1 (valuei)

   | Splice (exp0) -> 
     let v0 = eval0 exp0 env in (*return value of evali must be a term not value0*)
     begin 
       match v0 with (* v0 = <value1> ->Splice(v0) -> value1*)
       | ValCode0(value1) -> value1 
       | _ -> failwith ("fail with splice")
     end 

and

evali exp env i =
     
  match exp with
    | IntCons(n) -> ValInti(n)
    
    | Var(x)  ->  ValVari(x)

    | Plus(exp1, exp2) -> (*<1 + $(<2+3>)> to eval this we need to focus on splice we need to decrease the stage*)
      let v1 = evali exp1 env i in
      let v2 = evali exp2 env i in(*we need to check the occourance of splice in term1 and 2 of plus*)
      ValPlusi(v1,v2) 

    | Times(exp1, exp2) -> (*<1 + $(<2+3>)> to eval this we need to focus on splice we need to decrease the stage*)
      let v1 = evali exp1 env i in
      let v2 = evali exp2 env i in(*we need to check the occourance of splice in term1 and 2 of plus*)
      ValTimesi(v1,v2) 

    | Fun(x, exp1) -> 
     let v1 = evali exp1 env i in
     ValFuni(x, v1)

    | App(exp1,exp2) -> (*exp1 and 2 are level1 expressions*)
     let v1 = evali exp1 env i in
     let v2 = evali exp2 env i in
     ValAppi(v1, v2)

    | Pair (exp1, exp2) -> (*exp1 and 2 are level1 expressions*)
      let v1 = evali exp1 env i in
      let v2 = evali exp2 env i in 
      ValPairi (v1, v2)

    | Let (x,exp1, exp2) -> (*exp1 and 2 are level1 expressions*)
      let v1 = evali exp1 env i in
      let v2 = evali exp2 env i in 
      ValLeti (x, v1, v2)

   | Fix (exp1) -> 
      let valuei = evali exp1 env i in 
      ValFixi (valuei)

   | Match(exp1, (caseList, default_exp)) -> 
     let valuei = evali exp1 env i in  
     let valuei_match_cases = (List.map(fun(pattern, exp2) -> (pattern, evali exp2 env i)) caseList, evali default_exp env i) in 
     ValMatchi (valuei, valuei_match_cases)

   | Code(exp1) -> 
     let valuei = evali exp1 env (i+1) in 
     ValCodei (valuei)

   | Splice (exp1) -> 
    if i = 2 then 
     let value1  = eval1 exp1 env in (*return value of evali must be a term not value0*)
     ValSplice1(value1)
   else if i > 2 then 
    let valuei  = evali exp1 env (i-1) in (*return value of evali must be a term not value0*)
    ValSplicei(valuei)
   else failwith "The stage less than 2 in evali is not allowed."
and 
match0 v0 p = 
  match (v0,p) with 
   | (v0,PVar(x)) -> (*for this case ext the env with x,v0 and return env*)
      let env1 = emptyenv() in
      Some (ext env1 x v0) (*Some and None for success and fail*)

   | (ValInt0(n1),PIntCons(n2)) ->  (*type 'a option = None | Some of 'a use this type to represent env or failure*)
      if n1 = n2 then 
        Some(emptyenv()) 
    else None

   | (ValPair0(vp1,vp2),PPair(pp1,pp2)) ->
      let m1 = match0 vp1 pp1 in
      let m2 = match0 vp2 pp2 in 
      begin 
        match(m1,m2) with 
          |(Some(env1),Some(env2)) -> Some (union env1 env2)
          | _ -> None
      end

   | (ValCode0(v1), PCode(pattern1)) -> (*here it's sure that vo is code of v1 we don't need some case*)
      match1 v1 pattern1 (emptyenv())

   | _ -> None       
and 
  match1 v1 p env =  (*here env is not standard one this is rho reverse map env*)
      
      match (v1,p) with 
        | ( ValVar1(x1) , PVar(x2)) -> 
          (try( 
            if lookup x1 env = x2 then 
            Some(emptyenv())
            else None )
          with _ -> None)

        | (ValInt1(n1), PIntCons(n2)) -> 
          if n1 = n2 then
            Some(emptyenv())
          else None

        | (ValPlus1(v11,v12), (PPlus(pattern1,pattern2))) -> (*match t1 with
                                                   | p1+p2 -> env*)
            let m1 = match1 v11 pattern1 env in
            let m2 = match1 v12 pattern2 env in 
            begin 
              match(m1,m2) with 
                |(Some(env1),Some(env2)) -> Some (union env1 env2)
                | _ -> None
            end

        | (ValTimes1(v11,v12), (PTimes(pattern1,pattern2))) -> (*match t1 with
            | p1+p2 -> env*)
          let m1 = match1 v11 pattern1 env in
          let m2 = match1 v12 pattern2 env in 
          begin 
            match(m1,m2) with 
              |(Some(env1),Some(env2)) -> Some (union env1 env2)
              | _ -> None
          end

        | (ValFun1(a,v11), PFun(x,pattern1)) -> (*here v1 is assure that it is lambda fun*)(*a is exp var and x is pattern var*)
          match1 v11 pattern1 (ext env a (x)) (*here [env is rho] env is variant of an environment it has correspondance between two variables*)

        | (ValApp1(v11,v12), PApp(pattern1,pattern2)) ->
          let m1 = match1 v11 pattern1 env in
          let m2 = match1 v12 pattern2 env in 
          begin 
            match(m1,m2) with 
              |(Some(env1),Some(env2)) -> Some (union env1 env2)
              | _ -> None
          end

        | (ValPair1(v11,v12), PPair(pattern1,pattern2)) ->
          let m1 = match1 v11 pattern1 env in
          let m2 = match1 v12 pattern2 env in 
          begin 
            match(m1,m2) with 
              |(Some(env1),Some(env2)) -> Some (union env1 env2)
              | _ -> None
          end

        | (ValCode1(v11), PCode(pattern1)) -> 
           matchi v11 pattern1 env 

        | (ValFix1(v11), PFix(pattern1)) ->
          match1 v11 pattern1 env 
        
        | (v1, PHOV(f, xlist)) -> 
          let v1rho = apply env v1 [] in (*calculate v1 rho with apply fun and bound with new var*)
          let fv = freeVar v1rho [] in 
          if subset (intersect fv (range env)) xlist then (*all var in xlist must be in env because env has all bound variables in pattern*)(*should return an env with var f and its value lambdax1 ....*)
                let exp1 = insert_splice v1 env in (*v1 downarrow rho*)
                let exp2 = construct xlist exp1 in (*combine lambda with x's*)
                let value0 = exp_to_value0 exp2 in 
                Some(ext (emptyenv()) f value0) (*extend emptyenv with f and it's value*)
          else None                                           

        |_ -> None
and 
matchi vi p env =  (*here env is not standard one this is rho reverse map env*)
      
      match (vi,p) with 
        | ( ValVari(x1) , PVar(x2)) -> 
          (try( 
            if lookup x1 env = x2 then 
            Some(emptyenv())
            else None )
          with _ -> None)

        | (ValInti(n1), PIntCons(n2)) -> 
          if n1 = n2 then
            Some(emptyenv())
          else None

        | (ValPlusi(v11,v12), (PPlus(pattern1,pattern2))) -> (*match t1 with
                                                   | p1+p2 -> env*)
            let m1 = matchi v11 pattern1 env  in
            let m2 = matchi v12 pattern2 env  in 
            begin 
              match(m1,m2) with 
                |(Some(env1),Some(env2)) -> Some (union env1 env2)
                | _ -> None
            end

        | (ValTimesi(v11,v12), (PTimes(pattern1,pattern2))) -> (*match t1 with
            | p1+p2 -> env*)
          let m1 = matchi v11 pattern1 env  in
          let m2 = matchi v12 pattern2 env  in 
          begin 
            match(m1,m2) with 
              |(Some(env1),Some(env2)) -> Some (union env1 env2)
              | _ -> None
          end

        | (ValFuni(a,v11), PFun(x,pattern1)) -> (*here v1 is assure that it is lambda fun*)(*a is exp var and x is pattern var*)
          matchi v11 pattern1 (ext env a (x))  (*here [env is rho] env is variant of an environment it has correspondance between two variables*)

        | (ValAppi(v11,v12), PApp(pattern1,pattern2)) ->
          let m1 = matchi v11 pattern1 env  in
          let m2 = matchi v12 pattern2 env  in 
          begin 
            match(m1,m2) with 
              |(Some(env1),Some(env2)) -> Some (union env1 env2)
              | _ -> None
          end

        | (ValPairi(v11,v12), PPair(pattern1,pattern2)) ->
          let m1 = matchi v11 pattern1 env  in
          let m2 = matchi v12 pattern2 env  in 
          begin 
            match(m1,m2) with 
              |(Some(env1),Some(env2)) -> Some (union env1 env2)
              | _ -> None
          end

        | (ValCodei(v11), PCode(pattern1)) -> 
           matchi v11 pattern1 env 
        
        | (ValSplice1(v11), PSplice(pattern1)) -> 
          match1 v11 pattern1 env 

        | (ValSplicei(v11), PSplice(pattern1)) -> 
          matchi v11 pattern1 env 

        | (ValFixi(v11), PFix(pattern1)) ->
          matchi v11 pattern1 env                                          

        |_ -> None
(*examples (1)  Let("opt1",Fix(Fun("opt2",Fun("expr1",Match(Var("expr1"),([(PCode(PTimes(PHOV("x",[]),PIntCons(0))), Code(IntCons(0)));
      (PCode(PTimes(PIntCons(0),PHOV("y",[]))),Code(IntCons(0)));
      (PCode(PTimes(PHOV("x",[]),PHOV("y",[]))),Code(Times(Splice(App(Var("opt2"),Var("x"))),
      Splice(App(Var("opt2"),Var("y"))))))], Var("expr1")))))),
      Let("opt",Fun("expr",Match(Var("expr"),
      ([PCode(PFun("x",PHOV("f",["x"]))),
      Code(Fun("x",Splice(App(Var("opt1"),App(Var("f"),Code(Var("x")))))))],Var("expr")))),
      App(Var("opt"),Code(Fun("x",Times(Times(Var("x"),Var("x")),
      Times(IntCons(0),Var("x"))))))))  =>
      Let opt1 = fix (fun opt2 (expr1) -> 
      match expr1 with  
      | <$x * $y>  -> match (opt2 x, opt2 y) with 
                        | (<0>, x) -> <0>
                        | (y, <0>) -> <0>
                        | (x, y) -> <~x * ~y> 
                        | _ -> expr1 
      | _ -> expr1)
      
      Let opt  (expr : <int -> int>) =
      match expr with 
      | <fun x -> $f(x)> -> <fun x -> ~(opt1 (f<x>))>)
      
(2) Let("code", Code(Fun("x",Times(Times(Times(Times(Times(Var("x"), Var("x")), Var("x")), Var("x")), Var("x")), IntCons(1)))),
    Match(Var("code"),([(PCode(PFun("y",PTimes(PHOV("f",["y"]),PIntCons(0)))),Code(Fun("y",IntCons(0))));
    (PCode(PFun("y",PTimes(PHOV("f",["y"]),PIntCons(1)))),Code(Fun("y",Splice(App(Var("f"),Code(Var("y")))))))],Var("code")))) =>
    
    let code = <fun x -> x * x * x * x * x * 0/1> in 
    match code with
      | <fun y -> $f(y) * 0> -> <fun y -> 0>	 //no redundancy 	
      | <fun y -> $f(y) * 1> -> <fun y -> ~(f <y>)>
      | _ -> code  

(3) let power = fix (fun power (x: <int>) (n: int) -> 
if n = 0 then <1> 
else <~x * ~(power x (n - 1))>)
<fun x -> ~(power <x> 5)> => Let("power", )
 *) 
 (*Let("opt1",Fix(Fun("opt2",Fun("expr1",Match(Var("expr1"),
 ([(PCode(PTimes(PHOV("x",[]),PHOV("y",[]))), Match(Pair(App(Var("opt2"),Var("x")),App(Var("opt2"),Var("y"))),
 ([(PPair(PCode(PIntCons(0)),PVar("x")),Code(IntCons(0)));(PPair(PVar("y"), PCode(PIntCons(0))),Code(IntCons(0)));(PPair(PVar("x"),PVar("y")), Code(Times(Splice(Var("x")),Splice(Var("y")))))],Var("expr1"))))], Var("expr1")))))),
      Let("opt",Fun("expr",Match(Var("expr"),
      ([PCode(PFun("x",PHOV("f",["x"]))),
      Code(Fun("x",Splice(App(Var("opt1"),App(Var("f"),Code(Var("x")))))))],Var("expr")))),
      App(Var("opt"),Code(Fun("x",Times(Times(Var("x"),Var("x")),
      Times(IntCons(0),Var("x"))))))))  *)   