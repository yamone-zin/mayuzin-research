open Syntax

let emptyenv () = [] (*handle environment empty environment *)

let ext(*extend*) env x v(*3 argus env variable and value*) = (x,v) :: env (*add variable x and its value v pair to env*)               

let union env1 env2 = env1@env2 (*union two env*)

let rec lookup (x) env =
  match env with
    | [] -> failwith ("unbound variable: " ^ x)
    | (y,v)::tl -> if x = y  then v 
  else lookup x tl 

let rec range env = (*this is to extract values from env*)
  match env with 
    |[] -> [] 
    |(x,v)::tail -> v::range tail

let rec apply env v1 list = 
  match v1 with 
   | ValVar1(x) -> 
      if List.mem x list then v1 (*if we found x in list it shouldn't be replace*)(*List.mem is use to find var in a list*)
      else
        (try ValVar1(lookup x env)(*if we found x in env we replace x with value otherwise leave as x *)
        with _ -> v1) (*v1 is the value of x *)
   | ValInt1(n) -> v1
   | ValBool1(b) -> v1
   | ValPlus1(v11,v12) -> ValPlus1(apply env v11 list, apply env v12 list)
   | ValMinus1(v11,v12) -> ValMinus1(apply env v11 list, apply env v12 list)
   | ValTimes1(v11,v12) -> ValTimes1(apply env v11 list, apply env v12 list)
   | ValDiv1(v11,v12) -> ValDiv1(apply env v11 list, apply env v12 list)
   | ValFun1(x,v11) -> ValFun1(x, apply env v11 (x::list))(*we should retrun function*)(*x is already bound and must not be replaced So we need a set of var which must not be replaced*)  
   | ValApp1(v11,v12) -> ValApp1(apply env v11 list,apply env v12 list)
   | ValPair1(v11,v12) -> ValPair1(apply env v11 list,apply env v12 list)
   | ValLet1(x,v11,v12) -> ValLet1(x, apply env v11 list, apply env v12 (x::list))

let rec freeVar v1rho list= (*list for bound vars*)
  match v1rho with (*we should find unbound vars*)
  | ValVar1(x) -> 
    if List.mem x list then [] (*if we found x in list it's not free then return emptylist*)(*List.mem is use to find var in a list*)
    else
       [x]
 | ValInt1(n) -> []
 | ValBool1(b) -> []
 | ValPlus1(v11,v12) -> freeVar v11 list @ freeVar v12 list 
 | ValMinus1(v11,v12) -> freeVar v11 list @ freeVar v12 list 
 | ValTimes1(v11,v12) -> freeVar v11 list @ freeVar v12 list 
 | ValDiv1(v11,v12) -> freeVar v11 list @ freeVar v12 list 
 | ValFun1(x,v11) -> freeVar v11 (x::list)
 | ValApp1(v11,v12) -> freeVar v11 list @ freeVar v12 list (*combine two list*)
 | ValPair1(v11,v12) -> freeVar v11 list @ freeVar v12 list 
 | ValLet1(x,v11,v12) -> freeVar v11 list @ freeVar v12 (x::list)

let rec subset l1 l2 = (*check if l1 is a subset of l2 or not*)
  match l1 with 
    |[] -> true (*emptyset is the subset of l2*)
    |head::tail -> 
      if List.mem head l2 
        then subset tail l2 
    else false 

let rec construct xlist e1 = (*constructing lambdax1...lambdaxn.codeofe1<e1>*)
  match xlist with 
  |[] -> Code(e1)
  |head::tail -> Fun0(head,construct tail e1) (*return type is exp0*)

  let rec exp1_to_value1 e1 = 
  match e1 with 
   | Var1(x) -> ValVar1(x)
   | IntCons1(n) -> ValInt1(n)
   | BoolCons1(b) -> ValBool1(b)
   | Plus1(e1, e2) -> ValPlus1 (exp1_to_value1 e1, exp1_to_value1 e2)
   | Minus1(e1, e2) -> ValMinus1 (exp1_to_value1 e1, exp1_to_value1 e2)
   | Times1(e1, e2) -> ValTimes1 (exp1_to_value1 e1, exp1_to_value1 e2)
   | Div1(e1, e2) -> ValDiv1 (exp1_to_value1 e1, exp1_to_value1 e2)
   | Fun1(x, e1) -> ValFun1 (x, exp1_to_value1 e1)
   | App1(e1, e2) -> ValApp1 (exp1_to_value1 e1, exp1_to_value1 e2)
   | Pair1(e1, e2) -> ValPair1 (exp1_to_value1 e1, exp1_to_value1 e2)
   | Let1(x,e1,e2) -> ValLet1 (x, exp1_to_value1 e1, exp1_to_value1 e2) 
   | _ -> failwith ("fail with exp1 to v1")

let exp0_to_value0 e0 = 
  match e0 with 
  | Code(e1) -> ValCode(exp1_to_value1 e1)
  | Fun0(x, e0_1) -> ValFun0(x,e0_1,emptyenv())
  |_ -> failwith ("failwith changing to value")

(*let rec dualfun v1rho xlist list= (* implement a function that changes v1theta to the one with type exp1 and inserts splices into every occurance of x1,...,xn*)
    match v1rho with 
    | ValVar1(x) -> (*x is in list and xlist -> not inserting
                       x is in list -> not inserting
                        x is in xlist -> inserting
                        o.w. -> not inserting*)
      
      if List.mem x list then Var1(x) (*if we found x in list then we don't insert splice*)
      else
        if List.mem x xlist 
          then Splice(Var0(x))
        else Var1(x)
   | ValInt1(n) -> IntCons1(n)
   | ValFun1(x,v11) -> Fun1(x,dualfun v11 xlist (x::list))
   | ValApp1(v11,v12) -> App1(dualfun v11 xlist list, dualfun v12 xlist list) *)

let rec insert_splice value1 env = (*env is rho*)(*downarrow function*)
    match value1 with 
      | ValVar1(a) -> 
        (try(
          let x = lookup a env in 
          Splice(Var0(x))) 
        with _ -> Var1(a)) 
      | ValInt1(n) -> IntCons1(n) 
      | ValBool1(b) -> BoolCons1(b)
      | ValPlus1(v11, v12) -> Plus1 (insert_splice v11 env, insert_splice v12 env)
      | ValMinus1(v11, v12) -> Minus1 (insert_splice v11 env, insert_splice v12 env)
      | ValTimes1(v11, v12) -> Times1 (insert_splice v11 env, insert_splice v12 env)
      | ValDiv1(v11, v12) -> Div1 (insert_splice v11 env, insert_splice v12 env)
      | ValFun1(a,v1) -> 
        (try(
          let _ = lookup a env in 
           failwith ("failwith belong to rho")) 
        with _ -> Fun1(a, insert_splice v1 env)) 
      | ValApp1(v11, v12) -> App1 (insert_splice v11 env, insert_splice v12 env)
      | ValPair1(v11, v12) -> Pair1 (insert_splice v11 env, insert_splice v12 env)
      | ValLet1(a, v11, v12) -> 
        (try(
          let _ = lookup a env in 
           failwith ("failwith belong to rho")) 
        with _ -> Let1(a, insert_splice v11 env, insert_splice v12 env)) 
      
let rec eval0 exp0 env =
    let rec find_cases v0 match_cases env =  
      match match_cases with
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
          in     
        match exp0 with
          | IntCons0(n) -> ValInt0(n)

          | BoolCons0(b) -> ValBool0(b)

          | Var0(x)    -> lookup x env

          | Plus0 (exp1, exp2) -> 
            (match (eval0 exp1 env, eval0 exp2 env) with
              | (ValInt0(n1), ValInt0(n2)) -> ValInt0(n1 + n2)
              | _ -> failwith "Integer values expected")

          | Minus0 (exp1, exp2) -> 
            (match (eval0 exp1 env, eval0 exp2 env) with
              | (ValInt0(n1), ValInt0(n2)) -> ValInt0(n1 - n2)
              | _ -> failwith "Integer values expected")
            
          | Times0 (exp1, exp2) -> 
            (match (eval0 exp1 env, eval0 exp2 env) with
              | (ValInt0(n1), ValInt0(n2)) -> ValInt0(n1 * n2)
              | _ -> failwith "Integer values expected")

          | Div0 (exp1, exp2) -> 
            (match (eval0 exp1 env, eval0 exp2 env) with
              | (ValInt0(n1), ValInt0(n2)) -> ValInt0(n1 / n2)
              | _ -> failwith "Integer values expected")

          | Fun0(x, exp0) -> ValFun0(x, exp0, env)

          | App0(exp1,exp2) ->
            let funpart = (eval0 exp1 env) in
            let arg = (eval0 exp2 env) in
              begin
               match funpart with
               | ValFun0(x,body,env1) ->
                  let env2 = (ext env1 x arg) in
                  eval0 body env2
               | _ -> failwith "eval0 application" 
              end

          | Let0(x, exp1, exp2) -> 
            let val1 = (eval0 exp1 env) in 
            let env1 = (ext env x val1) in 
            eval0 exp2 env1

          | Match(exp0, match_cases) ->   (*match e with
                                          | x + y ->   Not OK
                                          | (x,y) ->   OK
                                          | <$x $y> ->   OK
                                          | < $x + $y > -> OK
                                          | < fun x -> ...  OK
                                          | < ($x,$y) > ->   OK*)
            let vt = eval0 exp0 env in 
            find_cases vt match_cases env 

          | Pair0 (exp1, exp2) -> (*here exp1, exp2 are not level 1 and 2 these are level0 expressions and 1 and 2 are just for differentiate them*)
            let v1 = eval0 exp1 env in 
            let v2 = eval0 exp2 env in
            ValPair0(v1,v2)

          | Code (exp1) -> (*the stage of Code(term) is 0 so the stage of term inside the code is only 1*)
              let value1 = eval1 exp1 env in (*here exp1 is level1 expression*)
              ValCode(value1)
              (*we need to carry the env of stage zero to eval stage i because if we find out splice in code we need to use this env*)
              (*v1 is the value of the term inside code type of v1 is the term we need to lift v1 into value at stage 0 *)
            (*eg. let x = <1+2> in <$x * 3>*)
and            
  match0 v0 p0 = 
  match (v0,p0) with 
   | (v0,PVar0(x)) -> (*for this case ext the env with x,v0 and return env*)
      let env1 = emptyenv() in
      Some (ext env1 x v0) (*Some and None for success and fail*)

   | (ValInt0(n1),PIntCons0(n2)) ->  (*type 'a option = None | Some of 'a use this type to represent env or failure*)
      if n1 = n2 then 
        Some(emptyenv()) 
    else None

   | (ValBool0(b1), PBoolCons0(b2)) ->
      if b1 = b2 then 
        Some(emptyenv())
    else None

   | (ValPair0(vp1,vp2),PPair0(pp1,pp2)) ->
      let m1 = match0 vp1 pp1 in
      let m2 = match0 vp2 pp2 in 
      begin 
        match(m1,m2) with 
          |(Some(env1),Some(env2)) -> Some (union env1 env2)
          | _ -> None
      end

   | (ValCode(v1), PCode(pattern1)) -> (*here it's sure that vo is code of v1 we don't need some case*)
      match1 v1 pattern1 (emptyenv())

   | _ -> None
and 
eval1 exp1 env =
     
  match exp1 with
    | IntCons1(n) -> ValInt1(n)

    | BoolCons1(b) -> ValBool1(b)
    
    | Var1(x)  ->  ValVar1(x)

    | Plus1(exp1, exp2) -> (*<1 + $(<2+3>)> to eval this we need to focus on splice we need to decrease the stage*)
      let v1 = eval1 exp1 env  in
      let v2 = eval1 exp2 env  in(*we need to check the occourance of splice in term1 and 2 of plus*)
      ValPlus1(v1,v2) 

    | Minus1(exp1, exp2) -> (*<1 + $(<2+3>)> to eval this we need to focus on splice we need to decrease the stage*)
      let v1 = eval1 exp1 env  in
      let v2 = eval1 exp2 env  in(*we need to check the occourance of splice in term1 and 2 of plus*)
      ValMinus1(v1,v2) 

    | Times1(exp1, exp2) -> (*<1 + $(<2+3>)> to eval this we need to focus on splice we need to decrease the stage*)
      let v1 = eval1 exp1 env  in
      let v2 = eval1 exp2 env  in(*we need to check the occourance of splice in term1 and 2 of plus*)
      ValTimes1(v1,v2) 

    | Div1(exp1, exp2) -> (*<1 + $(<2+3>)> to eval this we need to focus on splice we need to decrease the stage*)
      let v1 = eval1 exp1 env  in
      let v2 = eval1 exp2 env  in(*we need to check the occourance of splice in term1 and 2 of plus*)
      ValDiv1(v1,v2) 

    | Fun1(x, exp1) -> 
     let v1 = eval1 exp1 env in
     ValFun1(x, v1)

    | App1(exp1,exp2) -> (*exp1 and 2 are level1 expressions*)
     let v1 = eval1 exp1 env  in
     let v2 = eval1 exp2 env  in
     ValApp1(v1, v2)

    | Pair1 (exp1, exp2) -> (*exp1 and 2 are level1 expressions*)
      let v1 = eval1 exp1 env in
      let v2 = eval1 exp2 env in 
      ValPair1 (v1, v2)

    | Let1 (x,exp1, exp2) -> (*exp1 and 2 are level1 expressions*)
      let v1 = eval1 exp1 env in
      let v2 = eval1 exp2 env in 
      ValLet1 (x, v1, v2)

   | Splice (exp0) -> 
     let v0 = eval0 exp0 env in (*return value of evali must be a term not value0*)
     begin 
       match v0 with (* v0 = <value1> ->Splice(v0) -> value1*)
       | ValCode(value1) -> value1 
       | _ -> failwith ("fail with splice")
     end 

and

  match1 v1 p1 env =  (*here env is not standard one this is rho reverse map env*)
      
      match (v1,p1) with 
        | ( ValVar1(x1) , PVar1(x2)) -> 
          (try( 
            if lookup x1 env = x2 then 
            Some(emptyenv())
            else None )
          with _ -> None)

        | (ValInt1(n1), PIntCons1(n2)) -> 
          if n1 = n2 then
            Some(emptyenv())
          else None

        | (ValBool1(b1), PBoolCons1(b2)) -> 
          if b1 = b2 then 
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

        | (ValMinus1(v11,v12), (PMinus(pattern1,pattern2))) -> (*match t1 with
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

        | (ValDiv1(v11,v12), (PDiv(pattern1,pattern2))) -> (*match t1 with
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

        | (ValPair1(v11,v12), PPair1(pattern1,pattern2)) ->
          let m1 = match1 v11 pattern1 env in
          let m2 = match1 v12 pattern2 env in 
          begin 
            match(m1,m2) with 
              |(Some(env1),Some(env2)) -> Some (union env1 env2)
              | _ -> None
          end

        | (ValLet1(a,v11,v12), PLet1(x,pattern1,pattern2)) -> 
          let m1 = match1 v11 pattern1 env in
          let m2 = match1 v12 pattern2 (ext env a (x)) in  
          begin 
            match(m1,m2) with 
              |(Some(env1),Some(env2)) -> Some (union env1 env2)
              | _ -> None
          end

        | (v1, PHOV(f, xlist)) -> 
          let v1rho = apply env v1 [] in (*calculate v1 rho with apply fun and bound with new var*)
          let fv = freeVar v1rho [] in 
          if subset fv xlist && subset xlist (range env)then (*all var in xlist must be in env because env has all bound variables in pattern*)(*should return an env with var f and its value lambdax1 ....*)
                let exp1 = insert_splice v1 env in
                let exp0 = construct xlist exp1 in
                let value0 = exp0_to_value0 exp0 in 
                Some(ext (emptyenv()) f value0) (*extend emptyenv with f and it's value*)
          else None                                           

        |_ -> None

      let env = emptyenv() 
      let exp0 = Match ((Code(Fun1("x", Pair1(Var1("x"), IntCons1(1))))), [(PCode(PFun("y", PHOV("f",["y"])))),(App0(Var0("f"), Code(IntCons1(2))))])
      let exp1 = Match ((Code(Fun1("n", Let1("id",Fun1("x",Var1("x")),Pair1(App1(Var1("id"),Var1("n")),App1(Var1("id"),(BoolCons1(true)))))))),[(PCode(PFun("m",PHOV("f",["m"]))),App0(Var0("f"),Code(IntCons1 1)))])  
  
    (*match0 (ValFun0("x", Var0("x"))) (PVar0("y"))//[y -> lambda x. x]
      match0 (ValCode(ValInt1(1))) (PVar0("y"))//[ y-> Code(1)]
      match0 (ValInt0(1)) (PIntCons0(0))//fail
      match0 (ValInt0(1)) (PIntCons0(1))// []
      match0(ValCode(ValInt1(1))) (PIntCons0(1))// None or fail
      match0  (ValCode(ValInt1(1))) (PCode(PVar1("y")))// None
      match0 (ValCode(ValInt1(1))) (PCode(PHOV("y", [])))//match <1> with <$y>//[ y -> Code(1)]
      match0 (ValCode(ValInt1(1))) (PCode(PHOV("y", ["x"])))//match <1> with <$y(x)>// [y -> lambda x. <1>]//None
      match0 (ValCode(ValFun1("x", ValVar1("x")))) (PCode(PFun("y", PHOV("f", ["y"]))))// <[ f -> lambda y. <~y> ]
      match0 (ValCode(ValFun1("f", ValFun1("x",ValApp1(ValVar1("f"),ValVar1("x"))))))
      (PCode(PFun("y", PHOV("g", ["y"]))))//match <fun f -> fun x -> f x> with <fun y -> $g(y)>//[ g -> (fun y -> <fun x -> ~y x>) ] 
      match0(ValCode(ValFun1("f", ValFun1("x",ValApp1(ValVar1("f"),ValVar1("x"))))))(PCode(PFun("y", PFun("z", PHOV("g", ["y"; "z"])))))//match <fun f -> fun x -> f x> with <fun y -> fun z -> $g(y,z)>//[ g -> (fun y -> fun z -> <~y ~z>) ]
      exp0 = Match ((Code(Fun1("x", Pair1(Var1("x"), IntCons1(1))))), [(PCode(PFun("y", PHOV("f",["y"])))),(App0(Var0("f"), Code(IntCons1(2))))]) //match <fun x -> (x,1)> with
      |<fun y -> $f(y)> -> f <2>*)
      (*      Let("opt1",Fix(Fun("opt1",Fun("expr1",Match(Var("expr1"),([(PCode(PTimes(PHOV("x",[]),PIntCons(0))), Code(IntCons(0)));
      (PCode(PTimes(PIntCons(0),PHOV("y",[]))),Code(IntCons(0)));
      (PCode(PTimes(PHOV("x",[]),PHOV("y",[]))),Code(Times(Splice(App(Var("opt1"),Var("x"))),
      Splice(App(Var("opt1"),Var("y"))))))], Var("expr1")))))),
      Let("opt",Fun("expr",Match(Var("expr"),
      ([PCode(PFun("x",PHOV("f",["x"]))),
      Code(Fun("x",Splice(App(Var("opt1"),App(Var("f"),Code(Var("x")))))))],Var("expr")))),
      App(Var("opt"),Code(Fun("x",Times(Times(Var("x"),Var("x")),
      Times(IntCons(0),Var("x"))))))))*)
      (*fix (fun opt1 (expr1) -> 
      match expr1 with 
      | <$x * 0>  ->  <0> 
      | <0 * $y>  ->  <0> 
      | <$x * $y>  ->  <~(opt1 x) * ~(opt1 y)> 
      | _ -> expr1)
      
      let opt  (expr : <int -> int>) =
      match expr with 
      | <fun x -> $f(x)> -> <fun x -> ~(opt1 (f<x>))>)*)
      