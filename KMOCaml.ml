open KMSyntax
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
   | ValFun1(x,v11) -> ValFun1(x, apply env v11 (x::list))(*we should retrun function*)(*x is already bound and must not be replaced So we need a set of var which must not be replaced*)  
   | ValApp1(v11,v12) -> ValApp1(apply env v11 list,apply env v12 list)

let rec freeVar v1theta list= (*list for bound vars*)
  match v1theta with (*we should find unbound vars*)
  | ValVar1(x) -> 
    if List.mem x list then [] (*if we found x in list it's not free then return emptylist*)(*List.mem is use to find var in a list*)
    else
       [x]
 | ValInt1(n) -> []
 | ValFun1(x,v11) -> freeVar v11 (x::list)
 | ValApp1(v11,v12) -> freeVar v11 list @ freeVar v12 list (*combine two list*)

let rec subset l1 l2 = (*check if l1 is a subset of l2 or not*)
  match l1 with 
    |[] -> true (*emptyset is the subset of l2*)
    |head::tail -> 
      if List.mem head l2 
        then subset tail l2 
    else false 
let rec construct xlist e1 = (*constructing lambdax1...lambdaxn.codeofe1*)
  match xlist with 
  |[] -> Code(e1)
  |head::tail -> Fun0(head,construct tail e1) (*return type is exp0*)
let exp_to_value e0 = 
  match e0 with 
  | Fun0(x, e0_1) -> ValFun0(x,e0_1)
  |_ -> failwith ("failwith changing to value")
let rec dualfun v1theta xlist list= (* implement a function that changes v1theta to the one with type exp1 and inserts splices into every occurance of x1,...,xn*)
    match v1theta with 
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
   | ValApp1(v11,v12) -> App1(dualfun v11 xlist list, dualfun v12 xlist list)
  

let rec match0 v0 p0 = 
  match (v0,p0) with 
   | (v0,PVar0(x)) -> (*for this case ext the env with x,v0 and return env*)
      let env1 = emptyenv() in
      Some (ext env1 x v0)

   |  (ValInt0(n1),PIntCons0(n2)) ->              (*type 'a option = None | Some of 'a use this type to represent env or failure*)
      if n1 = n2 then 
        Some(emptyenv()) 
    else None

   | (ValCode(v1), PCode(pattern1)) -> (*here it's sure that vo is code of v1 we don't need some case*)
      match1 v1 pattern1 (emptyenv())

   | _ -> None
and 
    match1 v1 p1 env = 
      match (v1,p1) with 
        | (ValVar1(x1), PVar1(x2)) ->
          if x1 = x2 then 
            Some(emptyenv())
        else None

        | (ValInt1(n1), PIntCons1(n2)) -> 
          if n1 = n2 then
            Some(emptyenv())
          else None

        | (ValFun1(x,v11), PFun(y,pattern1)) -> (*here v1 is assure that it is lambda fun*)
          match1 v11 pattern1 (ext env x (y)) (*here env is variant of an environment it has correspondance between two variables*)

        | (ValApp1(v11,v12), PApp(pattern1,pattern2)) ->
          let m1 = match1 v11 pattern1 env in
          let m2 = match1 v12 pattern2 env in 
          begin 
            match(m1,m2) with 
              |(Some(env1),Some(env2)) -> Some (union env1 env2)
              | _ -> None
          end

        | (v1, PHOV(f, xlist)) -> 
          let v1theta = apply env v1 [] in (*calculate v1 theta with apply fun and bound with new var*)
          let fv = freeVar v1theta [] in 
          if subset fv xlist && subset xlist (range env)then (*all var in xlist must be in env because env has all bound variables in pattern*)(*should return an env with var f and its value lambdax1 ....*)
            match xlist with 
            |[] -> Some(ext (emptyenv()) f (ValCode(v1theta)))
            | _ -> 
                let e1theta = dualfun v1theta xlist [] in
                let con1 = construct xlist e1theta in (*the result of construct is exp0 we need to change it to value 0 bcuz it is store in an env*)
                let value0 = exp_to_value con1 in 
                Some(ext (emptyenv()) f value0) (*extend emptyenv with f and it's value*)
          else None                                           

        |_ -> None

    (*match0 (ValFun0("x", Var0("x"))) (PVar0("y"))//[y -> lambda x. x]
      match0 (ValCode(ValInt1(1))) (PVar0("y"))//[ y-> Code(1)]
      match0 (ValInt0(1)) (PIntCons0(0))//fail
      match0 (ValInt0(1)) (PIntCons0(1))// []
      match0(ValCode(ValInt1(1))) (PIntCons0(1))// None or fail
      match0  (ValCode(ValInt1(1))) (PCode(PVar1("y")))// None
      match0 (ValCode(ValInt1(1))) (PCode(PHOV("y", [])))//match <1> with <$y>//[ y -> Code(1)]
      match0 (ValCode(ValInt1(1))) (PCode(PHOV("y", ["x"])))//match <1> with <$y(x)>// [y -> lambda x. <1>]//None
      ValVar1("x") (PCode(PFun("y", PHOV("f", ["y"]))))// <[ f -> lambda y. <~y> ]
      match0 (ValCode(ValFun1("f", ValFun1("x",ValApp1(ValVar1("f"),ValVar1("x"))))))
      (PCode(PFun("y", PHOV("g", ["y"]))))//match <fun f -> fun x -> f x> with <fun y -> $g(y)>//[ g -> (fun y -> <fun x -> ~y x>) ] 
      match0(ValCode(ValFun1("f", ValFun1("x",ValApp1(ValVar1("f"),ValVar1("x"))))))(PCode(PFun("y", PFun("z", PHOV("g", ["y"; "z"])))))//match <fun f -> fun x -> f x> with <fun y -> fun z -> $g(y,z)>//[ g -> (fun y -> fun z -> <~y ~z>) ]*)


