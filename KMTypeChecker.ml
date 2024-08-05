open KMSyntax
open KMOCaml

type ty = TInt |TArrow of ty * ty |TPair of ty * ty |TCode of ty 
type tyenv = (string * ty) list (*we need type environment to handle the var*)

let rec tcheckargs t_f xList te= (*check t_f(it's type) and type of xList*)
  match (t_f, xList) with
    | (TCode(t), []) -> t 
    | (TArrow(TCode(t1),t2)(*type of f in te TCode(t1) is the type of argument *), x::xl) -> (*t1 = TInt and t2 = TCode(TPair(TInt, TInt))*)
        if t1 = lookup x te (*type TInt in test case*) then (*now the type of x is <type of x>*)(*have type int here but it should have int code*)
          tcheckargs t2 xl te
      else failwith "type of xList"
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
       tcheckcase1 e1 caseList te = 
            let t1 = tcheck0 te e1 in (*t1 should be the same as type of pattern p0 in caselist*)
            (*assert (t1 = TCode(TArrow((TInt, TPair(TInt,TInt))))); check t1*)
            match caseList with
            | [] -> failwith "empty case list" (*it's means perform pattern match for no pattern*)
            | (p0,e0)::caseList -> (*check the first case pair of pattern and result exp*)
          (*  assert(tcheckpat0 te p0 = TCode(TArrow((TInt, TPair(TInt,TInt)))));  *)
            if t1 = tcheckpat0 te p0 then 
                  tcheckcases t1 caseList (tcheck0 te e0) te (*match e1 with
                | p0 -> e0 e0 is the result of the whole expression so we have to check the type of e0 to get type of result t_res *)(*if type of p0 is equal t1 call other fun to check the rest of cases*)
              else failwith "Type of expression and pattern are different."
and
     tcheck0 te e = (*it takes two argus type environment and argu expression return the type of input expression *)
    match e with
      | Var0(s)    ->  lookup s te

      | IntCons0(_)    -> TInt (*if its IntLit then the type of expression is TInt*)
       
      | Fun0(x, e1) -> (*x is argu and e1 is the body of funciton*)
        let t1 = lookup x te in (*t1 is the type of argument*)
        let t2 = tcheck0 te e1 in (*t2 is the type of return value (expression)*)
           TArrow(t1,t2) (* the type of the whole fun is from t1 to t2*)

      | App0(e1,e2) ->  (*e1 is function and e2 is argu*)
        let t1 = tcheck0 te e1 in (*t1 is the type of fun that should be TArrow(ty,ty)*)
        let t2 = tcheck0 te e2 in (*t2 is the type of argu*)
          begin
           match t1 with
	          | TArrow(t10,t11) -> if t2=t10 then t11 (*t10 is the type of argu and t11 is the type of the function body so t2 should be equal with t10 if so the type of the whole expression (the return type) should be t11*)
                             else failwith "type error in App"
	          | _ -> failwith "type error in App"
          end 

      | Pair0(e1,e2) -> 
          let t1 = tcheck0 te e1 in 
          let t2 = tcheck0 te e2 in 
          TPair(t1,t2)
      
      | Match(e1,caseList) -> 
        tcheckcase1 e1 caseList te

      | Code(e1) -> 
         let t1 = tcheck1 te e1 in 
         TCode(t1)

and 

 tcheck1 te e = (*it takes two argus type environment and argu expression return the type of input expression *)
    match e with
      | Var1(s)    ->  lookup s te
      
      | IntCons1(_)    -> TInt (*if its IntLit then the type of expression is TInt*)
             
      | Fun1(x, e1) -> (*x is argu and e1 is the body of funciton*)
          let t1 = lookup x te in (*t1 is the type of argument*)
          let t2 = tcheck1 te e1 in (*t2 is the type of return value (expression)*)
          TArrow(t1,t2) (* the type of the whole fun is from t1 to t2*)
      | App1(e1,e2) ->  (*e1 is function and e2 is argu*)
          let t1 = tcheck1 te e1 in (*t1 is the type of fun that should be TArrow(ty,ty)*)
          let t2 = tcheck1 te e2 in (*t2 is the type of argu*)
                begin
                 match t1 with
                  | TArrow(t10,t11) -> if t2=t10 then t11 (*t10 is the type of argu and t11 is the type of the function body so t2 should be equal with t10 if so the type of the whole expression (the return type) should be t11*)
                                   else failwith "type error in App"
                  | _ -> failwith "type error in App"
                end

      | Pair1(e1,e2) -> 
            let t1 = tcheck1 te e1 in 
            let t2 = tcheck1 te e2 in 
            TPair(t1,t2)
              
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
          | PVar0(s)    ->  lookup s te
          
          | PIntCons0(_)    -> TInt (*if its IntLit then the type of expression is TInt*)
                 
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
          | PVar1(s)    ->  lookup s te
                
          | PIntCons1(_)    -> TInt (*if its IntLit then the type of expression is TInt*)
                       
          | PFun(x, p1) -> (*x is argu and p1(level1 pattern) is the body of funciton*)
                    let t1 = lookup x te in (*t1 is the type of argument*)
                    let t2 = tcheckpat1 te p1 in (*t2 is the type of return value (expression)*)
                    TArrow(t1,t2) (* the type of the whole fun is from t1 to t2*)
          | PApp(p1,p2) ->  (*p1 is function and p2 is argu both are level1 patterns*)
                    let t1 = tcheckpat1 te p1 in (*t1 is the type of fun that should be TArrow(ty,ty)*)
                    let t2 = tcheckpat1 te p2 in (*t2 is the type of argu*)
                          begin
                           match t1 with
                            | TArrow(t10,t11) -> if t2=t10 then t11 (*t10 is the type of argu and t11 is the type of the function body so t2 should be equal with t10 if so the type of the whole expression (the return type) should be t11*)
                                             else failwith "type error in App"
                            | _ -> failwith "type error in App"
                          end
          
          | PPair1(p1,p2) -> 
                      let t1 = tcheckpat1 te p1 in 
                      let t2 = tcheckpat1 te p2 in 
                      TPair(t1,t2)

          | PHOV(f, xList) ->  (*f is HOV and its argument x list*)
              let t_f = lookup f te in  (*find type of f in type env*)        
               tcheckargs t_f xList te (*the return value of test case here is TPair(TInt,TInt)*)(*t_f should be t_x1 -> t_x2 -> ... -> t_xn -> t
                                          and t is the return value*)

    let te = [("x", TInt); ("y", TInt); ("f", TArrow(TCode(TInt), TCode(TPair(TInt,TInt))))]
    (*match <fun x -> (x,1)> with
| <fun y -> $f(y)> -> f <2>
result of eval0: <(2,1)>
result of tcheck0: TCode(TPair(TInt,TInt)) (te: [(x, TInt); (y, TInt); (f, TArrow(TCode(TInt), TCode(TInt)))])
let te = [("x", TInt); ("y", TInt); ("f", TArrow(TCode(TInt), TCode(TPair(TInt,TInt))))]*)