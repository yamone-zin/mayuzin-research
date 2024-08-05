type 
  exp0 = 
  | Var0 of string
  | IntCons0 of int
  | Fun0 of string * exp0  
  | App0 of exp0 * exp0
  | Pair0 of exp0 * exp0
  | Match of exp0 * caseList 
  | Code of exp1

and 
  exp1 = 
  | Var1 of string
  | IntCons1 of int
  | Fun1 of string * exp1  
  | App1 of exp1 * exp1
  | Pair1 of exp1 * exp1 
  | Splice of exp0

and   
  value0 = 
  | ValInt0 of int 
  | ValFun0 of string * exp0 * env
  | ValPair0 of value0 * value0
  | ValCode of value1

and 
  value1 = 
  | ValVar1 of string
  | ValInt1 of int
  | ValFun1 of string * value1  
  | ValApp1 of value1 * value1
  | ValPair1 of value1 * value1 

and 
  pattern0 = 
  | PVar0 of string
  | PIntCons0 of int
  | PPair0 of pattern0 * pattern0   
  | PCode of pattern1

and   
  pattern1 = 
  | PVar1 of string
  | PIntCons1 of int
  | PFun of string * pattern1
  | PApp of pattern1 * pattern1
  | PPair1 of pattern1 * pattern1
  | PHOV of string * string list 

and 

case = pattern0 * exp0 
and 
caseList = case list (*include empty, list of one elements and so on*)
(* | Empty                 (*  *)
| Com of case * caseList   (*type term = Plus of term * term
                        type cases = XXX of caseList * case*)*) 
and 
env = (string * value0) list


 

