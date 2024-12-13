type 
  exp = 
  | Var of string
  | IntCons of int
  | Plus of exp * exp 
  | Times of exp * exp 
  | Fun of string * exp  
  | App of exp * exp
  | Pair of exp * exp
  | Let of string * exp * exp
  | Fix of exp 
  | Match of exp * exp_match_cases 
  | Code of exp
  | Splice of exp

and   
  value0 = 
  | ValInt0 of int 
  | ValFun0 of string * exp * env
  | ValFix0 of string * string * exp * env
  | ValPair0 of value0 * value0
  | ValCode0 of value1 

and 
  value1 = 
  | ValVar1 of string
  | ValInt1 of int
  | ValPlus1 of value1 * value1 
  | ValTimes1 of value1 * value1 
  | ValFun1 of string * value1  
  | ValApp1 of value1 * value1
  | ValPair1 of value1 * value1 
  | ValCode1 of valuei
  | ValFix1 of value1 
  | ValLet1 of string * value1 * value1
  | ValMatch1 of value1 * value1_match_cases

and 
  valuei = 
  | ValVari of string
  | ValInti of int
  | ValPlusi of valuei * valuei 
  | ValTimesi of valuei * valuei 
  | ValFuni of string * valuei  
  | ValAppi of valuei * valuei
  | ValPairi of valuei * valuei 
  | ValCodei of valuei
  | ValSplice1 of value1 
  | ValSplicei of valuei
  | ValFixi of valuei 
  | ValLeti of string * valuei * valuei
  | ValMatchi of valuei * valuei_match_cases

and   
  pattern = 
  | PVar of string
  | PIntCons of int
  | PPlus of pattern * pattern
  | PTimes of pattern * pattern
  | PFun of string * pattern
  | PApp of pattern * pattern
  | PPair of pattern * pattern
  | PFix of pattern 
  | PCode of pattern 
  | PSplice of pattern
  | PHOV of string * string list 

and
  case = pattern * exp 
and 
  caseList = case list 
and  
  exp_match_cases = (caseList * exp) (*exp0 is final case(failure case) when it can't match with any pattern we evaluate exp0*) (*include empty, list of one elements and so on*)
  (* | Empty                 (*  *)
  | Com of case * caseList   (*type term = Plus of term * term
                          type cases = XXX of caseList * case*)*) 
and 
  case1 = pattern * value1
and 
  caseList1 = case1 list 
and 
  value1_match_cases = (caseList1 * value1)
and 
  casei = pattern * valuei
and 
  caseListi = casei list 
and 
  valuei_match_cases = (caseListi * valuei)
and
  env = (string * value0) list



