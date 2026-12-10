(*1.1*)
type var = A | B | C | D

type expr =
  | Zero
  | Un
  | Var of var

type prog =
  | Skip
  | Assign of var * expr
  | Seq    of prog * prog
  | If     of var * prog * prog
  | While  of var * prog