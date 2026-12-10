(*Exercice 1.1*)

(*1.1.1*)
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

let exemple_if_vide =
  Seq (Assign (A, Zero),
       If (B, Assign (C, Un), Skip))

(*1..1.2*)
(*variable*)
V ::= 'a' | 'b' | 'c' | 'd'

(*constante 
 expression*)
C ::='0' | '1'
E ::= C | V

(*programme*)
P ::= P ';' I | I

(*instruction*)
I ::= vide
    | V ':' '=' E
    | 'i' '(' V ')' '{' P '}' '{' P '}'
    | 'w' '(' V ')' '{' P '}'

(*1.1.3*)
(*On applique la transformation classique : X ::= X a | b devient X ::= a X' et X' ::= a X' | vide.

alors X = P, a = ';' I, b = I, d'où :*)
P ::= I S
S ::= ';' I S | vide

(*1.1.4*)
C  ::= '0' | '1'
V  ::= 'a' | 'b' | 'c' | 'd'
A  ::= C | V
E  ::= T E'
E' ::= '+' T E' | vide
T  ::= F T'
T' ::= '.' F T' | vide
F  ::= '!' F | A | '(' E ')'