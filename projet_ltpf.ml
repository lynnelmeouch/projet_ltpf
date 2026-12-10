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


(*1.2.1*)
(*
   Notation :  s1 --P--> s2   « exécuter P depuis l'état s1 mène à s2 »
               [[expr]]s      « valeur de expr dans l'état s »
 
   Comme pour while, deux règles selon la valeur de la condition
   évaluée dans l'état de départ s1.
 
   Condition vraie : on exécute P
 
      [[expr]]s1 = true        s1 --P--> s2
      -------------------------------------------
      s1 --if expr then P else Q--> s2
 
   Condition fausse : on exécute Q
 
      [[expr]]s1 = false       s1 --Q--> s2
      -------------------------------------------
      s1 --if expr then P else Q--> s2
 
   L'état final du if est l'état final de la branche exécutée ;
   l'autre branche n'est pas exécutée. Contrairement à while, il
   n'y a pas de prémisse qui réexécute l'instruction : après la
   branche choisie, le if est terminé.*)
