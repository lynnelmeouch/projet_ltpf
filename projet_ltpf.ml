(* Bibliothèque de combinateurs du cours de PF *)
#use "anacomb.ml";;

(*Exercice 1.1*)

(*1.1.1*)
type var = A | B | C | D

(* atome : membre droit d'une affectation (0, 1 ou une variable) *)
type atome =
  | Zero
  | Un
  | V of var

type prog =
  | Skip
  | Assign of var * atome
  | Seq    of prog * prog
  | If     of var * prog * prog
  | While  of var * prog

let exemple_if_vide =
  Seq (Assign (A, Zero),
       If (B, Assign (C, Un), Skip))

(*1.1.2*)
(*
   Variable
     V ::= 'a' | 'b' | 'c' | 'd'

   Constante et expression
     C ::= '0' | '1'
     E ::= C | V

   Programme
     P ::= P ';' I | I

   Instruction
     I ::= vide
         | V ':' '=' E
         | 'i' '(' V ')' '{' P '}' '{' P '}'
         | 'w' '(' V ')' '{' P '}'
*)

(*1.1.3*)
(*
   On applique la transformation classique :
     X ::= X a | b   devient   X ::= b X'   et   X' ::= a X' | vide
   avec X = P, a = ';' I, b = I, d'où :
     P ::= I S
     S ::= ';' I S | vide
*)

(*1.1.4*)
(*
     C  ::= '0' | '1'
     V  ::= 'a' | 'b' | 'c' | 'd'
     A  ::= C | V
     E  ::= T E'
     E' ::= '+' T E' | vide
     T  ::= F T'
     T' ::= '.' F T' | vide
     F  ::= '!' F | A | '(' E ')'
*)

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
   
   


(*PARTIE 2*)

(*Exercice 2.1.1 : Reconnaissance sans construction d'AST *)

(* C ::= '0' | '1'*)
let rC : char analist = terminal '0' -| terminal '1'
                        
(* V ::= 'a' | 'b' | 'c' | 'd'*)
let rV : char analist =
  terminal_cond ( fun c -> c='a'||c='b'||c='c'||c='d')

(* A ::= C | V*)
let rA :char analist = rC -| rV

(* P ::= S P'*)
let rec rP: char analist = fun l -> l |> rS --> rP'
(*  S ::= epsilon
     | V ':=' A
     |'i' '(' V ')' '{' P '}' '{' P '}'
     |'w' '(' V ')' '{' P '}'
*)
and rS: char analist = fun l -> l |>
    (rV --> terminal ':' --> terminal '=' --> rA)
   -| (terminal 'i' --> terminal '(' --> rV --> terminal ')' --> terminal '{' --> rP --> terminal '}'--> terminal '{' --> rP --> terminal '}')
   -|(terminal 'w' --> terminal '(' --> rV --> terminal ')'-->terminal '{' --> rP --> terminal '}')
   -| epsilon
 (* P'::= ';' S P' | epsilon*)
and rP': char analist = fun l ->l |>
      (terminal ';' --> rS -->rP')
      -| epsilon

let reconnait (s:string) :bool =
  try rP (list_of_string s) = [] with Echec -> false
;;
(*test*)
assert (reconnait "d:=0");;
assert (reconnait "c:=d");;
assert (reconnait "a:=0;b:=a;d:=1");;
assert (reconnait "w(b){b:=0}");;
assert (reconnait "i(c){a:=1}{d:=0}");;
assert (reconnait "i(d){}{a:=0}");;
assert (reconnait "");;
assert (reconnait "w(a){}");;
assert (reconnait "i(b){}{}");;
assert (reconnait "a:=1;");;
assert (not (reconnait "b:=3"));;
assert (not (reconnait "f:=0"));;
assert (not (reconnait "a=b"));;
assert (not (reconnait "a:=1b:=0"));;


(*Construction de l'ast*)
(* C ::= '0' | '1'*)
let pC:(atome,char) ranalist =
  terminal_res(fun c ->
      match c with
      |'0'->Some Zero
      |'1'->Some Un
      |_->None)

(* V ::= 'a' | 'b' | 'c' | 'd'*)
let pV: (var,char) ranalist=
  terminal_res (fun c ->
      match c with
      |'a'->Some A
      |'b'->Some B
      |'c'->Some C
      |'d'->Some D
      |_->None)

(* A ::= C | V*)
let pA:(atome,char) ranalist = pC +|  (pV ++> fun v -> epsilon_res (V v))

(* ++> permet de recuperer le resultat de pV dans v.
   V v transforme la variable en atome.
   epsilon_res retourne cet atome sans consomme de caractere supplementaire. *)

(* P ::= S P'*)
let rec pP:(prog,char) ranalist = fun l->l |>
  pS ++> fun s ->
    pP' ++> fun f ->
    epsilon_res (f s)

(*  S ::= epsilon
     | V ':=' A
     |'i' '(' V ')' '{' P '}' '{' P '}'
     |'w' '(' V ')' '{' P '}'
*)
and pS : (prog, char) ranalist = fun l -> l |>
  (* V ':=' A *)
  (pV ++> fun v ->
   terminal ':' --> terminal '=' -+>
   pA ++> fun a ->
   epsilon_res (Assign (v,a)))
  (*'i' '(' V ')' '{' P '}' '{' P '}' *)
  +| (terminal 'i' --> terminal '(' -+>
      pV ++> fun v ->
      terminal ')' --> terminal '{' -+>
      pP ++> fun p ->
      terminal '}' --> terminal '{' -+>
      pP ++> fun q ->
      terminal '}' -+>
      epsilon_res (If (v,p,q)))
  (*'w' '(' V ')' '{' P '}' *)
  +| (terminal 'w' --> terminal '(' -+>
      pV ++> fun v ->
      terminal ')' --> terminal '{' -+>
      pP ++> fun p ->
      terminal '}' -+>
      epsilon_res (While (v,p)))
  (* epsilon *)
  +| epsilon_res Skip

(* P'::= ';' S P' | epsilon*)
and pP':(prog->prog,char) ranalist = fun l->l |>
  (terminal ';' -+>
   pS ++> fun s ->
   pP' ++> fun f ->
   epsilon_res (fun p -> f (Seq (p,s))))
  +| epsilon_res (fun p -> p)

(*Exercice 2.1.2*)
let t1 = "a:=1"                                  
let t2 = "a:=1;b:=a;c:=0"                       
let t3 = "i(a){b:=1}{b:=0}"                    
let t4 = "i(a){b:=1}{}"                     
let t5 = "w(a){a:=0}"                        
let t6 = "a:=1;w(a){i(b){a:=0}{b:=1}}"        
let t7 = "a:=1;b:=1;c:=1;w(a){i(c){c:=0;a:=b}{b:=0;c:=a}}"

let analyse (s : string) : prog =
  match pP (list_of_string s) with
  | (p, []) -> p
  | _       -> raise Echec
;;
assert (analyse t1 = Assign (A, Un));;
assert (analyse t2 = Seq (Seq (Assign (A, Un), Assign (B, V A)),Assign (C, Zero)));;
assert (analyse t3 = If (A, Assign (B, Un), Assign (B, Zero)));;
assert (analyse t5 = While (A, Assign (A, Zero)));;
assert (analyse t6 = Seq (Assign (A, Un), While (A, If (B, Assign (A, Zero), Assign (B, Un)))));;
assert (analyse t7 = Seq ( Seq (Seq (Assign (A, Un), Assign (B, Un)), Assign (C, Un)), While (A,If (C, Seq (Assign (C, Zero), Assign (A, V B)), Seq (Assign (B, Zero), Assign (C, V A))))));;

(*Exercice 2.1.3*)
type expr =
  | Atome of atome
  | Not of expr
  | And of expr * expr
  | Or of expr * expr

(*E ::= T E'*)
let rec pE:(expr,char) ranalist = fun l->l |>
  pT ++> fun t ->
    pE' ++> fun f ->
      epsilon_res(f t)

(* E'::= '+' T E' | epsilon*)
and pE':(expr -> expr,char) ranalist = fun l -> l |>
  (terminal '+' -+> 
      pT ++> fun f ->
        pE' ++> fun s ->
          epsilon_res(fun t -> s (Or(t,f))))
          +|
          epsilon_res (fun e -> e)

(* T ::= F T'*)
and pT:(expr,char) ranalist = fun l->l |>
       pF ++> fun f ->
         pT' ++> fun t ->
           epsilon_res (t f)


(* T'::= '.' F T' | epsilon*)
and pT':(expr -> expr,char) ranalist = fun l -> l |>
  (terminal '.' -+> 
      pF ++> fun f ->
        pT' ++> fun s ->
          epsilon_res(fun t -> s (And(t,f))))
          +|
          epsilon_res (fun e -> e)             
                      
                               
(*F ::= '!' F | A | '(' E ')'*)
and pF : (expr, char) ranalist = fun l -> l |>
  (* Negation *)
  (terminal '!' -+>
   pF ++> fun f ->
   epsilon_res (Not f))
  (* Atome *)
  +| (pA ++> fun a ->
      epsilon_res (Atome a))
  (* Expression entre parentheses *)
  +| (terminal '(' -+>
      pE ++> fun e ->
      terminal ')' -+>
      epsilon_res e)

let analyse_expr (s : string) : expr =
  match pE (list_of_string s) with
  | (e, []) -> e
  | _ -> raise Echec
;;
assert (analyse_expr "b+c" = Or (Atome (V B), Atome (V C)));;
assert (analyse_expr "a.d" = And (Atome (V A), Atome (V D)));;
assert (analyse_expr "a+b.d" = Or (Atome (V A), And (Atome (V B), Atome (V D))));;
assert (analyse_expr "(a+b).d" = And (Or (Atome (V A), Atome (V B)), Atome (V D)));;
assert (analyse_expr "a+b+d" = Or (Or (Atome (V A), Atome (V B)), Atome (V D)));;
assert (analyse_expr "a.b.d" = And (And (Atome (V A), Atome (V B)), Atome (V D)));;
assert (analyse_expr "!a+b" = Or (Not (Atome (V A)), Atome (V B)));;
assert (analyse_expr "!(a+b)" = Not (Or (Atome (V A), Atome (V B))));;

(* AST des programmes WHILEb *)
type prog_b =
  | SkipB
  | AssignB of var * expr
  | SeqB of prog_b * prog_b
  | IfB of expr * prog_b * prog_b
  | WhileB of expr * prog_b

(* P ::= S P'*)
let rec pPB:(prog_b,char) ranalist = fun l->l |>
  pSB ++> fun s ->
    pPB' ++> fun f ->
    epsilon_res (f s)

and pSB : (prog_b, char) ranalist = fun l -> l |>
  (* V ':=' E *)
  (pV ++> fun v ->
   terminal ':' --> terminal '=' -+>
   pE ++> fun a ->
   epsilon_res (AssignB (v,a)))
  (*'i' '(' E ')' '{' P '}' '{' P '}' *)
  +| (terminal 'i' --> terminal '(' -+>
      pE ++> fun v ->
      terminal ')' --> terminal '{' -+>
      pPB ++> fun p ->
      terminal '}' --> terminal '{' -+>
      pPB ++> fun q ->
      terminal '}' -+>
      epsilon_res (IfB (v,p,q)))
  (*'w' '(' E ')' '{' P '}' *)
  +| (terminal 'w' --> terminal '(' -+>
      pE ++> fun v ->
      terminal ')' --> terminal '{' -+>
      pPB ++> fun p ->
      terminal '}' -+>
      epsilon_res (WhileB (v,p)))
  (* epsilon *)
  +| epsilon_res SkipB

(* P'::= ';' S P' | epsilon*)
and pPB':(prog_b->prog_b,char) ranalist = fun l->l |>
  (terminal ';' -+>
   pSB ++> fun s ->
   pPB' ++> fun f ->
   epsilon_res (fun p -> f (SeqB (p,s))))
  +| epsilon_res (fun p -> p)

let analyse_b (s : string) : prog_b =
  match pPB (list_of_string s) with
  | (p, []) -> p
  | _ -> raise Echec
;;

assert (analyse_b "a:=!b" = AssignB (A, Not (Atome (V B))));;
assert (analyse_b "a:=b+c" = AssignB (A, Or (Atome (V B), Atome (V C))));;
assert (analyse_b "a:=b.c+d" = AssignB (A, Or (And (Atome (V B), Atome (V C)), Atome (V D))));;
assert (analyse_b "a:=(b+c).d" = AssignB (A, And (Or (Atome (V B), Atome (V C)), Atome (V D))));;
assert (analyse_b "w(a.b){a:=0}" = WhileB (And (Atome (V A), Atome (V B)), AssignB (A, Atome Zero)));;
assert (analyse_b "i(!a){b:=1}{b:=0}" = IfB (Not (Atome (V A)), AssignB (B, Atome Un), AssignB (B, Atome Zero)));;
assert (analyse_b "a:=1;b:=!a;c:=a+b" = SeqB (SeqB (AssignB (A, Atome Un), AssignB (B, Not (Atome (V A)))), AssignB (C, Or (Atome (V A), Atome (V B)))));;
assert (analyse_b "w(a+b){i(!c){a:=0}{b:=0}}" =WhileB (Or (Atome (V A), Atome (V B)),IfB (Not (Atome (V C)), AssignB (A, Atome Zero), AssignB (B, Atome Zero))));;


(*Exercice 2.1.4*)
(*on conserve la liste en suprrimant les char blanc*)
let remove_espace l =
  List .filter ( fun c -> c <> ' ' && c <> '\t' && c <> '\n' && c <> '\r') l
;;
remove_espace (list_of_string "a := b + c");;

let analyse (s : string) : prog =
  match pP ( remove_espace (list_of_string s)) with
  | (p, []) -> p
  | _ -> raise Echec
;;

let analyse_b (s : string) : prog_b =
  match pPB ( remove_espace (list_of_string s)) with
  | (p, []) -> p
  | _ -> raise Echec
;;

let analyse_expr (s : string) : expr =
  match pE ( remove_espace (list_of_string s)) with
  | (e, []) -> e
  | _ -> raise Echec
;;

(* Tests *)
assert (analyse_b "a := b + c" = analyse_b "a:=b+c");;
assert (analyse_b "a := (b + c) . d" = analyse_b "a:=(b+c).d");;
assert (analyse_b "w (a . b) { a := 0 }" = analyse_b "w(a.b){a:=0}");;
assert (analyse_b "i (!a) { b := 1 } { b := 0 }" = analyse_b "i(!a){b:=1}{b:=0}");;
assert (analyse_b "a :=\t1" = analyse_b "a:=1");;
assert (analyse_b "a := 1;\n b := 0" = analyse_b "a:=1;b:=0");;
assert (analyse "a := 1 ; b := a" = analyse "a:=1;b:=a");;
assert (analyse_expr "!a + b . c" = analyse_expr "!a+b.c");;



(*Exercice 2.2.1*)
type etat = var->bool
let etat_initial : etat = fun _-> false

(*modifie la valeur de v dans letat s*)
let update (s:etat)(v:var)(b:bool):etat=
  fun x -> if x=v then b else s x
;;

(*evaluation d'un atome dans un etat s*)
let eval_atome(s:etat)(a:atome):bool=
  match a with
  |Zero ->false
  |Un ->true
  |V v -> s v
;;


let rec exec (s:etat)(p:prog):etat =
  match p with
  |Skip ->s
  |Assign(v,a)->update s v (eval_atome s a)
  |Seq(p,q) -> let s2 = exec s p in exec s2 q
  |If(v,p,q) -> if s v then
      exec s p else exec s q
  |While(v,p)-> if s v then
      let s2 = exec s p in
      exec s2 (While (v,p))
    else s
;;

let s_test = exec etat_initial (Seq (Assign (A, Un), Assign (B, V A)));;
assert (s_test A=true);;
assert (s_test B=true);;
assert (s_test C=false);;
assert (s_test D=false);;

(* Analyse puis execution d'un programme *)
let executer (s : string) : etat =
  exec etat_initial (analyse s)

(* Retourne les valeurs des variables A, B, C et D *)
let valeurs (s : etat) : bool * bool * bool * bool =
  (s A, s B, s C, s D)
;;
assert(valeurs(executer "")=(false, false, false, false));;
assert(valeurs (executer "a:=1")=(true, false, false, false));;
assert(valeurs (executer "a:=1;b:=a")=(true, true, false, false));;
assert(valeurs (executer "a:=1;i(a){b:=1}{c:=1}")=(true, true, false, false));;
assert(valeurs (executer "i(a){b:=1}{c:=1}")=(false, false, true, false));;
assert(valeurs (executer "a:=1;w(a){b:=1;a:=0}")=(false, true, false, false));;
assert(valeurs (executer "w(a){b:=1}")=(false, false, false, false));;

(*exercice 2.2.2 : Interpréteur WHILEb *)
let rec eval_expr (s:etat)(e:expr):bool=
  match e with
  |Atome a -> eval_atome s a
  |Not e -> not( eval_expr s e)
  |And (e1,e2) ->eval_expr s e1 && eval_expr s e2
  |Or (e1,e2) -> eval_expr s e1 ||  eval_expr s e2
;;
(*test*)
let s_test = update (update etat_initial A true) B true;;
assert(eval_expr s_test (analyse_expr "a")=true);;
assert(eval_expr s_test (analyse_expr "!a")=false);;
assert(eval_expr s_test (analyse_expr "a.b")=true);;
assert(eval_expr s_test (analyse_expr "a.c")=false);;
assert(eval_expr s_test (analyse_expr "a+c")=true);;
assert(eval_expr s_test (analyse_expr "!a+b.c")=false);;
assert(eval_expr s_test (analyse_expr "!(a.c)")=true);;

let rec exec_b(s:etat)(p:prog_b):etat=
  match p with
  |SkipB -> s
  |AssignB(v,e) -> update s v (eval_expr s e)
  |SeqB(p,q)->let s2 = exec_b s p in exec_b s2 q
  |IfB(e,p,q)->if eval_expr s e then
      exec_b s p else exec_b s q
  |WhileB(e,p)-> if eval_expr s e then
      let s2 = exec_b s p in exec_b s2 (WhileB(e,p))
    else s
;;
let executer_b (s : string) : etat =
  exec_b etat_initial (analyse_b s)
;;   

assert(valeurs (executer_b "a:=!b")= (true, false, false, false));;
assert(valeurs (executer_b "a:=1;b:=a+c")= (true, true, false, false));;
assert(valeurs (executer_b "a:=1;b:=a.c")= (true, false, false, false));;
assert(valeurs (executer_b "a:=1;b:=!a;c:=a+b")=(true, false, true, false));;
assert(valeurs (executer_b "i(!a){b:=1}{c:=1}")=(false, true, false, false));;
assert(valeurs (executer_b "a:=1;b:=1;w(a.b){a:=0}")=(false, true, false, false));;
assert(valeurs (executer_b "w(!a){a:=1}")=(true, false, false, false));;


