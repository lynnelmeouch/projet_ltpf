(* On importe les bibliothèques de Rocq utiles pour le TD   *)

From Stdlib Require Import Bool Arith List.
Import List.ListNotations.

(** * On choisit de définir ici un état comme une liste d'entiers naturels.
      On utilise ici le type list de la bibliothèque standard de Rocq.
      Ce type est polymorphe. On le spécialise pour des éléments de type nat. *)

Check list.
Check list nat.

Print list.

(** * On reprend ici les AST définis aux séances précédentes *)

(** ** Syntaxe des expressions arithétiques *)

(* Définit les arbres de syntaxe abstraite des expressions arithmétiques. *)
Inductive aexp :=
(* Une constante contient directement un naturel. *)
| Aco : nat -> aexp (* constantes *)
(* Une variable contient son indice dans la mémoire. *)
| Ava : nat -> aexp (* variables *)
(* Addition de deux expressions. *)
| Apl : aexp -> aexp -> aexp
(* Multiplication de deux expressions. *)
| Amu : aexp -> aexp -> aexp
(* Soustraction sur les naturels *)
| Amo : aexp -> aexp -> aexp
.

(** ** Syntaxe des expressions booléennes *)

(* Définit les arbres de syntaxe abstraite des expressions booléennes. *)
Inductive bexp :=
(* Constante vraie. *)
| Btrue : bexp
(* Constante fausse. *)
| Bfalse : bexp
(* Négation logique. *)
| Bnot : bexp -> bexp
(* Conjonction logique (ET). *)
| Band : bexp -> bexp -> bexp
(* Disjonction logique (OU). *)
| Bor : bexp -> bexp -> bexp
(* Égalité de deux expressions booléennes. *)
| Beq : bexp -> bexp -> bexp (* test égalité de bexp *)
(* Égalité de deux expressions arithmétiques. *)
| Beqnat : aexp -> aexp -> bexp (* test égalité d'aexp *)
.

(** ** Syntaxe du langage impératif WHILE *)

(* Définit les cinq formes possibles d’une instruction WHILE. *)
Inductive winstr :=
(* Instruction vide : aucun effet sur la mémoire. *)
| Skip   : winstr
(* Affectation : indice de destination et expression source. *)
| Assign : nat -> aexp -> winstr
(* Exécution séquentielle de deux programmes. *)
| Seq    : winstr -> winstr -> winstr
(* Condition et deux branches. *)
| If     : bexp -> winstr -> winstr -> winstr
(* Boucle avec condition testée avant le corps. *)
| While  : bexp -> winstr -> winstr
.

(** ** Quelques listes/états pour faire des tests *)
(** Ci-dessous, S1 est un état dans lequel la variable numéro 0
    vaut 1, la variable numéro 1 vaut 2, et toutes les autres
    valent 0' (valeur par défaut).                                      *)
(** Plus généralement, une variable (Ava i) étant représentée par le
    numéro i, sa valeur dans un état S est la valeur en ieme position
    de la liste qui représente cet état S. *)

(* La mémoire est une liste de naturels indexée à partir de zéro. *)
Definition state := list nat.

Definition S1 := [1; 2].
Definition S2 := [0; 3].
Definition S3 := [0; 7; 5; 41].

(** * Sémantique *)
(** On reprend les sémantiques fonctionnelles
    des expressions artihmétiques et booléennes      *)

(** La fonction get x s rend la valeur de x dans s. *)
(** Elle rend 0 par défaut, par exemple si la variable
    n'est pas définie/initialisée    *)

(* Lit la variable x en parcourant la liste s récursivement. *)
Fixpoint get (x:nat) (s:state) : nat :=
  match x,s with
(* À l’indice zéro, retourne la tête de la liste. *)
  | 0   , v::_      => v
(* Passe à la queue et décrémente l’indice. *)
  | S x1, _::l1 => get x1 l1
  (* Variable absente : retourne zéro. *)
  | _   , _         => 0
end.

(** Exemples *)

Compute (get 0 S3).
Compute (get 1 S3).
Compute (get 2 S3).
Compute (get 3 S3).
Compute (get 4 S3).

(** La mise à jour d'une variable v par un nouvel entier n dans un état s
    s'écrit 'update s v n'
    Cette fonction n'échoue jamais et écrit la valeur à sa place même
    si elle n'est pas encore définie dans l'état *)


(* Construit un nouvel état dans lequel seule la variable v reçoit n ; complète la liste par des zéros si nécessaire. *)
Fixpoint update (s:state) (v:nat) (n:nat): state :=
  match v,s with
  | 0   , a :: l1 => n :: l1
  | 0   , nil     => n :: nil
  | S v1, a :: l1 => a :: (update l1 v1 n)
  | S v1, nil     => 0 :: (update nil v1 n)
  end.

Definition S4 := update (update (update (update (update S1 4 1) 3 2) 2 3) 1 4) 0 5.

Compute S1.
Compute S4.

(** ** Sémantique fonctionnelle de aexp*)
(* Calcule la valeur numérique de l’expression a dans la mémoire s. *)
Fixpoint evalA (a: aexp) (s: state) : nat :=
  match a with
  | Aco n => n
  | Ava x => get x s
  | Apl a1 a2 =>  evalA a1 s + evalA a2 s
  | Amu a1 a2 =>  evalA a1 s * evalA a2 s
  | Amo a1 a2 =>  evalA a1 s - evalA a2 s
  end.


(** ** Sémantique fonctionnelle de Baexp*)

(* Compare deux booléens par cas. *)
Definition eqboolb b1 b2 : bool :=
  match b1, b2  with
  | true , true  => true
  | false, false => true
  | _    , _     => false
  end.

(* Compare deux naturels en retirant simultanément leurs successeurs. *)
Fixpoint eqnatb n1 n2 : bool :=
  match n1, n2 with
  | O    , O     => true
  | S n1', S n2' => eqnatb n1' n2'
  | _    , _     => false
  end.

(* Calcule la valeur de vérité de b dans la mémoire s. *)
Fixpoint evalB (b : bexp) (s : state) : bool :=
  match b with
  | Btrue => true
  | Bfalse => false
  | Bnot b => negb (evalB b s)
  | Band e1 e2 => (evalB e1 s) && (evalB e2 s)
  | Bor e1 e2 => (evalB e1 s) || (evalB e2 s)
  | Beq e1 e2 => eqboolb (evalB e1 s) (evalB e2 s)
  | Beqnat n1 n2 => eqnatb (evalA n1 s) (evalA n2 s)
  end.

(** Pour définir plus facilement des expressions de test on prédéfinit
    des constantes entières ... *)

Definition N0 := Aco 0.
Definition N1 := Aco 1.
Definition N2 := Aco 2.
Definition N3 := Aco 3.
Definition N4 := Aco 4.

(** ...  et des variables *)

Definition X := Ava 1.
Definition Y := Ava 2.
Definition Z := Ava 3.


(** Quelques expressions arithmétiques pour tester *)

(** exp1 = x + 3 *)
Definition E1 := Apl X N3.

(** exp2 = y - 1 *)
Definition E2 := Amo Y N1.

(** exp3 = (x + y) * 2 *)
Definition E3 := Amu (Apl X Y) N2.

Compute (evalA E1 S1).
Compute (evalA E1 S2).
Compute (evalA E2 S1).
Compute (evalA E2 S2).
Compute (evalA E3 S1).
Compute (evalA E3 S2).

(** Quelques expressions booléennes pour tester *)

(** B1 :=  exp1 = 4 *)
Definition B1 := Beqnat E1 N4.

(** B2 := not ( bexp1 /\ (exp1 = 7) *)
Definition B2 := Bnot (Band B1 (Beqnat X N2)).

Compute (evalB B1 S1).
Compute (evalB B1 S2).
Compute (evalB B2 S1).
Compute (evalB B2 S2).

(** Corrigé du travail effectué en TD5 *)

Fail Fixpoint evalW (i : winstr) (s : state) {struct i} : state :=
  match i with
  | Skip       => s
  | Assign x e => update s x (evalA e s)
  | Seq i1 i2  => let s1 := evalW i1 s in evalW i2 s1
               (*   (evalW i2 (evalW i1 s) *)
  | If e i1 i2 => match evalB e s with
                  | true  => evalW i1 s
                  | false => evalW i2 s
                  end
  | (While e i1) as i => match evalB e s with
                  | true  =>
                    let s1 := evalW i1 s in evalW (While e i1) s1
               (*   let s1 := evalW i1 s in evalW i s1                *)
                  | false => s
                  end
  end.



(** ** Version relationnelle, appelée "sémantique naturelle" *)

(** Vu dans le CM précédent.
    La sémantique naturelle (ou sémantique opérationnelle à grands pas)
    du langage WHILE est donnée sous la forme d'un prédicat inductif. *)

Inductive SN: winstr -> state -> state -> Prop :=
| SN_Skip        : forall s,
                   SN Skip s s
| SN_Assign      : forall x a s,
                   SN (Assign x a) s (update s x (evalA a s))
| SN_Seq         : forall i1 i2 s s1 s2,
                   SN i1 s s1 -> SN i2 s1 s2 -> SN (Seq i1 i2) s s2
| SN_If_true     : forall b i1 i2 s s1,
                   (evalB b s = true)  ->  SN i1 s s1 -> SN (If b i1 i2) s s1
| SN_If_false    : forall b i1 i2 s s2,
                   (evalB b s = false) ->  SN i2 s s2 -> SN (If b i1 i2) s s2
| SN_While_false : forall b i s,
                   (evalB b s = false) ->  SN (While b i) s s
| SN_While_true  : forall b i s s1 s2,
                   (evalB b s = true)  ->  SN i s s1 -> SN (While b i) s1 s2 ->
                   SN (While b i) s s2
.

(** On code dans WHILE un programme P1 correspondant à
    while not (i=0) do {i:=i-1;x:=1+x} *)
Definition Il := 0.
Definition Ir := Ava Il.
Definition Xl := 1.
Definition Xr := Ava Xl.

Definition corps_boucle := Seq (Assign Il (Amo Ir N1)) (Assign Xl (Apl N1 Xr)).
Definition P1 := While (Bnot (Beqnat Ir N0)) corps_boucle.



(** *** Calcul du carré avec des additions *)
(** On code dans While un programme Pcarre correspondant à
    while not (i=n) do {i:= 1+i; x:= y+x ; y:= 2+y} *)
(* (* *déjà définis *)
Definition Il := 0.
Definition Ir := Ava Il.
Definition Xl := 1.
Definition Xr := Ava Xl.*)
Definition Yl := 2.
Definition Yr := Ava Yl.

Definition incrI := Assign Il (Apl N1 Ir).
Definition incrX := Assign Xl (Apl Yr Xr).
Definition incrY := Assign Yl (Apl N2 Yr).
Definition corps_carre := Seq incrI (Seq incrX incrY).
Definition Pcarre_2 := While (Bnot (Beqnat Ir (Aco 2))) corps_carre.
Definition Pcarre n := While (Bnot (Beqnat Ir (Aco n))) corps_carre.


(*2.3.1*)
Theorem reduction_Pcarre_2 : SN (Pcarre_2) [0;0;1] [2;4;5].
Proof.
  (* Déplie les définitions indiquées pour faire apparaître la structure du programme. *)
  cbv [Pcarre_2].

  (* Premier tour de boucle *)
  (* Si le test est vrai, exécute le corps puis le reste de la boucle. eapply laisse Rocq déterminer les états intermédiaires à partir des sous-preuves. *)
  eapply SN_While_true.
  (* Calcule la condition booléenne dans l’état courant ; reflexivity prouve l’égalité obtenue. *)
  { cbn. reflexivity. }
  {
    (* Déplie les définitions indiquées pour faire apparaître la structure du programme. *)
    cbv [corps_carre incrI incrX incrY].
    (* Exécute le premier programme jusqu’à s1, puis le second jusqu’à s2. eapply laisse Rocq déterminer les états intermédiaires à partir des sous-preuves. *)
    eapply SN_Seq.
    (* Évalue l’expression dans l’état de départ puis met à jour la variable. Applique le constructeur correspondant au but. *)
    - apply SN_Assign.
      (* Simplifie les calculs et les définitions réductibles dans le but courant. *)
    - cbn.
      (* Exécute le premier programme jusqu’à s1, puis le second jusqu’à s2. eapply laisse Rocq déterminer les états intermédiaires à partir des sous-preuves. *)
      eapply SN_Seq.
      (* Évalue l’expression dans l’état de départ puis met à jour la variable. Applique le constructeur correspondant au but. *)
      + apply SN_Assign.
      (* Simplifie l’état intermédiaire calculé précédemment, puis applique la règle
         d’affectation. *)
      + cbn. apply SN_Assign.
  }

  (* Deuxième tour de boucle *)
  cbn.
  (* Si le test est vrai, exécute le corps puis le reste de la boucle. eapply laisse Rocq déterminer les états intermédiaires à partir des sous-preuves. *)
  eapply SN_While_true.
(* Calcule la condition booléenne dans l’état courant ; reflexivity prouve l’égalité obtenue. *)
  { cbn. reflexivity. }
  {
    (* Exécute le premier programme jusqu’à s1, puis le second jusqu’à s2. eapply laisse Rocq déterminer les états intermédiaires à partir des sous-preuves. *)
    cbv [corps_carre incrI incrX incrY].
    eapply SN_Seq.
(* Évalue l’expression dans l’état de départ puis met à jour la variable. Applique le constructeur correspondant au but. *)
    - apply SN_Assign.
    - cbn.
    (* Exécute le premier programme jusqu’à s1, puis le second jusqu’à s2. eapply laisse Rocq déterminer les états intermédiaires à partir des sous-preuves. *)
      eapply SN_Seq.
      + apply SN_Assign.
        (* Simplifie l’état intermédiaire calculé précédemment, puis applique la règle d’affectation. *)
      + cbn. apply SN_Assign.
  }

  (* Sortie de la boucle *)
  cbn.
  apply SN_While_false.
  cbn.
  reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(** ** Interlude sur l'inversion *)

(** Dans l'exercice qui suit, on aura un but comprenant
    une hypothèse de la forme [SN i s s2],
    où [i] est lui-même de la forme [Seq i1 i2]    (1).
    Sans la condition (1), il serait naturel de procéder par
    cas sur [i], ce qui donnerait lieu aux 7 cas ;
    mais avec la condition (1), on voit que seul un cas
    est pertinent, correpondant à SN_Seq.
    Cette technique de preuve est dite "par inversion".
    On va se ramener à une situation plus simple au moyen du
    prédicat auxiliaire suivant, qui isole le cas intéressant de SN.
 *)

(*2.3.2*)
Inductive SN1_Seq i1 i2 s s2 : Prop :=
| SN1_Seq_intro : forall s1,
                  SN i1 s s1 -> SN i2 s1 s2 -> SN1_Seq i1 i2 s s2
.

(** On peut alors démontrer la conséquence suivante d'une hypothèse
    respectant la condition (1) ci-dessus *)

Lemma inv_Seq' : forall {i1 i2 s s2}, SN (Seq i1 i2) s s2 -> SN1_Seq i1 i2 s s2.
Proof.
  intros i1 i2 s s2 sn.
  (** Ici in utilise une tactique magique de Rocq. *)
  inversion sn.
  (** Puis une autre, pour nettoyer les égalités. *)
  subst.
  apply (SN1_Seq_intro _ _ _ _ _ H1 H4).
Qed.

(** Mode d'emploi. Devant ce but :

 H18 : SN (Seq i1 i2) s s2
 =========================
 conclusion

Au lieu d'un
  destruct H18
qui donne 7 cas, on observe que
[inv_Seq' H18]   est de type   [SN1_Seq i1 i2 s s2]
et donc on peut de manière plus adéquate utiliser
  destruct (inv_Seq' H18) as [s1 sn1 sn2]
qui ne prévoit qu'un cas, celui qui est pertinent.
*)

(** Voici une preuve par "petites inversions" du même théorème,
    qui n'utilise que les connaissances élémentaires déjà acquises,
    en particulier un programme à la "ouf_ouf" (voir rocq3_B_A_BA_ouf.v
    dans les supports de CM).
    Il n'est pas indispensable de la comprendre avant de l'utiliser.
    EXERCICES FACULTATIFS :
    1) expliquer le fonctionnement cette preuve.
    2) dans les scripts à suivre, utiliser SN_inv
       au lieu de inv_Seq
       (intérêt : cela pourra être généralisé).
 *)
Inductive SN1_trivial (s s1 : state) : Prop := Triv : SN1_trivial s s1.

Definition dispatch (i: winstr) : state -> state -> Prop :=
  match i with
  | Seq i1 i2 => SN1_Seq i1 i2
  | _ => SN1_trivial
  end.

Definition SN_inv {i s s2} (sn : SN i s s2) : dispatch i s s2 :=
  match sn with
  | SN_Seq i1 i2 s s1 s2 sn1 sn2 =>
    SN1_Seq_intro _ _ _ _ s1 sn1 sn2
  | _ => Triv _ _
  end.

Lemma inv_Seq : forall {i1 i2 s s2}, SN (Seq i1 i2) s s2 -> SN1_Seq i1 i2 s s2.
Proof.
  intros * sn. apply (SN_inv sn).
Qed.

(** *** Illustration *)
(** Une autre manière d'exprimer la sémantique de WHILE ;
    on prouvera que SN et SN' sont équivalentes. *)
Inductive SN': winstr -> state -> state -> Prop :=
| SN'_Skip        : forall s,
                    SN' Skip s s
| SN'_Assign      : forall x a s,
                    SN' (Assign x a) s (update s x (evalA a s))
| SN'_Seq         : forall i1 i2 s s1 s2,
                    SN' i1 s s1 -> SN' i2 s1 s2 -> SN' (Seq i1 i2) s s2
| SN'_If_true     : forall b i1 i2 s s1,
                    (evalB b s = true)  ->  SN' i1 s s1 -> SN' (If b i1 i2) s s1
| SN'_If_false    : forall b i1 i2 s s2,
                    (evalB b s = false) ->  SN' i2 s s2 -> SN' (If b i1 i2) s s2
| SN'_While_false : forall b i s,
                    (evalB b s = false) ->  SN' (While b i) s s
| SN'_While_true  : forall b i s s1,
                    (evalB b s = true)  ->  SN' (Seq i (While b i)) s s1 ->
                    SN' (While b i) s s1
.


(** La direction suivante ne pose pas de nouvelle difficulté *)
Lemma SN_SN' : forall i s s1, SN i s s1 -> SN' i s s1.
Proof.
  intros i s s1 sn.
  induction sn as  [ (* SN_Skip *) s
                   | (* SN_Assign *) x s a
                   | (* SN_Seq *) i1 i2 s s1 s' sn1 hrec_sn1 sn2 hrec_sn2
                   | (* SN_If_true *) cond i1 i2 s s' e sn hrec_sn
                   | (* SN_If_false *) cond i1 i2 s s' e sn hrec_sn
                   | (* SN_While_false *) cond i s e
                   | (* SN_While_true *) cond i s s1 s' e sn1 hrec_sn1 sn2 hrec_sn2
                   ].
  (* Cas SN_Skip *)
  - apply SN'_Skip.
  (* Cas SN_Assign *)
  - apply SN'_Assign.
  (* Cas SN_Seq *)
  - eapply SN'_Seq.
    + apply hrec_sn1.
    + apply hrec_sn2.
  (* Cas SN_If_true *)
  - apply SN'_If_true.
    + apply e.
    + apply hrec_sn.
  (* Cas SN_If_false *)
  - apply SN'_If_false.
    + apply e.
    + apply hrec_sn.
  (* Cas SN_While_false *)
  - apply SN'_While_false.
    apply e.
  - (** Le sous-but le plus intéressant, où les formulations diffèrent entre
        SN' et SN *)
    apply SN'_While_true.
    + apply e.
    + eapply SN'_Seq.
      -- apply hrec_sn1.
      -- apply hrec_sn2.
Qed.


(*2.3.3*)

(** Pour la réciproque le script est semblable SAUF au dernier sous-but,
    qui précisément demande une inversion. *)
Lemma SN'_SN : forall i s s1, SN' i s s1 -> SN i s s1.
Proof.
  intros i s s1 sn'.
  induction sn' as [ (* SN_Skip *) s
                   | (* SN_Assign *) x s a
                   | (* SN_Seq *) i1 i2 s s1 s' sn1 hrec_sn1 sn2 hrec_sn2
                   | (* SN_If_true *) cond i1 i2 s s' e sn hrec_sn
                   | (* SN_If_false *) cond i1 i2 s s' e sn hrec_sn
                   | (* SN_While_false *) cond i s e
                   | (* SN_While_true *)
                     cond i s s' e sn hrec_sn
                   ].
  - apply SN_Skip.
  - apply SN_Assign.
  - eapply SN_Seq.
    + apply hrec_sn1.
    + apply hrec_sn2.
  - apply SN_If_true.
    + apply e.
    + apply hrec_sn.
  - apply SN_If_false.
    + apply e.
    + apply hrec_sn.
  - apply SN_While_false.
    apply e.
  - (** NIVEAU 4 *)
    (** Ici il faut exploiter l'hypothèse
        hrec_sn : SN (Seq i (While cond i)) s s'
        On observe que cette hypothèse est de la forme SN (Seq i1 i2) s s'
        qui est un cas particulier de SN i s s' ;
        cependant un destruct de hrec_sn oublierait que l'on est
        dans ce cas particulier *)
    destruct hrec_sn as [ | | | | | | ].
    + (** Le but obtenu ici correspond au cas où
          [Seq i (While cond i)] serait en même temps [Skip]
          un cas qui est hors propos. *)
      Undo 1.
    Undo 1.
    (** Cela est résolu en utilisant
        conséquence de hrec_sn indiquée par inv_Seq.
        Voir le mode d'emploi indiqué ci-dessus.
     *)
    destruct (inv_Seq hrec_sn) as [s1 sn1 sn2].
    (** On termine en utilisant ici SN_While_true *)
    +
      eapply SN_While_true.
      * apply e.
      * apply sn1.
      * apply sn2.
      
Qed.

(*2.3.4*)

(* -------------------------------------------------------------------------- *)
(** ** Le langage REPEAT *)
(** On considère maintenant un langage impératif sans la commande While,
    mais comportant une autre instruction de boucle
                       'repeat i until b
    qui exécute i puis sort si b est vrai, et sinon recommence.
 *)

(** Voici la syntaxe du langage REPEAT
    (on redéfinit un nouveau type avec de nouveaux constructeurs.    *)

Inductive rinstr :=
| RSkip   : rinstr
| RAssign : nat -> aexp -> rinstr
| RSeq    : rinstr -> rinstr -> rinstr
| RIf     : bexp -> rinstr -> rinstr -> rinstr
| Repeat  : rinstr -> bexp -> rinstr.

(** Définir la sémantique naturelle du langage REPEAT *)

Inductive SNr: rinstr -> state -> state -> Prop :=
| SNr_Skip        : forall s,
                    SNr RSkip s s
| SNr_Assign      : forall x e s,
                    SNr (RAssign x e) s (update s x (evalA e s))
| SNr_Seq         : forall i1 i2 s s1 s2,
                    SNr i1 s s1 -> SNr i2 s1 s2 -> SNr (RSeq i1 i2) s s2
| SNr_If_true     : forall b i1 i2 s s1,
                    evalB b s = true -> SNr i1 s s1 -> SNr (RIf b i1 i2) s s1
| SNr_If_false    : forall b i1 i2 s s2,
                    evalB b s = false -> SNr i2 s s2 -> SNr (RIf b i1 i2) s s2
| SNr_Repeat_true : (** complétez ici NIVEAU 2 *)
  forall i b s s1,
                    SNr i s s1 ->
                    evalB b s1 = true ->
                    SNr (Repeat i b) s s1
| SNr_Repeat_false: (** complétez ici NIVEAU 2 *)
  forall i b s s1 s2,
                    SNr i s s1 ->
                    evalB b s1 = false ->
                    SNr (Repeat i b) s1 s2 ->
                    SNr (Repeat i b) s s2
.

(** On code dans REPEAT un programme P2 correspondant à
    repeat {i:=i-1;x:=1+x} until i=0 *)

Definition corps_boucleR : rinstr :=
  RSeq (RAssign Il (Amo Ir N1))
       (RAssign Xl (Apl N1 Xr)).
Definition P2 := Repeat corps_boucleR (Beqnat Ir N0).

Lemma P2_test : SNr P2 [2; 5] [0; 7].
Proof.
cbv [P2 corps_boucleR].

  (* Premier tour de boucle *)
  eapply SNr_Repeat_false.
  - eapply SNr_Seq.
    + apply SNr_Assign.
    + cbn. apply SNr_Assign.
  - cbn. reflexivity.

  (* Deuxième tour de boucle *)
  - cbn.
    eapply SNr_Repeat_true.
    + eapply SNr_Seq.
      * apply SNr_Assign.
      * cbn. apply SNr_Assign.
    + cbn. reflexivity.
Qed.

(** À FAIRE : présenter P2_test sous forme d'arbre *)
Definition AFAIRE_dessin_P2_test : unit.
(*

  A1 : Premier tour du corps de la boucle

  SNr (RAssign Il (Amo Ir N1)) [2;5] [1;5]     SNr (RAssign Xl (Apl N1 Xr)) [1;5] [1;6]
  -------------------------------------------------------------------------------------- SNr_Seq
                          SNr corps_boucleR [2;5] [1;6]


  A2 : Deuxième tour du corps de la boucle

  SNr (RAssign Il (Amo Ir N1)) [1;6] [0;6]     SNr (RAssign Xl (Apl N1 Xr)) [0;6] [0;7]
  -------------------------------------------------------------------------------------- SNr_Seq
                          SNr corps_boucleR [1;6] [0;7]


  A3 : Dernier tour de Repeat

                 A2                      evalB (Beqnat Ir N0) [0;7] = true
  ------------------------------------------------------------------------ SNr_Repeat_true
                            SNr P2 [1;6] [0;7]


  Arbre principal :

       A1          evalB (Beqnat Ir N0) [1;6] = false          A3
  ------------------------------------------------------------------------ SNr_Repeat_false
                            SNr P2 [2;5] [0;7]

*)

  exact tt.
Defined.


(** *** Preuves sur SNr *)
(** On va maintenant montrer que : 'Repeat i until b'
    peut être traduit  par       : 'i; while (not b) do i'     *)

(** Ecrire une fonction qui traduit toute expression rinstr en winstr en
    remplaçant les Repeat par l'expression équivalente ci-dessus
 *)

Fixpoint repeat_while (i:rinstr) : winstr :=
    match i with
    | RSkip        => Skip
    | RAssign v a  => Assign v a
    | RSeq i1 i2   => Seq (repeat_while i1)
                         (repeat_while i2)
    | RIf b i1 i2  => If b (repeat_while i1)
                          (repeat_while i2)
    | Repeat i1 b  => Seq (repeat_while i1)
                          (While (Bnot b) (repeat_while i1))
    end.

Definition P2_while : winstr := repeat_while P2.

Lemma P2_while_test : SN P2_while [2; 5] [0; 7].
Proof.
  cbv [P2_while P2 corps_boucleR].
  cbn [repeat_while].

  eapply SN_Seq.
  - eapply SN_Seq.
    + apply SN_Assign.
    + cbn. apply SN_Assign.
  - cbn.
    eapply SN_While_true.
    + cbn. reflexivity.
    + eapply SN_Seq.
      * apply SN_Assign.
      * cbn. apply SN_Assign.
    + cbn.
      apply SN_While_false.
      cbn. reflexivity.
Qed.

(** Montrer que cette transformation préserve la sémantique c-a-d : *)

Theorem repeat_while_correct : forall i s1 s2, SNr i s1 s2 -> SN (repeat_while i) s1 s2.
Proof.
  intros i s1 s2 sn.
  induction sn as
    [ (* SNr_Skip *) s
    | (* SNr_Assign *) x e s
    | (* SNr_Seq *) i1 i2 s s1 s2
        sn1 hrec_sn1 sn2 hrec_sn2
    | (* SNr_If_true *) b i1 i2 s s1 e sn hrec_sn
    | (* SNr_If_false *) b i1 i2 s s2 e sn hrec_sn
    | (* SNr_Repeat_true *) i b s s1 sn hrec_sn e
    | (* SNr_Repeat_false *) i b s s1 s2
        sn1 hrec_sn1 e sn2 hrec_sn2
    ].

  - cbn.
    apply SN_Skip.

  - cbn.
    apply SN_Assign.

  - cbn.
    eapply SN_Seq.
    + apply hrec_sn1.
    + apply hrec_sn2.

  - cbn.
    apply SN_If_true.
    + apply e.
    + apply hrec_sn.

  - cbn.
    apply SN_If_false.
    + apply e.
    + apply hrec_sn.

  - cbn.
    eapply SN_Seq.
    + apply hrec_sn.
    + apply SN_While_false.
      cbn.
      rewrite e.
      reflexivity.

  - cbn.
    eapply SN_Seq.
    + apply hrec_sn1.
    + cbn in hrec_sn2.
      destruct (inv_Seq hrec_sn2) as [s3 sn3 sn4].
      eapply SN_While_true.
      * cbn.
        rewrite e.
        reflexivity.
      * apply sn3.
      * apply sn4.
Qed.

(*2.3.5*)

(* -------------------------------------------------------------------------- *)
(** Transformation inverse *)
Fixpoint while_repeat (i:winstr) : rinstr :=
    match i with
    | Skip        => RSkip
    | Assign v a  => RAssign v a
    | Seq i1 i2   => RSeq (while_repeat i1)
                         (while_repeat i2)
    | If b i1 i2  => RIf b (while_repeat i1)
                           (while_repeat i2)
    | While b i1  => RIf b
                         (Repeat (while_repeat i1) (Bnot b))
                         RSkip
    end.

(*tests*)
Definition P2_repeat : rinstr := while_repeat P2_while.

Lemma P2_repeat_test : SNr P2_repeat [2; 5] [0; 7].
Proof.
  cbv [P2_repeat P2_while P2 corps_boucleR].
  cbn [repeat_while while_repeat].

  eapply SNr_Seq.
  - eapply SNr_Seq.
    + apply SNr_Assign.
    + cbn. apply SNr_Assign.
  - cbn.
    eapply SNr_If_true.
    + cbn. reflexivity.
    + eapply SNr_Repeat_true.
      * eapply SNr_Seq.
        -- apply SNr_Assign.
        -- cbn. apply SNr_Assign.
      * cbn. reflexivity.
Qed.

(** Montrer que cette transformation préserve la sémantique *)

Theorem while_repeat_correct :
  forall i s1 s2, SN i s1 s2 -> SNr (while_repeat i) s1 s2.
Proof.
  intros i s_1 s_2 sn.
  induction sn as
    [ (* SN_Skip *) s
    | (* SN_Assign *) x a s
    | (* SN_Seq *) i1 i2 s s1 s'
        sn1 hrec_sn1 sn2 hrec_sn2
    | (* SN_If_true *) cond i1 i2 s s'
        e sn hrec_sn
    | (* SN_If_false *) cond i1 i2 s s'
        e sn hrec_sn
    | (* SN_While_false *) cond i s e
    | (* SN_While_true *) cond i s s1 s'
        e sn1 hrec_sn1 sn2 hrec_sn2
    ].

  (* Cas SN_Skip *)
  - cbn.
    apply SNr_Skip.

  (* Cas SN_Assign *)
  - cbn.
    apply SNr_Assign.

  (* Cas SN_Seq *)
  - cbn.
    eapply SNr_Seq.
    + apply hrec_sn1.
    + apply hrec_sn2.

  (* Cas SN_If_true *)
  - cbn.
    apply SNr_If_true.
    + apply e.
    + apply hrec_sn.

  (* Cas SN_If_false *)
  - cbn.
    apply SNr_If_false.
    + apply e.
    + apply hrec_sn.

  (* Cas SN_While_false *)
  - cbn.
    apply SNr_If_false.
    + apply e.
    + apply SNr_Skip.

  (* Cas SN_While_true *)
  - cbn.
    apply SNr_If_true.
    + apply e.
    + cbn in hrec_sn2.
      destruct (evalB cond s1) eqn:E.

      (* La condition est encore vraie *)
      * eapply SNr_Repeat_false.
        -- apply hrec_sn1.
        -- cbn. rewrite E. reflexivity.
        -- inversion hrec_sn2; subst.
           ++ assumption.
           ++ rewrite E in *. discriminate.

      (* La condition est devenue fausse *)
      * assert (H : s1 = s').
        {
          inversion hrec_sn2; subst.
          - rewrite E in *. discriminate.
          - inversion H5.
            reflexivity.
        }
        subst s'.
        apply SNr_Repeat_true.
        -- apply hrec_sn1.
        -- cbn. rewrite E. reflexivity.
Qed.
