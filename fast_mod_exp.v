Require Import ZArith.
Require Import Zpow_facts.
Require Import Lia.
Open Scope Z_scope.

(* The baseline, non-optimized mathematical specification *)
Definition spec_mod_exp (g a p : Z) : Z :=
  (g ^ a) mod p.
  
  
  (* Helper function acting on the binary representation of the exponent *)
Fixpoint sq_mul_loop (base acc : Z) (p : Z) (bits : positive) : Z :=
  match bits with
  | xH => (* xH represents the final bit '1' *)
      (acc * base) mod p
  | xO remaining_bits => (* xO represents a '0' bit *)
      let next_base := (base * base) mod p in
      sq_mul_loop next_base acc p remaining_bits
  | xI remaining_bits => (* xI represents a '1' bit *)
      let next_base := (base * base) mod p in
      let next_acc := (acc * base) mod p in
      sq_mul_loop next_base next_acc p remaining_bits
  end.

(* The main optimized function wrapper *)
Definition fast_mod_exp (g a p : Z) : Z :=
  match a with
  | Z0 => 1 mod p        (* g^0 = 1 *)
  | Zneg _ => 0          (* Cryptographic exponents are non-negative *)
  | Zpos bits => sq_mul_loop g 1 p bits
  end.
  
  
  
Lemma sq_mul_loop_correct : forall bits base acc p,
  1 < p ->
  0 <= base ->
  0 <= acc ->
  sq_mul_loop base acc p bits = (acc * (base ^ (Zpos bits))) mod p.  
  
Proof.
 induction bits; intros base acc p Hp Hbase Hacc.
  
  - (* Case 1: bits = xI bits (The current bit is 1) *)
    simpl.
    rewrite IHbits.
    + (* Prove that the algebraic manipulation matches *)
      rewrite Z.mul_mod_idemp_l.
      rewrite <- Z.mul_mod_idemp_r.
      rewrite <- Zpower_mod by lia.
      rewrite Z.mul_mod_idemp_r.
      rewrite <- Z.pow_2_r.
      rewrite <- Z.pow_mul_r by lia.
      rewrite <- Z.mul_assoc.
      
      cbn.
      reflexivity.
      repeat lia.
      
    
      repeat lia.
      repeat lia.
    + (* Side conditions for IH *)
      lia.
    + (* Side conditions for IH *)
      apply Z.mod_pos_bound; lia.
    +  
      apply Z.mod_pos_bound; lia.
    
  - (* Case 2: bits = xO bits (The current bit is 0) *)
    simpl.
    rewrite IHbits.
    + (* Prove that the algebraic manipulation matches *)
      rewrite Z.mul_mod.
      rewrite <- Zpower_mod by lia.
      rewrite Z.mul_mod_idemp_r.
      rewrite <- Z.pow_2_r.
      rewrite <- Z.pow_mul_r by lia.
      rewrite Z.mul_mod_idemp_l.
      cbn.
      reflexivity.
      repeat lia.
      repeat lia.
      repeat lia.
    + lia.
    + apply Z.mod_pos_bound; lia.
    + lia.

  - (* Case 3: bits = xH (Base case: bits = 1) *)
    simpl.
    cbn.
    rewrite Z.mul_1_r.
    reflexivity.
Qed.

  
  
  
Theorem fast_mod_exp_correct : forall g a p,
  0 <= g ->
  0 <= a ->
  1 < p ->
  fast_mod_exp g a p = spec_mod_exp g a p.
  
Proof.

intros g a p Hg Ha Hp.
  
  (* Step 1: Unfold the specification to reveal the mathematical goal *)
  unfold spec_mod_exp.
  
  (* Step 2: Unfold your square-and-multiply algorithm wrapper *)
  unfold fast_mod_exp.
  
  (* Now destruct the exponent to handle the loop initiation *)
  destruct a.
  
  - (* Case 1: a = Z0 *)
    simpl.
    reflexivity.

  - (* Case 2: a = Zpos p0 *)
    rewrite sq_mul_loop_correct; try lia.
    + rewrite Z.mul_1_l.
      reflexivity.

  - (* Case 3: a = Zneg p0 *)
    lia.
Qed.
