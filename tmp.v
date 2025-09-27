Require Import List.

Require Import Arith.

Import ListNotations.

Require Import Lia.

Require Import Arith.EqNat.

Require Import Ascii.

Lemma combine_compose : forall {A : Type} {B : Type} (x : list A) (y : list B) (a : list A) (b : list B), 
List.length x = List.length y -> 
List.length a = List.length b -> 
(combine x y) ++ (combine a b) = combine (x ++ a) (y ++ b). Proof.
  intros A B x y a b Hxy Hab.
  generalize dependent y.
  induction x as [| hx tx IH].
  - (* x = nil *)
    intros y Hxy_nil.
    simpl in Hxy_nil. (* Hxy_nil becomes 0 = length y *)
    assert (y_is_nil : y = nil). {
      symmetry in Hxy_nil. (* Hxy_nil becomes length y = 0 *)
      apply List.length_zero_iff_nil.
      exact Hxy_nil.
    }
    rewrite y_is_nil.
    simpl.
    reflexivity.
  - (* x = hx :: tx *)
    intros y Hxy_cons.
    destruct y as [| hy ty].
    + (* y = nil. This contradicts length (hx :: tx) = length nil *)
      simpl in Hxy_cons. (* S (length tx) = 0 *)
      discriminate Hxy_cons.
    + (* y = hy :: ty *)
      simpl.
      f_equal.
      apply (IH ty). (* Apply IH with ty *)
      * (* Proof for length tx = length ty *)
        injection Hxy_cons as Hlen_eq.
        exact Hlen_eq.
Qed.