import RandicOrnament
import RandicSunDegrees
import RandicFibers
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace Randic.Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
  (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

open Pendant
variable [DecidableEq L] [DecidableEq J]
local notation "G" => ornament H l a
theorem ite_same (q : Prop) (d e : Decidable q) :
    @ite Nat q d 1 0 = @ite Nat q e 1 0 := by rw [Subsingleton.elim d e]

omit [Fintype C] [DecidableEq L] in
theorem copies_ind (f : L → C) (i : C) :
    (∑ j, if i = f j then 1 else 0) = copies f i := by
  simp only [show ∀ j, i = f j ↔ f j = i from fun _ => eq_comm,sum_boole,Nat.cast_id,copies]

omit [DecidableEq L] [DecidableEq J] in
theorem degree_c (i : C) :
    (G).degree (.inl (.inl i)) = H.degree i + copies l i + copies a i := by
  rw [← copies_ind,← copies_ind]
  simp only [count_adj,Pieces,Fintype.sum_sum_type,ornament,edges,if_false,sum_const_zero,add_zero]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_
  all_goals exact sum_congr rfl fun _ _ => ite_same _ _ _

omit [DecidableEq L] [DecidableEq J] [DecidableRel H.Adj] in
theorem degree_l (j : L) : (G).degree (.inl (.inr j)) = 1 := by
  simp only [count_adj,Pieces,Fintype.sum_sum_type,ornament,edges,if_false,sum_const_zero,add_zero]
  have e : (∑ i : C, if i = l j then 1 else 0) = (1:Nat) := by simp
  exact (sum_congr rfl fun _ _ => ite_same _ _ _).trans e

omit [DecidableEq L] [DecidableRel H.Adj] in
theorem degree_j (j : J) : (G).degree (.inr (.inl j)) = 2 := by
  simp only [count_adj,Pieces,Fintype.sum_sum_type,ornament,edges,if_false,sum_const_zero,add_zero,zero_add]
  have e : (∑ i : C, if i = a j then 1 else 0) = (1:Nat) := by simp
  have t : (∑ i : J, if j = i then 1 else 0) = (1:Nat) := by simp
  refine Eq.trans ?_ (congrArg₂ Nat.add e t)
  refine congrArg₂ Nat.add ?_ ?_
  all_goals exact sum_congr rfl fun _ _ => ite_same _ _ _

omit [DecidableEq C] [DecidableEq L] [DecidableRel H.Adj] in
theorem degree_e (j : J) : (G).degree (.inr (.inr j)) = 1 := by
  simp only [count_adj,Pieces,Fintype.sum_sum_type,ornament,edges,if_false,sum_const_zero,add_zero,zero_add]
  have t : (∑ i : J, if i = j then 1 else 0) = (1:Nat) := by simp
  exact (sum_congr rfl fun _ _ => ite_same _ _ _).trans t

omit [DecidableEq L] in
theorem total (f : L → C) : ∑ i, copies f i = Fintype.card L := by
  simp only [← copies_ind]
  rw [sum_comm]
  simp
end Randic.Global

