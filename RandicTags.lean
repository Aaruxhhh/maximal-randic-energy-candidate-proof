import RandicSpectral
import RandicLayout
noncomputable section
namespace Randic.Gram
open Finset Part

def side (x y : Option Nat) : ℝ := if x = y then -1 else 1

def tagMask (r : Nat → ℝ) (a b : Option Nat) : ℝ :=
  if a = b then 1 else (a.elim 1 r) * (b.elim 1 r)

theorem realize {ι : Type} [Fintype ι] (f : ι → Option Nat)
    (r : Nat → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) :
    ∃ cs : List (Cut ι), ∀ i j, mask cs i j = tagMask r (f i) (f j) := by
  let w := fun a : Option Nat => a.elim (1:ℝ) r
  have hw (a) : w a ∈ Set.Icc (0:ℝ) 1 := by
    cases a
    · exact ⟨zero_le_one,le_rfl⟩
    · exact hr _
  let C : Option Nat → Cut ι := fun a =>
    ⟨fun i => side (f i) a, fun i => by simp only [side]; split <;> norm_num,
      w a, (hw a).1,(hw a).2⟩
  let s := univ.image f
  refine ⟨s.toList.map C, fun i j => ?_⟩
  rw [mask,List.map_map,Finset.prod_map_toList]
  by_cases h : f i = f j
  · rw [tagMask,if_pos h]
    apply prod_eq_one
    intro a _
    simp only [Function.comp_apply,C,Cut.factor,side,h]
    split <;> ring
  · have aux (a) : (C a).factor i j =
        (if f i = a then w a else 1) * (if f j = a then w a else 1) := by
      simp only [C,Cut.factor,side]
      split_ifs with hi hj
      · exact (h (hi.trans hj.symm)).elim
      all_goals ring
    simp only [Function.comp_apply,aux,prod_mul_distrib]
    rw [prod_ite_eq_of_mem s _ w (mem_image_of_mem f (mem_univ i)),
      prod_ite_eq_of_mem s _ w (mem_image_of_mem f (mem_univ j)),tagMask,if_neg h]

def owner : Part → Option Nat
  | center i | joint i | tip i => some i
  | leaf _ => none
def arm : Part → Option Nat
  | joint i | tip i => some i
  | _ => none

def coeff (g : Shape) (x y : Nat → ℝ) : Part → Part → ℝ
  | center i,center j => if linked g i j then x i * x j else 0
  | center i,joint j | joint j,center i => if i = j then y i * Real.sqrt (1/2) else 0
  | center i,leaf j | leaf j,center i => if i = j then x i else 0
  | joint i,tip j | tip j,joint i => if i = j then Real.sqrt (1/2) else 0
  | _,_ => 0

theorem shrink (g : Shape) (x y X Y a b : Nat → ℝ)
    (hx : ∀ i, a i * X i = x i) (hy : ∀ i, b i * Y i = y i) (u v : Part) :
    coeff g x y u v = (tagMask a (owner u) (owner v) * tagMask b (arm u) (arm v)) *
      coeff g X Y u v := by
  cases u <;> cases v <;> simp [coeff,owner,arm,tagMask,Option.elim]
  all_goals
    split_ifs <;> try simp_all [linked, hx, hy]
  all_goals
    simp only [← hx,← hy]
    ring
#print axioms realize
end Randic.Gram

