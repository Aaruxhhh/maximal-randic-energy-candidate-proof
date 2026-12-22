import RandicTarget
open SimpleGraph Finset
noncomputable section
open scoped Classical
namespace Randic

theorem count_adj {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.degree i = ∑ j, if G.Adj i j then 1 else 0 := by
  unfold SimpleGraph.degree neighborFinset neighborSet
  rw [sum_boole,Set.toFinset_setOf,Nat.cast_id]

theorem sun_degrees (p : Nat) :
    (sun p).degree none = p ∧
    ∀ i : Fin p, (sun p).degree (some (i,false)) = 2 ∧
      (sun p).degree (some (i,true)) = 1 := by
  constructor
  · simp only [count_adj,SunV,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]; simp [sun,sunAdj]
  intro i
  simp only [count_adj,SunV,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]; simp [sun,sunAdj]

def sunLabel (p : Nat) : (Unit ⊕ Fin p ⊕ Fin p) ≃ SunV p where
  toFun := Sum.elim (fun _ => none) (Sum.elim (fun i => some (i,false)) (fun i => some (i,true)))
  invFun := fun v => match v with
    | none => .inl ()
    | some (i,false) => .inr (.inl i)
    | some (i,true) => .inr (.inr i)
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by rintro (_|⟨i,_|_⟩) <;> rfl

theorem double_degrees (p q : Nat) :
    (∀ a, (doubleSun p q).degree (.inl a) = (sun p).degree a + if a = none then 1 else 0) ∧
    (∀ b, (doubleSun p q).degree (.inr b) = (sun q).degree b + if b = none then 1 else 0) := by
  constructor
  · intro a
    simp only [count_adj,Fintype.sum_sum_type,doubleSun,doubleAdj]
    by_cases h : a = none <;> simp [h]
  · intro b
    simp only [count_adj,Fintype.sum_sum_type,doubleSun,doubleAdj]
    by_cases h : b = none <;> simp [h,add_comm]
end Randic

