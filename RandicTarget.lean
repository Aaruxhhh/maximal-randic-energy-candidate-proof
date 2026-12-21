import RandicSpectral
import RandicAnalytic
open SimpleGraph
noncomputable section
namespace Randic

abbrev SunV (p : ℕ) := Option (Fin p × Bool)

-- none is the center. The false and true vertices are the elbow and tip.
def sunAdj {p : ℕ} : SunV p → SunV p → Prop
  | none, none => False
  | none, some (_,b) => b = false
  | some (_,b), none => b = false
  | some (i,b), some (j,c) => i = j ∧ b ≠ c

def sun (p : ℕ) : SimpleGraph (SunV p) where
  Adj := sunAdj
  symm := by
    rintro (_|⟨i,b⟩) (_|⟨j,c⟩) h <;> simp_all [sunAdj,eq_comm,ne_comm]
  loopless := by rintro (_|⟨i,b⟩) <;> simp [sunAdj]

def doubleAdj {p q : ℕ} : SunV p ⊕ SunV q → SunV p ⊕ SunV q → Prop
  | .inl u,.inl v => (sun p).Adj u v
  | .inr u,.inr v => (sun q).Adj u v
  | .inl u,.inr v => u = none ∧ v = none
  | .inr v,.inl u => u = none ∧ v = none

def doubleSun (p q : ℕ) : SimpleGraph (SunV p ⊕ SunV q) where
  Adj := doubleAdj
  symm := by
    rintro (a|a) (b|b) h
    · exact (sun p).symm h
    · exact h
    · exact h
    · exact (sun q).symm h
  loopless := by
    rintro (a|a)
    · exact (sun p).loopless a
    · exact (sun q).loopless a

theorem sun_order (p : ℕ) : Fintype.card (SunV p) = 2*p+1 := by
  simp [SunV, mul_comm]
theorem double_order (p q : ℕ) :
    Fintype.card (SunV p ⊕ SunV q) = 2*p+2*q+2 := by
  rw [Fintype.card_sum, sun_order, sun_order]
  omega

theorem balanced_exists (n : ℕ) (hn : 2 ≤ n) (he : n%2 = 0) :
    ∃ p q : ℕ, Fintype.card (SunV p ⊕ SunV q) = n ∧ p ≤ q+1 ∧ q ≤ p+1 := by
  refine ⟨(n-2)/4,(n-2)/2-(n-2)/4,?_⟩
  rw [double_order]
  omega

-- The requested theorem, stated explicitly as an open proposition.
-- No implication in this file takes it as a premise.
open scoped Classical in
def MaximalRandic : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    (∀ p, Fintype.card V = 2*p+1 →
      energy G ≤ energy (sun p) ∧
      (energy G = energy (sun p) →
        Nonempty (G ≃g sun p) ∨ (p = 1 ∧ G = ⊤))) ∧
    (∀ p q, Fintype.card V = 2*p+2*q+2 → p ≤ q+1 → q ≤ p+1 →
      energy G ≤ energy (doubleSun p q) ∧
      (energy G = energy (doubleSun p q) → Nonempty (G ≃g doubleSun p q)))

#print axioms balanced_exists
end Randic
