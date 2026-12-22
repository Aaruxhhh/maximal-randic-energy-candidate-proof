import RandicBenchmark
import RandicComparison
import RandicAnalyticExtended

open scoped Classical
namespace Randic

theorem unbalanced_lt {p q u v : Nat}
    (hs : u+v = p+q) (hp : p ≤ q+1) (hq : q ≤ p+1)
    (hu : u > v+1 ∨ v > u+1) :
    energy (doubleSun u v) < energy (doubleSun p q) := by
  have h := RandicRefExtended.double_sun_balance_strictly_better (by omega : 2 ≤ p+q)
    hs hp hq hu (Real.sqrt_nonneg _) (Real.mul_self_sqrt
      (by positivity : (0:ℝ) ≤ 1 / ((p+1:ℝ)*(q+1:ℝ))))
    (Real.sqrt_nonneg _) (Real.mul_self_sqrt
      (by positivity : (0:ℝ) ≤ 1 / ((u+1:ℝ)*(v+1:ℝ))))
  have pos := RandicAnalytic.balanced_double_sun_pos hp hq (Real.sqrt_nonneg _)
    (Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 1 / ((p+1:ℝ)*(q+1:ℝ))))
  have d : duoTerm u v < duoTerm p q := by
    unfold duoTerm lastTerm
    push_cast
    simp only [div_eq_mul_inv,one_mul] at h pos ⊢
    apply (Real.sqrt_lt_sqrt_iff_of_pos _).mpr
    · linarith
    · linarith
  have a := double_energy u v
  have b := double_energy p q
  rw [show 2*u+2*v+2 = 2*p+2*q+2 by omega] at a
  linarith

def exchange (p q : Nat) : doubleSun p q ≃g doubleSun q p where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by rintro (i|i) (j|j) <;> simp [doubleSun,doubleAdj,and_comm]

theorem double_best {p q u v : Nat}
    (hs : u+v = p+q) (hp : p ≤ q+1) (hq : q ≤ p+1) :
    energy (doubleSun u v) ≤ energy (doubleSun p q) ∧
      (energy (doubleSun u v) = energy (doubleSun p q) →
        Nonempty (doubleSun u v ≃g doubleSun p q)) := by
  by_cases h : u > v+1 ∨ v > u+1
  · have hlt := unbalanced_lt hs hp hq h
    exact ⟨hlt.le,fun eq => (hlt.ne eq).elim⟩
  rcases (by omega : u = p ∧ v = q ∨ u = q ∧ v = p) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨le_rfl,fun _ => ⟨SimpleGraph.Iso.refl⟩⟩
  · exact ⟨(energy_equiv _ _ (exchange _ _)).le,fun _ => ⟨exchange _ _⟩⟩

namespace Gram
theorem odd_bound (B : Box) (hb : B ∈ starts) (p : Point) (hp : fits B.cells p)
    (k : Nat) (hn : order B.g p = 2*k+1) :
    reducedMass B.g p - dim B.g p*cArm < energy (sun k) - order B.g p*cArm := by
  have hs := starts_size
  simp only [List.all_eq_true,decide_eq_true_eq] at hs
  have hk : 0 < k := by
    have := hs B hb
    unfold order at hn
    omega
  rw [hn,sun_energy hk,← hn]
  exact comparison B hb p hp

theorem even_bound (B : Box) (hb : B ∈ starts) (p : Point) (hp : fits B.cells p)
    (k l : Nat) (hn : order B.g p = 2*k+2*l+2) (hk : k ≤ l+1) (hl : l ≤ k+1) :
    reducedMass B.g p - dim B.g p*cArm < energy (doubleSun k l) - order B.g p*cArm := by
  rw [hn,balanced_energy hk hl,← hn]
  exact comparison B hb p hp
end Gram

#print axioms double_best
#print axioms Gram.odd_bound
#print axioms Gram.even_bound
end Randic

