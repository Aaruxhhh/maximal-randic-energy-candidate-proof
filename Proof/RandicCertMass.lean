import RandicGram
import RandicWitness
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace Randic.Gram
open Matrix

def entry (r : Nat × Nat) := Real.sqrt ((r.1:ℝ)/r.2)
def envelope (B : Box) : Matrix (Fin B.dim) (Fin B.dim) ℝ :=
  Matrix.of fun i j => entry (ratio B i j)

theorem selfAdj (B : Box) : (envelope B).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [envelope,Matrix.of_apply,star_trivial,ratio,entry,mul_comm]

theorem unit_pos : (0:ℝ) < unitSq := by norm_num [unitSq,D]

theorem near_bound {r : Nat × Nat} {z : Int} (h : near r z = true) :
    |(unitSq:ℝ) * entry r - z| ≤ tol := by
  simp only [near,decide_eq_true_eq] at h
  have hb : (0:ℝ) < r.2 := by exact_mod_cast h.1
  have hu : (0:ℝ) ≤ z + (tol:ℝ) := by exact_mod_cast h.2.1
  have hq : (r.1:ℝ) * (unitSq:ℝ)^2 ≤ ((z:ℝ) + tol)^2 * r.2 := by
    exact_mod_cast h.2.2.1
  have he : (unitSq:ℝ) * entry r = Real.sqrt ((r.1:ℝ) * (unitSq:ℝ)^2 / r.2) := by
    rw [show (r.1:ℝ) * (unitSq:ℝ)^2 / r.2 = (unitSq:ℝ)^2 * (r.1/r.2:ℝ) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq unit_pos.le]
    rfl
  rw [he,abs_le]
  constructor
  · suffices (z:ℝ) - tol ≤ Real.sqrt ((r.1:ℝ) * (unitSq:ℝ)^2 / r.2) by linarith
    rcases h.2.2.2 with h0|h0
    · exact le_trans (by exact_mod_cast h0 : (z:ℝ) - tol ≤ 0) (Real.sqrt_nonneg _)
    · apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hb]
      exact_mod_cast h0
  · have hz := (Real.sqrt_le_iff).mpr ⟨hu,(div_le_iff₀ hb).mpr hq⟩
    linarith

def convertCol (n : Nat) (c : Col) : ℝ × (Fin n → ℝ) :=
  (sgn c, fun i => val c i)

theorem dot_exact (n : Nat) (cs : List Col) (i j : Fin n) :
    fit (cs.map (convertCol n)) i j = (dot cs i j : ℝ) := by
  simp [fit,dot,convertCol,Function.comp_def,Int.cast_sum]

theorem cost_exact (n : Nat) (cs : List Col) :
    cost (cs.map (convertCol n)) = (weight cs n : ℝ) := by
  simp [cost,weight,convertCol,Function.comp_def,Fin.sum_ofFn,Int.cast_sum]

theorem sound {B : Box} {cs : List Col} (ok : check B cs = true) :
    mass (selfAdj B) < limit B := by
  unfold check at ok
  cases ht : thresholds B with
  | none => simp [ht] at ok
  | some lu =>
    obtain ⟨l,u⟩ := lu
    simp only [ht,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    have signs : ∀ z ∈ cs.map (convertCol B.dim), |z.1| = 1 := by
      intro z hz
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
      simp [convertCol,sgn,apply_ite]
    have bound := approx_mass (selfAdj B) _ signs unitSq tol unit_pos (by
      intro i j
      rw [dot_exact]
      exact near_bound (ok.2 i (by simp) j (by simp)))
    rw [cost_exact,Fintype.card_fin] at bound
    have lt : ((weight cs B.dim:ℝ) + (B.dim:ℝ)^2 * tol) * t < (unitSq:ℝ) * l := by
      unfold t
      exact_mod_cast ok.1
    apply lt_of_mul_lt_mul_left _ unit_pos.le
    apply lt_of_mul_lt_mul_right _ tpos.le
    refine (mul_le_mul_of_nonneg_right bound tpos.le).trans_lt (lt.trans_le ?_)
    rw [mul_assoc, mul_comm (limit B)]
    exact mul_le_mul_of_nonneg_left (threshold_lower ht) unit_pos.le
#print axioms sound
end Randic.Gram
