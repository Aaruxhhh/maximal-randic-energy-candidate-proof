import RandicModel
import RandicValues
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace Randic.Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
  (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

local notation "V" => site H l a
variable [DecidableEq J] [DecidableEq L]
theorem rows_log (hd : ∀ i, 0 < (V i).d) (x : ℝ) :
    (rows H l a x).det ≠ 0 ∧
    log (Complex.normSq (rows H l a x).det) + 2*Fintype.card J*log (1+x^2) =
    (∑ i, log ((V i).d^2)) + log (Complex.normSq (shift (S H l a) x).det) := by
  have e := rows_det H l a hd x
  have hp (i : C) : (↑((V i).d):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i).ne'
  have hs := shift_nonzero (symmS H l a) x
  have hr : (rows H l a x).det ≠ 0 := by
    intro h
    rw [h,zero_mul] at e
    exact (mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => hp i)) hs) e.symm
  refine ⟨hr,?_⟩
  have v := congrArg (fun y => log (Complex.normSq y)) e
  have p : ∀ i, (V i).d ^ 2 ≠ 0 := fun i => pow_ne_zero _ (hd i).ne'
  change log (Complex.normSq (_ * _)) = log (Complex.normSq (_ * _)) at v
  rw [map_mul,map_mul,map_pow,map_prod,
    show 1+(x:ℂ)^2 = ↑(1+x^2:ℝ) by push_cast; rfl] at v
  simp only [Complex.normSq_ofReal,← sq] at v
  rw [Real.log_mul (mt Complex.normSq_eq_zero.mp hr) (by positivity),
      Real.log_mul (prod_ne_zero_iff.mpr (fun i _ => p i)) (mt Complex.normSq_eq_zero.mp hs),
      Real.log_prod _ _ (fun i _ => p i),Real.log_pow,Real.log_pow] at v
  push_cast at v
  linarith

theorem point [LinearOrder C] (hd : ∀ i, 0 < (V i).d)
    (p : C → C) (kids : Finset C) (ord : ∀ i ∈ kids, p i < i)
    (ok : admissible H l a p kids) (x : ℝ) (hx : 0 < x) :
    integr (S H l a) x + (∑ i ∈ kids, gain (wgt H l a p i) x) +
      (2*Fintype.card C)*kernel 1 x ≤
    (∑ i, integr (V i).W x) + (2*Fintype.card J)*kernel 1 x := by
  obtain ⟨hr,e⟩ := rows_log H l a hd x
  have h := rows_bound H l a hd p kids ord ok x hr
  have t := sum_congr (s₁:=univ) rfl (fun i _ => (V i).log_q (hd i) x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at t
  rw [← Finset.mul_sum] at h
  simp only [integr,kernel,one_mul,← Finset.sum_div,← mul_div_assoc]
  rw [← add_div _ _ (x^2)]
  field_simp
  apply div_le_div_of_nonneg_right _ (sq_nonneg x)
  linarith
end Randic.Global


