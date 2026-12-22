import RandicBipartite
noncomputable section
namespace Randic
open Matrix Finset
abbrev Three := Fin 3
abbrev Mat3 := Matrix Three Three ℝ

theorem sqrt_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b = Real.sqrt (a+b+2*Real.sqrt (a*b)) := by
  rw [Real.sqrt_mul ha,← Real.sqrt_sq (show 0 ≤ Real.sqrt a + Real.sqrt b by positivity)]
  congr 1
  nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb]

theorem triple_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : (1-a)*((1-b)*(1-c)) = 0) :
    Real.sqrt a + (Real.sqrt b + Real.sqrt c) =
      1 + Real.sqrt (a+(b+c)-1 + 2*Real.sqrt (a*(b*c))) := by
  simp only [mul_eq_zero,sub_eq_zero] at he
  rcases he with rfl|rfl|rfl
  · simp [sqrt_pair hb hc]
  · rw [Real.sqrt_one,show a+(1+c)-1 = a+c by ring,one_mul,
      show Real.sqrt a + (1 + Real.sqrt c) = 1 + (Real.sqrt a + Real.sqrt c) by ring,
      sqrt_pair ha hc]
  · rw [Real.sqrt_one,show a+(b+1)-1 = a+b by ring,mul_one,
      show Real.sqrt a + (Real.sqrt b + 1) = 1 + (Real.sqrt a + Real.sqrt b) by ring,
      sqrt_pair ha hb]

theorem triple_trace {M : Mat3} (h : M.PosSemidef) (he : (1-M).det = 0) :
    (rootOp h.1).trace = 1 + Real.sqrt (M.trace - 1 + 2*Real.sqrt M.det) := by
  let U := basisM h.1
  have hu : star U * U = 1 := basis_left h.1
  have hv : U * star U = 1 := basis_right h.1
  have hd : star U * M * U = diagonal h.1.eigenvalues := by
    rw [show star U * M = _ from basis_eq h.1, Matrix.mul_assoc,hu,mul_one]
  have ht : M.trace = ∑ i, h.1.eigenvalues i := by
    rw [← Matrix.trace_diagonal,← hd,Matrix.trace_mul_comm,← Matrix.mul_assoc,hv,one_mul]
  have hz : ∏ i, (1-h.1.eigenvalues i) = 0 := by
    have eq : star U * (1-M) * U = diagonal (fun i => 1-h.1.eigenvalues i) := by
      rw [Matrix.mul_sub,Matrix.sub_mul,mul_one,hu,hd]
      ext i j
      by_cases hij : i = j <;> simp [hij,Matrix.one_apply,Matrix.diagonal_apply]
    rw [← Matrix.det_diagonal,← eq,Matrix.det_mul,Matrix.det_mul,he,mul_zero,zero_mul]
  rw [root_trace,ht,h.1.det_eq_prod_eigenvalues]
  simp only [Three,Fin.sum_univ_succ,Fin.prod_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,Finset.prod_empty,add_zero,mul_one,RCLike.ofReal_real_eq_id,id_eq] at hz ⊢
  exact triple_sum (h.eigenvalues_nonneg _) (h.eigenvalues_nonneg _) (h.eigenvalues_nonneg _) hz
end Randic
