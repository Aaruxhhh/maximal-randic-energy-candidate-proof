import RandicRows
import RandicOrnDegrees
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace Randic.Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
  (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

local notation "V" => site H l a

def incidence (f : L → C) (w : C → ℝ) : Matrix C L ℝ :=
  Matrix.of fun i j => if i = f j then w i else 0
omit [Fintype C] in
theorem inc_gram (f : L → C) (w : C → ℝ) (i j : C) :
    (incidence f w * (incidence f w)ᵀ) i j =
      if i = j then ↑(copies f i) * (w i)^2 else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i = j
  · subst j
    simp only [incidence,Matrix.of_apply,transpose_apply,ite_mul,mul_ite,
      zero_mul,mul_zero,ite_true,ite_self,← sq,← sum_filter,sum_const,nsmul_eq_mul]
    simp [copies,eq_comm]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [if_neg h]
  apply sum_eq_zero
  intro k _
  simp [incidence]
  exact fun e t => (h (t.trans e.symm)).elim

def K := Matrix.of fun i j => if H.Adj i j then
    √2 / (√((V i).d) * √((V j).d)) else 0
def Y := incidence l (fun i => √2 / √((V i).d))
def Z := incidence a (fun i => 1 / √((V i).d))
variable [DecidableEq J]
def S := spider (K H l a) (Y H l a) (Z H l a)
theorem symmS : (S H l a).IsHermitian := by
  apply spider_symm
  ext i j
  simp only [K,conjTranspose_apply,Matrix.of_apply,star_trivial]
  by_cases e : H.Adj i j
  · simp [e,e.symm,mul_comm]
  simp [e,show ¬ H.Adj j i from fun a => e a.symm]

omit [DecidableEq J] in
theorem ysq (i j : C) : (Y H l a * (Y H l a)ᵀ) i j =
    if i = j then (V i).b else 0 := by
  rw [Y,inc_gram,div_pow,Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (show 0 ≤ (V i).d by unfold Site.d; positivity)]
  unfold Site.b site
  split <;> ring

omit [DecidableEq J] in
theorem zsq (i j : C) : (Z H l a * (Z H l a)ᵀ) i j =
    if i = j then (V i).t else 0 := by
  rw [Z,inc_gram,div_pow,one_pow,
    Real.sq_sqrt (show 0 ≤ (V i).d by unfold Site.d; positivity)]
  unfold Site.t site
  split <;> ring

def root (i : C) : ℂ := ↑(√((V i).d))
omit [DecidableEq J] in
theorem root_sq (i : C) : root H l a i * root H l a i = ↑((V i).d) := by
  rw [root,← Complex.ofReal_mul,Real.mul_self_sqrt (by unfold Site.d; positivity)]

omit [DecidableEq J] in
theorem rows_eq (hd : ∀ i, 0 < (V i).d) (x : ℝ) :
    rows H l a x = diagonal (root H l a) *
      reduced (K H l a) (Y H l a) (Z H l a) x * diagonal (root H l a) := by
  ext i j
  rw [mul_diagonal,diagonal_mul,reduced,Matrix.of_apply,ysq,zsq,shift_apply]
  by_cases h : i = j
  · subst j
    simp [rows,K,Site.r,D]
    linear_combination (1 + (x:ℂ)^2/(1+(x:ℂ)^2)*↑((V i).t) + (x:ℂ)^2*↑((V i).b)) * -root_sq H l a i
  have hp (k : C) : root H l a k ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd k)).ne'
  by_cases aij : H.Adj i j
  · simp only [rows,K,Matrix.of_apply,if_neg h,if_pos aij,Complex.ofReal_zero,mul_zero,add_zero,zero_add,
      Complex.ofReal_div,Complex.ofReal_mul]
    change z x * ↑(√2:ℝ) = root H l a i * (z x * (↑(√2:ℝ) / (root H l a i * root H l a j))) * root H l a j
    field_simp [hp]
    ring
  simp [rows,K,h,aij]

variable [DecidableEq L]
theorem rows_det (hd : ∀ i, 0 < (V i).d) (x : ℝ) :
    (rows H l a x).det * (1+(x:ℂ)^2)^Fintype.card J =
    (∏ i, (↑((V i).d):ℂ)) * (shift (S H l a) x).det := by
  rw [rows_eq H l a hd,det_mul,det_mul,det_diagonal,S,spider_det,
    mul_right_comm _ _ (∏ i, root H l a i),← prod_mul_distrib]
  simp_rw [root_sq]
  ring
end Randic.Global

