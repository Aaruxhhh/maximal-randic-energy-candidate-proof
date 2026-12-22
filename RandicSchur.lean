import RandicComplex
import RandicArms
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Matrix Finset
noncomputable section
namespace Randic.Global
variable {C J : Type} [Fintype C] [Fintype J] [DecidableEq C] [DecidableEq J]

theorem eliminate (A : Matrix C C ℂ) (B X : Matrix C J ℂ)
    (E : Matrix J C ℂ) (D : Matrix J J ℂ) (h : X*D = B) :
    (fromBlocks A B E D).det = D.det * (A-X*E).det := by
  have e : fromBlocks A B E D =
      fromBlocks 1 X 0 1 * fromBlocks (A-X*E) 0 E D := by
    simp [fromBlocks_multiply,h]
  rw [e,det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_one,det_one,one_mul,
      one_mul,mul_comm]

def z (x : ℝ) := Complex.I * (x:ℂ)
theorem z_sq (x : ℝ) : z x * z x = -((x:ℂ)^2) := by
  rw [z,mul_mul_mul_comm,Complex.I_mul_I,neg_one_mul,sq]

theorem shift_apply (A : Matrix C C ℝ) (x : ℝ) (i j : C) :
    shift A x i j = (if i = j then 1 else 0) + z x * (A i j : ℂ) := by
  rw [shift,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply];rfl

def pairShift (J : Type) [DecidableEq J] (x : ℝ) : Matrix (J ⊕ J) (J ⊕ J) ℂ :=
  fromBlocks 1 (z x • 1) (z x • 1) 1

theorem pair_det (x : ℝ) :
    (pairShift J x).det = (1+(x:ℂ)^2) ^ Fintype.card J := by
  rw [pairShift,det_fromBlocks_one₂₂,Matrix.smul_mul,Matrix.one_mul,smul_smul,z_sq,
      neg_smul,sub_neg_eq_add,show (1 : Matrix J J ℂ) + (x:ℂ)^2 • 1 = (1+(x:ℂ)^2) • (1 : Matrix J J ℂ) by rw [add_smul,one_smul],Matrix.det_smul,Matrix.det_one,mul_one]

def armOff (Z : Matrix C J ℝ) (x : ℝ) : Matrix C (J ⊕ J) ℂ :=
  Matrix.of fun i j => z x * (wide Z i j : ℂ)
def pivot (Z : Matrix C J ℝ) (x : ℝ) : Matrix C (J ⊕ J) ℂ :=
  Matrix.of fun i => Sum.elim
    (fun j => z x * (Z i j:ℂ) / (1+(x:ℂ)^2))
    (fun j => -(z x * (Z i j:ℂ) / (1+(x:ℂ)^2)) * z x)

theorem nz (x : ℝ) : 1+(x:ℂ)^2 ≠ 0 := by
  exact_mod_cast (show (1+x^2:ℝ) ≠ 0 by positivity)

omit [Fintype C] [DecidableEq C] in
theorem pivot_eq (Z : Matrix C J ℝ) (x : ℝ) :
    pivot Z x * pairShift J x = armOff Z x := by
  ext i (j|j) <;>
    simp [pivot,Matrix.mul_apply,pairShift,Fintype.sum_sum_type,Matrix.one_apply,
      mul_ite,armOff,wide]
  all_goals
    have e := z_sq x
    field_simp [nz x]
    linear_combination -(Z i j:ℂ) * z x * e

omit [Fintype C] [DecidableEq C] [DecidableEq J] in
theorem pivot_gram (Z : Matrix C J ℝ) (x : ℝ) (i k : C) :
    (pivot Z x * (armOff Z x)ᵀ) i k =
      -((x:ℂ)^2/(1+(x:ℂ)^2)) * ((Z * Zᵀ) i k : ℂ) := by
  simp [Matrix.mul_apply,pivot,armOff,wide,Fintype.sum_sum_type,Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination ((Z i j:ℂ) * (Z k j:ℂ) / (1+(x:ℂ)^2)) * z_sq x

theorem arms_det (K : Matrix C C ℝ) (Z : Matrix C J ℝ) (x : ℝ) :
    (shift (armed K Z 1) x).det =
      (1+(x:ℂ)^2)^Fintype.card J *
      (Matrix.of fun i k => shift K x i k +
        (x:ℂ)^2/(1+(x:ℂ)^2) * ((Z * Zᵀ) i k : ℂ)).det := by
  have eq : shift (armed K Z 1) x =
      fromBlocks (shift K x) (armOff Z x) (armOff Z x)ᵀ (pairShift J x) := by
    ext (i|i|i) (j|j|j) <;>
      simp [shift_apply,armed,joined,pairs,armOff,pairShift,Matrix.one_apply,apply_ite] <;> split_ifs <;> simp_all
  rw [eq, eliminate _ _ _ _ _ (pivot_eq Z x),pair_det]
  congr 2
  ext i k
  rw [Matrix.sub_apply,pivot_gram,neg_mul,sub_neg_eq_add,Matrix.of_apply]
end Randic.Global


