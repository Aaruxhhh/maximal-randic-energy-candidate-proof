import RandicTriple

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import RandicSun
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace Randic

def pathHalf (r x z y : ℝ) : Mat3 := !![r,0,0; x,z,0; 0,y,r]

theorem path_trace (r x z y : ℝ) :
    (pathHalf r x z y * (pathHalf r x z y)ᴴ).trace = 2*r^2 + x^2 + y^2 + z^2 := by
  simp [Matrix.trace,Matrix.diag,pathHalf,Matrix.mul_apply,Three,Fin.sum_univ_succ]
  ring

theorem path_det (r x z y : ℝ) :
    (pathHalf r x z y * (pathHalf r x z y)ᴴ).det = r^2 * r^2 * z^2 := by
  rw [Matrix.det_mul,Matrix.det_conjTranspose,star_trivial]
  simp [pathHalf,Matrix.det_fin_three]
  ring

theorem path_shift (r x z y : ℝ) :
    (1 - pathHalf r x z y * (pathHalf r x z y)ᴴ).det =
      (1-r^2-x^2)*(1-r^2-y^2)-z^2*(1-r^2)^2 := by
  simp only [Matrix.det_fin_three,Matrix.sub_apply,Matrix.mul_apply,Three,Fin.sum_univ_succ,
    Matrix.conjTranspose_apply,star_trivial]
  simp [Matrix.one_apply,pathHalf]
  ring

theorem bip_three (C : Mat3) (h : (1-C*Cᴴ).det = 0) :
    mass (bip_symm C) =
      2*(1 + Real.sqrt ((C*Cᴴ).trace - 1 + 2 * Real.sqrt (C*Cᴴ).det)) := by
  have h' : (1-Cᴴ*C).det = 0 := by
    have d := Matrix.det_one_add_mul_comm (-Cᴴ) C
    simpa only [Matrix.neg_mul,Matrix.mul_neg,← sub_eq_add_neg,h] using d
  rw [bip_mass C (posSemidef_self_mul_conjTranspose C).1
    (posSemidef_conjTranspose_mul_self C).1,triple_trace (posSemidef_self_mul_conjTranspose C) h,triple_trace (posSemidef_conjTranspose_mul_self C) h',
    Matrix.trace_mul_comm Cᴴ C,Matrix.det_mul,Matrix.det_mul]
  rw [mul_comm (Cᴴ.det),← two_mul]

theorem six_mass {x y z a b : ℝ} (hx : x^2 = (1-a)/2) (hy : y^2 = (1-b)/2)
    (hz : z^2 = a*b) :
    mass (bip_symm (pathHalf cArm x z y)) =
      2 + Real.sqrt (4 + 4 * Real.sqrt (a*b) - 2 * (a+b-2*a*b)) := by
  have hr : cArm^2 = 1/2 := by rw [sq,cArm_sq]
  rw [bip_three, path_trace,path_det,hr,hx,hy,hz]
  · rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2*(1/2)),
        show Real.sqrt ((1:ℝ)/2*(1/2)) = 1/2 by
          rw [Real.sqrt_mul_self (by norm_num)]]
    rw [mul_add,mul_one]
    congr 1
    rw [show ∀ t : ℝ, 2*Real.sqrt t = Real.sqrt (2^2 * t) from fun t => by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
    congr 1
    ring
  · rw [path_shift,hr,hx,hy,hz]
    ring
#print axioms six_mass
end Randic


