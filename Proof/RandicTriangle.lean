import RandicResolved
noncomputable section
namespace Randic
open Matrix Finset
open scoped Classical
def triMat : Mat3 := !![0,1/2,1/2;1/2,0,1/2;1/2,1/2,0]

theorem triSymm : triMat.IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem tri_energy : mass triSymm = 2 := by
  have e : (2:ℝ) • (triMat * triMat) = triMat + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Matrix.one_apply,Three,Fin.sum_univ_succ,triMat]
  let U := basisM triSymm
  let L := diagonal triSymm.eigenvalues
  have hl : triMat * U = U * L := eq_basis triSymm
  have hU : star U * U = 1 := basis_left _
  have hV : U * star U = 1 := basis_right _
  have d : star U * triMat * U = L := by rw [Matrix.mul_assoc,hl,← Matrix.mul_assoc,hU,one_mul]
  have sq : star U * (triMat*triMat) * U = L * L := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,hl,← Matrix.mul_assoc triMat,hl,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hU,one_mul]
  have s := congrArg (fun M => star U * M * U) e
  dsimp only at s
  rw [Matrix.mul_smul,Matrix.smul_mul,sq,Matrix.mul_add,Matrix.add_mul,mul_one,d,hU] at s
  have abs_eq (i : Three) : |triSymm.eigenvalues i| = (triSymm.eigenvalues i + 2)/3 := by
    have a := congrArg (fun M : Mat3 => M i i) s
    simp only [Matrix.smul_apply,smul_eq_mul,L,Matrix.diagonal_mul,Matrix.add_apply,
      Matrix.diagonal_apply_eq,Matrix.one_apply_eq] at a
    have b : (triSymm.eigenvalues i - 1)*(2*triSymm.eigenvalues i + 1) = 0 := by linarith
    rcases mul_eq_zero.mp b with h|h
    · rw [sub_eq_zero.mp h];norm_num
    · rw [show triSymm.eigenvalues i = -1/2 by linarith];norm_num
  have ht := congrArg Matrix.trace d
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hV,one_mul] at ht
  have hz : triMat.trace = 0 := by simp [Matrix.trace,Matrix.diag,Three,triMat,Fin.sum_univ_succ]
  unfold L at ht
  rw [hz,Matrix.trace_diagonal] at ht
  simp only [mass,abs_eq,← sum_div,sum_add_distrib,← ht,sum_const,card_univ,nsmul_eq_mul]
  norm_num [Three]

theorem triangle_top : energy (⊤ : SimpleGraph Three) = 2 := by
  rw [← tri_energy]
  apply mass_equiv _ _ (Equiv.refl _)
  have d (i : Three) : (⊤ : SimpleGraph Three).degree i = 2 := by
    rw [count_adj]
    fin_cases i <;> simp [Three,Fin.sum_univ_succ]
  intro i j
  simp only [matrixR,Matrix.of_apply,d, Equiv.refl_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [triMat]
  all_goals rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num),one_div]
#print axioms triangle_top
end Randic

