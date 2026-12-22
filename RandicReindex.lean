import RandicTransfer
open Matrix
noncomputable section
namespace Randic
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}

theorem mass_equiv (h : A.IsHermitian) (k : B.IsHermitian) (e : ι ≃ κ)
    (he : ∀ i j, A i j = B (e i) (e j)) : mass h = mass k := by
  let P : Matrix ι κ ℝ := Matrix.of fun i j => if e i = j then 1 else 0
  let Q : Matrix κ ι ℝ := Matrix.of fun i j => if i = e j then 1 else 0
  have hp : A * P = P * B := by
    ext i j
    simp only [P,Matrix.mul_apply,of_apply,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul]
    rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
    simp [he,Equiv.apply_eq_iff_eq_symm_apply]
  simpa using mass_transfer h k (le_refl (0:ℝ)) P Q hp (by
    have hq : P*Q = 1 := by
      ext i j
      simp [P,Q,Matrix.mul_apply,Matrix.one_apply]
    rw [hq]; simp) (by
    have hq : Q*P = 1 := by
      ext i j
      simp [P,Q,Matrix.mul_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq_symm_apply]
    rw [hq]; simp)

theorem energy_equiv (G : SimpleGraph ι) [DecidableRel G.Adj]
    (H : SimpleGraph κ) [DecidableRel H.Adj] (e : G ≃g H) : energy G = energy H := by
  apply mass_equiv (hermitianR G) (hermitianR H) e.toEquiv
  intro i j
  have hd (v : ι) : G.degree v = H.degree (e v) := by
    rw [← G.card_neighborSet_eq_degree,← H.card_neighborSet_eq_degree]
    exact Fintype.card_congr (e.toEquiv.subtypeEquiv (fun _ => e.map_rel_iff.symm))
  simp [matrixR,e.map_rel_iff,hd]

theorem mass_of_cube (h : A.IsHermitian) (hc : A * (A * A) = A) :
    mass h = (A*A).trace := by
  let U := basisM h
  let L := diagonal h.eigenvalues
  have hl : A * U = U * L := eq_basis h
  have hU : star U * U = 1 := basis_left h
  have hV : U * star U = 1 := basis_right h
  have e := congrArg (fun M => star U * (M * U)) hc
  dsimp only at e
  rw [Matrix.mul_assoc A,Matrix.mul_assoc A,hl,← Matrix.mul_assoc A U,hl,
    Matrix.mul_assoc U,← Matrix.mul_assoc A U,hl,← Matrix.mul_assoc (star U),
    ← Matrix.mul_assoc (star U),hU,one_mul] at e
  have he : ∀ i, |h.eigenvalues i| = h.eigenvalues i * h.eigenvalues i := by
    intro i
    have a := congrArg (fun M : Matrix ι ι ℝ => M i i) e
    simp only [L,Matrix.diagonal_mul,Matrix.diagonal_apply_eq] at a
    by_cases hz : h.eigenvalues i = 0
    · simp [hz]
    have ho : h.eigenvalues i * h.eigenvalues i = 1 := mul_left_cancel₀ hz (by simpa using a)
    rw [ho]
    have ht := congrArg Real.sqrt ho
    rwa [Real.sqrt_mul_self_eq_abs,Real.sqrt_one] at ht
  have d : star U * (A*A) * U = L * L := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,hl,← Matrix.mul_assoc A,hl,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hU,one_mul]
  have dt := congrArg Matrix.trace d
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hV,one_mul] at dt
  rw [dt]
  simp [L,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,mass,he]
end Randic


