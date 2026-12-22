import RandicTransfer
import Mathlib.LinearAlgebra.Matrix.PosDef
noncomputable section
namespace Randic
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}

def rootOp (h : A.IsHermitian) :=
  basisM h * diagonal (fun i => Real.sqrt (h.eigenvalues i)) * star (basisM h)

theorem root_trace (h : A.IsHermitian) :
    (rootOp h).trace = ∑ i, Real.sqrt (h.eigenvalues i) := by
  rw [rootOp,Matrix.trace_mul_comm,← Matrix.mul_assoc,basis_left,one_mul,Matrix.trace_diagonal]

theorem square_transfer (h : A.IsHermitian) (k : B.IsHermitian)
    (P : Matrix ι κ ℝ) (hp : A * (A * P) = P * B) :
    shifted h 0 * P = P * rootOp k := by
  let W := star (basisM h) * P * basisM k
  have e : diagonal h.eigenvalues * (diagonal h.eigenvalues * W) = W * diagonal k.eigenvalues := by
    have aux (N : Matrix ι κ ℝ) :
        diagonal h.eigenvalues * (star (basisM h) * N * basisM k) =
          star (basisM h) * (A * N) * basisM k := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← basis_eq,Matrix.mul_assoc _ A]
    unfold W
    rw [aux,aux,hp,Matrix.mul_assoc _ _ (basisM k),Matrix.mul_assoc P B,eq_basis]
    simp only [Matrix.mul_assoc]
  have d : diagonal (fun i => |h.eigenvalues i| - 0) * W =
      W * diagonal (fun i => Real.sqrt (k.eigenvalues i)) := by
    ext i j
    have v := congrArg (fun M : Matrix ι κ ℝ => M i j) e
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,sub_zero] at v ⊢
    by_cases hz : W i j = 0
    · simp [hz]
    · rw [← mul_assoc,mul_comm (W i j)] at v
      rw [← mul_right_cancel₀ hz v,Real.sqrt_mul_self_eq_abs,mul_comm]
  have t := congrArg (fun M => basisM h * M * star (basisM k)) d
  dsimp only [W] at t
  simp only [Matrix.mul_assoc,basis_right,Matrix.mul_one] at t
  rw [← Matrix.mul_assoc (basisM h) (star (basisM h)), basis_right,Matrix.one_mul] at t
  simpa only [shifted,rootOp,Matrix.mul_assoc] using t

def bip (C : Matrix ι κ ℝ) := fromBlocks 0 C Cᴴ 0
omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem bip_symm (C : Matrix ι κ ℝ) : (bip C).IsHermitian :=
  isHermitian_zero.fromBlocks rfl isHermitian_zero

theorem bip_mass (C : Matrix ι κ ℝ) (h : (C*Cᴴ).IsHermitian) (k : (Cᴴ*C).IsHermitian) :
    mass (bip_symm C) = (rootOp h).trace + (rootOp k).trace := by
  let P : Matrix (ι ⊕ κ) ι ℝ := Matrix.of fun i j => if i = Sum.inl j then 1 else 0
  let Q : Matrix (ι ⊕ κ) κ ℝ := Matrix.of fun i j => if i = Sum.inr j then 1 else 0
  have sq : bip C * bip C = fromBlocks (C*Cᴴ) 0 0 (Cᴴ*C) := by
    simp [bip,fromBlocks_multiply]
  have pl : bip C * (bip C * P) = P * (C*Cᴴ) := by
    rw [← Matrix.mul_assoc,sq]
    ext (i|i) j <;> simp [P,Matrix.mul_apply,Fintype.sum_sum_type]
  have qr : bip C * (bip C * Q) = Q * (Cᴴ*C) := by
    rw [← Matrix.mul_assoc,sq]
    ext (i|i) j <;> simp [Q,Matrix.mul_apply,Fintype.sum_sum_type]
  have dl (i : ι) : shifted (bip_symm C) 0 (.inl i) (.inl i) = rootOp h i i := by
    have v := congrArg (fun M : Matrix (ι ⊕ κ) ι ℝ => M (.inl i) i)
      (square_transfer (bip_symm C) h P pl)
    simpa [P,Matrix.mul_apply] using v
  have dr (i : κ) : shifted (bip_symm C) 0 (.inr i) (.inr i) = rootOp k i i := by
    have v := congrArg (fun M : Matrix (ι ⊕ κ) κ ℝ => M (.inr i) i)
      (square_transfer (bip_symm C) k Q qr)
    simpa [Q,Matrix.mul_apply] using v
  have t := trace_shifted (bip_symm C) 0
  rw [mul_zero,sub_zero] at t
  rw [← t]
  simp [Matrix.trace,Matrix.diag,Fintype.sum_sum_type,dl,dr]
#print axioms bip_mass
end Randic

