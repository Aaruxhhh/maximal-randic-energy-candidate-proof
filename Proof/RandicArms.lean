import RandicBlock
import RandicFibers

open Matrix
noncomputable section
namespace Randic
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

def pairs (κ : Type) [DecidableEq κ] (r : ℝ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
  fromBlocks 0 (r • 1) (r • 1) 0

def twice (T : Matrix κ ν ℝ) := fromBlocks T 0 0 T
def wide (C : Matrix ι κ ℝ) : Matrix ι (κ ⊕ κ) ℝ :=
  Matrix.of fun i => Sum.elim (C i) (fun _ => 0)

omit [Fintype κ] in
theorem pairs_symm (κ : Type) [DecidableEq κ] (r : ℝ) : (pairs κ r).IsHermitian := by
  unfold Matrix.IsHermitian pairs
  simp [fromBlocks_conjTranspose,fromBlocks_transpose]

theorem pairs_sq (κ : Type) [DecidableEq κ] [Fintype κ] (r : ℝ) :
    pairs κ r * pairs κ r = r^2 • (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) := by
  rw [← fromBlocks_one]
  simp only [pairs,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,
    zero_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,sq,fromBlocks_smul,smul_zero]

theorem pairs_twice (r : ℝ) (T : Matrix κ ν ℝ) :
    pairs κ r * twice T = twice T * pairs ν r := by
  simp only [pairs,twice,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,
    zero_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_zero]

omit [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] in
theorem wide_twice (C : Matrix ι κ ℝ) (T : Matrix κ ν ℝ) :
    wide C * twice T = wide (C*T) := by
  ext i (j|j) <;> simp [wide,twice,Matrix.mul_apply,Fintype.sum_sum_type]

def armed (K : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (r : ℝ) :=
  joined K (wide C) (pairs κ r)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem armed_symm {K : Matrix ι ι ℝ} (h : K.IsHermitian) (C : Matrix ι κ ℝ) (r : ℝ) :
    (armed K C r).IsHermitian := joined_symm h _ (pairs_symm _ _)

theorem compress_arms {K : Matrix ι ι ℝ} (h : K.IsHermitian)
    (W : Matrix ι ν ℝ) (f : κ → ν) {r : ℝ} (hr : 0 ≤ r) :
    mass (armed_symm h (expand W f) r) - (Fintype.card (ι ⊕ κ ⊕ κ):ℝ)*r =
    mass (armed_symm h (collectCols W f) r) - (Fintype.card (ι ⊕ ν ⊕ ν):ℝ)*r := by
  apply joined_mass _ _ _ _ _ (twice (average f)) hr h (pairs_symm κ r) (pairs_symm ν r)
    (pairs_sq κ r) (pairs_sq ν r) _ _ (pairs_twice r _)
  · rw [wide_twice,average_right]
  · rw [show (twice (average f))ᴴ = twice (average f)ᴴ by
          simp [twice,fromBlocks_conjTranspose,fromBlocks_transpose],wide_twice,average_left]

theorem compress_leaves {K : Matrix ι ι ℝ} (h : K.IsHermitian)
    (W : Matrix ι ν ℝ) (f : κ → ν) :
    mass (joined_symm h (expand W f) (isHermitian_zero : (0 : Matrix κ κ ℝ).IsHermitian)) =
    mass (joined_symm h (collectCols W f) (isHermitian_zero : (0 : Matrix ν ν ℝ).IsHermitian)) := by
  simpa using joined_mass K _ _ _ _ (average f) (le_refl (0:ℝ)) h
    isHermitian_zero isHermitian_zero (by simp) (by simp)
    (average_right W f) (average_left W f) (by simp)
#print axioms compress_arms
#print axioms compress_leaves
end Randic

