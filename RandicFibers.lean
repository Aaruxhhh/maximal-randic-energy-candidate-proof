import RandicSpectral
noncomputable section
namespace Randic
open Matrix Finset
variable {ι κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν]

def copies (f : κ → ν) (j : ν) := (univ.filter fun a => f a = j).card
def average (f : κ → ν) : Matrix κ ν ℝ :=
  Matrix.of fun a j => if f a = j then (Real.sqrt (copies f j))⁻¹ else 0
def expand (W : Matrix ι ν ℝ) (f : κ → ν) : Matrix ι κ ℝ :=
  Matrix.of fun i a => W i (f a)
def collectCols (W : Matrix ι ν ℝ) (f : κ → ν) : Matrix ι ν ℝ :=
  Matrix.of fun i j => W i j * Real.sqrt (copies f j)

omit [Fintype ν] in
theorem average_right (W : Matrix ι ν ℝ) (f : κ → ν) :
    expand W f * average f = collectCols W f := by
  ext i j
  simp only [Matrix.mul_apply,expand,average,collectCols,of_apply,mul_ite,mul_zero,← sum_filter]
  have he : (∑ a ∈ univ.filter (fun a => f a = j), W i (f a) * (Real.sqrt (copies f j))⁻¹) =
      (copies f j:ℝ) * (W i j * (Real.sqrt (copies f j))⁻¹) := by
    trans ∑ _a ∈ univ.filter (fun a => f a = j), W i j * (Real.sqrt (copies f j))⁻¹
    · refine sum_congr rfl fun a ha => ?_
      rw [(mem_filter.mp ha).2]
    · rw [sum_const,nsmul_eq_mul]; rfl
  rw [he]
  by_cases h : copies f j = 0
  · simp [h]
  have hp : 0 < Real.sqrt (copies f j) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero h)
  rw [← mul_assoc,← div_eq_mul_inv,div_eq_iff hp.ne',mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg _),mul_comm]

theorem average_left (W : Matrix ι ν ℝ) (f : κ → ν) :
    collectCols W f * (average f)ᴴ = expand W f := by
  ext i a
  have ht : 0 < copies f (f a) := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hp : 0 < Real.sqrt (copies f (f a)) := Real.sqrt_pos.2 (by exact_mod_cast ht)
  simp only [Matrix.mul_apply,collectCols,expand,Matrix.conjTranspose_apply,average,
    of_apply,star_trivial,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  rw [mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
#print axioms average_left
#print axioms average_right
end Randic
