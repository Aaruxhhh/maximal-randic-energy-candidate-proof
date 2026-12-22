import RandicCoverage
import RandicTags
import RandicRatios

noncomputable section
namespace Randic.Gram
open Part Matrix

theorem link_symm (g : Shape) (i j : Nat) : linked g i j = linked g j i := by
  simp [linked,ne_comm,Bool.or_comm, bne_comm]

theorem pair_entry (B : Box) (u v : Part) :
    entry (pairRatio B u v) = coeff B.g (topX B) (topY B) u v := by
  have h : entry (pairRatio B u v) = entry (directed B u v) * entry (directed B v u) := by
    simp only [pairRatio,entry,Nat.cast_mul, ← div_mul_div_comm,Real.sqrt_mul (by positivity :
      0 ≤ ((directed B u v).1:ℝ)/(directed B u v).2)]
  rw [h]
  cases u <;> cases v <;> simp only [directed, coeff]
  · rename_i i j
    rw [link_symm B.g j i]
    split <;> simp [topX,entry]
  all_goals
    clear h
    try split_ifs
  all_goals simp_all [entry,topX,topY,mul_comm]

theorem env_coeff (B : Box) (i j : Fin B.dim) :
    envelope B i j = coeff B.g (topX B) (topY B) (slot B i) (slot B j) :=
  pair_entry B _ _

def compressed (B : Box) (p : Point) : Matrix (Fin B.dim) (Fin B.dim) ℝ :=
  Matrix.of fun i j => coeff B.g (centerX B.g p) (armY B.g p) (slot B i) (slot B j)

theorem coeff_symm (g : Shape) (x y : Nat → ℝ) (u v : Part) :
    coeff g x y u v = coeff g x y v u := by
  cases u <;> cases v <;> simp only [coeff]
  rename_i i j
  rw [link_symm g j i, mul_comm]

theorem compressed_symm (B : Box) (p : Point) : (compressed B p).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [compressed, Matrix.of_apply,star_trivial]
  exact coeff_symm _ _ _ _ _

theorem compressed_le {B : Box} {p : Point} (hp : fits B.cells p)
    (reg : ∀ i < p.length, 0 < (B.g.neighbors i).length) :
    mass (compressed_symm B p) ≤ mass (selfAdj B) := by
  obtain ⟨a,ha,ea⟩ := factor_exists (centerX B.g p) (topX B)
    (fun _ => Real.sqrt_nonneg _) (fun i => (ratio_bounds hp reg i).1)
  obtain ⟨b,hb,eb⟩ := factor_exists (armY B.g p) (topY B)
    (fun _ => Real.sqrt_nonneg _) (fun i => (ratio_bounds hp reg i).2)
  obtain ⟨cs,hcs⟩ := realize (fun i : Fin B.dim => owner (slot B i)) a ha
  obtain ⟨ds,hds⟩ := realize (fun i : Fin B.dim => arm (slot B i)) b hb
  apply contracts _ _ (cs ++ ds)
  intro i j
  rw [show mask (cs ++ ds) i j = mask cs i j * mask ds i j by
    simp [mask], hcs, hds, env_coeff]
  exact shrink B.g _ _ _ _ a b ea eb _ _

theorem compressed_limit (B : Box) (hb : B ∈ starts) (p : Point) (hp : fits B.cells p) :
    ∃ C : Box, C.g = B.g ∧ fits C.cells p ∧ mass (compressed_symm C p) < limit C := by
  obtain ⟨C,hg,hf,hm⟩ := all_envelopes B hb p hp
  refine ⟨C,hg,hf,(compressed_le hf ?_).trans_lt hm⟩
  intro i hi
  rw [hg]
  have h := startsRegular
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact h B hb i (by rwa [(shape_info hp).1])
#print axioms compressed_le
#print axioms compressed_limit
end Randic.Gram

