import RandicBounds
import RandicSpectral

noncomputable section
namespace Randic

def above (ys : List ℝ) (x : Int) := (ys.filter (fun y => (x:ℝ) < y)).length

theorem head_rank {y : ℝ} {ys : List ℝ} (desc : ∀ z ∈ ys, z ≤ y) (x : Int) :
    (0 < above (y::ys) x ↔ (x:ℝ) < y) ∧
    above (y::ys) x - 1 = above ys x := by
  unfold above
  by_cases hx : (x:ℝ) < y
  · simp [hx]
  · have f : (ys.filter (fun z => (x:ℝ) < z)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro z hz
      simp only [decide_eq_true_eq]
      exact not_lt_of_ge ((desc z hz).trans (le_of_not_gt hx))
    simp [hx,f]

def rangeTest (poly : Array Int) (off : Nat) (xs : List Int) : Bool :=
  (xs.zipIdx off).all fun (x,j) => variations poly x > j && variations poly (x+1) ≤ j

-- Sorting and counts alone locate all the real numbers, with ties allowed.
theorem locate {poly : Array Int} {off : Nat} {xs : List Int} {ys : List ℝ}
    (len : xs.length = ys.length) (desc : ys.Pairwise (· ≥ ·))
    (counts : ∀ x, variations poly x - off = above ys x)
    (test : rangeTest poly off xs = true) : enclosed xs ys := by
  induction xs generalizing ys off with
  | nil =>
    cases ys
    · trivial
    · simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨hd,hs⟩ := List.pairwise_cons.mp desc
      simp only [rangeTest,List.zipIdx_cons,List.all_cons,Bool.and_eq_true,
        decide_eq_true_eq] at test
      have lo := counts x
      have hi := counts (x+1)
      refine ⟨⟨(head_rank hd x).1.mp ?_, le_of_not_gt ?_⟩,
        ih (off := off+1) (by simpa using len) hs ?_ test.2⟩
      · omega
      · intro e
        have k := (head_rank hd (x+1)).1.mpr e
        omega
      · intro z
        rw [← (head_rank hd z).2, ← counts, Nat.sub_sub]

-- The outstanding polynomial obligation is explicit. No theorem here
-- identifies the array computed by Newton recursion with a matrix spectrum.
def CountLaw (B : Box) (ys : List ℝ) : Prop :=
  ∀ p, polynomial B = some p → ∀ x, variations p x = above ys x

theorem numerical_limit {B : Box} (hB : Passed B) (ys : List ℝ)
    (len : ys.length = B.dim) (desc : ys.Pairwise (· ≥ ·)) (law : CountLaw B ys) :
    (ys.map abs).sum < t * limit B := by
  obtain ⟨xs,ok,le⟩ := passed_limit hB
  unfold checkNumeric at ok
  cases hp : polynomial B with
  | none => simp [hp] at ok
  | some p =>
    simp only [hp,Bool.and_eq_true,beq_iff_eq] at ok
    exact le ys (locate (poly := p) (off := 0) (ok.1.trans len.symm) desc
      (fun x => by simpa using law p hp x) ok.2)

open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- This interface requires actual scaled eigenvalues, with multiplicities.
def spectrumList {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (ys : List ℝ) : Prop :=
  ys.Pairwise (· ≥ ·) ∧
    ys.Perm (Finset.univ.toList.map (fun i => t * hA.eigenvalues i))

theorem scaled_mass {A : Matrix ι ι ℝ} {hA : A.IsHermitian} {ys : List ℝ}
    (spec : spectrumList hA ys) : (ys.map abs).sum = t * mass hA := by
  rw [(spec.2.map abs).sum_eq, List.map_map, Finset.sum_map_toList]
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,abs_mul,abs_of_pos tpos]

theorem matrix_limit {B : Box} (hB : Passed B)
    {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (size : Fintype.card ι = B.dim)
    (cs : List (Cut ι)) (eq : ∀ i j, X i j = mask cs i j * Y i j)
    (ys : List ℝ) (spec : spectrumList hY ys) (law : CountLaw B ys) :
    mass hX < limit B := by
  have len : ys.length = B.dim := by simpa [size] using spec.2.length_eq
  have h := numerical_limit hB ys len spec.1 law
  rw [scaled_mass spec] at h
  exact lt_of_le_of_lt (contracts hX hY cs eq) (lt_of_mul_lt_mul_left h tpos.le)

-- One uniform theorem for all assignments in all regenerated roots.
-- The count law and the matrix representation remain hypotheses.
theorem all_boxes_limit (B : Box) (hB : B ∈ starts) (a : Point) (ha : fits B.cells a) :
    ∃ C : Box, C.g = B.g ∧ fits C.cells a ∧ Passed C ∧
      ∀ ys : List ℝ, ys.length = C.dim → ys.Pairwise (· ≥ ·) →
        CountLaw C ys → (ys.map abs).sum < t * limit C := by
  obtain ⟨C,hg,hf,hp⟩ := starting_boxes_covered B hB a ha
  exact ⟨C,hg,hf,hp,numerical_limit hp⟩

#print axioms matrix_limit
#print axioms all_boxes_limit
end Randic
