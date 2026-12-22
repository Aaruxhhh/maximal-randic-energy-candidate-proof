import RandicCompressed
import RandicThreshold

noncomputable section
namespace Randic.Gram
open Matrix

def model (g : Shape) (p : Point) (us : List Nat) :
    Matrix (Fin (3*g.n + us.sum)) (Fin (3*g.n + us.sum)) ℝ :=
  let part := fun i : Nat => (layout g us)[i]?.getD (Part.center 0)
  Matrix.of fun i j => coeff g (centerX g p) (armY g p) (part i) (part j)

theorem model_symm (g : Shape) (p : Point) (us : List Nat) :
    (model g p us).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [model, Matrix.of_apply,star_trivial]
  exact coeff_symm _ _ _ _ _

def reducedMass (g : Shape) (p : Point) := mass (model_symm g p (p.map Prod.snd))

theorem reduced_eq {B : Box} {p : Point} (hp : fits B.cells p) :
    mass (compressed_symm B p) = reducedMass B.g p := by
  change mass (model_symm B.g p (B.cells.map Cell.u)) = _
  rw [(shape_info hp).2]
  rfl

theorem comparison (B : Box) (hb : B ∈ starts) (p : Point) (hp : fits B.cells p) :
    reducedMass B.g p - dim B.g p * Real.sqrt (1/2) < offset (order B.g p) := by
  obtain ⟨C,hg,hf,hm⟩ := compressed_limit B hb p hp
  have hs := starts_size
  simp only [List.all_eq_true,decide_eq_true_eq] at hs
  have he := limit_offset hf (by rw [hg]; exact hs B hb)
  have hd : C.dim = dim C.g p := by simp [Box.dim,dim,(shape_info hf).2]
  rw [reduced_eq hf] at hm
  rw [← hg, ← hd]
  exact lt_of_lt_of_le (sub_lt_sub_right hm _) he

#print axioms comparison
end Randic.Gram
