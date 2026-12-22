import RandicDecor
import RandicExtremal
noncomputable section
namespace Randic.Gram
set_option maxRecDepth 3000
open Matrix
open scoped Classical

def fixedPart (g : Shape) (p : Point) : Matrix (FixedV g (us p)) (FixedV g (us p)) ℝ :=
  Matrix.of fun a b => coeff g (centerX g p) (armY g p)
    (label g (us p) (.inl a)) (label g (us p) (.inl b))

theorem fixed_symm (g : Shape) (p : Point) : (fixedPart g p).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [fixedPart,of_apply,star_trivial]
  exact coeff_symm _ _ _ _ _

def couplings (g : Shape) (p : Point) (w : Nat → ℝ) :
    Matrix (FixedV g (us p)) (CoreV g) ℝ :=
  Matrix.of fun a j => Sum.elim (fun i : CoreV g => if i = j then w i * cArm else 0)
    (fun _ => 0) a

theorem merge (g : Shape) (p : Point) :
    collectCols (couplings g p (centerX g p)) (ownerOf g p) =
      couplings g p (armY g p) := by
  ext (i|i) j
  · by_cases h : i = j
    · subst j
      simp only [collectCols,couplings,of_apply,Sum.elim_inl,if_true,copies_arm,centerX,armY]
      rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),Real.sqrt_one]
      ring
    · simp [collectCols,couplings,h]
  · simp [collectCols,couplings]

theorem compact_mass (g : Shape) (p : Point) :
    mass (armed_symm (fixed_symm g p) (couplings g p (armY g p)) cArm) = reducedMass g p := by
  apply mass_equiv _ (model_symm _ _ _) (indexEquiv g (us p))
  intro u v
  simp only [model,of_apply,layout_index]
  rcases u with ((i|i)|i|i) <;> rcases v with ((j|j)|j|j) <;>
    simp [armed,joined,pairs,fixedPart,label,wide,couplings,coeff,Matrix.one_apply,
      Fin.val_inj,cArm]
  all_goals simp [eq_comm]

set_option maxHeartbeats 700000 in
theorem decorated_mass {g : Shape} {p : Point} (hr : regular g (us p) = true) :
    mass (armed_symm (fixed_symm g p)
      (expand (couplings g p (centerX g p)) (ownerOf g p)) cArm) =
      energy (decorated g p) := by
  apply mass_equiv _ (hermitianR (decorated g p)) (Equiv.refl _)
  have a (i j) : (decorated g p).Adj i j = connects g p i j := rfl
  rintro ((i|i)|i|i) ((j|j)|j|j) <;>
    simp [matrixR,deg_core hr,deg_leaf hr,deg_tip,deg_joint,a,connects,armed,joined,pairs,
      fixedPart,label,wide,couplings,expand,coeff,Matrix.one_apply,centerDeg,centerX,
      cArm_eq,mul_comm]
  all_goals simp [eq_comm]

theorem compression {g : Shape} {p : Point} (hr : regular g (us p) = true) :
    energy (decorated g p) - order g p * cArm =
    reducedMass g p - dim g p * cArm := by
  have e := compress_arms (fixed_symm g p) (couplings g p (centerX g p))
    (ownerOf g p) (show 0 ≤ cArm from Real.sqrt_nonneg _)
  rw [decorated_mass hr,order_arms hr,merge,compact_mass] at e
  have hd : Fintype.card (CompactV g (us p)) = dim g p := by
    rw [Fintype.card_congr (indexEquiv g (us p)),Fintype.card_fin]; rfl
  rw [← hd]
  exact e

theorem decorated_odd (B : Box) (hb : B ∈ starts) (p : Point) (hp : fits B.cells p)
    (k : Nat) (hn : Fintype.card (FullV B.g p) = 2*k+1) :
    energy (decorated B.g p) < energy (sun k) := by
  have hr := regular_start hb hp
  refine (sub_lt_sub_iff_right (order B.g p * cArm)).mp ?_
  rw [compression hr]
  exact odd_bound B hb p hp k ((order_arms hr).symm.trans hn)

theorem decorated_even (B : Box) (hb : B ∈ starts) (p : Point) (hp : fits B.cells p)
    (k l : Nat) (hn : Fintype.card (FullV B.g p) = 2*k+2*l+2) (hk : k ≤ l+1) (hl : l ≤ k+1) :
    energy (decorated B.g p) < energy (doubleSun k l) := by
  have hr := regular_start hb hp
  refine (sub_lt_sub_iff_right (order B.g p * cArm)).mp ?_
  rw [compression hr]
  exact even_bound B hb p hp k l ((order_arms hr).symm.trans hn) hk hl
#print axioms compression
#print axioms decorated_odd
#print axioms decorated_even
end Randic.Gram


