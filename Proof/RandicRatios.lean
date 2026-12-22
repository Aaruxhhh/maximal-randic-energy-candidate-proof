import RandicLayout
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
noncomputable section
namespace Randic.Gram

def atP (p : Point) (i : Nat) := p[i]?.getD (0,0)
def centerX (g : Shape) (p : Point) (i : Nat) :=
  Real.sqrt (1 / ((baseDeg g i (atP p i).2 + (atP p i).1 : Nat) : ℝ))
def armY (g : Shape) (p : Point) (i : Nat) :=
  Real.sqrt (((atP p i).1:ℝ) / ((baseDeg g i (atP p i).2 + (atP p i).1 : Nat) : ℝ))
def topX (B : Box) (i : Nat) := Real.sqrt (1 / (low B i : ℝ))
def topY (B : Box) (i : Nat) := Real.sqrt ((frac B i).1 / ((frac B i).2 : ℝ))

theorem fits_at {B : Box} {p : Point} (hp : fits B.cells p) (i : Nat) :
    (cell B i).lo ≤ (atP p i).1 ∧
    (∀ b, (cell B i).hi = some b → (atP p i).1 ≤ b) ∧
    (cell B i).u = (atP p i).2 := by
  obtain ⟨g,cs⟩ := B
  simp only [cell, atP] at *
  induction cs generalizing p i with
  | nil =>
    cases p <;> simp_all [fits]
  | cons c cs ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      obtain ⟨m,u⟩ := a
      cases i with
      | zero => exact ⟨hp.1,hp.2.1,hp.2.2.1⟩
      | succ i => exact ih i hp.2.2.2

theorem shape_info {cs : List Cell} {p : Point} (hp : fits cs p) :
    cs.length = p.length ∧ cs.map Cell.u = p.map Prod.snd := by
  induction cs generalizing p with
  | nil => cases p <;> simp_all [fits]
  | cons c cs ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      obtain ⟨m,u⟩ := a
      obtain ⟨h,k⟩ := ih hp.2.2.2
      simp [h,k,hp.2.2.1]

theorem startsRegular : starts.all (fun B =>
    (List.range B.cells.length).all (fun i => 0 < (B.g.neighbors i).length)) = true := by
  native_decide

theorem ratio_bounds {B : Box} {p : Point} (hp : fits B.cells p)
    (reg : ∀ i < p.length, 0 < (B.g.neighbors i).length) (i : Nat) :
    centerX B.g p i ≤ topX B i ∧ armY B.g p i ≤ topY B i := by
  obtain ⟨hl,hu,he⟩ := fits_at hp i
  by_cases hi : i < p.length
  · have hk : 0 < baseDeg B.g i (atP p i).2 := Nat.add_pos_left (reg i hi) _
    have hk' : (0:ℝ) < baseDeg B.g i (atP p i).2 := by exact_mod_cast hk
    constructor
    · unfold centerX topX low
      rw [he]
      apply Real.sqrt_le_sqrt
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_left hl _)
    · unfold armY topY frac
      rw [he]
      apply Real.sqrt_le_sqrt
      cases hb : (cell B i).hi with
      | none =>
        simp only [Nat.cast_one,div_one,Nat.cast_add]
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
      | some b =>
        have h : ((atP p i).1:ℝ) ≤ b := by exact_mod_cast hu b hb
        simp only [Nat.cast_add]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_left h hk'.le]
  · have hi' : B.cells.length ≤ i := by rw [(shape_info hp).1]; omega
    simp [centerX,topX,low,cell,armY,topY,frac,atP,
      List.getElem?_eq_none (Nat.le_of_not_gt hi),List.getElem?_eq_none hi']

theorem factor_exists (x X : Nat → ℝ) (hn : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ X i) :
    ∃ r : Nat → ℝ, (∀ i, r i ∈ Set.Icc (0:ℝ) 1) ∧ ∀ i, r i * X i = x i := by
  refine ⟨fun i => x i / X i,fun i => ?_,fun i => ?_⟩
  · obtain he|hp := (le_trans (hn i) (h i)).eq_or_lt
    · simp [← he]
    exact ⟨div_nonneg (hn i) hp.le,(div_le_one hp).mpr (h i)⟩
  · by_cases hz : X i = 0
    · have hx := le_antisymm ((h i).trans_eq hz) (hn i)
      simp [hz,hx]
    exact div_mul_cancel₀ _ hz
end Randic.Gram

