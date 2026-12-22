import RandicCertificate
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Randic

theorem root_lower {n d a : Nat} (ok : root n d = some a) :
    (a : ℝ) ≤ Real.sqrt ((n : ℝ)/d) := by
  unfold root at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases ok
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by exact_mod_cast h.1 : (0 : ℝ) < d),sq]
    exact_mod_cast h.2.1
  · contradiction

def t : ℝ := scale
theorem tpos : 0 < t := by norm_num [t,scale]

theorem base_lower {d a : Nat} (ok : root (scale*scale) d = some a) :
    (a : ℝ) ≤ t * Real.sqrt (1/(d : ℝ)) := by
  have h := root_lower ok
  rw [Nat.cast_mul, show (scale : ℝ) * scale / d = t^2 * (1/d) by unfold t; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq tpos.le] at h
  exact h

def lastTerm (h d : Nat) :=
  Real.sqrt (4 + 4 * Real.sqrt (1/(d : ℝ)) - 2*h/d)

theorem outer_lower {h d j a : Nat} (hd : 0 < d) (hs : 2*h ≤ 4*d)
    (hj : root (scale*scale) d = some j) (ha : root (outer h d j) d = some a) :
    (a : ℝ) ≤ t * lastTerm h d := by
  have hp := tpos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine (root_lower ha).trans ?_
  unfold lastTerm
  rw [← Real.sqrt_sq hp.le, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  unfold outer
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs]
  push_cast
  change ((4*(d:ℝ)-2*h)*t*t+4*j*t*d)/d ≤ t^2*(4+4*Real.sqrt (1/(d:ℝ))-2*h/d)
  rw [div_le_iff₀ hd']
  have H := mul_le_mul_of_nonneg_right (base_lower hj) (show 0 ≤ 4*t*(d:ℝ) by positivity)
  have e : t^2*(4+4*Real.sqrt (1/(d:ℝ))-2*h/d)*d =
      (4*(d:ℝ)-2*h)*t*t + (t*Real.sqrt (1/(d:ℝ)))*(4*t*d) := by
    field_simp
    ring
  rw [e]
  linarith

-- In ordinary energy units, before multiplying by the integer scale.
def limit (B : Box) : ℝ :=
  let L := B.dim
  if L%2 = 1 then 2+((L-3 : Nat) : ℝ)*Real.sqrt (1/2)
  else
    let base := 2+((L-6 : Nat) : ℝ)*Real.sqrt (1/2)
    if B.cells.any (fun c => c.hi != some c.lo) then base+2
    else
      let h := B.orderMin/2-1
      base+lastTerm h ((h/2+1)*(h-h/2+1))

theorem linear_lower (k : Nat) {w : Nat} (hw : root (scale*scale) 2 = some w) :
    ((2*scale+k*w : Nat) : ℝ) ≤ t*(2+(k:ℝ)*Real.sqrt (1/2)) := by
  have h := base_lower hw
  push_cast at h ⊢
  change 2*t+(k:ℝ)*w ≤ _
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

theorem threshold_lower {B : Box} {lo hi : Nat} (ok : thresholds B = some (lo,hi)) :
    (lo : ℝ) ≤ t * limit B := by
  unfold thresholds at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  next w hw =>
    unfold limit
    dsimp only
    split at ok
    · rename_i odd
      cases ok
      rw [if_pos odd]
      exact linear_lower _ hw
    next even =>
      rw [if_neg even]
      split at ok
      · rename_i varied
        cases ok
        rw [if_pos varied, Nat.cast_add, mul_add t _ 2]
        exact add_le_add (linear_lower _ hw) (by push_cast; unfold t; linarith)
      next fixed =>
        rw [if_neg fixed]
        split at ok
        · contradiction
        next hn =>
          split at ok
          · contradiction
          next j hj =>
            split at ok
            · rename_i a b ha hb
              cases ok
              rw [Nat.cast_add,mul_add t]
              exact add_le_add (linear_lower _ hw)
                (outer_lower (by positivity) (by omega) hj ha)
            · contradiction

-- Any list of scaled real numbers enclosed in the proposed half-open
-- brackets has absolute sum bounded by the computed integer upper endpoint.
def enclosed : List Int → List ℝ → Prop
  | [],[] => True
  | x::xs,y::ys => ((x:ℝ) < y ∧ y ≤ ((x+1:Int):ℝ)) ∧ enclosed xs ys
  | _,_ => False

theorem enclosed_bound {xs : List Int} {ys : List ℝ} (h : enclosed xs ys) :
    (ys.map abs).sum ≤ (energyHi xs : ℝ) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [enclosed,energyHi]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨⟨l,u⟩,tail⟩ := h
      have hy : |y| ≤ (upperAbs x : ℝ) := by
        unfold upperAbs
        rw [Nat.cast_max,Int.cast_natAbs,Int.cast_natAbs, Int.cast_abs, Int.cast_abs]
        exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _))
          ((neg_abs_le _).trans l.le), u.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      simp only [energyHi,List.map_cons,List.sum_cons,Nat.cast_add]
      exact add_le_add hy (ih tail)

theorem passed_limit {B : Box} (pass : Passed B) :
    ∃ xs : List Int, checkNumeric B xs = true ∧
      ∀ ys : List ℝ, enclosed xs ys → (ys.map abs).sum < t * limit B := by
  obtain ⟨xs,l,u,hx,ht,he⟩ := pass
  refine ⟨xs,hx,fun ys hy => ?_⟩
  exact lt_of_le_of_lt (enclosed_bound hy)
    (lt_of_lt_of_le (by exact_mod_cast he) (threshold_lower ht))

#print axioms passed_limit
end Randic
