import RandicRatios
import RandicBounds
import RandicAnalytic
noncomputable section
namespace Randic.Gram

def order (g : Shape) (p : Point) := g.n + (p.map fun a => 2*a.1+a.2).sum
def dim (g : Shape) (p : Point) := 3*g.n + (p.map Prod.snd).sum
def tailTerm (n : Nat) :=
  let h := n / 2 - 1
  lastTerm h ((h/2+1)*(h-h/2+1))
def offset (n : Nat) : ℝ :=
  if n%2 = 1 then 2 - 3 * Real.sqrt (1/2)
  else 2 + tailTerm n - 6 * Real.sqrt (1/2)

theorem tail_gt (n : Nat) : 2 < tailTerm n := by
  let h := n/2-1
  let p := h/2
  let q := h-p
  have he : h = p+q := by unfold q p; omega
  change 2 < lastTerm h ((p+1)*(q+1))
  unfold lastTerm
  push_cast
  have hb := RandicAnalytic.balanced_double_sun_pos (p := p) (q := q)
    (by unfold q p; omega) (by unfold q p; omega)
    (Real.sqrt_nonneg _) (Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 1 / ((p+1:ℝ)*(q+1:ℝ))))
  rw [he,Nat.cast_add]
  apply Real.lt_sqrt_of_sq_lt
  rw [div_eq_mul_one_div (2 * _)]
  linarith

theorem parity (g : Shape) (p : Point) : order g p % 2 = dim g p % 2 := by
  unfold order dim
  induction p with
  | nil => simp; omega
  | cons a p ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

theorem fixed_order {cs : List Cell} {p : Point} (hp : fits cs p)
    (h : cs.any (fun c => c.hi != some c.lo) = false) :
    (cs.map fun c => 2*c.lo+c.u).sum = (p.map fun a => 2*a.1+a.2).sum := by
  induction cs generalizing p with
  | nil => cases p <;> simp_all [fits]
  | cons c cs ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      obtain ⟨m,u⟩ := a
      simp only [List.any_cons,Bool.or_eq_false_iff,bne_eq_false_iff_eq] at h
      have hm := le_antisymm hp.1 (hp.2.1 _ h.1)
      simp [hm,hp.2.2.1,ih hp.2.2.2 h.2]

theorem limit_offset {B : Box} {p : Point} (hp : fits B.cells p) (h : 2 ≤ B.g.n) :
    limit B - B.dim * Real.sqrt (1/2) ≤ offset (order B.g p) := by
  have hd : dim B.g p = B.dim := by simp [dim,Box.dim,(shape_info hp).2]
  have h6 : 6 ≤ B.dim := by unfold Box.dim; omega
  unfold offset limit
  rw [parity,hd]
  dsimp only
  by_cases ho : B.dim % 2 = 1
  · simp only [if_pos ho,Nat.cast_sub (by omega : 3 ≤ B.dim)]
    norm_num
    linarith
  simp only [if_neg ho,Nat.cast_sub h6]
  cases hv : B.cells.any (fun c => c.hi != some c.lo) with
  | true =>
    norm_num
    linarith [tail_gt (order B.g p)]
  | false =>
    have he : order B.g p = B.orderMin := by rw [order,Box.orderMin,fixed_order hp hv]
    rw [he]
    simp only [tailTerm, Bool.false_eq_true,if_false]
    push_cast
    linarith

theorem starts_size : starts.all (fun B => 2 ≤ B.g.n) = true := by native_decide
#print axioms limit_offset
end Randic.Gram
