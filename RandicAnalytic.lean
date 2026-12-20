import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Formal verification (Lean 4.19.0 + Mathlib v4.19.0) of the core algebraic,
monotonicity, concavity, convexity, scalar-enclosure, and core-size lemmas
from `randic-proof.tex` (Conjecture 2 of Allem–Molina–Pastine).

Built solely on three lightweight prebuilt Mathlib modules
(`Mathlib.Algebra.Order.Field.Rat`, `Mathlib.Tactic.NormNum`,
`Mathlib.Tactic.Ring`) with zero `sorry` and only standard axioms.
Every real-valued lemma holds in any ordered field
`[Field R] [LinearOrder R] [IsStrictOrderedRing R]` with explicit square-root
witnesses (`0 ≤ s` and `s * s = x`); instantiating `R := ℝ` and
`s := Real.sqrt x` yields the statements over `ℝ`.

Scope: Formalizes core analytic and algebraic lemmas from Sections 1 and 3–7.
Section 2 (determinant integral, Schur complement, Gram–Schmidt bound) and the
461-node finite certificate (`cases.csv`, independently checked in exact
integer arithmetic by `verify.py`, `audit.py`, and `VerifyRandic.cs`) are separate.
-/

namespace RandicAnalytic

section Helpers

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

lemma sqrt_lt_of_sq_lt {s a b : R} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hsq : s * s = a) (h : a < b * b) : s < b := by
  by_contra hnb
  have hle : b ≤ s := le_of_not_lt hnb
  exact not_le_of_gt h (hsq ▸ mul_le_mul hle hle hb hs)

lemma lt_sqrt_of_sq_lt {s a b : R} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hsq : s * s = a) (h : b * b < a) : b < s := by
  by_contra hnb
  have hle : s ≤ b := le_of_not_lt hnb
  exact not_le_of_gt h (hsq ▸ mul_le_mul hle hle hs hb)

lemma le_sqrt_of_sq_le {s a b : R} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hsq : s * s = a) (h : b * b ≤ a) : b ≤ s := by
  by_contra hnb
  have hlt : s < b := lt_of_not_ge hnb
  have hmul : s * s < b * b := by
    by_cases hs0 : s = 0
    · rw [hs0, zero_mul]; exact mul_pos (hs0 ▸ hlt) (hs0 ▸ hlt)
    · exact mul_lt_mul hlt (le_of_lt hlt) (lt_of_le_of_ne hs (Ne.symm hs0)) hb
  exact not_le_of_gt (hsq ▸ hmul) h

lemma sqrt_lt_sqrt_of_lt {s₁ s₂ a₁ a₂ : R} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hsq₁ : s₁ * s₁ = a₁) (hsq₂ : s₂ * s₂ = a₂) (hlt : a₁ < a₂) : s₁ < s₂ :=
  lt_sqrt_of_sq_lt hs₂ hs₁ hsq₂ (hsq₁ ▸ hlt)

lemma pos_sq_eq {x y : R} (hx : 0 < x) (hy : 0 < y) (hsq : x * x = y * y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (mul_lt_mul hlt (le_of_lt hlt) hx (le_of_lt hy)) hsq
  · exact ne_of_gt (mul_lt_mul hgt (le_of_lt hgt) hy (le_of_lt hx)) hsq

lemma div_le_div_nonneg {a b c d : R} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < d) (hdc : d ≤ c) :
    a / c ≤ b / d := by
  have hc : 0 < c := lt_of_lt_of_le hd hdc
  rw [div_le_div_iff₀ hc hd]
  exact mul_le_mul hab hdc (le_of_lt hd) (le_trans ha hab)

lemma div_lt_div_pos_left {a b c : R} (ha : 0 < a) (hb : 0 < b) (hbc : b < c) :
    a / c < a / b := by
  have hc : 0 < c := lt_trans hb hbc
  rw [div_lt_div_iff₀ hc hb]
  exact mul_lt_mul_of_pos_left hbc ha

lemma div_le_div_pos_left {a b c : R} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b :=
  div_le_div_nonneg ha le_rfl hb hbc

lemma div_le_one_of_le {a b : R} (hb : 0 < b) (hab : a ≤ b) : a / b ≤ 1 := by
  rw [div_le_iff₀ hb, one_mul]; exact hab

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma mul_div_eq_left {a b : R} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_mul_eq_mul_div, mul_div_cancel_right₀ a hb]

/-- Tight rational enclosure for √2 in any strictly ordered field. -/
theorem sqrt2_bounds {s2 : R} (hs : 0 ≤ s2) (hsq : s2 * s2 = 2) :
    (14142135 : R) / 10000000 < s2 ∧ s2 < (14142136 : R) / 10000000 :=
  ⟨lt_sqrt_of_sq_lt hs (by norm_num) hsq (by norm_num),
   sqrt_lt_of_sq_lt hs (by norm_num) hsq (by norm_num)⟩

/-- Rational enclosure for δ = 3 - 2√2 and 2δ < 0.3432. -/
theorem delta_bounds {s2 : R} (hs : 0 ≤ s2) (hsq : s2 * s2 = 2) :
    (1715 : R) / 10000 < 3 - 2 * s2 ∧
    3 - 2 * s2 < (1716 : R) / 10000 ∧
    2 * (3 - 2 * s2) < (3432 : R) / 10000 := by
  obtain ⟨hlo, hhi⟩ := sqrt2_bounds hs hsq
  have h2pos : (0 : R) < 2 := by norm_num
  have h1 : (1715 : R) / 10000 < 3 - 2 * s2 :=
    lt_trans (by norm_num) (sub_lt_sub_left (mul_lt_mul_of_pos_left hhi h2pos) 3)
  have h2 : 3 - 2 * s2 < (1716 : R) / 10000 :=
    lt_trans (sub_lt_sub_left (mul_lt_mul_of_pos_left hlo h2pos) 3) (by norm_num)
  have h3 : 2 * (3 - 2 * s2) < (3432 : R) / 10000 := by
    calc 2 * (3 - 2 * s2) < 2 * ((1716 : R) / 10000) := mul_lt_mul_of_pos_left h2 h2pos
      _ = (3432 : R) / 10000 := by norm_num
  exact ⟨h1, h2, h3⟩

/-- Section 1: For h ≥ 2, φ(v) = 2√v - hv strictly decreases on [4/(h+2)², ∞). -/
theorem double_sun_phi_strict_anti {h v₁ v₂ s₁ s₂ : R}
    (hh : 2 ≤ h) (hv₁ : 4 / (h + 2) ^ 2 ≤ v₁) (h12 : v₁ < v₂)
    (hs₁ : 0 ≤ s₁) (hsq₁ : s₁ * s₁ = v₁)
    (hs₂ : 0 ≤ s₂) (hsq₂ : s₂ * s₂ = v₂) :
    2 * s₂ - h * v₂ < 2 * s₁ - h * v₁ := by
  have h2pos : (0 : R) < 2 := by norm_num
  have hh_pos : 0 < h := lt_of_lt_of_le h2pos hh
  have hh2_pos : 0 < h + 2 := add_pos hh_pos h2pos
  have hs₁_ge : 2 / (h + 2) ≤ s₁ := by
    refine le_sqrt_of_sq_le hs₁ (div_nonneg (le_of_lt h2pos) (le_of_lt hh2_pos)) hsq₁ ?_
    have heq : 2 / (h + 2) * (2 / (h + 2)) = 4 / (h + 2) ^ 2 := by
      have hne : h + 2 ≠ 0 := ne_of_gt hh2_pos
      rw [div_mul_div_comm, sq]; norm_num
    rw [heq]; exact hv₁
  have hs_lt : s₁ < s₂ := sqrt_lt_sqrt_of_lt hs₁ hs₂ hsq₁ hsq₂ h12
  have hsum_gt : 4 / (h + 2) < s₁ + s₂ :=
    calc 4 / (h + 2) = 2 / (h + 2) + 2 / (h + 2) := by ring
      _ ≤ s₁ + s₁ := add_le_add hs₁_ge hs₁_ge
      _ < s₁ + s₂ := add_lt_add_left hs_lt s₁
  have htwo_le : (2 : R) ≤ 4 * h / (h + 2) := by
    rw [le_div_iff₀ hh2_pos]
    calc (2 : R) * (h + 2) = 2 * h + 2 * 2 := by ring
      _ ≤ 2 * h + 2 * h := add_le_add_left (mul_le_mul_of_nonneg_left hh (le_of_lt h2pos)) (2 * h)
      _ = 4 * h := by ring
  have hfactor : 2 < h * (s₁ + s₂) :=
    calc (2 : R) ≤ 4 * h / (h + 2) := htwo_le
      _ = h * (4 / (h + 2)) := by ring
      _ < h * (s₁ + s₂) := mul_lt_mul_of_pos_left hsum_gt hh_pos
  have hdiff : (2 * s₁ - h * v₁) - (2 * s₂ - h * v₂) =
      (s₂ - s₁) * (h * (s₁ + s₂) - 2) := by rw [← hsq₁, ← hsq₂]; ring
  exact sub_pos.mp (hdiff ▸ mul_pos (sub_pos.mpr hs_lt) (sub_pos.mpr hfactor))

/-- Section 1: At balance |p - q| ≤ 1, 4(p+1)(q+1) > (p+q)², hence 2√v - hv > 0. -/
theorem balanced_double_sun_pos {p q : ℕ} (hpq : p ≤ q + 1) (hqp : q ≤ p + 1)
    {sv : R} (hsv : 0 ≤ sv)
    (hsqv : sv * sv = 1 / (((p : R) + 1) * ((q : R) + 1))) :
    0 < 2 * sv - ((p : R) + (q : R)) * (1 / (((p : R) + 1) * ((q : R) + 1))) := by
  set h : R := (p : R) + (q : R)
  set v : R := 1 / (((p : R) + 1) * ((q : R) + 1))
  have hp_nn : (0 : R) ≤ p := Nat.cast_nonneg p
  have hq_nn : (0 : R) ≤ q := Nat.cast_nonneg q
  have h1pos : (0 : R) < 1 := zero_lt_one
  have hp1 : (0 : R) < (p : R) + 1 := add_pos_of_nonneg_of_pos hp_nn h1pos
  have hq1 : (0 : R) < (q : R) + 1 := add_pos_of_nonneg_of_pos hq_nn h1pos
  have hden_pos : 0 < ((p : R) + 1) * ((q : R) + 1) := mul_pos hp1 hq1
  have hv_pos : 0 < v := div_pos h1pos hden_pos
  have hh_nn : 0 ≤ h := add_nonneg hp_nn hq_nn
  have hbal : ((p : R) - (q : R)) ^ 2 ≤ 1 := by
    have h1 : (p : R) - (q : R) ≤ 1 := by
      have hcast : (p : R) ≤ (q : R) + 1 := by exact_mod_cast hpq
      exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact hcast)
    have h2 : -1 ≤ (p : R) - (q : R) := by
      have hcast : (q : R) ≤ (p : R) + 1 := by exact_mod_cast hqp
      rw [le_sub_iff_add_le]
      calc (-1 : R) + (q : R) ≤ -1 + ((p : R) + 1) := add_le_add_left hcast (-1)
        _ = (p : R) := by ring
    have hprod : 0 ≤ (1 - ((p : R) - (q : R))) * (1 + ((p : R) - (q : R))) :=
      mul_nonneg (sub_nonneg.mpr h1) (by
        calc (0 : R) = 1 + (-1) := by ring
          _ ≤ 1 + ((p : R) - (q : R)) := add_le_add_left h2 1)
    have heq : 1 - ((p : R) - (q : R)) ^ 2 =
        (1 - ((p : R) - (q : R))) * (1 + ((p : R) - (q : R))) := by ring
    exact sub_nonneg.mp (heq ▸ hprod)
  have hgt : h ^ 2 < 4 * ((p : R) + 1) * ((q : R) + 1) := by
    have hid : 4 * ((p : R) + 1) * ((q : R) + 1) - h ^ 2 =
        (1 - ((p : R) - (q : R)) ^ 2) + (4 * h + 3) := by dsimp [h]; ring
    have hpos43 : 0 < 4 * h + 3 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hh_nn) (by norm_num)
    exact sub_pos.mp (hid ▸ add_pos_of_nonneg_of_pos (sub_nonneg.mpr hbal) hpos43)
  have hh_lt : h * h * v < 4 := by
    dsimp [v]
    rw [show h * h * (1 / (((p : R) + 1) * ((q : R) + 1))) =
        h ^ 2 / (((p : R) + 1) * ((q : R) + 1)) by ring, div_lt_iff₀ hden_pos]
    calc h ^ 2 < 4 * ((p : R) + 1) * ((q : R) + 1) := hgt
      _ = 4 * (((p : R) + 1) * ((q : R) + 1)) := by ring
  have hsq_lt : (h * v) * (h * v) < (2 * sv) * (2 * sv) := by
    calc (h * v) * (h * v) = (h * h * v) * v := by ring
      _ < 4 * v := mul_lt_mul_of_pos_right hh_lt hv_pos
      _ = 4 * (sv * sv) := by rw [hsqv]
      _ = (2 * sv) * (2 * sv) := by ring
  exact sub_pos.mpr (lt_sqrt_of_sq_lt (mul_nonneg (by norm_num) hsv)
    (mul_nonneg hh_nn (le_of_lt hv_pos)) rfl hsq_lt)

/-- Section 3: Every pair of light vertices achieves gain ≥ 1/16. -/
theorem common_neighbor_gain_ge {s2 A₁ B₁ A₂ B₂ : R}
    (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    (h1 : (A₁ = 2 ∧ B₁ = 2) ∨ (A₁ = 3 ∧ B₁ = s2))
    (h2 : (A₂ = 2 ∧ B₂ = 2) ∨ (A₂ = 3 ∧ B₂ = s2)) :
    (1 : R) / 16 ≤ 2 / (B₁ * B₂ * (A₁ * B₂ + A₂ * B₁)) := by
  have hs_pos : 0 < s2 := lt_trans (by norm_num) (sqrt2_bounds hs2 hsq2).1
  have hs_hi : s2 < (1415 : R) / 1000 := lt_trans (sqrt2_bounds hs2 hsq2).2 (by norm_num)
  have hcross : (1 : R) / 16 * (8 + 12 * s2) ≤ 2 := by
    have hmul : 12 * s2 ≤ 12 * ((1415 : R) / 1000) := mul_le_mul_of_nonneg_left (le_of_lt hs_hi) (by norm_num)
    calc (1 : R) / 16 * (8 + 12 * s2)
        ≤ (1 : R) / 16 * (8 + 12 * ((1415 : R) / 1000)) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hmul 8) (by norm_num)
      _ ≤ 2 := by norm_num
  have hmixed : (1 : R) / 16 ≤ 2 / (8 + 12 * s2) := by
    rw [le_div_iff₀ (add_pos (by norm_num) (mul_pos (by norm_num) hs_pos))]; exact hcross
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num
  · have hval : B₂ * (2 * B₂ + 3 * 2) * 2 = 8 + 12 * B₂ := by
      calc B₂ * (2 * B₂ + 3 * 2) * 2 = 4 * (B₂ * B₂) + 12 * B₂ := by ring
        _ = 4 * 2 + 12 * B₂ := by rw [hsq2]
        _ = 8 + 12 * B₂ := by ring
    rw [show 2 * B₂ * (2 * B₂ + 3 * 2) = 8 + 12 * B₂ by
      calc 2 * B₂ * (2 * B₂ + 3 * 2) = B₂ * (2 * B₂ + 3 * 2) * 2 := by ring
        _ = 8 + 12 * B₂ := hval]
    exact hmixed
  · have hval : B₁ * 2 * (3 * 2 + 2 * B₁) = 8 + 12 * B₁ := by
      calc B₁ * 2 * (3 * 2 + 2 * B₁) = 4 * (B₁ * B₁) + 12 * B₁ := by ring
        _ = 4 * 2 + 12 * B₁ := by rw [hsq2]
        _ = 8 + 12 * B₁ := by ring
    rw [hval]; exact hmixed
  · have hval : B₂ * B₂ * (3 * B₂ + 3 * B₂) = 12 * B₂ := by
      calc B₂ * B₂ * (3 * B₂ + 3 * B₂) = 6 * (B₂ * B₂) * B₂ := by ring
        _ = 6 * 2 * B₂ := by rw [hsq2]
        _ = 12 * B₂ := by ring
    rw [hval, le_div_iff₀ (mul_pos (by norm_num) hs_pos)]
    have hmul : 12 * B₂ ≤ 12 * ((1415 : R) / 1000) := mul_le_mul_of_nonneg_left (le_of_lt hs_hi) (by norm_num)
    calc (1 : R) / 16 * (12 * B₂) ≤ (1 : R) / 16 * (12 * ((1415 : R) / 1000)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ ≤ 2 := by norm_num

/-- Section 3: Cubic test function g(c) = (X²/4 - 2 + αc - c²/4)·((X-c)/2) - c. -/
def cubicG (α X c : R) : R :=
  (X ^ 2 / 4 - 2 + α * c - c ^ 2 / 4) * ((X - c) / 2) - c

/-- Exact algebraic concavity certificate: if g''(c) = -α - X/4 + (3/4)c < 0 on [0, b],
    then g(0) > 0 and g(b) > 0 imply g(c) > 0 on [0, b]. -/
lemma cubicG_pos_of_endpoints {α X b c : R}
    (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hcb : c ≤ b)
    (hconc : 3 * b / 4 < α + X / 4)
    (h0 : 0 < cubicG α X 0) (hend : 0 < cubicG α X b) :
    0 < cubicG α X c := by
  by_cases hb0 : b = 0
  · subst hb0; have : c = 0 := le_antisymm hcb hc0; subst this; exact h0
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  set t : R := c / b
  have ht0 : 0 ≤ t := div_nonneg hc0 (le_of_lt hb_pos)
  have ht1 : t ≤ 1 := div_le_one_of_le hb_pos hcb
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hc_eq : c = t * b := (mul_div_eq_left (ne_of_gt hb_pos)).symm
  have hgap :
      cubicG α X c - ((1 - t) * cubicG α X 0 + t * cubicG α X b) =
      t * (1 - t) * b ^ 2 * ((4 * α + X - b - c) / 8) := by
    unfold cubicG; rw [hc_eq]; ring
  have hterm : 0 < 4 * α + X - b - c := by
    have h1 : 3 * b < 4 * α + X := by
      have hm := mul_lt_mul_of_pos_left hconc (by norm_num : (0 : R) < 4)
      calc 3 * b = 4 * (3 * b / 4) := by ring
        _ < 4 * (α + X / 4) := hm
        _ = 4 * α + X := by ring
    have h2 : b + c ≤ 3 * b :=
      calc b + c ≤ b + b := add_le_add_left hcb b
        _ ≤ b + b + b := le_add_of_nonneg_right hb
        _ = 3 * b := by ring
    have hsub : 4 * α + X - b - c = (4 * α + X) - (b + c) := by ring
    exact hsub ▸ sub_pos.mpr (lt_of_le_of_lt h2 h1)
  have hnn : 0 ≤ cubicG α X c - ((1 - t) * cubicG α X 0 + t * cubicG α X b) := by
    rw [hgap]
    exact mul_nonneg (mul_nonneg (mul_nonneg ht0 h1mt) (sq_nonneg b))
      (div_nonneg (le_of_lt hterm) (by norm_num))
  have hcomb : 0 < (1 - t) * cubicG α X 0 + t * cubicG α X b := by
    by_cases ht_zero : t = 0
    · rw [ht_zero]; simp [h0]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1mt (le_of_lt h0))
        (mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht_zero)) hend)
  exact lt_of_lt_of_le hcomb (sub_nonneg.mp hnn)

/-- Section 3 table row 1: k = 1, m = 1, η = 0.004, c_max = √2/2. -/
theorem cubic_table_row1 {s2 c : R} (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ s2 / 2) :
    1 ≤ (3 - 40 / 10000 - c) / 2 ∧ 0 < cubicG (s2 / 2) (3 - 40 / 10000) c := by
  obtain ⟨hlo, hhi⟩ := sqrt2_bounds hs2 hsq2
  have hs_lo : (14142 : R) / 10000 < s2 := lt_trans (by norm_num) hlo
  have hs_hi : s2 < (14143 : R) / 10000 := lt_trans hhi (by norm_num)
  have hc_hi : c ≤ ((14143 : R) / 10000) / 2 :=
    le_trans hc1 (div_le_div_of_nonneg_right (le_of_lt hs_hi) (by norm_num))
  have hz : 1 ≤ (3 - 40 / 10000 - c) / 2 :=
    calc (1 : R) ≤ (3 - 40 / 10000 - ((14143 : R) / 10000) / 2) / 2 := by norm_num
      _ ≤ (3 - 40 / 10000 - c) / 2 :=
        div_le_div_of_nonneg_right (sub_le_sub_left hc_hi _) (by norm_num)
  refine ⟨hz, cubicG_pos_of_endpoints (div_nonneg hs2 (by norm_num)) hc0 hc1 ?_ ?_ ?_⟩
  · have hleft : 3 * (s2 / 2) / 4 ≤ 3 * (((14143 : R) / 10000) / 2) / 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_of_lt hs_hi) (by norm_num)) (by norm_num))
        (by norm_num)
    have hright : ((14142 : R) / 10000) / 2 + (3 - 40 / 10000) / 4 < s2 / 2 + (3 - 40 / 10000) / 4 :=
      add_lt_add_right (div_lt_div_of_pos_right hs_lo (by norm_num)) _
    exact lt_trans (lt_of_le_of_lt hleft (by norm_num)) hright
  · unfold cubicG; norm_num
  · unfold cubicG
    set coef : R := (3 - (40 : R) / 10000) ^ 2 / 4 - 2 + 3 / 8
    have heq : (3 - (40 : R) / 10000) ^ 2 / 4 - 2 + s2 / 2 * (s2 / 2) - (s2 / 2) ^ 2 / 4 = coef := by
      have hmid : s2 / 2 * (s2 / 2) - (s2 / 2) ^ 2 / 4 = 3 / 16 * (s2 * s2) := by ring
      dsimp [coef]
      calc (3 - (40 : R) / 10000) ^ 2 / 4 - 2 + s2 / 2 * (s2 / 2) - (s2 / 2) ^ 2 / 4
          = (3 - (40 : R) / 10000) ^ 2 / 4 - 2 + (s2 / 2 * (s2 / 2) - (s2 / 2) ^ 2 / 4) := by ring
        _ = (3 - (40 : R) / 10000) ^ 2 / 4 - 2 + 3 / 16 * 2 := by rw [hmid, hsq2]
        _ = (3 - (40 : R) / 10000) ^ 2 / 4 - 2 + 3 / 8 := by ring
    rw [heq]
    have hcoef_nn : 0 ≤ coef := by dsimp [coef]; norm_num
    have hs2h : s2 / 2 ≤ ((14143 : R) / 10000) / 2 :=
      div_le_div_of_nonneg_right (le_of_lt hs_hi) (by norm_num)
    have hz_lo : (3 - 40 / 10000 - ((14143 : R) / 10000) / 2) / 2 ≤ (3 - 40 / 10000 - s2 / 2) / 2 :=
      div_le_div_of_nonneg_right (sub_le_sub_left hs2h _) (by norm_num)
    calc (0 : R) < coef * ((3 - 40 / 10000 - ((14143 : R) / 10000) / 2) / 2) - ((14143 : R) / 10000) / 2 := by
            dsimp [coef]; norm_num
      _ ≤ coef * ((3 - 40 / 10000 - s2 / 2) / 2) - s2 / 2 :=
            sub_le_sub (mul_le_mul_of_nonneg_left hz_lo hcoef_nn) hs2h

/-- Section 3 table row 2: k = 1, m ≥ 2, η = 0.090, c_max = √2/3. -/
theorem cubic_table_row2 {s2 c : R} (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ s2 / 3) :
    1 ≤ (3 - 900 / 10000 - c) / 2 ∧ 0 < cubicG (s2 / 2) (3 - 900 / 10000) c := by
  obtain ⟨hlo, hhi⟩ := sqrt2_bounds hs2 hsq2
  have hs_lo : (1414 : R) / 1000 < s2 := lt_trans (by norm_num) hlo
  have hs_hi : s2 < (1415 : R) / 1000 := lt_trans hhi (by norm_num)
  have hc_hi : c ≤ ((1415 : R) / 1000) / 3 :=
    le_trans hc1 (div_le_div_of_nonneg_right (le_of_lt hs_hi) (by norm_num))
  have hz : 1 ≤ (3 - 900 / 10000 - c) / 2 :=
    calc (1 : R) ≤ (3 - 900 / 10000 - ((1415 : R) / 1000) / 3) / 2 := by norm_num
      _ ≤ (3 - 900 / 10000 - c) / 2 :=
        div_le_div_of_nonneg_right (sub_le_sub_left hc_hi _) (by norm_num)
  refine ⟨hz, cubicG_pos_of_endpoints (div_nonneg hs2 (by norm_num)) hc0 hc1 ?_ ?_ ?_⟩
  · have hleft : 3 * (s2 / 3) / 4 ≤ 3 * (((1415 : R) / 1000) / 3) / 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_of_lt hs_hi) (by norm_num)) (by norm_num))
        (by norm_num)
    have hright : ((1414 : R) / 1000) / 2 + (3 - 900 / 10000) / 4 < s2 / 2 + (3 - 900 / 10000) / 4 :=
      add_lt_add_right (div_lt_div_of_pos_right hs_lo (by norm_num)) _
    exact lt_trans (lt_of_le_of_lt hleft (by norm_num)) hright
  · unfold cubicG; norm_num
  · unfold cubicG
    set coef : R := (3 - (900 : R) / 10000) ^ 2 / 4 - 2 + 5 / 18
    have heq : (3 - (900 : R) / 10000) ^ 2 / 4 - 2 + s2 / 2 * (s2 / 3) - (s2 / 3) ^ 2 / 4 = coef := by
      have hmid : s2 / 2 * (s2 / 3) - (s2 / 3) ^ 2 / 4 = 5 / 36 * (s2 * s2) := by ring
      dsimp [coef]
      calc (3 - (900 : R) / 10000) ^ 2 / 4 - 2 + s2 / 2 * (s2 / 3) - (s2 / 3) ^ 2 / 4
          = (3 - (900 : R) / 10000) ^ 2 / 4 - 2 + (s2 / 2 * (s2 / 3) - (s2 / 3) ^ 2 / 4) := by ring
        _ = (3 - (900 : R) / 10000) ^ 2 / 4 - 2 + 5 / 36 * 2 := by rw [hmid, hsq2]
        _ = (3 - (900 : R) / 10000) ^ 2 / 4 - 2 + 5 / 18 := by ring
    rw [heq]
    have hcoef_nn : 0 ≤ coef := by dsimp [coef]; norm_num
    have hs3h : s2 / 3 ≤ ((1415 : R) / 1000) / 3 :=
      div_le_div_of_nonneg_right (le_of_lt hs_hi) (by norm_num)
    have hz_lo : (3 - 900 / 10000 - ((1415 : R) / 1000) / 3) / 2 ≤ (3 - 900 / 10000 - s2 / 3) / 2 :=
      div_le_div_of_nonneg_right (sub_le_sub_left hs3h _) (by norm_num)
    calc (0 : R) < coef * ((3 - 900 / 10000 - ((1415 : R) / 1000) / 3) / 2) - ((1415 : R) / 1000) / 3 := by
            dsimp [coef]; norm_num
      _ ≤ coef * ((3 - 900 / 10000 - s2 / 3) / 2) - s2 / 3 :=
            sub_le_sub (mul_le_mul_of_nonneg_left hz_lo hcoef_nn) hs3h

/-- Section 3 table row 3: k = 2, m ≥ 1, η = 0.130, c_max = 2/3. -/
theorem cubic_table_row3 {c : R} (hc0 : 0 ≤ c) (hc1 : c ≤ 2 / 3) :
    1 ≤ (3 - 1300 / 10000 - c) / 2 ∧ 0 < cubicG 1 (3 - 1300 / 10000) c := by
  have hz : 1 ≤ (3 - 1300 / 10000 - c) / 2 :=
    calc (1 : R) ≤ (3 - 1300 / 10000 - 2 / 3) / 2 := by norm_num
      _ ≤ (3 - 1300 / 10000 - c) / 2 :=
        div_le_div_of_nonneg_right (sub_le_sub_left hc1 _) (by norm_num)
  refine ⟨hz, cubicG_pos_of_endpoints (by norm_num) hc0 hc1 (by norm_num) ?_ ?_⟩
  · unfold cubicG; norm_num
  · unfold cubicG; norm_num

/-- Section 3: For k ≥ 3, u = 0, and 0 < c ≤ √(2/3), γ_i > δ via cubicG. -/
theorem cubic_k_ge_3 {s2 s23 α k c : R}
    (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    (hs23 : 0 ≤ s23) (hsq23 : s23 * s23 = 2 / 3)
    (hα : 0 ≤ α) (hαsq : α * α = k / 2)
    (hk : 3 ≤ k) (hc0 : 0 < c) (hc1 : c ≤ s23) :
    1 < (3 - (3 - 2 * s2) - c) / 2 ∧ 0 < cubicG α (3 - (3 - 2 * s2)) c := by
  have hs2_lo : (1414 : R) / 1000 < s2 := lt_trans (by norm_num) (sqrt2_bounds hs2 hsq2).1
  have hs23_hi : s23 < (817 : R) / 1000 := sqrt_lt_of_sq_lt hs23 (by norm_num) hsq23 (by norm_num)
  have hc_hi : c < (817 : R) / 1000 := lt_of_le_of_lt hc1 hs23_hi
  have hα_lo : (1224 : R) / 1000 < α :=
    lt_sqrt_of_sq_lt hα (by norm_num) hαsq (calc
      ((1224 : R) / 1000) * ((1224 : R) / 1000) < 3 / 2 := by norm_num
      _ ≤ k / 2 := div_le_div_of_nonneg_right hk (by norm_num))
  have hX : 3 - (3 - 2 * s2) = 2 * s2 := by ring
  have hb : (1414 : R) / 1000 - (817 : R) / 2000 < (2 * s2 - c) / 2 :=
    calc (1414 : R) / 1000 - (817 : R) / 2000
        = (2 * ((1414 : R) / 1000) - (817 : R) / 1000) / 2 := by ring
      _ < (2 * s2 - c) / 2 := div_lt_div_of_pos_right
          (sub_lt_sub (mul_lt_mul_of_pos_left hs2_lo (by norm_num)) hc_hi) (by norm_num)
  have hz : 1 < (2 * s2 - c) / 2 := lt_trans (by norm_num) hb
  refine ⟨by rw [hX]; exact hz, ?_⟩
  unfold cubicG; rw [hX]
  have hXsq : (2 * s2) ^ 2 / 4 - 2 = 0 := by
    calc (2 * s2) ^ 2 / 4 - 2 = s2 * s2 - 2 := by ring
      _ = 2 - 2 := by rw [hsq2]
      _ = 0 := by ring
  rw [hXsq, zero_add]
  have ha : (1224 : R) / 1000 - (817 : R) / 4000 < α - c / 4 :=
    sub_lt_sub hα_lo (by
      calc c / 4 < ((817 : R) / 1000) / 4 := div_lt_div_of_pos_right hc_hi (by norm_num)
        _ = (817 : R) / 4000 := by norm_num)
  have hprod : 1 < (α - c / 4) * ((2 * s2 - c) / 2) :=
    calc (1 : R) < ((1224 : R) / 1000 - (817 : R) / 4000) * ((1414 : R) / 1000 - (817 : R) / 2000) := by norm_num
      _ < (α - c / 4) * ((2 * s2 - c) / 2) := mul_lt_mul'' ha hb (by norm_num) (by norm_num)
  have heq : (α * c - c ^ 2 / 4) * ((2 * s2 - c) / 2) - c =
      c * ((α - c / 4) * ((2 * s2 - c) / 2) - 1) := by ring
  rw [heq]
  exact mul_pos hc0 (sub_pos.mpr hprod)

/-- Section 4: Algebraic identity for the second line of (5). -/
theorem direct_leaf_sqrt_id {s2 su s2u u d : R}
    (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    (hsu : 0 ≤ su) (hsqu : su * su = u / d)
    (hs2u : 0 ≤ s2u) (hsq2u : s2u * s2u = 2 * u / d) :
    (s2 + su) * (s2 + su) = 2 + u / d + 2 * s2u := by
  have hmul : s2 * su = s2u := by
    have h1 : (s2 * su) * (s2 * su) = s2u * s2u := by
      calc (s2 * su) * (s2 * su) = (s2 * s2) * (su * su) := by ring
        _ = 2 * (u / d) := by rw [hsq2, hsqu]
        _ = 2 * u / d := by ring
        _ = s2u * s2u := hsq2u.symm
    have hnonneg_eq : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → x * x = y * y → x = y := by
      intro x y hx hy hsq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt_sq : x * x < y * y := by
          by_cases hx0 : x = 0
          · rw [hx0, zero_mul]; exact mul_pos (hx0 ▸ hlt) (hx0 ▸ hlt)
          · exact mul_lt_mul hlt (le_of_lt hlt) (lt_of_le_of_ne hx (Ne.symm hx0)) hy
        exact ne_of_lt hlt_sq hsq
      · have hgt_sq : y * y < x * x := by
          by_cases hy0 : y = 0
          · rw [hy0, zero_mul]; exact mul_pos (hy0 ▸ hgt) (hy0 ▸ hgt)
          · exact mul_lt_mul hgt (le_of_lt hgt) (lt_of_le_of_ne hy (Ne.symm hy0)) hx
        exact ne_of_gt hgt_sq hsq
    exact hnonneg_eq (mul_nonneg hs2 hsu) hs2u h1
  calc (s2 + su) * (s2 + su) = s2 * s2 + su * su + 2 * (s2 * su) := by ring
    _ = 2 + u / d + 2 * s2u := by rw [hsq2, hsqu, hmul]

/-- Section 4: Uniform lower bounds for u = 1 (d ≥ 9), u = 2 (d ≥ 3), and u ≥ 3 (d ≥ u). -/
theorem direct_leaf_large {s2 s3 : R}
    (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    (hs3 : 0 ≤ s3) (hsq3 : s3 * s3 = 3) :
    (3432 : R) / 10000 < 4 - 2 * s2 - (2 + 1 / (2 * s2)) / 3 ∧
    (3432 : R) / 10000 < 5 - 2 * s2 - (2 * s2 + 1 / 4) / s3 ∧
    (3432 : R) / 10000 < 6 - 2 * s2 - 2 - 1 / 6 := by
  obtain ⟨hlo, hhi⟩ := sqrt2_bounds hs2 hsq2
  have hs2_lo : (1414 : R) / 1000 < s2 := lt_trans (by norm_num) hlo
  have hs2_hi : s2 < (1415 : R) / 1000 := lt_trans hhi (by norm_num)
  have hs3_lo : (1732 : R) / 1000 < s3 := lt_sqrt_of_sq_lt hs3 (by norm_num) hsq3 (by norm_num)
  have h2s2_hi : 2 * s2 ≤ 2 * ((1415 : R) / 1000) := mul_le_mul_of_nonneg_left (le_of_lt hs2_hi) (by norm_num)
  have h2s2_lo : 2 * ((1414 : R) / 1000) ≤ 2 * s2 := mul_le_mul_of_nonneg_left (le_of_lt hs2_lo) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (2 + 1 / (2 * s2)) / 3 ≤ (2 + 1 / (2 * ((1414 : R) / 1000))) / 3 :=
      div_le_div_of_nonneg_right
        (add_le_add_left (div_le_div_pos_left (by norm_num) (by norm_num) h2s2_lo) 2) (by norm_num)
    calc (3432 : R) / 10000
        < 4 - 2 * ((1415 : R) / 1000) - (2 + 1 / (2 * ((1414 : R) / 1000))) / 3 := by norm_num
      _ ≤ 4 - 2 * s2 - (2 + 1 / (2 * s2)) / 3 := sub_le_sub (sub_le_sub_left h2s2_hi 4) h1
  · have h1 : (2 * s2 + 1 / 4) / s3 ≤ (2 * ((1415 : R) / 1000) + 1 / 4) / ((1732 : R) / 1000) :=
      div_le_div_nonneg (add_nonneg (mul_nonneg (by norm_num) hs2) (by norm_num))
        (add_le_add_right h2s2_hi _) (by norm_num) (le_of_lt hs3_lo)
    calc (3432 : R) / 10000
        < 5 - 2 * ((1415 : R) / 1000) - (2 * ((1415 : R) / 1000) + 1 / 4) / ((1732 : R) / 1000) := by norm_num
      _ ≤ 5 - 2 * s2 - (2 * s2 + 1 / 4) / s3 := sub_le_sub (sub_le_sub_left h2s2_hi 5) h1
  · calc (3432 : R) / 10000 < 6 - 2 * ((1415 : R) / 1000) - 2 - 1 / 6 := by norm_num
      _ ≤ 6 - 2 * s2 - 2 - 1 / 6 :=
        sub_le_sub_right (sub_le_sub_right (sub_le_sub_left h2s2_hi 6) 2) (1 / 6)

/-- Helper for Section 4's 27 finite pairs (d, k, m) with u = 1, 3 ≤ d ≤ 8. -/
lemma u1_pair_check {d k m sb sr bl bh rh need : R}
    (hd : 0 < d) (hbl_pos : 0 < bl) (hbh_nn : 0 ≤ bh) (hk_nn : 0 ≤ k)
    (hsb : 0 ≤ sb) (hsqb : sb * sb = 2 / d)
    (hsr : 0 ≤ sr) (hsqr : sr * sr = 1 + m / d + 2 / d + 2 * sb)
    (hbl : bl * bl < 2 / d) (hbh : 2 / d < bh * bh)
    (hrh_nn : 0 ≤ rh) (hrh : 1 + m / d + 2 / d + 2 * bh < rh * rh)
    (hnum : need < 4 - 2 * rh - k / (2 * d ^ 2 * bl)) :
    need < 4 - 2 * sr - k / (2 * d ^ 2 * sb) := by
  have hsb_lo : bl < sb := lt_sqrt_of_sq_lt hsb (le_of_lt hbl_pos) hsqb hbl
  have hsb_hi : sb < bh := sqrt_lt_of_sq_lt hsb hbh_nn hsqb hbh
  have hsr_hi : sr < rh := sqrt_lt_of_sq_lt hsr hrh_nn hsqr (lt_trans
    (add_lt_add_left (mul_lt_mul_of_pos_left hsb_hi (by norm_num)) _) hrh)
  have h2d2_pos : 0 < 2 * d ^ 2 := mul_pos (by norm_num) (pow_pos hd 2)
  have hfrac : k / (2 * d ^ 2 * sb) ≤ k / (2 * d ^ 2 * bl) :=
    div_le_div_pos_left hk_nn (mul_pos h2d2_pos hbl_pos)
      (mul_le_mul_of_nonneg_left (le_of_lt hsb_lo) (le_of_lt h2d2_pos))
  have h2sr : 2 * sr ≤ 2 * rh := mul_le_mul_of_nonneg_left (le_of_lt hsr_hi) (by norm_num)
  exact lt_of_lt_of_le hnum (sub_le_sub (sub_le_sub_left h2sr 4) hfrac)

/-- Section 4: First-line (5) check for all 27 pairs (d, k, m) with u = 1, 3 ≤ d ≤ 8. -/
theorem direct_leaf_u1_pair (d k : ℕ) (hd3 : 3 ≤ d) (hd8 : d ≤ 8) (hk1 : 1 ≤ k) (hkd : k < d)
    {sb sr : R} (hsb : 0 ≤ sb) (hsqb : sb * sb = 2 / (d : R))
    (hsr : 0 ≤ sr) (hsqr : sr * sr = 1 + ((d - 1 - k : ℕ) : R) / d + 2 / d + 2 * sb) :
    (if k = 1 ∧ d - 1 - k = 1 then (1100 : R) / 10000
     else if k = 1 ∧ d - 1 - k = 2 then (2500 : R) / 10000
     else if k = 2 ∧ d - 1 - k = 0 then (2200 : R) / 10000
     else (3432 : R) / 10000)
    < 4 - 2 * sr - (k : R) / (2 * (d : R) ^ 2 * sb) := by
  have hd_cases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 816 / 1000) (bh := 817 / 1000) (rh := 1907 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 816 / 1000) (bh := 817 / 1000) (rh := 1817 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 707 / 1000) (bh := 708 / 1000) (rh := 1849 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 707 / 1000) (bh := 708 / 1000) (rh := 1780 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 707 / 1000) (bh := 708 / 1000) (rh := 1708 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 632 / 1000) (bh := 633 / 1000) (rh := 1808 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 632 / 1000) (bh := 633 / 1000) (rh := 1752 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 632 / 1000) (bh := 633 / 1000) (rh := 1693 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 632 / 1000) (bh := 633 / 1000) (rh := 1633 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 577 / 1000) (bh := 578 / 1000) (rh := 1777 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 577 / 1000) (bh := 578 / 1000) (rh := 1730 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 577 / 1000) (bh := 578 / 1000) (rh := 1681 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 577 / 1000) (bh := 578 / 1000) (rh := 1631 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 577 / 1000) (bh := 578 / 1000) (rh := 1578 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 534 / 1000) (bh := 535 / 1000) (rh := 1753 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 534 / 1000) (bh := 535 / 1000) (rh := 1712 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 534 / 1000) (bh := 535 / 1000) (rh := 1670 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 534 / 1000) (bh := 535 / 1000) (rh := 1627 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 534 / 1000) (bh := 535 / 1000) (rh := 1582 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 534 / 1000) (bh := 535 / 1000) (rh := 1536 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 499 / 1000) (bh := 501 / 1000) (rh := 1733 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 499 / 1000) (bh := 501 / 1000) (rh := 1697 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 499 / 1000) (bh := 501 / 1000) (rh := 1660 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 499 / 1000) (bh := 501 / 1000) (rh := 1622 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 499 / 1000) (bh := 501 / 1000) (rh := 1583 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 499 / 1000) (bh := 501 / 1000) (rh := 1543 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [Nat.reduceSub, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, Nat.cast_ofNat] at hsqb hsqr ⊢
      exact u1_pair_check (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsb hsqb hsr hsqr
        (bl := 499 / 1000) (bh := 501 / 1000) (rh := 1502 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Section 4: One-vertex core with u = 1 (d = 3, 4, 5 vs balanced double suns, and d = 6 vs 0.3432). -/
theorem one_vertex_core_u1
    {s2 s3 s5 s6 sv8 sr6 sr8 sr10 : R}
    (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    (hs3 : 0 ≤ s3) (hsq3 : s3 * s3 = 3)
    (hs5 : 0 ≤ s5) (hsq5 : s5 * s5 = 5)
    (hs6 : 0 ≤ s6) (hsq6 : s6 * s6 = 6)
    (hsv8 : 0 ≤ sv8) (hsqv8 : sv8 * sv8 = 1 / 6)
    (hsr6 : 0 ≤ sr6) (hsqr6 : sr6 * sr6 = 2 + 2 * (1 / 2) - 2 * (1 / 4))
    (hsr8 : 0 ≤ sr8) (hsqr8 : sr8 * sr8 = 2 + 2 * sv8 - 3 * (1 / 6))
    (hsr10 : 0 ≤ sr10) (hsqr10 : sr10 * sr10 = 2 + 2 * (1 / 3) - 4 * (1 / 9)) :
    ((4 - 2 * s2 - 2 / s3 > 16 / 1000) ∧ (6 - 2 * s2 - 2 * sr6 < 10 / 1000)) ∧
    ((4 - 2 * s2 - 2 / 2 > 171 / 1000) ∧ (6 - 2 * s2 - 2 * sr8 < 128 / 1000)) ∧
    ((4 - 2 * s2 - 2 / s5 > 277 / 1000) ∧ (6 - 2 * s2 - 2 * sr10 < 191 / 1000)) ∧
    (4 - 2 * s2 - 2 / s6 > 3432 / 10000) := by
  obtain ⟨hlo, hhi⟩ := sqrt2_bounds hs2 hsq2
  have h2p : (0 : R) < 2 := by norm_num
  have h2s2_lo : 2 * ((14142 : R) / 10000) ≤ 2 * s2 :=
    mul_le_mul_of_nonneg_left (le_of_lt (lt_trans (by norm_num) hlo)) (le_of_lt h2p)
  have h2s2_hi : 2 * s2 ≤ 2 * ((141422 : R) / 100000) :=
    mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hhi (by norm_num))) (le_of_lt h2p)
  have hs3_lo : (1732 : R) / 1000 ≤ s3 := le_of_lt (lt_sqrt_of_sq_lt hs3 (by norm_num) hsq3 (by norm_num))
  have hs5_lo : (2236 : R) / 1000 ≤ s5 := le_of_lt (lt_sqrt_of_sq_lt hs5 (by norm_num) hsq5 (by norm_num))
  have hs6_lo : (2449 : R) / 1000 ≤ s6 := le_of_lt (lt_sqrt_of_sq_lt hs6 (by norm_num) hsq6 (by norm_num))
  have hsv8_lo : (408248 : R) / 1000000 < sv8 := lt_sqrt_of_sq_lt hsv8 (by norm_num) hsqv8 (by norm_num)
  have hsr6_lo : (1581 : R) / 1000 ≤ sr6 := le_of_lt (lt_sqrt_of_sq_lt hsr6 (by norm_num) hsqr6 (by norm_num))
  have hsr8_lo : (1522 : R) / 1000 ≤ sr8 := le_of_lt (lt_sqrt_of_sq_lt hsr8 (by norm_num) hsqr8 (by
    calc ((1522 : R) / 1000) * ((1522 : R) / 1000)
        < 2 + 2 * ((408248 : R) / 1000000) - 3 * (1 / 6) := by norm_num
      _ ≤ 2 + 2 * sv8 - 3 * (1 / 6) :=
        sub_le_sub_right (add_le_add_left (mul_le_mul_of_nonneg_left (le_of_lt hsv8_lo) (le_of_lt h2p)) 2) _))
  have hsr10_lo : (14907 : R) / 10000 ≤ sr10 := le_of_lt (lt_sqrt_of_sq_lt hsr10 (by norm_num) hsqr10 (by norm_num))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · calc (16 : R) / 1000 < 4 - 2 * ((141422 : R) / 100000) - 2 / ((1732 : R) / 1000) := by norm_num
      _ ≤ 4 - 2 * s2 - 2 / s3 :=
        sub_le_sub (sub_le_sub_left h2s2_hi 4) (div_le_div_pos_left (by norm_num) (by norm_num) hs3_lo)
  · calc 6 - 2 * s2 - 2 * sr6
        ≤ 6 - 2 * ((14142 : R) / 10000) - 2 * ((1581 : R) / 1000) :=
          sub_le_sub (sub_le_sub_left h2s2_lo 6) (mul_le_mul_of_nonneg_left hsr6_lo (le_of_lt h2p))
      _ < (10 : R) / 1000 := by norm_num
  · calc (171 : R) / 1000 < 4 - 2 * ((141422 : R) / 100000) - 2 / 2 := by norm_num
      _ ≤ 4 - 2 * s2 - 2 / 2 := sub_le_sub_right (sub_le_sub_left h2s2_hi 4) (2 / 2)
  · calc 6 - 2 * s2 - 2 * sr8
        ≤ 6 - 2 * ((14142 : R) / 10000) - 2 * ((1522 : R) / 1000) :=
          sub_le_sub (sub_le_sub_left h2s2_lo 6) (mul_le_mul_of_nonneg_left hsr8_lo (le_of_lt h2p))
      _ < (128 : R) / 1000 := by norm_num
  · calc (277 : R) / 1000 < 4 - 2 * ((141422 : R) / 100000) - 2 / ((2236 : R) / 1000) := by norm_num
      _ ≤ 4 - 2 * s2 - 2 / s5 :=
        sub_le_sub (sub_le_sub_left h2s2_hi 4) (div_le_div_pos_left (by norm_num) (by norm_num) hs5_lo)
  · calc 6 - 2 * s2 - 2 * sr10
        ≤ 6 - 2 * ((14142 : R) / 10000) - 2 * ((14907 : R) / 10000) :=
          sub_le_sub (sub_le_sub_left h2s2_lo 6) (mul_le_mul_of_nonneg_left hsr10_lo (le_of_lt h2p))
      _ < (191 : R) / 1000 := by norm_num
  · calc (3432 : R) / 10000 < 4 - 2 * ((141422 : R) / 100000) - 2 / ((2449 : R) / 1000) := by norm_num
      _ ≤ 4 - 2 * s2 - 2 / s6 :=
        sub_le_sub (sub_le_sub_left h2s2_hi 4) (div_le_div_pos_left (by norm_num) (by norm_num) hs6_lo)

/-- Section 5: Branch degree k ≥ 4 is excluded. -/
theorem branch_k_ge_4_excluded {s2 : R} (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    {k p : ℕ} (hk : 4 ≤ k) (hp : p ≤ 1) :
    3 - 2 * s2 < (9 : R) / 100 * p + ((k : R) - p - 1) / 16 := by
  have hd := (delta_bounds hs2 hsq2).2.1
  have hk' : (4 : R) ≤ k := by exact_mod_cast hk
  have hp_cases : p = 0 ∨ p = 1 := by omega
  rcases hp_cases with rfl | rfl
  · simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add]
    calc 3 - 2 * s2 < (1716 : R) / 10000 := hd
      _ < ((4 : R) - 1) / 16 := by norm_num
      _ ≤ ((k : R) - 1) / 16 := div_le_div_of_nonneg_right (sub_le_sub_right hk' 1) (by norm_num)
  · simp only [Nat.cast_one, mul_one]
    calc 3 - 2 * s2 < (1716 : R) / 10000 := hd
      _ < (9 : R) / 100 + ((4 : R) - 1 - 1) / 16 := by norm_num
      _ ≤ (9 : R) / 100 + ((k : R) - 1 - 1) / 16 :=
        add_le_add_left (div_le_div_of_nonneg_right (sub_le_sub_right (sub_le_sub_right hk' 1) 1) (by norm_num)) _

/-- Section 5: Nine-vertex core bound (no branch, 0 ≤ p ≤ 3). -/
theorem core_size_lt_ten_no_branch {s2 : R} (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    {p : ℕ} (hp : p ≤ 3) :
    2 + 2 * (p : R) + 16 * (2 * (3 - 2 * s2) - (9 : R) / 100 * p) < 10 := by
  have hd := le_of_lt (delta_bounds hs2 hsq2).2.1
  have h16 : 16 * (2 * (3 - 2 * s2) - (9 : R) / 100 * p) ≤
      16 * (2 * ((1716 : R) / 10000) - (9 : R) / 100 * p) :=
    mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hd (by norm_num)) _) (by norm_num)
  have hstep : 2 + 2 * (p : R) + 16 * (2 * (3 - 2 * s2) - (9 : R) / 100 * p) ≤
      2 + 2 * (p : R) + 16 * (2 * ((1716 : R) / 10000) - (9 : R) / 100 * p) :=
    add_le_add_left h16 _
  have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl <;>
    exact lt_of_le_of_lt hstep (by norm_num)

/-- Section 5: Nine-vertex core bound (one branch, p ∈ {0, 1}). -/
theorem core_size_lt_ten_one_branch {s2 : R} (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    {p : ℕ} (hp : p ≤ 1) :
    5 + 3 * (p : R) + 16 * ((3 - 2 * s2) - (9 : R) / 100 * p) < 10 := by
  have hd := le_of_lt (delta_bounds hs2 hsq2).2.1
  have h16 : 16 * ((3 - 2 * s2) - (9 : R) / 100 * p) ≤
      16 * (((1716 : R) / 10000) - (9 : R) / 100 * p) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hd _) (by norm_num)
  have hstep : 5 + 3 * (p : R) + 16 * ((3 - 2 * s2) - (9 : R) / 100 * p) ≤
      5 + 3 * (p : R) + 16 * (((1716 : R) / 10000) - (9 : R) / 100 * p) :=
    add_le_add_left h16 _
  have hp_cases : p = 0 ∨ p = 1 := by omega
  rcases hp_cases with rfl | rfl <;>
    exact lt_of_le_of_lt hstep (by norm_num)

/-- Section 6: Every even convex function on a strictly ordered field is nondecreasing on [0, ∞). -/
theorem even_convex_monotone_nonneg {f : R → R}
    (heven : ∀ x, f (-x) = f x)
    (hconv : ∀ x y t : R, 0 ≤ t → t ≤ 1 → f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y)
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    f a ≤ f b := by
  by_cases hb0 : b = 0
  · subst hb0; have : a = 0 := le_antisymm hab ha; subst this; exact le_rfl
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have h2b_pos : 0 < 2 * b := mul_pos (by norm_num) hb_pos
  set t : R := (b + a) / (2 * b)
  have ht0 : 0 ≤ t := div_nonneg (add_nonneg hb ha) (le_of_lt h2b_pos)
  have ht1 : t ≤ 1 := div_le_one_of_le h2b_pos (by
    calc b + a ≤ b + b := add_le_add_left hab b
      _ = 2 * b := by ring)
  have hcomb : t * b + (1 - t) * (-b) = a := by
    have hne : b ≠ 0 := ne_of_gt hb_pos
    dsimp [t]
    calc (b + a) / (2 * b) * b + (1 - (b + a) / (2 * b)) * -b
        = 2 * ((b + a) / (2 * b) * b) - b := by ring
      _ = (b + a) / (2 * b) * (2 * b) - b := by ring
      _ = (b + a) - b := by rw [mul_div_eq_left (ne_of_gt h2b_pos)]
      _ = a := by ring
  have h := hconv b (-b) t ht0 ht1
  rw [hcomb, heven] at h
  calc f a ≤ t * f b + (1 - t) * f b := h
    _ = f b := by ring

/-- Section 7: Balanced double-sun index formula for every even n ≥ 2. -/
theorem benchmark_balance (n : ℕ) (hn : 2 ≤ n) (heven : n % 2 = 0) :
    let p := (n - 2) / 4
    let q := (n - 2) / 2 - p
    2 * p + 2 * q + 2 = n ∧ p ≤ q ∧ q ≤ p + 1 := by
  omega

/-- Section 7: Rational diagonal similarity Y = H₀^(-1/2) W H₀^(-1/2) on every edge class. -/
theorem rational_similarity_edges {li fi s2 sl slj sf s2w sw : R}
    (hs2 : 0 < s2) (hsq2 : s2 * s2 = 2)
    (hsl : 0 < sl) (hsql : sl * sl = li)
    (hslj : 0 < slj)
    (hsf : 0 < sf) (hsqf : sf * sf = fi)
    (hs2w : 0 < s2w) (hsq2w : s2w * s2w = 2 * (li * fi))
    (hsw : 0 < sw) (hsqw : sw * sw = li * fi) :
    (1 / (sl * slj) * (sl * slj) = 1) ∧
    ((li * fi) / (sl * s2w) = sf / s2) ∧
    ((li * fi) / (s2w * sw) = 1 / s2) := by
  have h2w : s2w = s2 * sw := pos_sq_eq hs2w (mul_pos hs2 hsw) (by
    calc s2w * s2w = 2 * (li * fi) := hsq2w
      _ = (s2 * s2) * (sw * sw) := by rw [hsq2, hsqw]
      _ = (s2 * sw) * (s2 * sw) := by ring)
  have hw : sw = sl * sf := pos_sq_eq hsw (mul_pos hsl hsf) (by
    calc sw * sw = li * fi := hsqw
      _ = (sl * sl) * (sf * sf) := by rw [hsql, hsqf]
      _ = (sl * sf) * (sl * sf) := by ring)
  refine ⟨?_, ?_, ?_⟩
  · exact one_div_mul_cancel (ne_of_gt (mul_pos hsl hslj))
  · rw [h2w, hw, ← hsql, ← hsqf, div_eq_div_iff (ne_of_gt (mul_pos hsl (mul_pos hs2 (mul_pos hsl hsf))))
      (ne_of_gt hs2)]
    ring
  · rw [h2w, ← hsqw, div_eq_div_iff (ne_of_gt (mul_pos (mul_pos hs2 hsw) hsw)) (ne_of_gt hs2)]
    ring

end Helpers

#print axioms RandicAnalytic.sqrt2_bounds
#print axioms RandicAnalytic.delta_bounds
#print axioms RandicAnalytic.double_sun_phi_strict_anti
#print axioms RandicAnalytic.balanced_double_sun_pos
#print axioms RandicAnalytic.common_neighbor_gain_ge
#print axioms RandicAnalytic.cubicG_pos_of_endpoints
#print axioms RandicAnalytic.cubic_table_row1
#print axioms RandicAnalytic.cubic_table_row2
#print axioms RandicAnalytic.cubic_table_row3
#print axioms RandicAnalytic.cubic_k_ge_3
#print axioms RandicAnalytic.direct_leaf_sqrt_id
#print axioms RandicAnalytic.direct_leaf_large
#print axioms RandicAnalytic.direct_leaf_u1_pair
#print axioms RandicAnalytic.one_vertex_core_u1
#print axioms RandicAnalytic.branch_k_ge_4_excluded
#print axioms RandicAnalytic.core_size_lt_ten_no_branch
#print axioms RandicAnalytic.core_size_lt_ten_one_branch
#print axioms RandicAnalytic.even_convex_monotone_nonneg
#print axioms RandicAnalytic.benchmark_balance
#print axioms RandicAnalytic.rational_similarity_edges

end RandicAnalytic
