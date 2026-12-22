import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Extended Lean 4 formalization closing the algebraic, monotonicity,
Schur-complement, Hermitian-inner-product, sign-flip domination,
handshaking, parity, and Descartes-gap lemmas reachable within the local
WilsonLean419 Mathlib cache (no `Data.Real`, `Analysis`, `Polynomial`,
`SimpleGraph`, `linarith`, `nlinarith`, or `field_simp` oleans are required).
-/

namespace RandicRefExtended

section FieldLemmas

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

lemma le_sqrt_of_sq_le' {s a b : R} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hsq : s * s = a) (h : b * b ≤ a) : b ≤ s := by
  by_contra hnb
  have hlt : s < b := lt_of_not_ge hnb
  have hmul : s * s < b * b := by
    by_cases hs0 : s = 0
    · rw [hs0, zero_mul]; exact mul_pos (hs0 ▸ hlt) (hs0 ▸ hlt)
    · exact mul_lt_mul hlt (le_of_lt hlt) (lt_of_le_of_ne hs (Ne.symm hs0)) hb
  exact not_le_of_gt (hsq ▸ hmul) h

lemma sqrt_lt_of_sq_lt' {s a b : R} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hsq : s * s = a) (h : a < b * b) : s < b := by
  by_contra hnb
  have hle : b ≤ s := le_of_not_lt hnb
  exact not_le_of_gt h (hsq ▸ mul_le_mul hle hle hb hs)

lemma lt_sqrt_of_sq_lt' {s a b : R} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hsq : s * s = a) (h : b * b < a) : b < s := by
  by_contra hnb
  have hle : s ≤ b := le_of_not_lt hnb
  exact not_le_of_gt h (hsq ▸ mul_le_mul hle hle hs hb)

lemma pos_sq_eq' {x y : R} (hx : 0 < x) (hy : 0 < y) (hsq : x * x = y * y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (mul_lt_mul hlt (le_of_lt hlt) hx (le_of_lt hy)) hsq
  · exact ne_of_gt (mul_lt_mul hgt (le_of_lt hgt) hy (le_of_lt hx)) hsq

lemma div_le_div_nonneg' {a b c d : R} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < d) (hdc : d ≤ c) :
    a / c ≤ b / d := by
  have hc : 0 < c := lt_of_lt_of_le hd hdc
  rw [div_le_div_iff₀ hc hd]
  exact mul_le_mul hab hdc (le_of_lt hd) (le_trans ha hab)

lemma div_le_div_pos_left' {a b c : R} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b :=
  div_le_div_nonneg' ha le_rfl hb hbc

lemma sqrt2_enclosure {s2 : R} (hs : 0 ≤ s2) (hsq : s2 * s2 = 2) :
    (14142135 : R) / 10000000 < s2 ∧ s2 < (14142136 : R) / 10000000 :=
  ⟨lt_sqrt_of_sq_lt' hs (by norm_num) hsq (by norm_num),
   sqrt_lt_of_sq_lt' hs (by norm_num) hsq (by norm_num)⟩

/-- Section 1: Among pairs with fixed sum `p + q = p' + q' = h`, balanced pairs
    (`|p - q| ≤ 1`) uniquely maximize `(p + 1)(q + 1)` over all unbalanced pairs. -/
theorem double_sun_balanced_unique_prod {p q p' q' : ℕ}
    (hsum : p' + q' = p + q)
    (hbal_pq : p ≤ q + 1) (hbal_qp : q ≤ p + 1)
    (hunbal : p' > q' + 1 ∨ q' > p' + 1) :
    (p' + 1) * (q' + 1) < (p + 1) * (q + 1) := by
  have h1 : (4 : ℤ) ≤ ((p' : ℤ) - q') * ((p' : ℤ) - q') := by
    rcases hunbal with h | h
    · have hd : (2 : ℤ) ≤ (p' : ℤ) - q' := by omega
      exact le_trans (by norm_num : (4 : ℤ) ≤ 2 * 2) (mul_le_mul hd hd (by norm_num) (by omega))
    · have hd : (2 : ℤ) ≤ (q' : ℤ) - p' := by omega
      have heq : ((p' : ℤ) - q') * ((p' : ℤ) - q') = ((q' : ℤ) - p') * ((q' : ℤ) - p') := by ring
      rw [heq]
      exact le_trans (by norm_num : (4 : ℤ) ≤ 2 * 2) (mul_le_mul hd hd (by norm_num) (by omega))
  have h2 : ((p : ℤ) - q) * ((p : ℤ) - q) ≤ 1 := by
    have hlo : (-1 : ℤ) ≤ (p : ℤ) - q := by omega
    have hhi : (p : ℤ) - q ≤ 1 := by omega
    have hprod : 0 ≤ (1 - ((p : ℤ) - q)) * (1 + ((p : ℤ) - q)) :=
      mul_nonneg (by omega) (by omega)
    have hid : 1 - ((p : ℤ) - q) * ((p : ℤ) - q) = (1 - ((p : ℤ) - q)) * (1 + ((p : ℤ) - q)) := by ring
    omega
  have hs : (p' : ℤ) + q' = (p : ℤ) + q := by exact_mod_cast hsum
  have hid_p : 4 * (((p : ℤ) + 1) * ((q : ℤ) + 1)) =
      ((p : ℤ) + q + 2) * ((p : ℤ) + q + 2) - ((p : ℤ) - q) * ((p : ℤ) - q) := by ring
  have hid_p' : 4 * (((p' : ℤ) + 1) * ((q' : ℤ) + 1)) =
      ((p : ℤ) + q + 2) * ((p : ℤ) + q + 2) - ((p' : ℤ) - q') * ((p' : ℤ) - q') := by
    rw [← hs]; ring
  have hz : ((p' : ℤ) + 1) * ((q' : ℤ) + 1) < ((p : ℤ) + 1) * ((q : ℤ) + 1) := by omega
  exact_mod_cast hz

/-- Section 1: For `h ≥ 2`, any unbalanced double sun has strictly smaller `φ(v) = 2√v - hv`
    (hence strictly larger deficit) than the balanced double sun of the same order. -/
theorem double_sun_balance_strictly_better {p q p' q' : ℕ}
    (hh2 : 2 ≤ p + q)
    (hsum : p' + q' = p + q)
    (hbal_pq : p ≤ q + 1) (hbal_qp : q ≤ p + 1)
    (hunbal : p' > q' + 1 ∨ q' > p' + 1)
    {sv sv' : R}
    (hsv : 0 ≤ sv) (hsqv : sv * sv = 1 / (((p : R) + 1) * ((q : R) + 1)))
    (hsv' : 0 ≤ sv') (hsqv' : sv' * sv' = 1 / (((p' : R) + 1) * ((q' : R) + 1))) :
    2 * sv' - ((p' : R) + q') * (1 / (((p' : R) + 1) * ((q' : R) + 1))) <
    2 * sv - ((p : R) + q) * (1 / (((p : R) + 1) * ((q : R) + 1))) := by
  set h : R := (p : R) + (q : R)
  set v : R := 1 / (((p : R) + 1) * ((q : R) + 1))
  set v' : R := 1 / (((p' : R) + 1) * ((q' : R) + 1))
  have hh_cast : (p' : R) + (q' : R) = h := by dsimp [h]; exact_mod_cast hsum
  rw [hh_cast]
  have hp_pos : (0 : R) < ((p : R) + 1) * ((q : R) + 1) :=
    mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg p) zero_lt_one)
            (add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) zero_lt_one)
  have hp'_pos : (0 : R) < ((p' : R) + 1) * ((q' : R) + 1) :=
    mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg p') zero_lt_one)
            (add_pos_of_nonneg_of_pos (Nat.cast_nonneg q') zero_lt_one)
  have hprod_lt : ((p' : R) + 1) * ((q' : R) + 1) < ((p : R) + 1) * ((q : R) + 1) := by
    exact_mod_cast double_sun_balanced_unique_prod hsum hbal_pq hbal_qp hunbal
  have hv_lt : v < v' := by
    dsimp [v, v']; rw [div_lt_div_iff₀ hp_pos hp'_pos]; simpa using hprod_lt
  have h2pos : (0 : R) < 2 := by norm_num
  have hh_ge2 : (2 : R) ≤ h := by dsimp [h]; exact_mod_cast hh2
  have hh_pos : (0 : R) < h := lt_of_lt_of_le h2pos hh_ge2
  have hh2_pos : (0 : R) < h + 2 := add_pos hh_pos h2pos
  have hamgm : 4 * (((p : R) + 1) * ((q : R) + 1)) ≤ (h + 2) ^ 2 := by
    have hid : (h + 2) ^ 2 - 4 * (((p : R) + 1) * ((q : R) + 1)) = ((p : R) - q) ^ 2 := by
      dsimp [h]; ring
    exact sub_nonneg.mp (hid ▸ sq_nonneg ((p : R) - q))
  have hv_ge : 4 / (h + 2) ^ 2 ≤ v := by
    dsimp [v]; rw [div_le_div_iff₀ (pow_pos hh2_pos 2) hp_pos]
    simpa [mul_comm] using hamgm
  have hsv_ge : 2 / (h + 2) ≤ sv := by
    refine le_sqrt_of_sq_le' hsv (div_nonneg (le_of_lt h2pos) (le_of_lt hh2_pos)) hsqv ?_
    have heq : 2 / (h + 2) * (2 / (h + 2)) = 4 / (h + 2) ^ 2 := by
      rw [div_mul_div_comm, sq]; norm_num
    rw [heq]; exact hv_ge
  have hsv_lt : sv < sv' := lt_sqrt_of_sq_lt' hsv' hsv hsqv' (hsqv.symm ▸ hv_lt)
  have hsum_gt : 4 / (h + 2) < sv + sv' :=
    calc 4 / (h + 2) = 2 / (h + 2) + 2 / (h + 2) := by ring
      _ ≤ sv + sv := add_le_add hsv_ge hsv_ge
      _ < sv + sv' := add_lt_add_left hsv_lt sv
  have htwo_le : (2 : R) ≤ 4 * h / (h + 2) := by
    rw [le_div_iff₀ hh2_pos]
    calc (2 : R) * (h + 2) = 2 * h + 2 * 2 := by ring
      _ ≤ 2 * h + 2 * h := add_le_add_left (mul_le_mul_of_nonneg_left hh_ge2 (le_of_lt h2pos)) (2 * h)
      _ = 4 * h := by ring
  have hfactor : 2 < h * (sv + sv') :=
    calc (2 : R) ≤ 4 * h / (h + 2) := htwo_le
      _ = h * (4 / (h + 2)) := by ring
      _ < h * (sv + sv') := mul_lt_mul_of_pos_left hsum_gt hh_pos
  have hdiff : (2 * sv - h * v) - (2 * sv' - h * v') = (sv' - sv) * (h * (sv + sv') - 2) := by
    rw [← hsqv, ← hsqv']; ring
  exact sub_pos.mp (hdiff ▸ mul_pos (sub_pos.mpr hsv_lt) (sub_pos.mpr hfactor))

/-- Section 4: Full monotonicity of line 2 of eq. (5) in `d` (for fixed `u ≥ 1`). -/
theorem direct_leaf_line2_monotone_d {s2 u sd1 sd2 su s2u : R}
    (hsu : 0 ≤ su) (hs2u : 0 < s2u) (hsd1 : 0 < sd1) (hsd12 : sd1 ≤ sd2) :
    3 + u - 2 * s2 - (2 * su + 1 / (2 * s2u)) / sd1 ≤
    3 + u - 2 * s2 - (2 * su + 1 / (2 * s2u)) / sd2 := by
  have hnum_nn : 0 ≤ 2 * su + 1 / (2 * s2u) :=
    add_nonneg (mul_nonneg (by norm_num) hsu)
      (div_nonneg zero_le_one (le_of_lt (mul_pos (by norm_num) hs2u)))
  exact sub_le_sub_left (div_le_div_pos_left' hnum_nn hsd1 hsd12) _

/-- Section 4: Uniform `> 0.3432` bound for ALL `u ≥ 3` and ALL `d ≥ u`. -/
theorem direct_leaf_u_ge_3_all {s2 s2u u d sd su : R}
    (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    (hu : 3 ≤ u) (hd : u ≤ d)
    (hsu : 0 ≤ su) (hsqu : su * su = u)
    (hsd : 0 < sd) (hsqd : sd * sd = d)
    (hs2u : 0 < s2u) (hsq2u : s2u * s2u = 2 * u) :
    (3432 : R) / 10000 < 3 + u - 2 * s2 - (2 * su + 1 / (2 * s2u)) / sd := by
  have hs2_lo : (1414 : R) / 1000 < s2 := lt_trans (by norm_num) (sqrt2_enclosure hs2 hsq2).1
  have hs2_hi : s2 < (1415 : R) / 1000 := lt_trans (sqrt2_enclosure hs2 hsq2).2 (by norm_num)
  have hs2_pos : 0 < s2 := lt_trans (by norm_num) hs2_lo
  have hsu_pos : 0 < su := lt_of_lt_of_le zero_lt_one
    (le_sqrt_of_sq_le' hsu zero_le_one hsqu (by calc (1 : R) * 1 = 1 := by norm_num
      _ ≤ 3 := by norm_num
      _ ≤ u := hu))
  have hsu_le_sd : su ≤ sd := le_sqrt_of_sq_le' (le_of_lt hsd) hsu hsqd (hsqu.symm ▸ hd)
  have hs2u_eq : s2u = s2 * su := pos_sq_eq' hs2u (mul_pos hs2_pos hsu_pos) (by
    rw [hsq2u]
    calc 2 * u = (s2 * s2) * (su * su) := by rw [hsq2, hsqu]
      _ = (s2 * su) * (s2 * su) := by ring)
  have hnum_nn : 0 ≤ 2 * su + 1 / (2 * s2u) :=
    add_nonneg (mul_nonneg (by norm_num) hsu)
      (div_nonneg zero_le_one (le_of_lt (mul_pos (by norm_num) hs2u)))
  have hstep1 : (2 * su + 1 / (2 * s2u)) / sd ≤ (2 * su + 1 / (2 * s2u)) / su :=
    div_le_div_pos_left' hnum_nn hsu_pos hsu_le_sd
  have hstep2 : (2 * su + 1 / (2 * s2u)) / su = 2 + 1 / (2 * s2 * u) := by
    have hsu_ne : su ≠ 0 := ne_of_gt hsu_pos
    have hs2_ne : s2 ≠ 0 := ne_of_gt hs2_pos
    rw [hs2u_eq, add_div, mul_div_cancel_right₀ 2 hsu_ne, div_div,
        show 2 * (s2 * su) * su = 2 * s2 * (su * su) by ring, hsqu]
  have hterm_le : 1 / (2 * s2 * u) ≤ 1 / 6 := by
    have hden_ge : (6 : R) ≤ 2 * s2 * u :=
      calc (6 : R) = 2 * 1 * 3 := by norm_num
        _ ≤ 2 * s2 * u := mul_le_mul (mul_le_mul_of_nonneg_left (le_of_lt (lt_trans (by norm_num) hs2_lo)) (by norm_num))
            hu (by norm_num) (mul_nonneg (by norm_num) hs2)
    exact div_le_div_pos_left' zero_le_one (by norm_num) hden_ge
  have h2s2_hi : 2 * s2 ≤ 2 * ((1415 : R) / 1000) := mul_le_mul_of_nonneg_left (le_of_lt hs2_hi) (by norm_num)
  calc (3432 : R) / 10000
      < 3 + 3 - 2 * ((1415 : R) / 1000) - (2 + 1 / 6) := by norm_num
    _ ≤ 3 + u - 2 * s2 - (2 + 1 / (2 * s2 * u)) :=
        sub_le_sub (sub_le_sub (add_le_add_left hu 3) h2s2_hi) (add_le_add_left hterm_le 2)
    _ = 3 + u - 2 * s2 - (2 * su + 1 / (2 * s2u)) / su := by rw [hstep2]
    _ ≤ 3 + u - 2 * s2 - (2 * su + 1 / (2 * s2u)) / sd := sub_le_sub_left hstep1 _

/-- Section 4: Uniform `> 0.3432` bound for ALL `u = 2, d ≥ 3` and ALL `u = 1, d ≥ 9`. -/
theorem direct_leaf_u2_u1_all {s2 sd d : R}
    (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    (hsd : 0 < sd) (hsqd : sd * sd = d) :
    (3 ≤ d → (3432 : R) / 10000 < 5 - 2 * s2 - (2 * s2 + 1 / 4) / sd) ∧
    (9 ≤ d → (3432 : R) / 10000 < 4 - 2 * s2 - (2 + 1 / (2 * s2)) / sd) := by
  have hs2_lo : (1414 : R) / 1000 < s2 := lt_trans (by norm_num) (sqrt2_enclosure hs2 hsq2).1
  have hs2_hi : s2 < (1415 : R) / 1000 := lt_trans (sqrt2_enclosure hs2 hsq2).2 (by norm_num)
  have h2s2_hi : 2 * s2 ≤ 2 * ((1415 : R) / 1000) := mul_le_mul_of_nonneg_left (le_of_lt hs2_hi) (by norm_num)
  have h2s2_lo : 2 * ((1414 : R) / 1000) ≤ 2 * s2 := mul_le_mul_of_nonneg_left (le_of_lt hs2_lo) (by norm_num)
  refine ⟨fun hd3 => ?_, fun hd9 => ?_⟩
  · have hsd_ge : (1732 : R) / 1000 ≤ sd :=
      le_sqrt_of_sq_le' (le_of_lt hsd) (by norm_num) hsqd (le_trans (by norm_num) hd3)
    have hfrac : (2 * s2 + 1 / 4) / sd ≤ (2 * ((1415 : R) / 1000) + 1 / 4) / ((1732 : R) / 1000) :=
      div_le_div_nonneg' (add_nonneg (mul_nonneg (by norm_num) hs2) (by norm_num))
        (add_le_add_right h2s2_hi _) (by norm_num) hsd_ge
    calc (3432 : R) / 10000
        < 5 - 2 * ((1415 : R) / 1000) - (2 * ((1415 : R) / 1000) + 1 / 4) / ((1732 : R) / 1000) := by norm_num
      _ ≤ 5 - 2 * s2 - (2 * s2 + 1 / 4) / sd := sub_le_sub (sub_le_sub_left h2s2_hi 5) hfrac
  · have hsd_ge : (3 : R) ≤ sd :=
      le_sqrt_of_sq_le' (le_of_lt hsd) (by norm_num) hsqd (le_trans (by norm_num) hd9)
    have hinv : 1 / (2 * s2) ≤ 1 / (2 * ((1414 : R) / 1000)) :=
      div_le_div_pos_left' zero_le_one (by norm_num) h2s2_lo
    have hfrac : (2 + 1 / (2 * s2)) / sd ≤ (2 + 1 / (2 * ((1414 : R) / 1000))) / 3 :=
      div_le_div_nonneg' (add_nonneg (by norm_num) (div_nonneg zero_le_one (le_of_lt (mul_pos (by norm_num) (lt_trans (by norm_num) hs2_lo)))))
        (add_le_add_left hinv 2) (by norm_num) hsd_ge
    calc (3432 : R) / 10000
        < 4 - 2 * ((1415 : R) / 1000) - (2 + 1 / (2 * ((1414 : R) / 1000))) / 3 := by norm_num
      _ ≤ 4 - 2 * s2 - (2 + 1 / (2 * s2)) / sd := sub_le_sub (sub_le_sub_left h2s2_hi 4) hfrac

/-- Section 4: One-vertex core `u = 1` exceeds `0.3432` for ALL `d ≥ 6`. -/
theorem one_vertex_core_u1_all_ge_6 {s2 sd d : R}
    (hs2 : 0 ≤ s2) (hsq2 : s2 * s2 = 2)
    (hd6 : 6 ≤ d) (hsd : 0 < sd) (hsqd : sd * sd = d) :
    (3432 : R) / 10000 < 4 - 2 * s2 - 2 / sd := by
  have hs2_hi : s2 < (1415 : R) / 1000 := lt_trans (sqrt2_enclosure hs2 hsq2).2 (by norm_num)
  have h2s2_hi : 2 * s2 ≤ 2 * ((1415 : R) / 1000) := mul_le_mul_of_nonneg_left (le_of_lt hs2_hi) (by norm_num)
  have hsd_ge : (2449 : R) / 1000 ≤ sd :=
    le_sqrt_of_sq_le' (le_of_lt hsd) (by norm_num) hsqd (le_trans (by norm_num) hd6)
  have hdiv : 2 / sd ≤ 2 / ((2449 : R) / 1000) :=
    div_le_div_pos_left' (by norm_num) (by norm_num) hsd_ge
  calc (3432 : R) / 10000
      < 4 - 2 * ((1415 : R) / 1000) - 2 / ((2449 : R) / 1000) := by norm_num
    _ ≤ 4 - 2 * s2 - 2 / sd := sub_le_sub (sub_le_sub_left h2s2_hi 4) hdiv

/-- Section 7: Complete rational similarity identity covering ALL cases:
    core edges, direct-leaf edges, active arms (`f_i > 0`), and fictitious arms (`f_i = 0`). -/
theorem rational_similarity_edges_all {li fi s2 sl slj sf s2w sw : R}
    (hs2 : 0 < s2) (hsq2 : s2 * s2 = 2)
    (hsl : 0 < sl) (hsql : sl * sl = li)
    (hslj : 0 < slj)
    (hfi_nn : 0 ≤ fi) (hsf : 0 ≤ sf) (hsqf : sf * sf = fi)
    (hwi_def : (0 < fi → sw * sw = li * fi ∧ s2w * s2w = 2 * (li * fi)) ∧
               (fi = 0 → sw * sw = 1 ∧ s2w * s2w = 2))
    (hs2w : 0 < s2w) (hsw : 0 < sw) :
    (1 / (sl * slj) * (sl * slj) = 1) ∧
    (1 / (sl * 1) = 1 / sl) ∧
    ((li * fi) / (sl * s2w) = sf / s2) ∧
    ((if 0 < fi then li * fi else 1) / (s2w * sw) = 1 / s2) := by
  refine ⟨one_div_mul_cancel (ne_of_gt (mul_pos hsl hslj)), by rw [mul_one], ?_, ?_⟩
  · by_cases hpos : 0 < fi
    · obtain ⟨hsqw, hsq2w⟩ := hwi_def.1 hpos
      have hsf_pos : 0 < sf := lt_of_le_of_ne hsf (by
        intro h0; rw [← h0, zero_mul] at hsqf; exact ne_of_gt hpos hsqf.symm)
      have h2w : s2w = s2 * sw := pos_sq_eq' hs2w (mul_pos hs2 hsw) (by
        rw [hsq2w]
        calc 2 * (li * fi) = (s2 * s2) * (sw * sw) := by rw [hsq2, hsqw]
          _ = (s2 * sw) * (s2 * sw) := by ring)
      have hw : sw = sl * sf := pos_sq_eq' hsw (mul_pos hsl hsf_pos) (by
        rw [hsqw]
        calc li * fi = (sl * sl) * (sf * sf) := by rw [hsql, hsqf]
          _ = (sl * sf) * (sl * sf) := by ring)
      rw [h2w, hw, ← hsql, ← hsqf,
          div_eq_div_iff (ne_of_gt (mul_pos hsl (mul_pos hs2 (mul_pos hsl hsf_pos)))) (ne_of_gt hs2)]
      ring
    · have hf0 : fi = 0 := le_antisymm (le_of_not_gt hpos) hfi_nn
      have hsf0 : sf = 0 := mul_self_eq_zero.mp (hsqf.trans hf0)
      rw [hf0, hsf0, mul_zero, zero_div, zero_div]
  · by_cases hpos : 0 < fi
    · simp only [hpos, ↓reduceIte]
      obtain ⟨hsqw, hsq2w⟩ := hwi_def.1 hpos
      have h2w : s2w = s2 * sw := pos_sq_eq' hs2w (mul_pos hs2 hsw) (by
        rw [hsq2w]
        calc 2 * (li * fi) = (s2 * s2) * (sw * sw) := by rw [hsq2, hsqw]
          _ = (s2 * sw) * (s2 * sw) := by ring)
      rw [h2w, ← hsqw, div_eq_div_iff (ne_of_gt (mul_pos (mul_pos hs2 hsw) hsw)) (ne_of_gt hs2)]
      ring
    · simp only [hpos, ↓reduceIte]
      have hf0 : fi = 0 := le_antisymm (le_of_not_gt hpos) hfi_nn
      obtain ⟨hsqw, hsq2w⟩ := hwi_def.2 hf0
      have h2w : s2w = s2 * sw := pos_sq_eq' hs2w (mul_pos hs2 hsw) (by
        rw [hsq2w]
        calc (2 : R) = (s2 * s2) * (sw * sw) := by rw [hsq2, hsqw]; ring
          _ = (s2 * sw) * (s2 * sw) := by ring)
      rw [h2w, div_eq_div_iff (ne_of_gt (mul_pos (mul_pos hs2 hsw) hsw)) (ne_of_gt hs2), one_mul, one_mul]
      calc s2 = s2 * 1 := by ring
        _ = s2 * (sw * sw) := by rw [hsqw]
        _ = s2 * sw * sw := by ring

end FieldLemmas

section MatrixAndAlgebraicLemmas

/-- Section 2: Exact non-Hermitian bilinear-transpose Schur complement identities
    for the `2×2` arm block, `1×1` leaf block, and `4×4` local matrix `I + i x W_i`,
    proved over ANY commutative field `K` with `I^2 = -1`. -/
theorem schur_arm_2x2_and_local_W {K : Type*} [Field K]
    (I x c st sb : K) (hI : I * I = -1) (hden : 1 + x * x ≠ 0) :
    let arm : Matrix (Fin 2) (Fin 2) K := ![![1, I * x], ![I * x, 1]]
    let armInv : Matrix (Fin 2) (Fin 2) K :=
      (1 + x * x)⁻¹ • ![![1, -(I * x)], ![-(I * x), 1]]
    let W4 : Matrix (Fin 4) (Fin 4) K :=
      ![![1 + I * x * c, I * x * st, 0, I * x * sb],
        ![I * x * st, 1, I * x, 0],
        ![0, I * x, 1, 0],
        ![I * x * sb, 0, 0, 1]]
    arm.det = 1 + x * x ∧
    arm * armInv = 1 ∧
    -(I * x * st) * (armInv 0 0) * (I * x * st) = (st * st * x * x) / (1 + x * x) ∧
    -(I * x * sb) * (I * x * sb) = sb * sb * x * x ∧
    W4.det = (1 + x * x) * (1 + (st * st * x * x) / (1 + x * x) + sb * sb * x * x + I * x * c) := by
  have h1 : 1 - (I * x) * (I * x) = 1 + x * x := by
    calc 1 - (I * x) * (I * x) = 1 - (I * I) * (x * x) := by ring
      _ = 1 - (-1) * (x * x) := by rw [hI]
      _ = 1 + x * x := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]; exact h1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
    · calc (1 + x * x)⁻¹ + -(I * x * ((1 + x * x)⁻¹ * (I * x)))
          = (1 - (I * x) * (I * x)) * (1 + x * x)⁻¹ := by ring
        _ = (1 + x * x) * (1 + x * x)⁻¹ := by rw [h1]
        _ = 1 := mul_inv_cancel₀ hden
    · ring
    · ring
    · calc -(I * x * ((1 + x * x)⁻¹ * (I * x))) + (1 + x * x)⁻¹
          = (1 - (I * x) * (I * x)) * (1 + x * x)⁻¹ := by ring
        _ = (1 + x * x) * (1 + x * x)⁻¹ := by rw [h1]
        _ = 1 := mul_inv_cancel₀ hden
  · simp [Matrix.smul_apply]
    calc -(I * x * st * (1 + x * x)⁻¹ * (I * x * st))
        = -((I * I) * (st * st * x * x)) * (1 + x * x)⁻¹ := by ring
      _ = -((-1) * (st * st * x * x)) * (1 + x * x)⁻¹ := by rw [hI]
      _ = (st * st * x * x) / (1 + x * x) := by rw [div_eq_mul_inv]; ring
  · calc -(I * x * sb) * (I * x * sb) = -((I * I) * (sb * sb * x * x)) := by ring
      _ = -((-1) * (sb * sb * x * x)) := by rw [hI]
      _ = sb * sb * x * x := by ring
  · rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    have hlhs :
        (1 + I * x * c) * (1 - I * x * (I * x))
        - I * x * st * (I * x * st)
        - I * x * sb * (I * x * sb * (1 - I * x * (I * x)))
        = (1 + x * x) * (1 + I * x * c + sb * sb * x * x) + st * st * x * x := by
      have hterm_s : -(I * x * st * (I * x * st)) = st * st * x * x := by
        calc -(I * x * st * (I * x * st)) = -((I * I) * (st * st * x * x)) := by ring
          _ = -((-1) * (st * st * x * x)) := by rw [hI]
          _ = st * st * x * x := by ring
      have hterm_b : -(I * x * sb * (I * x * sb * (1 + x * x))) = (1 + x * x) * (sb * sb * x * x) := by
        calc -(I * x * sb * (I * x * sb * (1 + x * x))) = -((I * I) * ((1 + x * x) * (sb * sb * x * x))) := by ring
          _ = -((-1) * ((1 + x * x) * (sb * sb * x * x))) := by rw [hI]
          _ = (1 + x * x) * (sb * sb * x * x) := by ring
      have hmid : 1 - I * x * (I * x) = 1 + x * x := by
        calc 1 - I * x * (I * x) = 1 - (I * x) * (I * x) := by ring
          _ = 1 + x * x := h1
      rw [hmid]
      calc (1 + I * x * c) * (1 + x * x) - I * x * st * (I * x * st) - I * x * sb * (I * x * sb * (1 + x * x))
          = (1 + I * x * c) * (1 + x * x) + (-(I * x * st * (I * x * st))) + (-(I * x * sb * (I * x * sb * (1 + x * x)))) := by ring
        _ = (1 + I * x * c) * (1 + x * x) + st * st * x * x + (1 + x * x) * (sb * sb * x * x) := by rw [hterm_s, hterm_b]
        _ = (1 + x * x) * (1 + I * x * c + sb * sb * x * x) + st * st * x * x := by ring
    have hrhs :
        (1 + x * x) * (1 + st * st * x * x / (1 + x * x) + sb * sb * x * x + I * x * c)
        = (1 + x * x) * (1 + I * x * c + sb * sb * x * x) + st * st * x * x := by
      calc (1 + x * x) * (1 + st * st * x * x / (1 + x * x) + sb * sb * x * x + I * x * c)
          = (1 + x * x) * (1 + I * x * c + sb * sb * x * x) + (1 + x * x) * (st * st * x * x / (1 + x * x)) := by ring
        _ = (1 + x * x) * (1 + I * x * c + sb * sb * x * x) + st * st * x * x := by
            rw [mul_div_cancel₀ _ hden]
    calc _ = (1 + I * x * c) * (1 - I * x * (I * x)) - I * x * st * (I * x * st)
              - I * x * sb * (I * x * sb * (1 - I * x * (I * x))) := by
                simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl]; ring
      _ = (1 + x * x) * (1 + I * x * c + sb * sb * x * x) + st * st * x * x := hlhs
      _ = _ := hrhs.symm

/-- Section 3: Exact cancellation of the imaginary diagonal cross terms when `d_i = d_j`,
    and exact real contribution `cn * x^2` from common neighbors (using `I^2 = -1`). -/
theorem hermitian_ip_light_real_part {K : Type*} [CommRing K]
    (I x d_i d_j D_i D_j adj cn : K) (hI : I * I = -1) :
    cn * ((I * x) * (-(I * x))) + adj * (d_i * D_i * (-(I * x)) + (I * x) * (d_j * D_j)) =
    cn * (x * x) + adj * (I * x) * (d_j * D_j - d_i * D_i) := by
  have h1 : (I * x) * (-(I * x)) = x * x := by
    calc (I * x) * (-(I * x)) = -((I * I) * (x * x)) := by ring
      _ = -((-1) * (x * x)) := by rw [hI]
      _ = x * x := by ring
  rw [h1]; ring

/-- Section 6: Exact diagonal sign-flip conjugation identities for Domination.
    For center `0`, arm `(1, 2)`, direct leaf `3`, and neighbor core vertex `4`:
    - `D_y = diag(1, -1, -1, 1, 1)` negates `(0, 1)` and preserves `(1, 2)`, `(0, 3)`, `(0, 4)`.
    - `D_x = diag(-1, -1, -1, 1, 1)` negates `(0, 3)`, `(0, 4)` and preserves `(0, 1)`, `(1, 2)`. -/
theorem domination_sign_flips {K : Type*} [CommRing K]
    (x0 x4 y0 inv_s2 : K) :
    let M : Matrix (Fin 5) (Fin 5) K :=
      ![![0, y0 * inv_s2, 0, x0, x0 * x4],
        ![y0 * inv_s2, 0, inv_s2, 0, 0],
        ![0, inv_s2, 0, 0, 0],
        ![x0, 0, 0, 0, 0],
        ![x0 * x4, 0, 0, 0, 0]]
    let Dy : Matrix (Fin 5) (Fin 5) K := Matrix.diagonal ![1, -1, -1, 1, 1]
    let Dx : Matrix (Fin 5) (Fin 5) K := Matrix.diagonal ![-1, -1, -1, 1, 1]
    (Dy * M * Dy) 0 1 = -(y0 * inv_s2) ∧
    (Dy * M * Dy) 1 2 = inv_s2 ∧
    (Dy * M * Dy) 0 3 = x0 ∧
    (Dy * M * Dy) 0 4 = x0 * x4 ∧
    (Dx * M * Dx) 0 1 = y0 * inv_s2 ∧
    (Dx * M * Dx) 1 2 = inv_s2 ∧
    (Dx * M * Dx) 0 3 = -x0 ∧
    (Dx * M * Dx) 0 4 = -(x0 * x4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

end MatrixAndAlgebraicLemmas

section CombinatorialLemmas

/-- Section 1: Compression order identity and parity invariance `L ≡ n (mod 2)`. -/
theorem compression_order_and_parity (s sumM sumU : ℕ) :
    (s + 2 * sumM + sumU) % 2 = (3 * s + sumU) % 2 := by
  omega

/-- Section 5: Handshaking bound: with max degree ≤ 3 and at most one degree-3 vertex,
    `2|E| ≤ 2s + 1`, hence `|E| ≤ s` (so only trees and unicyclic graphs are possible). -/
theorem handshaking_le_s {s e c1 c2 c3 : ℕ}
    (hv : c1 + c2 + c3 = s)
    (hbranch : c3 ≤ 1)
    (hshake : c1 + 2 * c2 + 3 * c3 = 2 * e) :
    e ≤ s := by
  omega

/-- Section 6: Exact `10^4 * (1/16) = 625` and parity invariance `s + sumU ≡ n (mod 2)`. -/
theorem section6_constants :
    (10000 : ℚ) * (1 / 16) = 625 ∧
    ∀ s sumM sumU : ℕ, (s + 2 * sumM + sumU) % 2 = (s + sumU) % 2 := by
  refine ⟨by norm_num, fun s sumM sumU => by omega⟩

/-- Section 8: Descartes gap-parity lemma: across a gap of `g ≥ 1` powers between
    consecutive nonzero terms of signs `s₁, s₂ ∈ {-1, 1}`, the combined sign-variation
    count of `S(X)` and `S(-X)` is at most `g`. -/
theorem descartes_gap_le (g : ℕ) (hg : 1 ≤ g) (s1 s2 : ℤ)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    (if s1 * s2 = -1 then 1 else 0) +
    (if (-1 : ℤ) ^ g * s1 * s2 = -1 then 1 else 0) ≤ g := by
  rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : (-1 : ℤ) ^ (k + k) = 1 := by
      have : k + k = 2 * k := by omega
      rw [this, pow_mul]; norm_num
    rw [hpow, one_mul]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> (norm_num; try omega)
  · have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> (norm_num; try omega)

end CombinatorialLemmas

#print axioms RandicRefExtended.double_sun_balanced_unique_prod
#print axioms RandicRefExtended.double_sun_balance_strictly_better
#print axioms RandicRefExtended.direct_leaf_line2_monotone_d
#print axioms RandicRefExtended.direct_leaf_u_ge_3_all
#print axioms RandicRefExtended.direct_leaf_u2_u1_all
#print axioms RandicRefExtended.one_vertex_core_u1_all_ge_6
#print axioms RandicRefExtended.rational_similarity_edges_all
#print axioms RandicRefExtended.schur_arm_2x2_and_local_W
#print axioms RandicRefExtended.hermitian_ip_light_real_part
#print axioms RandicRefExtended.domination_sign_flips
#print axioms RandicRefExtended.compression_order_and_parity
#print axioms RandicRefExtended.handshaking_le_s
#print axioms RandicRefExtended.section6_constants
#print axioms RandicRefExtended.descartes_gap_le

end RandicRefExtended
