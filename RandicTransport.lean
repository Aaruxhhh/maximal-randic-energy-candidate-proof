import RandicBill
open SimpleGraph Finset
namespace Randic.Grow
open Pendant Gram
open scoped Classical
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
    {H : SimpleGraph C} [DecidableRel H.Adj] (l : L → C) (a : J → C)
    {g : Shape} (hg : g ∈ shapes g.n) (hr : g.n ∈ List.range' 2 8)
    (e : skeleton g ≃g H)
omit [DecidableEq C] in
include hg hr in
theorem core_degree (i : CoreV g) : H.degree (e i) = (g.neighbors i).length := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp forests_checked _ hr) _ hg
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 i (by simp)
  rw [beq_iff_eq,Fin.sum_ofFn] at h
  rw [count_adj,← Equiv.sum_comp e.toEquiv]
  change (∑ j : CoreV g, if H.Adj (e i) (e j) then 1 else 0) = _
  simp only [e.map_rel_iff]
  refine Eq.trans ?_ h
  exact sum_congr rfl fun _ _ => ite_same _ _ _

include hg hr in
theorem gain_le (c : C → Nat) (h : ConstantOnEdges (common H) (light H l a) c) :
    gain g ((List.finRange g.n).filter fun i => cost H l a (e i) ≤ 40) ≤ bonus H l a c := by
  let P : CoreV g → Bool := fun i => cost H l a (e i) ≤ 40
  let s := (List.finRange g.n).filter P
  have mem (i) : P i = true ↔ e i ∈ light H l a := by simp [P,light]
  have adj (i) (hi : P i = true) (j) (hj : P j = true) (he : same g i j = true) :
      c (e i) = c (e j) := by
    by_cases ht : i = j
    · rw [ht]
    obtain ⟨k,_,hk⟩ := List.any_eq_true.mp he
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hk
    exact h _ ((mem i).mp hi) _ ((mem j).mp hj)
      ⟨e.injective.ne ht, e k,e.map_rel_iff.mpr hu,e.map_rel_iff.mpr hv⟩
  have t := forest_bound hg hr P (c ∘ e) adj
  have eq : s.toFinset.image e = light H l a := by
    ext x
    obtain ⟨i,rfl⟩ := e.surjective x
    simp [Finset.mem_image,e.injective.eq_iff,s,mem]
  have hcard := card_image_of_injective s.toFinset e.injective
  unfold bonus
  rw [← eq,image_image,hcard]
  exact Nat.le_sub_of_add_le' t

omit [DecidableEq C] in
theorem positive_degree (hc : H.Connected) (hn : 2 ≤ Fintype.card C) (i : C) :
    1 ≤ H.degree i := by
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hn i
  obtain ⟨v,hv⟩ := Pendant.neighbor hc hj.symm
  rw [← card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨v,(H.mem_neighborFinset i v).mpr hv⟩

theorem fits_mapped (v : CoreV g → Cell) (p : CoreV g → Nat × Nat)
    (h : ∀ i, (v i).lo ≤ (p i).1 ∧ (∀ b, (v i).hi = some b → (p i).1 ≤ b) ∧
      (v i).u = (p i).2) (xs : List (CoreV g)) : fits (xs.map v) (xs.map p) := by
  induction xs with
  | nil => trivial
  | cons i xs ih => exact ⟨(h i).1,(h i).2.1,(h i).2.2,ih⟩

include hg hr e in
theorem use_shape [DecidableEq L] [DecidableEq J] (hc : H.Connected) (hs : Sparse H)
    (c : C → Nat) (he : ConstantOnEdges (common H) (light H l a) c)
    (budget : (∑ i, cost H l a i) + 625 * bonus H l a c <
      cap (g.n + Fintype.card L))
    (keep : skip g (Fintype.card L) (∑ i, cost H l a i) = false) :
    Resolved (ornament H l a) := by
  let w := fun i : CoreV g => cost H l a (e i)
  let p := fun i : CoreV g => (copies a (e i),copies l (e i))
  have hsum : ∑ i, w i = ∑ i, cost H l a i := Equiv.sum_comp e.toEquiv (cost H l a)
  have pos : 2 ≤ Fintype.card C := by
    rw [← Fintype.card_congr e.toEquiv]
    simpa [CoreV] using (List.mem_range'_1.mp hr).1
  have ok (i : CoreV g) : ∃ v : Cell, (v,w i) ∈ options (g.neighbors i).length ∧
      v.lo ≤ (p i).1 ∧ (∀ b, v.hi = some b → (p i).1 ≤ b) ∧ v.u = (p i).2 := by
    obtain ⟨_,b,hb,ht⟩ := hs
    have h3 : H.degree (e i) ≤ 3 := by
      by_cases hi : e i = b
      · rwa [hi]
      exact (ht _ hi).trans (by decide)
    have hw : w i ≤ ∑ i, cost H l a i := single_le_sum (f := cost H l a)
      (fun _ _ => Nat.zero_le _) (mem_univ (e i))
    have ub (n) : cap n ≤ 3432 := by unfold cap;split <;> omega
    have h4 := budget.trans_le (ub _)
    have low : cost H l a (e i) < 3432 := by change w i < 3432; omega
    rw [← core_degree hg hr e i]
    exact score_option (positive_degree hc pos _) h3 low
  choose v ho hf using ok
  have hu : ∑ i, (v i).u = Fintype.card L := by
    simp_rw [show ∀ i, (v i).u = copies l (e i) from fun i => (hf i).2.2]
    exact (Equiv.sum_comp e.toEquiv (copies l)).trans (sum_copies l)
  have em := emit_start hg hr v w ho (by rwa [hu,hsum]) (by
    rw [hu,hsum]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (gain_le l a hg hr e c he)) _) budget)
  exact resolve_matching l a _ em (fits_mapped v p hf _) e
    (fun i => by simp [atP,← List.ofFn_eq_map,p])
    (fun i => by simp [atP,← List.ofFn_eq_map,p])
end Randic.Grow


