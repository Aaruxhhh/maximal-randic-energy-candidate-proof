import RandicActualBill
import RandicNoLeaves
import RandicTinyDuo
open SimpleGraph Finset Real
open scoped Classical
noncomputable section
namespace Randic.Pendant
open Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
    (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

theorem single_price {T : Type} [Fintype T] [DecidableEq T] (G : SimpleGraph T)
    [DecidableRel G.Adj] (hn : 3 < Fintype.card T) (w : Site) (hk : w.k = 0)
    (hu : 0 < w.u) (hd : 3 ≤ w.u+w.m) (he : Fintype.card T = 1+w.u+2*w.m)
    (hb : w.gamma ≤ deficit G) : Resolved G := by
  by_contra bad
  have limit : w.gamma < (3432:ℝ)/10000 := by
    linarith [delta_small,(competitive G hn bad).1]
  have d : w.d = ↑(w.u+w.m:ℕ) := by simp [Site.d,hk]
  have hp : 3 ≤ w.d := by rw [d];exact_mod_cast hd
  have aux : w.u = 1 ∧ w.u+w.m < 9 := by
    by_contra hh
    exact (not_lt_of_ge limit.le) (w.large hu (fun _ => hp) (fun h => by
      rw [d]; exact_mod_cast (by omega : 9 ≤ w.u+w.m)))
  have t := w.first hu
  have r := w.rad hu
  rw [hk,Nat.cast_zero,zero_div,sub_zero,aux.1,Nat.cast_one] at t
  rw [aux.1,Nat.cast_one,Real.sqrt_one] at r
  have q : 4-2*√2-2/√w.d ≤ w.gamma := by
    rw [show (2:ℝ)/√w.d = 2*(1/√w.d) by ring]
    linarith
  by_cases lo : 6 ≤ w.u+w.m
  · have h6 : 6 ≤ w.d := by rw [d]; exact_mod_cast lo
    have p : 0 < w.d := by linarith
    have b := RandicRefExtended.one_vertex_core_u1_all_ge_6 (Real.sqrt_nonneg _)
      (Real.mul_self_sqrt (by norm_num)) h6 (Real.sqrt_pos.mpr p) (Real.mul_self_sqrt p.le)
    linarith
  rw [d] at q
  exact bad (tiny_resolve G (w.u+w.m) (by omega) hd (by omega) (q.trans hb))

variable [DecidableEq L] [DecidableEq J]
theorem one (hs : Fintype.card C = 1)
    (hn : 3 < Fintype.card (Pieces C L J)) (hv : Valid H l a) :
    Resolved (ornament H l a) := by
  by_cases hl : Fintype.card L = 0
  · exact one_empty H l a hs hl
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hs
  let w := site H l a i
  have hk : H.degree i = 0 := by
    rw [count_adj];exact sum_eq_zero (fun j _ => by rw [hi j];simp)
  have ul : copies l i = Fintype.card L := by simp [copies,show ∀ j, l j = i from fun j => hi _]
  have ma : copies a i = Fintype.card J := by simp [copies,show ∀ j, a j = i from fun j => hi _]
  have hu : 0 < copies l i := by omega
  have hd := (hv i).2 hu
  rw [hk,zero_add] at hd
  have pos (j : C) : 0 < (site H l a j).d := by
    rw [hi j];unfold Site.d site; positivity
  obtain ⟨_,_,b⟩ := spanning_deficit H l a pos ∅ (by simp)
  have un : (univ : Finset C) = {i} := by ext j;simp [hi j]
  rw [un,sum_singleton] at b
  simp only [card_empty,Nat.zero_sub,Nat.cast_zero,zero_div,add_zero] at b
  refine single_price (ornament H l a) hn w hk hu hd ?_ b
  simp only [Pieces,Fintype.card_sum,w,site,hs,ul,ma]
  omega
#print axioms one
end Randic.Pendant
