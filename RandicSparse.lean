import RandicDelete
import RandicReduction
namespace Randic
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

def Sparse (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  Fintype.card V ≤ 9 ∧ ∃ b, H.degree b ≤ 3 ∧ ∀ i, i ≠ b → H.degree i ≤ 2

theorem delta_lower : (1715:ℝ)/10000 < delta :=
  (RandicAnalytic.delta_bounds (Real.sqrt_nonneg 2) (Real.mul_self_sqrt (by norm_num))).1

theorem small_sparse (hc : H.Connected)
    (S : Finset V) (c : V → Nat) (he : ConstantOnEdges (common H) S c)
    (W : V → ℝ) (hn : ∀ i, 0 ≤ W i)
    (hb : ∀ i, 3 ≤ H.degree i → i ∉ S ∧ delta ≤ W i)
    (hp : ∀ i ∉ S, (9:ℝ)/100 ≤ W i)
    (hcst : (∑ i, W i) + ((S.card - (S.image c).card : Nat):ℝ)/16 < 2*delta) :
    Sparse H := by
  let T := univ \ S
  let f := S.card - (S.image c).card
  have hcard : S.card + T.card = Fintype.card V := by
    rw [show T = univ \ S from rfl,card_sdiff (subset_univ _),card_univ]
    exact Nat.add_sub_of_le (card_le_univ _)
  have hf : S.card = f + (S.image c).card := (Nat.sub_add_cancel card_image_le).symm
  have hc' : (∑ i, W i) + (f:ℝ)/16 < 2*delta := hcst
  have hd (d : Nat) (hm : ∀ i, (common H).degree i ≤ d) :
      (S.image c).card ≤ 2 + T.card * (d-1) := by
    have eq : univ \ T = S := by ext; simp [T]
    have h := delete_bound hc d hm T c (by rwa [eq])
    rwa [eq] at h
  have low (A : Finset V) (h : A ⊆ T) : (9:ℝ)/100 * A.card ≤ ∑ i ∈ A, W i := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => hp i (mem_sdiff.mp (h hi)).2
  have sub (A : Finset V) : ∑ i ∈ A, W i ≤ ∑ i, W i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)
  by_cases br : ∃ b, 3 ≤ H.degree b
  · obtain ⟨b,hb'⟩ := br
    have hbt : b ∈ T := mem_sdiff.mpr ⟨mem_univ _,(hb b hb').1⟩
    let p := (T.erase b).card
    have ht : T.card = p+1 := (card_erase_add_one hbt).symm
    have cost : delta + (9:ℝ)/100*p + (f:ℝ)/16 ≤ (∑ i,W i) + (f:ℝ)/16 := by
      apply add_le_add_right
      refine le_trans (add_le_add (hb b hb').2 (low _ (erase_subset b T))) ?_
      rw [add_sum_erase _ _ hbt]
      exact sub T
    have hp1 : p ≤ 1 := by
      by_cases h : p ≤ 1
      · exact h
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
      linarith [delta_small,Nat.cast_nonneg (α := ℝ) f]
    have cl := clique_budget S c he b (hb b hb').1
    have hb3 := max_core_degree hp1 (by omega : H.degree b ≤ f+p+1) hc' cost
    have hm (i) (hi : i ≠ b) : H.degree i ≤ 2 := by
      by_cases h : H.degree i ≤ 2
      · exact h
      have hpair : W i + W b ≤ ∑ j,W j := by
        simpa [hi] using sub {i,b}
      linarith [(hb b hb').2,(hb i (by omega)).2,Nat.cast_nonneg (α := ℝ) f]
    have dc := hd 3 (branch_degree b hb3 hm)
    have ht' := core_count_bound (b := 1) (p := p) (q := S.card) (f := f) hc'
      (by simpa using cost) (by omega) (by omega)
    exact ⟨by omega,b,hb3,hm⟩
  · push_neg at br
    have hm (i) : H.degree i ≤ 2 := by have := br i; omega
    have dc := hd 2 (no_branch_degree hm)
    have ht' := core_count_bound (b := 0) (p := T.card) (q := S.card) (f := f) hc'
      (by simp only [Nat.cast_zero,zero_mul,zero_add]; exact add_le_add_right ((low T (Subset.refl _)).trans (sub T)) _) (by omega) (by omega)
    obtain ⟨b⟩ := hc.nonempty
    exact ⟨by omega,b,by have := hm b;omega,fun i _ => hm i⟩
#print axioms small_sparse
end Randic

