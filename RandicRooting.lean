import RandicDelete

import Mathlib.Data.Prod.Lex
open SimpleGraph Finset
noncomputable section
namespace Randic.Global
variable {C : Type} [Fintype C] (G : SimpleGraph C)

def rep (i : C) : C := (G.connectedComponentMk i).out
omit [Fintype C] in
theorem rep_reach (i : C) : G.Reachable i (rep G i) := by
  exact ConnectedComponent.eq.mp ((G.connectedComponentMk i).out_eq).symm
omit [Fintype C] in
theorem rep_same {i j : C} (e : G.Adj i j) : rep G i = rep G j := by
  unfold rep
  rw [ConnectedComponent.eq.mpr e.reachable]

def distance (i j : C) := sInf (Set.range (fun p : G.Walk i j => p.length))
omit [Fintype C] in
theorem step {i j : C} (h : G.Reachable i j) (hne : i ≠ j) :
    ∃ k, G.Adj i k ∧ distance G k j < distance G i j := by
  have hm : distance G i j ∈ Set.range (fun p : G.Walk i j => p.length) :=
    Nat.sInf_mem (let ⟨p⟩ := h; ⟨_,p,rfl⟩)
  obtain ⟨p,e⟩ := hm
  change p.length = distance G i j at e
  cases p with
  | nil => contradiction
  | @cons _ k _ t p =>
    exact ⟨k,t,by rw [← e, Walk.length_cons]; exact Nat.lt_succ_of_le (Nat.sInf_le (show p.length ∈ Set.range (fun q : G.Walk k j => q.length) from ⟨p,rfl⟩))⟩

def restricted (s : Finset C) : SimpleGraph C where
  Adj i j := i ∈ s ∧ j ∈ s ∧ G.Adj i j
  symm := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := fun _ h => h.2.2.ne rfl

theorem rooting (s : Finset C) :
    ∃ (c : C → ℕ) (r : C → ℕ) (p : C → C) (kids : Finset C),
    ConstantOnEdges G s c ∧ s.card - (s.image c).card ≤ kids.card ∧
      ∀ i ∈ kids, i ∈ s ∧ p i ∈ s ∧ G.Adj i (p i) ∧ r (p i) < r i := by
  classical
  let B := restricted G s
  let c := fun i => ((Fintype.equivFin C) (rep B i)).val
  let r := fun i => distance B i (rep B i)
  let kids := s.filter fun i => i ≠ rep B i
  have par (i : C) : ∃ k, i ∈ kids → i ∈ s ∧ k ∈ s ∧ G.Adj i k ∧ r k < r i := by
    by_cases hi : i ∈ kids
    · obtain ⟨k,t,u⟩ := step B (rep_reach B i) (mem_filter.mp hi).2
      refine ⟨k,fun _ => ⟨t.1,t.2.1,t.2.2,?_⟩⟩
      unfold r
      rwa [← rep_same B t]
    exact ⟨i,fun hi' => (hi hi').elim⟩
  choose p hp using par
  refine ⟨c,r,p,kids,?_,?_,hp⟩
  · intro i hi j hj e
    simp only [c,rep_same B (i:=i) (j:=j) ⟨hi,hj,e⟩]
  let roots := s.filter fun i => ¬ i ≠ rep B i
  have inj : Set.InjOn c roots := by
    intro i hi j hj e
    have he := (Fintype.equivFin C).injective (Fin.ext e : (Fintype.equivFin C) (rep B i) = _)
    exact (not_ne_iff.mp (mem_filter.mp hi).2).trans (he.trans (not_ne_iff.mp (mem_filter.mp hj).2).symm)
  have small := card_le_card (image_mono (filter_subset (fun i => ¬ i ≠ rep B i) s) (f:=c))
  rw [card_image_of_injOn inj] at small
  have count : kids.card + roots.card = s.card := by
    unfold kids roots
    rw [← card_union_of_disjoint (disjoint_filter_filter_neg _ _ _),filter_union_filter_neg_eq]
  omega

theorem order_rank (r : C → ℕ) :
    ∃ o : LinearOrder C, ∀ i j, r i < r j → @LT.lt C o.toLT i j := by
  let e := Fintype.equivFin C
  let f := fun i => toLex (r i, e i)
  have hi : Function.Injective f := by
    intro i j h
    exact e.injective (congrArg (fun u => (ofLex u).2) h)
  exact ⟨LinearOrder.lift' f hi,fun i j h => Prod.Lex.left _ _ h⟩
end Randic.Global


