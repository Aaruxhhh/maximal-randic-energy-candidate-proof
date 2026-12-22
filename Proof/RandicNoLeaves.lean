import RandicTransport
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Randic.Pendant
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
    (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

def nilLeaf (C : Type) : Empty → C := Empty.elim
def strip (C J : Type) : Pieces C Empty J ≃ C ⊕ J ⊕ J where
  toFun := Sum.elim (Sum.elim Sum.inl Empty.elim) Sum.inr
  invFun := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  left_inv := by rintro ((i|i)|i) <;> first | rfl | cases i
  right_inv := by rintro (i|i) <;> rfl

def singleIso (p : ℕ) :
    ornament (⊤ : SimpleGraph Unit) (nilLeaf _) (fun _ : Fin p => ()) ≃g sun p where
  toEquiv := (strip Unit (Fin p)).trans (sunLabel p)
  map_rel_iff' := by
    rintro ((i|i)|i|i) ((j|j)|j|j) <;> try cases (by assumption : Empty)
    all_goals simp [ornament,edges,strip,sunLabel,sun,sunAdj,eq_comm]

set_option maxHeartbeats 700000 in
def pairIso (p q : ℕ) :
    ornament (⊤ : SimpleGraph Bool) (nilLeaf _) (sideOf p q) ≃g doubleSun p q where
  toEquiv := (strip Bool (Sides p q)).trans (duoLabel p q)
  map_rel_iff' := by
    rintro (((_|_)|i)|(i|i)|(i|i)) (((_|_)|j)|(j|j)|(j|j)) <;> try cases (by assumption : Empty)
    all_goals simp [ornament,edges,strip,duoLabel,doubleSun,doubleAdj,sun,sunAdj,sideOf,eq_comm]

omit [Fintype C] [DecidableEq C] [DecidableRel H.Adj] in
theorem topPair (hc : H.Connected) (e : C ≃ Bool) : Nonempty (H ≃g (⊤ : SimpleGraph Bool)) := by
  refine ⟨⟨e,?_⟩⟩
  intro i j
  simp only [top_adj,e.injective.ne_iff]
  refine ⟨fun ne => ?_, fun h => h.ne⟩
  obtain ⟨k,hk⟩ := neighbor hc ne
  have t : k = j := by
    apply e.injective
    have h1 := e.injective.ne hk.ne
    have h2 := e.injective.ne ne
    cases a : e i <;> cases b : e j <;> cases c : e k <;> simp_all
  rwa [← t]

omit [Fintype C] in
theorem empty_copies (hl : Fintype.card L = 0) (i : C) : copies l i = 0 :=
  Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans (by rw [card_univ,hl]))

variable [DecidableEq L] [DecidableEq J]
omit [DecidableRel H.Adj] in
theorem one_empty (hn : Fintype.card C = 1) (hl : Fintype.card L = 0) :
    Resolved (ornament H l a) := by
  let e : C ≃ Unit := Fintype.equivOfCardEq (by simp [hn])
  have sub : Subsingleton C := e.injective.subsingleton
  let u : H ≃g (⊤ : SimpleGraph Unit) := ⟨e,by
    intro i j
    rw [Subsingleton.elim i j];simp⟩
  let p := Fintype.card J
  obtain ⟨t⟩ := match_ornament l (nilLeaf Unit) a (fun _ : Fin p => ()) u
    (fun i => by rw [empty_copies l hl];simp [copies]) (fun i => by
      have eq (j : J) : a j = i := Subsingleton.elim _ _
      simp [copies,eq,p])
  exact resolve_iso (t.trans (singleIso p)) (resolve_sun p)

omit [DecidableRel H.Adj] in
theorem two_empty (hc : H.Connected) (hn : Fintype.card C = 2) (hl : Fintype.card L = 0) :
    Resolved (ornament H l a) := by
  obtain ⟨e⟩ := topPair H hc (Fintype.equivOfCardEq (by simp [hn]))
  let p := copies a (e.symm false)
  let q := copies a (e.symm true)
  obtain ⟨t⟩ := match_ornament l (nilLeaf Bool) a (sideOf p q) e
    (fun i => by rw [empty_copies l hl];simp [copies]) (fun i => by
      rw [side_copies]
      obtain ⟨j,rfl⟩ := e.symm.surjective i
      cases j <;> simp [p,q])
  exact resolve_iso (t.trans (pairIso p q)) (resolve_double p q)
#print axioms two_empty
end Randic.Pendant

