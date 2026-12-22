import RandicCommon
import RandicPendant
open SimpleGraph Finset
namespace Randic
variable {V : Type} [DecidableEq V] [Fintype V] {H : SimpleGraph V}

def ConstantOnEdges (H : SimpleGraph V) (S : Finset V) (c : V → Nat) :=
  ∀ i ∈ S, ∀ j ∈ S, H.Adj i j → c i = c j

omit [Fintype V] [DecidableEq V] in
theorem full_colors (hc : H.Connected) {c : V → Nat}
    (h : ∀ i j, (common H).Adj i j → c i = c j) :
    ∃ a b, ∀ i, c i = a ∨ c i = b := by
  obtain ⟨x,y,t⟩ := two_representatives hc
  have eq {i j} (he : (common H).Reachable i j) : c j = c i := by
    obtain ⟨w⟩ := he
    exact Pendant.propagate (P := fun v => c v = c i)
      (fun u v hu a => (h u v a).symm.trans hu) w rfl
  exact ⟨c x,c y,fun i => (t i).imp eq eq⟩

omit [Fintype V] in
theorem grow_at {S : Finset V} {x : V} (hx : x ∉ S)
    {c : V → Nat} (h : ConstantOnEdges H S c) (N : Finset Nat)
    (hn : ∀ v, H.Adj x v → c v ∈ N) :
    ∃ f, ConstantOnEdges H (insert x S) f ∧
      (S.image c).card ≤ ((insert x S).image f).card + (N.card-1) := by
  obtain ⟨y,hy⟩ : ∃ y : Nat, N.Nonempty → y ∈ N := by
    by_cases ne : N.Nonempty
    · exact ⟨ne.choose,fun _ => ne.choose_spec⟩
    · exact ⟨0,fun t => (ne t).elim⟩
  let f v := if v = x ∨ c v ∈ N then y else c v
  have fx : f x = y := by simp [f]
  have same (i j : V) (e : H.Adj i j) (hi : i ∈ insert x S) (hj : j ∈ insert x S) :
      f i = f j := by
    rcases mem_insert.mp hi with rfl|hi
    · rw [fx];simp [f,hn _ e]
    rcases mem_insert.mp hj with rfl|hj
    · rw [fx];simp [f,hn _ e.symm]
    have u : i ≠ x := by rintro rfl; contradiction
    have v : j ≠ x := by rintro rfl; contradiction
    simp [f,u,v,h i hi j hj e]
  refine ⟨f,fun i hi j hj e => same i j e hi hj,?_⟩
  have sub : S.image c ⊆ (insert x S).image f ∪ N.erase y := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [mem_union]
    by_cases he : c v = y
    · exact Or.inl (mem_image.mpr ⟨x,mem_insert_self _ _,fx.trans he.symm⟩)
    by_cases hm : c v ∈ N
    · exact Or.inr (mem_erase.mpr ⟨he,hm⟩)
    have hvx : v ≠ x := by rintro rfl;contradiction
    exact Or.inl (mem_image.mpr ⟨v,mem_insert_of_mem hv,by simp [f,hvx,hm]⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rcases N.eq_empty_or_nonempty with h0|h0
  · simp [h0]
  rw [card_erase_of_mem (hy h0)]

theorem delete_bound [DecidableRel (common H).Adj] (hc : H.Connected)
    (d : Nat) (hd : ∀ i, (common H).degree i ≤ d) (T : Finset V)
    (c : V → Nat) (h : ConstantOnEdges (common H) (univ \ T) c) :
    ((univ \ T).image c).card ≤ 2 + T.card * (d - 1) := by
  induction T using Finset.induction_on generalizing c with
  | empty =>
    simp only [sdiff_empty,card_empty,zero_mul,add_zero] at h ⊢
    obtain ⟨x,y,t⟩ := full_colors hc (fun i j => h i (mem_univ i) j (mem_univ j))
    have sub : univ.image c ⊆ {x,y} := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      simpa using t i
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  | @insert x T hx ih =>
    let S := univ \ insert x T
    have he : insert x S = univ \ T := by
      ext i
      by_cases hi : i = x <;> simp [S,hi,hx]
    let N := ((common H).neighborFinset x).image c
    have hn : N.card ≤ d := card_image_le.trans (by
      rw [card_neighborFinset_eq_degree];exact hd x)
    obtain ⟨f,hf,b⟩ := grow_at (x := x) (by simp) h N
      (fun v hv => mem_image_of_mem _ ((common H).mem_neighborFinset x v |>.mpr hv))
    rw [he] at hf b
    have t := ih f hf
    rw [card_insert_of_not_mem hx,add_mul,one_mul]
    omega
#print axioms delete_bound
end Randic


namespace Randic
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] [Fintype V] {H : SimpleGraph V}

theorem clique_budget [DecidableRel H.Adj] (S : Finset V) (c : V → Nat)
    (hc : ConstantOnEdges (common H) S c) (b : V) (hb : b ∉ S) :
    H.degree b + (S.image c).card ≤ Fintype.card V := by
  let N := H.neighborFinset b
  let L := S ∩ N
  have hL : (L.image c).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨us,un⟩ := mem_inter.mp hu
    obtain ⟨vs,vn⟩ := mem_inter.mp hv
    by_cases e : u = v
    · rw [e]
    exact hc _ us _ vs ⟨e,b,((H.mem_neighborFinset b u).mp un).symm,
      ((H.mem_neighborFinset b v).mp vn).symm⟩
  have sub : S.image c ⊆ L.image c ∪ (S \ N).image c := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    by_cases e : i ∈ N
    · exact mem_union_left _ (mem_image_of_mem _ (mem_inter.mpr ⟨hi,e⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,e⟩))
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hL card_image_le))
  have hdis : Disjoint N (S \ N) := disjoint_sdiff_self_right
  have hnot : b ∉ N ∪ (S \ N) := by simp [N,hb]
  have h := card_le_univ (insert b (N ∪ (S \ N)))
  rw [card_insert_of_not_mem hnot,card_union_of_disjoint hdis] at h
  change N.card + _ ≤ _
  omega
end Randic
