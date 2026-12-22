import RandicExtensions
import RandicSparse
import RandicMatch
open SimpleGraph Finset
namespace Randic.Grow
open Gram Pendant

theorem obtain_next {g : Shape} (hg : g ∈ shapes g.n) (hr : g.n ∈ List.range' 2 7)
    {b : List Bool} (hl : b.length = g.n)
    (he : ∃ i : Fin g.n, edge g b none (some i) = true)
    (hd : ∀ i, deg g b i ≤ 3) (hu : ∀ i j, 3 ≤ deg g b i → 3 ≤ deg g b j → i = j) :
    ∃ t ∈ shapes (g.n+1), t.n = g.n+1 ∧ ∃ e : New g ≃ CoreV t,
      ∀ i j, linked t (e i) (e j) = edge g b i j := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp all_extensions _ hr) _ hg
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp c).2 b (hl ▸ all_bits b)
  let is := none :: (List.finRange g.n).map some
  have mem (i : New g) : i ∈ is := by cases i <;> simp [is]
  unfold check at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,List.any_eq_true,exists_eq_right] at h
    let f : New g → CoreV (next g b) := fun i => ⟨image g b i,h.1.1.2 i (mem i)⟩
    have inj : Function.Injective f :=
      fun i j e => h.1.2 i (mem i) j (mem j) (congrArg Fin.val e)
    have card : Fintype.card (New g) = Fintype.card (CoreV (next g b)) := by
      simp [New,CoreV,h.1.1.1.2]
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩)
    exact ⟨_,h.1.1.1.1,h.1.1.1.2,e,fun i j => h.2 i (mem i) j (mem j)⟩
  · rename_i bad
    apply False.elim
    apply bad
    simp only [Bool.and_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq]
    obtain ⟨i,hi⟩ := he
    exact ⟨⟨⟨i,by simp,hi⟩,fun j _ => hd j⟩,fun i _ j _ => hu i j⟩

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
omit [DecidableEq V] in
theorem deg_le {g : Shape} {b : List Bool} (f : New g → V) (hf : Function.Injective f)
    (he : ∀ i j, edge g b i j = true ↔ H.Adj (f i) (f j)) (i : New g) :
    deg g b i ≤ H.degree (f i) := by
  have e : deg g b i = (univ.filter (fun j => edge g b i j = true)).card := by
    rw [← Nat.cast_id (Finset.card _),← sum_boole]
    simp only [deg,New,Fin.sum_ofFn,Fintype.sum_option]
  rw [e,← card_neighborFinset_eq_degree]
  exact card_le_card_of_injOn f (fun j hj => (H.mem_neighborFinset _ _).mpr
    ((he i j).mp (mem_filter.mp hj).2)) hf.injOn

def Partial (H : SimpleGraph V) (n : Nat) : Prop :=
  ∃ g ∈ shapes n, g.n = n ∧ ∃ f : CoreV g → V, Function.Injective f ∧
    ∀ i j : CoreV g, linked g i j = true ↔ H.Adj (f i) (f j)

theorem grow (hc : H.Connected) (hs : Sparse H) {n : Nat}
    (h2 : 2 ≤ n) (hn : n < Fintype.card V) (h : Partial H n) : Partial H (n+1) := by
  obtain ⟨g,hg,rfl,f,hf,he⟩ := h
  let S := univ.image f
  have card : S.card = g.n := by simp [S,card_image_of_injective _ hf,CoreV]
  have ne : S.Nonempty := card_pos.mp (by omega)
  have br : ∃ i ∈ S, ∃ y, H.Adj i y ∧ y ∉ S := by
    by_contra! h
    have t := Pendant.closed hc S ne h
    omega
  obtain ⟨_,hi,y,hy,ny⟩ := br
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  have neq (j) : f j ≠ y := fun e => ny (mem_image.mpr ⟨j,mem_univ _,e⟩)
  let F : New g → V := fun a => a.elim y f
  have inj : Function.Injective F := by
    rintro (_|a) (_|b) <;> simp [F,neq,fun j => (neq j).symm,hf.eq_iff]
  let b := List.ofFn fun j : CoreV g => decide (H.Adj y (f j))
  have edgeF (j k) : edge g b j k = true ↔ H.Adj (F j) (F k) := by
    cases j <;> cases k <;> simp [edge,F,b,he,H.adj_comm]
  have dl := deg_le F inj edgeF
  obtain ⟨sz,u,du,dv⟩ := hs
  have de (j) (h : 3 ≤ deg g b j) : F j = u := by
    by_cases a : F j = u
    · exact a
    exact False.elim (by have hv := dv (F j) a; have hl := dl j; omega)
  have hd (j) : deg g b j ≤ 3 := by
    by_cases a : 3 ≤ deg g b j
    · exact (dl j).trans (by rw [de j a]; exact du)
    omega
  obtain ⟨t,ht,htn,e,d⟩ := obtain_next (g := g) hg (by rw [List.mem_range'_1];omega)
    (b := b) (by simp [b]) ⟨i,(edgeF _ _).mpr hy.symm⟩ hd
    (fun i j hi hj => inj ((de i hi).trans (de j hj).symm))
  refine ⟨t,ht,htn,F ∘ e.symm,inj.comp e.symm.injective,fun j k => ?_⟩
  have d' := d (e.symm j) (e.symm k)
  rw [e.apply_symm_apply,e.apply_symm_apply] at d'
  rw [d']
  exact edgeF _ _
end Randic.Grow



namespace Randic.Grow
open Gram Pendant SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem start_pair (hc : H.Connected) (hn : 2 ≤ Fintype.card V) : Partial H 2 := by
  obtain ⟨x⟩ := hc.nonempty
  obtain ⟨z,hz⟩ := Fintype.exists_ne_of_one_lt_card hn x
  obtain ⟨y,a⟩ := Pendant.neighbor hc hz.symm
  let g : Shape := ⟨"path",2,line 2⟩
  let f : Fin 2 → V := ![x,y]
  refine ⟨g,by simp [g,shapes],rfl,f,?_,?_⟩
  · intro i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> simp [f,a.ne,a.ne.symm]
  · intro i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> simp [g,f,linked,line,a,a.symm]

theorem classified (hc : H.Connected) (hs : Sparse H) (hn : 2 ≤ Fintype.card V) :
    ∃ g ∈ shapes (Fintype.card V), g.n = Fintype.card V ∧ Nonempty (skeleton g ≃g H) := by
  have partials (n : Nat) (h : 2 ≤ n) (k : n ≤ Fintype.card V) : Partial H n := by
    induction n,h using Nat.le_induction with
    | base => exact start_pair hc hn
    | succ n h ih => exact grow hc hs h k (ih (by omega))
  obtain ⟨g,hg,eq,f,hf,he⟩ := partials _ hn le_rfl
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simp [CoreV,eq]⟩)
  exact ⟨g,hg,eq,⟨⟨e,fun {i j} => (he i j).symm⟩⟩⟩
#print axioms classified
end Randic.Grow
