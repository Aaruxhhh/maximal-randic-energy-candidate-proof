import RandicOrnament
import RandicFamilies
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Randic.Pendant

variable {C L J C' L' J' : Type}
theorem match_fibers [Fintype L] [Fintype L'] [DecidableEq C] [DecidableEq C']
    (f : L → C) (g : L' → C') (e : C ≃ C') (h : ∀ i, copies f i = copies g (e i)) :
    ∃ d : L ≃ L', ∀ i, e (f i) = g (d i) := by
  let k := e.symm ∘ g
  have he (i : C) : Fintype.card {x // f x = i} = Fintype.card {x // k x = i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa [k,Equiv.symm_apply_eq,copies] using h i
  let w := fun i => Fintype.equivOfCardEq (he i)
  let d := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight w).trans (Equiv.sigmaFiberEquiv k))
  refine ⟨d,fun i => ?_⟩
  have t : k (d i) = f i := (w (f i) ⟨i,rfl⟩).property
  exact (e.apply_eq_iff_eq_symm_apply.mpr t.symm)

def relabel {H : SimpleGraph C} {H' : SimpleGraph C'} {l : L → C} {l' : L' → C'}
    {a : J → C} {a' : J' → C'} (e : H ≃g H') (f : L ≃ L') (g : J ≃ J')
    (hl : ∀ i, e (l i) = l' (f i)) (ha : ∀ i, e (a i) = a' (g i)) :
    ornament H l a ≃g ornament H' l' a' where
  toEquiv := (e.toEquiv.sumCongr f).sumCongr (g.sumCongr g)
  map_rel_iff' := by
    rintro ((i|i)|i|i) ((j|j)|j|j) <;>
      simp [ornament,edges,← hl,← ha,e.map_rel_iff]

theorem match_ornament [Fintype L] [Fintype L'] [Fintype J] [Fintype J']
    [DecidableEq C] [DecidableEq C'] {H : SimpleGraph C} {H' : SimpleGraph C'}
    (l : L → C) (l' : L' → C') (a : J → C) (a' : J' → C')
    (e : H ≃g H') (hl : ∀ i, copies l i = copies l' (e i))
    (ha : ∀ i, copies a i = copies a' (e i)) :
    Nonempty (ornament H l a ≃g ornament H' l' a') := by
  obtain ⟨f,hf⟩ := match_fibers l l' e.toEquiv hl
  obtain ⟨g,hg⟩ := match_fibers a a' e.toEquiv ha
  exact ⟨relabel e f g hf hg⟩

open Gram

def skeleton (g : Shape) : SimpleGraph (CoreV g) where
  Adj i j := linked g i j
  symm := by intro i j h; rw [link_symm];exact h
  loopless := by intro i;simp [linked]

variable {g : Shape} {p : Point}
def leafAt (hr : regular g (us p) = true) (j : LeafV (us p)) : CoreV g :=
  ⟨parent (us p) j,(regular_spec hr).2.1 j⟩

theorem leaf_copies (hr : regular g (us p) = true) (i : CoreV g) :
    copies (leafAt hr) i = (atP p i).2 := by
  rw [← ((regular_spec hr).2.2 i).2]
  unfold copies
  rw [← Nat.cast_id (Finset.card _),← sum_boole]
  refine sum_congr rfl fun j _ => ?_
  simp only [← Fin.val_inj,leafAt,eq_comm]

set_option maxRecDepth 3000 in
def as_decorated (hr : regular g (us p) = true) :
    ornament (skeleton g) (leafAt hr) (ownerOf g p) ≃g decorated g p where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    rintro ((i|i)|i|i) ((j|j)|j|j) <;>
      simp only [Equiv.refl_apply,ornament,edges,skeleton,decorated,connects]
    all_goals simp [leafAt,← Fin.val_inj,eq_comm]

theorem resolve_matching [Fintype L] [Fintype J] [Fintype C] [DecidableEq C]
    [DecidableEq L] [DecidableEq J] {H : SimpleGraph C} (l : L → C) (a : J → C)
    (B : Box) (hb : B ∈ starts) (hp : fits B.cells p) (e : skeleton B.g ≃g H)
    (hl : ∀ i, copies l (e i) = (atP p i).2) (ha : ∀ i, copies a (e i) = (atP p i).1) :
    Resolved (ornament H l a) := by
  have hr := regular_start hb hp
  obtain ⟨w⟩ := match_ornament (leafAt hr) l (ownerOf B.g p) a e
    (fun i => (leaf_copies hr i).trans (hl i).symm)
    (fun i => (copies_arm B.g p i).trans (ha i).symm)
  exact resolve_iso (w.symm.trans (as_decorated hr)) (resolve_decorated B hb p hp)
#print axioms resolve_matching
end Randic.Pendant

