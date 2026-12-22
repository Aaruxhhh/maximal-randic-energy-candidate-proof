import RandicComparison
namespace Randic.Gram
open Part
abbrev CoreV (g : Shape) := Fin g.n
abbrev LeafV (us : List Nat) := Fin us.sum
abbrev FixedV (g : Shape) (us : List Nat) := CoreV g ⊕ LeafV us
abbrev CompactV (g : Shape) (us : List Nat) := FixedV g us ⊕ CoreV g ⊕ CoreV g

def leaves (us : List Nat) :=
  us.zipIdx.flatMap fun (u,i) => List.replicate u i
def parent (us : List Nat) (j : LeafV us) := (leaves us)[j.val]?.getD 0
def label (g : Shape) (us : List Nat) : CompactV g us → Part
  | .inl (.inl i) => center i
  | .inl (.inr j) => leaf (parent us j)
  | .inr (.inl i) => joint i
  | .inr (.inr i) => tip i

def index (g : Shape) (us : List Nat) : CompactV g us → Fin (3*g.n + us.sum)
  | .inl (.inl i) => ⟨i,by omega⟩
  | .inl (.inr j) => ⟨3*g.n+j,by omega⟩
  | .inr (.inl i) => ⟨g.n+i,by omega⟩
  | .inr (.inr i) => ⟨2*g.n+i,by omega⟩

noncomputable def indexEquiv (g : Shape) (us : List Nat) :
    CompactV g us ≃ Fin (3*g.n + us.sum) :=
  Equiv.ofBijective (index g us) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ((i|i)|i|i) ((j|j)|j|j) h <;>
        simp only [index,Fin.mk.injEq] at h <;> simp <;> try omega
      all_goals apply Fin.ext; omega
    · simp only [CompactV,FixedV,CoreV,LeafV,Fintype.card_sum,Fintype.card_fin]; omega)

theorem leaves_length (us : List Nat) : (leaves us).length = us.sum := by
  unfold leaves
  simp [List.length_flatMap]

theorem layout_index (g : Shape) (us : List Nat) (a : CompactV g us) :
    (layout g us)[(indexEquiv g us a).val]?.getD (center 0) = label g us a := by
  change (layout g us)[(index g us a).val]?.getD (center 0) = _
  have e : layout g us = (List.range g.n).map center ++ (List.range g.n).map joint ++
      (List.range g.n).map tip ++ (leaves us).map leaf := by
    simp [layout,leaves,List.map_flatMap,Function.comp_def]
  rw [e]
  rcases a with ((i|j)|i|i)
  · simp only [index,label]
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp)]
    simp
  · simp only [index,label]
    rw [List.getElem?_append_right (by simp; omega),List.getElem?_map,
      show 3*g.n+j.val-(((List.range g.n).map center ++ (List.range g.n).map joint ++
        (List.range g.n).map tip).length) = j.val by simp; omega]
    have hj : j.val < (leaves us).length := by rw [leaves_length];exact j.isLt
    simp [parent,List.getElem?_eq_getElem hj]
  · simp only [index,label]
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simp),
        List.getElem?_append_right (by simp)]
    simp
  · simp only [index,label]
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by simp; omega),
      show 2*g.n+i.val-(((List.range g.n).map center ++ (List.range g.n).map joint).length)
        = i.val by simp; omega]
    simp
end Randic.Gram

