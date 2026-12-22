import RandicTriangle
import RandicPendant
open SimpleGraph Finset
open scoped Classical
namespace Randic

theorem resolve_tri : Resolved (⊤ : SimpleGraph Three) := by
  constructor
  · intro p hn
    simp only [Three,Fintype.card_fin] at hn
    have he : p = 1 := by omega
    subst p
    have h := sun_energy (p := 1) (by decide)
    rw [Gram.offset,if_pos (by decide)] at h
    norm_num [cArm] at h
    exact ⟨by rw [triangle_top];linarith,fun _ => Or.inr ⟨rfl,rfl⟩⟩
  · intro p q hn
    simp only [Three,Fintype.card_fin] at hn
    omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem top_copy {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (ht : G = ⊤) (ht' : H = ⊤)
    (hn : Fintype.card V = Fintype.card W) (h : Resolved H) : Resolved G := by
  let e := Fintype.equivOfCardEq hn
  have a : G ≃g H := ⟨e,by intro i j; simp [ht,ht']⟩
  exact resolve_iso a h

theorem three_path (hn : Fintype.card V = 3) {x y z : V} (hx : x ≠ y)
    (h : ¬ G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) : Resolved G := by
  let f : SunV 1 → V := fun u => match u with
    | none => x
    | some (_,false) => z
    | some (_,true) => y
  have uniq (i j : Fin 1) : i = j := Subsingleton.elim _ _
  have inj : Function.Injective f := by
    rintro (_|⟨i,_|_⟩) (_|⟨j,_|_⟩) <;>
      simp [f,hx,hx.symm,a.ne,b.ne,a.ne.symm,b.ne.symm,show ∀ i j : Fin 1, (i = j) ↔ True from fun i j => iff_true_intro (uniq i j)]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [sun_order,hn]⟩)
  have rev : ¬ G.Adj y x := fun ht => h ht.symm
  have iso : sun 1 ≃g G := ⟨e,by
    rintro (_|⟨i,_|_⟩) (_|⟨j,_|_⟩) <;>
      simp [e,f,sun,sunAdj,a,b,a.symm,b.symm,h,rev,show ∀ i j : Fin 1, (i = j) ↔ True from fun i j => iff_true_intro (uniq i j)]⟩
  exact resolve_iso iso.symm (resolve_sun 1)

theorem resolve_small (hc : G.Connected) (hn : Fintype.card V ≤ 3) : Resolved G := by
  by_cases ht : G = ⊤
  · have hp := Fintype.card_pos_iff.mpr hc.nonempty
    rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3)
      with h|h|h
    · apply top_copy ht _ _ (resolve_sun 0)
      · ext (i|⟨i,b⟩) (j|⟨j,c⟩) <;> simp [sun,sunAdj] <;> first | exact Fin.elim0 i | exact Fin.elim0 j
      · rw [h,sun_order]
    · apply top_copy ht _ _ (resolve_double 0 0)
      · have t (i : SunV 0) : i = none := by
          rcases i with _|⟨i,b⟩
          · rfl
          · exact Fin.elim0 i
        ext (i|i) (j|j) <;> simp [t i,t j,doubleSun,doubleAdj,sun,sunAdj]
      · rw [h,double_order]
    · exact top_copy ht rfl (by simp [Three,h]) resolve_tri
  have bad : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! he
    apply ht
    ext x y
    exact ⟨fun a => a.ne,he x y⟩
  obtain ⟨x,y,hxy,h⟩ := bad
  obtain ⟨z,a⟩ := Pendant.neighbor hc hxy
  have hyz : y ≠ z := by rintro rfl; contradiction
  have hs : ({x,y,z} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,hxy,a.ne,hyz,rfl⟩
  have he : ({x,y,z} : Finset V) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [hs,card_univ]; exact hn)
  obtain ⟨w,b⟩ := Pendant.neighbor hc hxy.symm
  have hw : w ∈ ({x,y,z} : Finset V) := by rw [he]; simp
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact (h b.symm).elim
  · exact (b.ne rfl).elim
  · rw [he,card_univ] at hs
    exact three_path hs hxy h a b
#print axioms resolve_small
end Randic


