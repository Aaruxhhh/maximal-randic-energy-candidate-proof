import RandicTarget
namespace Randic.Pendant
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

def EndAt (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ z, G.Adj x z → z = y
def Fork (G : SimpleGraph V) (x y z : V) : Prop :=
  y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ ∀ t, G.Adj x t → t = y ∨ t = z
def Leaf (G : SimpleGraph V) (x : V) : Prop := ∃ y, EndAt G x y
def Joint (G : SimpleGraph V) (x : V) : Prop :=
  ∃ y z, EndAt G y x ∧ Fork G x y z
def Core (G : SimpleGraph V) (x : V) : Prop := ¬ Leaf G x ∧ ¬ Joint G x

theorem fork_not_leaf {x y z : V} (h : Fork G x y z) : ¬ Leaf G x := by
  rintro ⟨u,_,k⟩
  exact h.1 ((k y h.2.1).trans (k z h.2.2.1).symm)

theorem propagate {P : V → Prop} (step : ∀ i j, P i → G.Adj i j → P j)
    {u v : V} (w : G.Walk u v) (h : P u) : P v := by
  induction w with
  | nil => exact h
  | cons e _ ih => exact ih (step _ _ h e)

theorem neighbor (hc : G.Connected) {u v : V} (h : u ≠ v) : ∃ x, G.Adj u x := by
  obtain ⟨w⟩ := hc u v
  cases w with
  | nil => contradiction
  | cons e _ => exact ⟨_,e⟩

variable [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
theorem closed (hc : G.Connected) (s : Finset V) (hs : s.Nonempty)
    (step : ∀ i ∈ s, ∀ j, G.Adj i j → j ∈ s) : Fintype.card V ≤ s.card := by
  obtain ⟨u,hu⟩ := hs
  rw [← card_univ]
  apply card_le_card
  intro v _
  obtain ⟨w⟩ := hc u v
  exact propagate (P := fun x => x ∈ s) (fun i j hi => step i hi j) w hu

theorem no_pair (hc : G.Connected) (hn : 2 < Fintype.card V)
    {x y : V} (a : EndAt G x y) : ¬ Leaf G y := by
  rintro ⟨z,_,b⟩
  have t := b x a.1.symm
  subst z
  have h := closed hc {x,y} (by simp) (by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi ⊢
    rcases hi with rfl|rfl
    · exact Or.inr (a.2 _ hj)
    · exact Or.inl (b _ hj))
  have e := card_insert_le x ({y} : Finset V)
  rw [card_singleton] at e
  omega

def NoChain (G : SimpleGraph V) : Prop :=
  ∀ x y z w, EndAt G y x → Fork G x y z → EndAt G w z → Fork G z w x → False

theorem joint_target (hc : G.Connected) (hn : 3 < Fintype.card V) (nc : NoChain G)
    {x y z : V} (a : EndAt G y x) (b : Fork G x y z) : Core G z := by
  have nz : ¬ Leaf G z := by
    rintro ⟨t,_,d⟩
    have := d x b.2.2.1.symm
    subst t
    have h := closed hc {x,y,z} (by simp) (by
      intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi ⊢
      rcases hi with rfl|rfl|rfl
      · exact Or.inr (b.2.2.2 _ hj)
      · exact Or.inl (a.2 _ hj)
      · exact Or.inl (d _ hj))
    have e := card_insert_le x ({y,z} : Finset V)
    have f := card_insert_le y ({z} : Finset V)
    rw [card_singleton] at f
    omega
  refine ⟨nz,?_⟩
  rintro ⟨w,t,c,d⟩
  have xt : x = t := (d.2.2.2 _ b.2.2.1.symm).resolve_left (by
    intro hw
    subst w
    exact fork_not_leaf b ⟨_,c⟩)
  subst t
  exact nc x y z w a b c d

theorem no_chain (hc : G.Connected) (hn : 4 < Fintype.card V) : NoChain G := by
  intro x y z w a b c d
  have h := closed hc {x,y,z,w} (by simp) (by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi ⊢
    rcases hi with rfl|rfl|rfl|rfl
    · rcases b.2.2.2 _ hj with h|h <;> simp [h]
    · exact Or.inl (a.2 _ hj)
    · rcases d.2.2.2 _ hj with h|h <;> simp [h]
    · exact Or.inr (Or.inr (Or.inl (c.2 _ hj))))
  have e := card_insert_le x ({y,z,w} : Finset V)
  have f := card_insert_le y ({z,w} : Finset V)
  have g := card_insert_le z ({w} : Finset V)
  rw [card_singleton] at g
  omega
end Randic.Pendant


namespace Randic.Pendant
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem core_exists (hc : G.Connected) (hn : 3 < Fintype.card V) (nc : NoChain G) :
    Nonempty {v // Core G v} := by
  obtain ⟨x⟩ := hc.nonempty
  by_cases hj : ∃ y, Joint G y
  · obtain ⟨_,_,z,a,b⟩ := hj
    exact ⟨z,joint_target hc hn nc a b⟩
  push_neg at hj
  by_cases hl : Leaf G x
  · obtain ⟨y,a⟩ := hl
    exact ⟨y,no_pair hc (by omega) a,hj y⟩
  exact ⟨x,hl,hj x⟩

omit [Fintype V] [DecidableEq V] in
theorem joint_of_adj {x y : V} (hx : Core G x) (h : Joint G y) (e : G.Adj x y) :
    ∃ z, EndAt G z y ∧ Fork G y z x := by
  obtain ⟨z,w,a,b⟩ := h
  have he := (b.2.2.2 x e.symm).resolve_left (by
    intro t
    subst z
    exact hx.1 ⟨_,a⟩)
  subst w
  exact ⟨_,a,b⟩

def base (G : SimpleGraph V) := G.induce {v | Core G v}

def belongs (G : SimpleGraph V) (x y : V) : Prop :=
  y = x ∨ EndAt G y x ∨
    ∃ j z, EndAt G z j ∧ Fork G j z x ∧ (y = j ∨ y = z)

omit [Fintype V] [DecidableEq V] in
theorem unique_core {x y : V} (hy : Core G y) (h : belongs G x y) : y = x := by
  rcases h with h|h|⟨j,z,a,b,h|h⟩
  · exact h
  · exact (hy.1 ⟨_,h⟩).elim
  · subst y
    exact (hy.2 ⟨_,_,a,b⟩).elim
  · subst y
    exact (hy.1 ⟨_,a⟩).elim

omit [Fintype V] [DecidableEq V] in
theorem next_base {x y w : V} (hx : Core G x) (h : belongs G x y) (e : G.Adj y w) :
    belongs G x w ∨ (G.Adj x w ∧ Core G w) := by
  rcases h with rfl|a|⟨j,z,a,b,h|h⟩
  · by_cases hl : Leaf G w
    · obtain ⟨v,a⟩ := hl
      have hv := a.2 _ e.symm
      subst v
      exact Or.inl (Or.inr (Or.inl a))
    by_cases hj : Joint G w
    · obtain ⟨z,a,b⟩ := joint_of_adj hx hj e
      exact Or.inl (Or.inr (Or.inr ⟨w,z,a,b,Or.inl rfl⟩))
    exact Or.inr ⟨e,hl,hj⟩
  · exact Or.inl (Or.inl (a.2 w e))
  · subst y
    rcases b.2.2.2 w e with rfl|rfl
    · exact Or.inl (Or.inr (Or.inr ⟨j,_,a,b,Or.inr rfl⟩))
    · exact Or.inl (Or.inl rfl)
  · subst y
    exact Or.inl (Or.inr (Or.inr ⟨j,z,a,b,Or.inl (a.2 _ e)⟩))

theorem base_connected (hc : G.Connected) (hn : 3 < Fintype.card V) (nc : NoChain G) :
    (base G).Connected := by
  letI : Nonempty ↑{v | Core G v} := core_exists hc hn nc
  constructor
  intro u v
  let P := fun y => ∃ x : {x // Core G x}, (base G).Reachable u x ∧ belongs G x.val y
  have step : ∀ i j, P i → G.Adj i j → P j := by
    rintro i j ⟨x,hx,h⟩ e
    rcases next_base x.property h e with a|⟨a,b⟩
    · exact ⟨x,hx,a⟩
    · have adj : (base G).Adj x ⟨j,b⟩ := a
      exact ⟨⟨j,b⟩,hx.trans adj.reachable,Or.inl rfl⟩
  obtain ⟨w⟩ := hc u.val v.val
  obtain ⟨x,hx,h⟩ := propagate step w ⟨u,Reachable.refl _,Or.inl rfl⟩
  have he : v = x := Subtype.ext (unique_core v.property h)
  rw [he]
  exact hx
#print axioms base_connected
end Randic.Pendant


