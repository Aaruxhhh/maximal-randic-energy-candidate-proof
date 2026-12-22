import RandicGrow
namespace Randic.Grow
open Gram Pendant Finset
def same (g : Shape) (i j : CoreV g) :=
  (List.finRange g.n).any fun k => linked g i k && linked g j k

def arrange (g : Shape) : Nat → List (CoreV g) → List (CoreV g) → List (CoreV g)
  | 0, _, done => done
  | _+1, [], done => done
  | k+1, x::xs, done =>
    let i := ((x::xs).find? (fun i => done.any (same g i))).getD x
    arrange g k ((x::xs).erase i) (i::done)

def roots (g : Shape) : List (CoreV g) → Nat
  | [] => 0
  | i::is => (if is.any (same g i) then 0 else 1) + roots g is

def hoods (g : Shape) := (List.range g.n).map g.neighbors
def gain (g : Shape) (s : List (CoreV g)) := forestSize (hoods g) (s.map Fin.val).reverse

def maskSet (g : Shape) (b : List Bool) :=
  (List.finRange g.n).filter fun i => b[i.val]?.getD false

def good (g : Shape) (b : List Bool) : Bool :=
  let s := maskSet g b
  let l := arrange g g.n s []
  s.all (fun i => l.contains i) && l.all (fun i => s.contains i) &&
    (roots g l + gain g s ≤ s.length)

def shapeOK (g : Shape) : Bool :=
  ((List.finRange g.n).all fun i =>
    ((List.ofFn fun j : CoreV g => if linked g i j then 1 else 0).sum ==
      (g.neighbors i).length)) &&
  (bits g.n).all (good g)

theorem forests_checked : (List.range' 2 8).all (fun n => (shapes n).all shapeOK) = true := by
  native_decide

theorem colors_le {g : Shape} (c : CoreV g → Nat)
    (l : List (CoreV g))
    (h : ∀ i ∈ l, ∀ j ∈ l, same g i j = true → c i = c j) :
    (l.toFinset.image c).card ≤ roots g l := by
  induction l with
  | nil => simp [roots]
  | cons i l ih =>
    have e := ih (fun u hu v hv => h u (by simp [hu]) v (by simp [hv]))
    rw [List.toFinset_cons,image_insert,roots]
    split
    · rename_i a
      obtain ⟨j,hj,b⟩ := List.any_eq_true.mp a
      have t : c i ∈ l.toFinset.image c := mem_image.mpr
        ⟨j,List.mem_toFinset.mpr hj,(h i (by simp) j (by simp [hj]) b).symm⟩
      rw [insert_eq_of_mem t,zero_add]; exact e
    · exact (card_insert_le _ _).trans (by omega)

theorem forest_bound {g : Shape} (hg : g ∈ shapes g.n) (hr : g.n ∈ List.range' 2 8)
    (P : CoreV g → Bool) (c : CoreV g → Nat)
    (h : ∀ i, P i = true → ∀ j, P j = true → same g i j = true → c i = c j) :
    let s := (List.finRange g.n).filter P
    (s.toFinset.image c).card + gain g s ≤ s.toFinset.card := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp forests_checked _ hr) _ hg
  have k := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (List.ofFn P)
    (by simpa using all_bits (List.ofFn P))
  let s := (List.finRange g.n).filter P
  have eq : maskSet g (List.ofFn P) = s := by simp [maskSet,s]
  unfold good at k
  rw [eq] at k
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq] at k
  let l := arrange g g.n s []
  have he : s.toFinset = l.toFinset := by
    ext i; simp only [List.mem_toFinset];exact ⟨k.1.1 i,k.1.2 i⟩
  have b := colors_le c l (fun i hi j hj => h i (List.mem_filter.mp (k.1.2 _ hi)).2
    j (List.mem_filter.mp (k.1.2 _ hj)).2)
  have t : s.Nodup := (List.nodup_finRange _).filter _
  change (s.toFinset.image c).card + gain g s ≤ s.toFinset.card
  rw [List.toFinset_card_of_nodup t,he]
  exact (Nat.add_le_add_right b _).trans k.2
#print axioms forest_bound
end Randic.Grow
