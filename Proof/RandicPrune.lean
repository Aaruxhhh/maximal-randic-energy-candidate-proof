import RandicForestCheck
namespace Randic.Grow
open Pendant Gram
def cap (n : Nat) := if n%2 = 1 then 1716 else 3432
def skip (g : Shape) (u w : Nat) :=
  (g.n == 2 && u == 0) || (g.name == "cycle" && g.n == 3 && w == 0)

variable {g : Shape}
def lights (w : CoreV g → Nat) (xs : List (CoreV g)) :=
  ((xs.filter fun i => w i ≤ 40).map Fin.val).reverse

theorem emit (v : CoreV g → Cell) (w : CoreV g → Nat)
    (opt : ∀ i : CoreV g, (v i,w i) ∈ options (g.neighbors i).length)
    (xs : List (CoreV g)) (acc : List Cell) (d : Nat) (l : List Nat) (u : Nat)
    (idx : xs.map Fin.val = List.range' acc.length xs.length)
    (hs : skip g (u+(xs.map fun i => (v i).u).sum) (d+(xs.map w).sum) = false)
    (hc : d + (xs.map w).sum + 625 * forestSize (hoods g) (lights w xs ++ l) <
      cap (g.n + (u + (xs.map fun i => (v i).u).sum))) :
    (⟨g,acc.reverse ++ xs.map v⟩ : Box) ∈
      startsAt g (hoods g) acc d l u (xs.map fun i : CoreV g => (g.neighbors i).length) := by
  induction xs generalizing acc d l u with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero,lights,List.filter_nil,
      List.reverse_nil,List.nil_append,skip,cap] at hc hs
    simp [startsAt,hs,hc]
  | cons i xs ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at idx
    simp only [List.map_cons,List.sum_cons,← Nat.add_assoc] at hs hc
    simp only [List.map_cons,startsAt,List.mem_flatMap]
    refine ⟨(v i,w i),opt i,?_⟩
    have bound (n) : cap n ≤ 3432 := by unfold cap;split <;> omega
    have small : ¬ d + w i ≥ 3432 := by
      have h := lt_of_lt_of_le hc (bound _)
      omega
    rw [if_neg small]
    have hl : lights w (i::xs) ++ l =
        lights w xs ++ (if w i ≤ 40 then acc.length :: l else l) := by
      by_cases h : w i ≤ 40 <;> simp [lights,h,idx.1]
    rw [hl] at hc
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (v i::acc) (d+w i) _ (u+(v i).u) idx.2 hs (by simpa only [Nat.add_assoc] using hc)

theorem finvals (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem emit_start (hg : g ∈ shapes g.n) (hr : g.n ∈ List.range' 2 8)
    (v : CoreV g → Cell) (w : CoreV g → Nat)
    (opt : ∀ i : CoreV g, (v i,w i) ∈ options (g.neighbors i).length)
    (hs : skip g (∑ i, (v i).u) (∑ i, w i) = false)
    (hc : (∑ i, w i) + 625 * gain g ((List.finRange g.n).filter fun i => w i ≤ 40) <
      cap (g.n + ∑ i, (v i).u)) :
    (⟨g,(List.finRange g.n).map v⟩ : Box) ∈ starts := by
  have idx : (List.finRange g.n).map Fin.val =
      List.range' 0 (List.finRange g.n).length := by rw [finvals,List.length_finRange,List.range_eq_range']
  have h := emit v w opt (List.finRange g.n) [] 0 [] 0 idx
  simp only [List.reverse_nil,List.nil_append,List.append_nil,zero_add,← List.ofFn_eq_map,
    Fin.sum_ofFn] at h
  refine List.mem_flatMap.mpr ⟨g.n,hr,List.mem_flatMap.mpr ⟨g,hg,?_⟩⟩
  have d : (hoods g).map List.length =
      List.ofFn (fun i : CoreV g => (g.neighbors i).length) := by
    unfold hoods
    rw [← finvals,List.ofFn_eq_map]
    simp only [List.map_map,Function.comp_def]
  change _ ∈ startsAt g (hoods g) [] 0 [] 0 ((hoods g).map List.length)
  rw [d,← List.ofFn_eq_map]
  exact h hs hc
#print axioms emit_start
end Randic.Grow


