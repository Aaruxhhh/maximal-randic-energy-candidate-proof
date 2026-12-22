import RandicLayout
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

namespace Randic.Grow
open Gram
deriving instance DecidableEq for Shape
def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bits n).map (false :: ·) ++ (bits n).map (true :: ·)

theorem all_bits (b : List Bool) : b ∈ bits b.length := by
  induction b with
  | nil => simp [bits]
  | cons x b ih => cases x <;> simp [bits,ih]

abbrev New (g : Shape) := Option (Fin g.n)

def edge (g : Shape) (b : List Bool) : New g → New g → Bool
  | none,none => false
  | some i,none | none,some i => b[i.val]?.getD false
  | some i,some j => linked g i j

def deg (g : Shape) (b : List Bool) (i : New g) :=
  (if edge g b i none then 1 else 0) +
    (List.ofFn fun j : Fin g.n => if edge g b i (some j) then 1 else 0).sum

def glist := (List.range' 2 7).flatMap shapes
def hints := ((include_str "../certificates/extensions.txt").trim.splitOn "\n").map (fun s => s.trim.splitOn ";")
def hint (g : Shape) (b : List Bool) :=
  let row := hints[glist.idxOf g]?.getD []
  let m := b.foldl (fun a bit => 2*a + bit.toNat) 0
  ((row[m]?.getD "-").splitOn ",").map fun s => s.toNat?.getD 0

def next (g : Shape) (b : List Bool) :=
  (shapes (g.n+1))[(hint g b).headD 0]?.getD default
def image (g : Shape) (b : List Bool) (i : New g) :=
  (hint g b)[1 + i.elim g.n Fin.val]?.getD 0

def check (g : Shape) (b : List Bool) : Bool :=
  let t := next g b
  let f := image g b
  let d := deg g b
  let is := none :: (List.finRange g.n).map some
  let ok := (List.finRange g.n).any (fun i => edge g b none (some i)) &&
    is.all (fun i => d i ≤ 3) &&
    is.all (fun i => is.all fun j => decide (3 ≤ d i → 3 ≤ d j → i = j))
  if ok then
    ((shapes (g.n+1)).any (fun x => decide (x = t)) && decide (t.n = g.n+1)) &&
    is.all (fun i => f i < t.n) &&
    is.all (fun i => is.all fun j => decide (f i = f j → i = j)) &&
    is.all (fun i => is.all fun j => linked t (f i) (f j) == edge g b i j)
  else true

set_option maxRecDepth 4000 in
theorem all_extensions :
    (List.range' 2 7).all (fun n => (shapes n).all fun g =>
      g.n == n && (bits n).all (check g)) = true := by native_decide
#print axioms all_extensions
end Randic.Grow


