import RandicArithmetic
namespace Randic.Gram
inductive Part where
  | center (i : Nat)
  | joint (i : Nat)
  | tip (i : Nat)
  | leaf (i : Nat)
  deriving DecidableEq, Repr
open Part

def layout (g : Shape) (us : List Nat) : List Part :=
  let is := List.range g.n
  is.map center ++ is.map joint ++ is.map tip ++
    us.zipIdx.flatMap fun (u,i) => List.replicate u (leaf i)

def slot (B : Box) (i : Nat) := (layout B.g (B.cells.map Cell.u))[i]?.getD (center 0)
def cell (B : Box) (i : Nat) := B.cells[i]?.getD ⟨0,some 0,0⟩
def baseDeg (g : Shape) (i u : Nat) := (g.neighbors i).length + u
def low (B : Box) (i : Nat) := baseDeg B.g i (cell B i).u + (cell B i).lo
def frac (B : Box) (i : Nat) : Nat × Nat :=
  match (cell B i).hi with
  | none => (1,1)
  | some b => (b,baseDeg B.g i (cell B i).u + b)

def linked (g : Shape) (i j : Nat) :=
  i != j && (g.es.contains (i,j) || g.es.contains (j,i))

def directed (B : Box) : Part → Part → Nat × Nat
  | center i,center j => if linked B.g i j then (1,low B i) else (0,1)
  | center i,joint j => if i = j then frac B i else (0,1)
  | center i,leaf j => if i = j then (1,low B i) else (0,1)
  | joint i,center j | joint i,tip j => if i = j then (1,2) else (0,1)
  | tip i,joint j | leaf i,center j => if i = j then (1,1) else (0,1)
  | _,_ => (0,1)

def pairRatio (B : Box) (i j : Part) :=
  ((directed B i j).1 * (directed B j i).1,(directed B i j).2 * (directed B j i).2)

def arcAt (B : Box) (i j : Nat) := directed B (slot B i) (slot B j)
end Randic.Gram
