import RandicBoxes

namespace Randic

def scale : Nat := 268435456
abbrev Arc := Nat × Nat × Nat × Nat

def Box.dim (B : Box) := 3*B.g.n + (B.cells.map Cell.u).sum
def Box.orderMin (B : Box) := B.g.n + (B.cells.map fun c => 2*c.lo+c.u).sum

-- Directed entries (row, column, numerator, denominator) of H⁻¹W.
def arcs (B : Box) : List Arc := Id.run do
  let s := B.g.n
  let degrees := (List.range s).map fun i => (B.g.neighbors i).length
  let ds := B.cells.zipIdx.map fun (c,i) => degrees[i]! + c.lo + c.u
  let mut out : List Arc := []
  for (i,j) in B.g.es do
    out := (i,j,1,ds[i]!) :: (j,i,1,ds[j]!) :: out
  let mut leaf := 3*s
  for (c,i) in B.cells.zipIdx do
    out := (s+i,2*s+i,1,2) :: (2*s+i,s+i,1,1) :: out
    if c.hi != some 0 then
      let (p,q) := match c.hi with
        | none => (1,1)
        | some b => (b,degrees[i]! + b + c.u)
      out := (i,s+i,p,q) :: (s+i,i,1,2) :: out
    if c.u == 1 then
      out := (i,leaf,1,ds[i]!) :: (leaf,i,1,1) :: out
      leaf := leaf + 1
  return out

-- Descending coefficients for T^n det((Q X/T)I - A), A = Q H⁻¹W.
-- Sparse multiplication by A yields the traces for Newton's recursion.
def polynomial (B : Box) : Option (Array Int) := do
  let n := B.dim
  let es := arcs B
  guard (es.all fun (i,j,p,q) => i < n && j < n && p > 0 && q > 0)
  let Q := es.foldl (fun v (_,_,_,q) => Nat.lcm v q) 1
  let mut power : Array Int := Array.replicate (n*n) 0
  for i in [:n] do power := power.set! (i*n+i) 1
  let mut cs : Array Int := #[1]
  let mut tr : Array Int := #[0]
  for r in [1:n+1] do
    let mut next : Array Int := Array.replicate (n*n) 0
    for (i,j,p,q) in es do
      guard (Q % q == 0)
      let a : Int := ↑(p*(Q/q))
      for k in [:n] do
        let v := next[i*n+k]! + a*power[j*n+k]!
        next := next.set! (i*n+k) v
    power := next
    let mut t : Int := 0
    for i in [:n] do t := t + power[i*n+i]!
    tr := tr.push t
    let mut num : Int := 0
    for i in [:r] do num := num - cs[i]! * tr[r-i]!
    guard (num % (r : Int) == 0)
    cs := cs.push (num / (r : Int))
  let mut out := #[]
  for j in [:n+1] do
    out := out.push (cs[j]! * (Q : Int)^(n-j) * (scale : Int)^j)
  return out

-- Taylor shift followed by sign variations, ignoring zero coefficients.
def variations (poly : Array Int) (x : Int) : Nat := Id.run do
  let mut arr := poly
  for r in [:poly.size-1] do
    for j in [1:poly.size-r] do
      let v := arr[j]! + x*arr[j-1]!
      arr := arr.set! j v
  let mut prev : Int := 0
  let mut count := 0
  for a in arr do
    if a != 0 then
      if prev * a < 0 then count := count + 1
      prev := a
  return count

def brackets (p : Array Int) (xs : List Int) : Bool :=
  xs.zipIdx.all fun (x,j) => variations p x > j && variations p (x+1) ≤ j

-- Integer square roots are checked again by the defining inequalities.
def searchRoot (q : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := q+1
  for _ in [:q.log2+2] do
    let m := (a+b)/2
    if m*m ≤ q then a := m else b := m
  return a

def root (num den : Nat) : Option Nat :=
  let a := searchRoot (num/den)
  if den > 0 ∧ a*a*den ≤ num ∧ num < (a+1)*(a+1)*den then some a else none

def outer (h d z : Nat) := (4*d-2*h)*scale*scale + 4*z*scale*d

def thresholds (B : Box) : Option (Nat × Nat) :=
  let L := B.dim
  if L < 6 then none else
  match root (scale*scale) 2 with
  | none => none
  | some w =>
    if L%2 = 1 then some (2*scale+(L-3)*w,2*scale+(L-3)*(w+1)) else
    let lo := 2*scale+(L-6)*w
    let hi := lo+(L-6)
    if B.cells.any (fun c => c.hi != some c.lo) then some (lo+2*scale,hi+2*scale) else
    let n := B.orderMin
    let h := n/2-1
    let d := (h/2+1)*(h-h/2+1)
    if n < 2 ∨ n%2 ≠ 0 ∨ 4*d < 2*h then none else
    match root (scale*scale) d with
    | none => none
    | some j =>
      match root (outer h d j) d, root (outer h d (j+1)) d with
      | some l, some u => some (lo+l,hi+u+1)
      | _,_ => none

def lowerAbs (x : Int) := min x.natAbs (x+1).natAbs
def upperAbs (x : Int) := max x.natAbs (x+1).natAbs
def energyLo (xs : List Int) := (xs.map lowerAbs).sum
def energyHi (xs : List Int) := (xs.map upperAbs).sum

-- Only the proposed lower endpoints are read as numerical witnesses.
def witnesses (row : String) : Option (List Int) := do
  let tail ← (row.splitOn "\"[").getLast?
  ((tail.dropRight 2).splitOn ", ").mapM String.toInt?

def listText {α} (f : α → String) (xs : List α) :=
  "[" ++ String.intercalate ", " (xs.map f) ++ "]"

def encode (idx : Nat) (B : Box) (xs : List Int) (l u : Nat) (pass : Bool) :=
  let edges := listText (fun (i,j) => s!"({i}, {j})") B.g.es
  let cells := listText (fun c =>
    let h := c.hi.elim "None" toString
    s!"({c.lo}, {h}, {c.u})") B.cells
  let status := if pass then "pass" else "split"
  s!"{idx},{B.g.name},\"{edges}\",\"{cells}\",{status},{energyLo xs},{energyHi xs},{l},{u},\"{listText toString xs}\""

def checkNumeric (B : Box) (xs : List Int) : Bool :=
  xs.length == B.dim &&
    match polynomial B with
    | none => false
    | some p => brackets p xs

end Randic
