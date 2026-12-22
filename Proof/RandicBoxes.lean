import Std

/- Enumeration and coverage. hi = none represents an unbounded interval.
   The integer costs have scale 10000. There are no inputs from the CSV here. -/
namespace Randic

abbrev Edge := Nat × Nat
structure Shape where
  name : String
  n : Nat
  es : List Edge
  deriving Repr, Inhabited, BEq

structure Cell where
  lo : Nat
  hi : Option Nat
  u : Nat
  deriving Repr, Inhabited, BEq

structure Box where
  g : Shape
  cells : List Cell
  deriving Repr, Inhabited, BEq

def line (s : Nat) : List Edge := (List.range (s-1)).map fun i => (i,i+1)
def branch (i len : Nat) : List Edge :=
  (0,i) :: (List.range (len-1)).map fun j => (i+j,i+j+1)

def shapes (s : Nat) : List Shape :=
  [⟨"path",s,line s⟩] ++
  (if s ≥ 3 then [⟨"cycle",s,line s ++ [(s-1,0)]⟩] else []) ++
  ((List.range' 3 (s-3)).map fun a => ⟨"cycle-tail",s,line s ++ [(a-1,0)]⟩) ++
  ((List.range' 1 (s-1)).flatMap fun a => (List.range' a (s-a)).filterMap fun b =>
    let c := s-1-a-b
    if b ≤ c then some ⟨"three arms",s,branch 1 a ++ branch (1+a) b ++ branch (1+a+b) c⟩
    else none)

def Shape.neighbors (g : Shape) (v : Nat) : List Nat :=
  g.es.filterMap fun (i,j) => if i == v then some j else if j == v then some i else none

def options : Nat → List (Cell × Nat)
  | 1 => [(⟨1,some 1,0⟩,40),(⟨2,none,0⟩,900),(⟨1,some 1,1⟩,1100),(⟨2,some 2,1⟩,2500)]
  | 2 => [(⟨0,some 0,0⟩,0),(⟨1,none,0⟩,1300),(⟨0,some 0,1⟩,2200)]
  | 3 => [(⟨0,none,0⟩,1715)]
  | _ => []

-- Connect light neighbors of each vertex by a star. Count successful component merges.
def forestSize (hoods : List (List Nat)) (light : List Nat) : Nat := Id.run do
  let mut labels := (List.range hoods.length).toArray
  let mut count := 0
  for h in hoods do
    match h.filter (fun v => light.contains v) with
    | [] => pure ()
    | i :: js =>
      for j in js do
        let x := labels[i]!
        let y := labels[j]!
        if x != y then
          labels := labels.map (fun z => if z == y then x else z)
          count := count + 1
  return count

def startsAt (g : Shape) (hoods : List (List Nat)) (acc : List Cell)
    (cost : Nat) (light : List Nat) (leaves : Nat) : List Nat → List Box
  | [] =>
    if (g.n == 2 && leaves == 0) ||
       (g.name == "cycle" && g.n == 3 && cost == 0) then []
    else if cost + 625 * forestSize hoods light < (if (g.n+leaves)%2 == 1 then 1716 else 3432)
    then [⟨g,acc.reverse⟩] else []
  | k :: ks => (options k).flatMap fun (cell,w) =>
      if cost+w ≥ 3432 then [] else
        startsAt g hoods (cell::acc) (cost+w)
          (if w ≤ 40 then acc.length :: light else light) (leaves+cell.u) ks

def starts : List Box :=
  (List.range' 2 8).flatMap fun s => (shapes s).flatMap fun g =>
    let h := (List.range s).map g.neighbors
    startsAt g h [] 0 [] 0 (h.map List.length)

def Cell.width (a : Cell) : Nat × Nat :=
  match a.hi with
  | none => (1,a.lo+1)
  | some b => (b-a.lo,(a.lo+1)*(b+1))

def priority (x y : Cell) : Bool :=
  let a := x.width.1 * y.width.2
  let b := y.width.1 * x.width.2
  a > b || (a == b && x.lo < y.lo)

def chosen (cs : List Cell) : Nat :=
  cs.zipIdx.foldl (fun j z => if priority z.1 cs[j]! then z.2 else j) 0

def divide : List Cell → Nat → Option (List Cell × List Cell)
  | [],_ => none
  | c::cs,0 =>
    let m := match c.hi with | none => 2*c.lo+1 | some b => (c.lo+b)/2
    if c.lo ≤ m && (c.hi.all (fun h => m < h)) then
      some (⟨m+1,c.hi,c.u⟩::cs,⟨c.lo,some m,c.u⟩::cs)
    else none
  | c::cs,i+1 => (divide cs i).map fun (a,b) => (c::a,c::b)

-- A point specifies the arm multiplicity and direct leaves at every vertex.
abbrev Point := List (Nat × Nat)
def fits : List Cell → Point → Prop
  | [], [] => True
  | c::cs, (m,u)::p =>
    c.lo ≤ m ∧ (∀ b, c.hi = some b → m ≤ b) ∧ c.u = u ∧ fits cs p
  | _,_ => False

theorem divide_covers {cs a b : List Cell} {p : Point} {i : Nat}
    (hd : divide cs i = some (a,b)) (hp : fits cs p) :
    fits a p ∨ fits b p := by
  induction cs generalizing a b p i with
  | nil => simp [divide] at hd
  | cons c cs ih =>
    cases p with
    | nil => simp [fits] at hp
    | cons v p =>
      obtain ⟨m,u⟩ := v
      simp only [fits] at hp
      cases i with
      | zero =>
        simp only [divide] at hd
        generalize (match c.hi with | none => 2*c.lo+1 | some b => (c.lo+b)/2) = cut at hd
        split at hd
        · simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl,rfl⟩ := hd
          by_cases hm : m ≤ cut
          · exact Or.inr ⟨hp.1,by simpa using hm,hp.2.2.1,hp.2.2.2⟩
          · exact Or.inl ⟨Nat.lt_of_not_ge hm,hp.2.1,hp.2.2.1,hp.2.2.2⟩
        · contradiction
      | succ i =>
        simp only [divide] at hd
        cases h : divide cs i with
        | none => simp [h] at hd
        | some z =>
          obtain ⟨x,y⟩ := z
          simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl,rfl⟩ := hd
          rcases ih h hp.2.2.2 with hl|hr
          · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,hl⟩
          · exact Or.inr ⟨hp.1,hp.2.1,hp.2.2.1,hr⟩

end Randic
