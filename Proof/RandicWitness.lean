import RandicLayout
namespace Randic.Gram
def D : Nat := 10000000000
def unitSq : Nat := D*D
def tol : Nat := 100*D
abbrev Col := Bool × Array Int
def parse (row : String) : List Col :=
  (row.splitOn ";").map fun c =>
    let l := c.splitOn ","
    (l.head? == some "+", (l.tail.map fun s => s.toInt?.getD 0).toArray)
def sgn (c : Col) : Int := if c.1 then 1 else -1
def val (c : Col) (i : Nat) : Int := c.2[i]?.getD 0
def dot (cs : List Col) (i j : Nat) : Int :=
  (cs.map fun c => sgn c * val c i * val c j).sum
def weight (cs : List Col) (n : Nat) : Int :=
  (cs.map fun c => (List.ofFn fun i : Fin n => val c i ^ 2).sum).sum

def ratio (B : Box) (i j : Nat) : Nat × Nat :=
  let a := arcAt B i j
  let b := arcAt B j i
  (a.1*b.1,a.2*b.2)

def near (r : Nat × Nat) (z : Int) : Bool :=
  let a : Int := ↑r.1 * (unitSq:Int)^2
  let b : Int := ↑r.2
  decide (0 < b ∧ 0 ≤ z + tol ∧ a ≤ (z + tol)^2 * b ∧
    (z - tol ≤ 0 ∨ (z - tol)^2 * b ≤ a))

def check (B : Box) (cs : List Col) : Bool :=
  match thresholds B with
  | none => false
  | some (l,_) =>
    decide ((weight cs B.dim + (B.dim:Int)^2 * tol) * scale < (unitSq:Int) * l) &&
    (List.finRange B.dim).all fun i =>
      (List.finRange B.dim).all fun j => near (ratio B i j) (dot cs i j)

/-- Reject invalid signs, unparsable integers and wrong dimensions before decoding. -/
def validRow (n : Nat) (r : String) : Bool :=
  let cols := r.splitOn ";"
  cols.length == n && cols.all fun col =>
    match col.splitOn "," with
    | [] => false
    | sign :: xs => (sign == "+" || sign == "-") && xs.length == n &&
        xs.all fun x => x.toInt?.isSome

def sweep : List String → List Box → Bool
  | [],todo => todo.isEmpty
  | _::_,[] => false
  | r::rs,B::bs =>
    if r == "-" then
      match divide B.cells (chosen B.cells) with
      | none => false
      | some (a,b) => sweep rs (⟨B.g,a⟩::⟨B.g,b⟩::bs)
    else validRow B.dim r && (check B (parse r) && sweep rs bs)

def data := (include_str "../certificates/gram.txt").trim.splitOn "\n" |>.map String.trim
theorem checked : data.length = 461 ∧ (data.filter (· != "-")).length = 278 ∧
    sweep data starts = true := by native_decide
#print axioms checked
end Randic.Gram

