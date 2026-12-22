import RandicCertificate
namespace Randic

-- Negative controls. The first changes the numerical witnesses before the
-- row-text comparison. The other controls exercise replay and coverage.
def perturbedNumeric : Bool :=
  match starts, rows with
  | b :: _, r :: _ =>
    match witnesses r with
    | some (x :: xs) => checkNumeric b (x::xs) && !checkNumeric b ((x+1)::xs)
    | _ => false
  | _,_ => false

def negativeTests : Bool :=
  perturbedNumeric &&
  !replay (rows.eraseIdx 5) starts 1 &&
  !replay (rows.set 1 rows[0]!) starts 1 &&
  !replay (rows.set 0 (rows[0]!.replace "1296121040" "1296121041")) starts 1 &&
  !replay (rows.set 4 (rows[4]!.replace ",split," ",pass,")) starts 1

theorem rejects_corruptions : negativeTests = true := by native_decide

def profile :=
  (["path","cycle","three arms","cycle-tail"].map fun name =>
    ((starts.filter (fun b => b.g.name == name)).length,
     (rows.filter (fun r => (r.splitOn (","++name++",")).length == 2)).length))

def endpointTotal : Nat :=
  (rows.map fun row =>
    let xs := (witnesses row).getD []
    (xs ++ xs.map (· + 1)).eraseDups.length).sum

theorem checked_profile :
    profile = [(65,389),(21,41),(6,20),(3,11)] ∧ endpointTotal = 10632 := by
  native_decide

#print axioms rejects_corruptions
#print axioms checked_profile
end Randic
