import RandicWitness

namespace Randic.Gram
/-- Negative controls run through the same queue and numerical checks as the proof. -/
def corruptionsRejected : Bool :=
  match data with
  | [] => false
  | first :: rest =>
    let flipped := "+" ++ first.drop 1
    let malformed := first.replace "-4082482905" "oops"
    let badSign := "?" ++ first.drop 1
    first.startsWith "-," && malformed != first &&
    !sweep (flipped :: rest) starts &&
    !sweep (malformed :: rest) starts &&
    !sweep (badSign :: rest) starts &&
    !sweep (("-," ++ first) :: rest) starts &&
    !sweep (data.eraseIdx 0) starts &&
    !sweep (data.eraseIdx 4) starts &&
    !sweep (data ++ ["-"]) starts

theorem rejects_corruptions : corruptionsRejected = true := by native_decide
end Randic.Gram
