import RandicArithmetic
namespace Randic

def csvLines (raw : String) := ((raw.trim.splitOn "\n").drop 1).map String.trim

def replay : List String → List Box → Nat → Bool
  | [], todo, _ => todo.isEmpty
  | _ :: _, [], _ => false
  | line :: ls, B :: todo, id =>
    match witnesses line, thresholds B with
    | some xs, some (l,u) =>
      checkNumeric B xs &&
      if energyHi xs < l then
        encode id B xs l u true == line && replay ls todo (id+1)
      else
        u < energyLo xs && encode id B xs l u false == line &&
        match divide B.cells (chosen B.cells) with
        | none => false
        | some (a,b) => replay ls (⟨B.g,a⟩::⟨B.g,b⟩::todo) (id+1)
    | _,_ => false

def Passed (B : Box) : Prop :=
  ∃ xs l u, checkNumeric B xs = true ∧ thresholds B = some (l,u) ∧ energyHi xs < l

def Covered (B : Box) : Prop :=
  ∀ p, fits B.cells p → ∃ C : Box, C.g = B.g ∧ fits C.cells p ∧ Passed C

theorem covered_of_pass {B : Box} (h : Passed B) : Covered B :=
  fun _ hp => ⟨B,rfl,hp,h⟩

theorem covered_of_divide {B : Box} {a b : List Cell}
    (h : divide B.cells (chosen B.cells) = some (a,b))
    (ha : Covered ⟨B.g,a⟩) (hb : Covered ⟨B.g,b⟩) : Covered B := by
  intro p hp
  rcases divide_covers h hp with x|x
  · exact ha p x
  · exact hb p x

-- The verifier consumes a row per stack operation. The conclusion quantifies
-- over all assignments, including every tail of every infinite interval.
theorem replay_covers {ls : List String} {todo : List Box} {id : Nat}
    (ok : replay ls todo id = true) : ∀ B ∈ todo, Covered B := by
  induction ls generalizing todo id with
  | nil =>
    cases todo <;> simp [replay] at *
  | cons row ls ih =>
    cases todo with
    | nil => simp
    | cons B todo =>
      rw [replay] at ok
      cases hw : witnesses row with
      | none => simp [hw] at ok
      | some xs =>
        cases ht : thresholds B with
        | none => simp [hw,ht] at ok
        | some lu =>
          obtain ⟨l,u⟩ := lu
          simp only [hw,ht,Bool.and_eq_true] at ok
          have hx := ok.1
          have rest := ok.2
          rw [List.forall_mem_cons]
          split at rest
          · rename_i h
            exact ⟨covered_of_pass ⟨xs,l,u,hx,ht,h⟩, ih (Bool.and_eq_true_iff.mp rest).2⟩
          · cases hd : divide B.cells (chosen B.cells) with
            | none => simp [hd] at rest
            | some ab =>
              obtain ⟨a,b⟩ := ab
              simp only [hd,Bool.and_eq_true] at rest
              have sub := ih rest.2
              rw [List.forall_mem_cons,List.forall_mem_cons] at sub
              exact ⟨covered_of_divide hd sub.1 sub.2.1, sub.2.2⟩

end Randic
