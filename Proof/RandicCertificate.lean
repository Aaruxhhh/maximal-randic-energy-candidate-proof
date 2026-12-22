import RandicReplay
namespace Randic

def rows : List String := csvLines (include_str "../certificates/cases.csv")

def terminalRows := rows.filter fun r => (r.splitOn ",pass,").length == 2
def certificateOK : Bool :=
  starts.length == 95 && rows.length == 461 && terminalRows.length == 278 &&
  (terminalRows.filter fun r => (r.splitOn "None").length > 1).length == 149 &&
  replay rows starts 1

theorem certificate_checked : certificateOK = true := by native_decide

theorem starting_boxes_covered : ∀ B ∈ starts, Covered B := by
  have h := certificate_checked
  unfold certificateOK at h
  exact replay_covers (Bool.and_eq_true_iff.mp h).2

#print axioms replay_covers
#print axioms starting_boxes_covered
end Randic
