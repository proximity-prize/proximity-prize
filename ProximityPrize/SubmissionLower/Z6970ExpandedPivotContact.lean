import ProximityPrize.SubmissionLower.Z6970ExpandedRankBudget
import ProximityPrize.SubmissionLower.Low48PrimaryPivotRect
set_option Elab.async false

-- merged module Z6970ExpandedTriangle
section Merged_Z6970ExpandedTriangle

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedTaper6970
open Low48PrimaryPivot (twiceTri)
open ExpandedPivotOpt6970 (Column Triple columnPoint)

def triangle (z : Column) : ℤ :=
  let p := columnPoint z
  if p.index ≤ 1679 then
    twiceTri (3000 + (p.index : ℤ) - (p.contact : ℤ) - 1679) -
      twiceTri (3000 + (p.index : ℤ) - (p.contact : ℤ) - 3514)
  else 0

end ExpandedTaper6970

end Merged_Z6970ExpandedTriangle

-- merged module Z6970ExpandedPivotContact
section Merged_Z6970ExpandedPivotContact

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ExpandedPivotOpt6970

def Triple.floorChoice (p : Triple) : ℕ :=
  min p.fourthCap
    (min ((p.b+p.c-p.room)/2) ((p.b + (500-p.f)-p.room)/3))

theorem fourth_eq_floor (p : Triple) : p.fourth = p.floorChoice := by
  unfold Triple.fourth Triple.floorChoice
  dsimp
  split
  · rename_i h
    obtain ⟨hCap,hGain⟩ := h
    simp only [Triple.gainAt] at hGain
    omega
  · rfl

theorem contact_eq_gain (p : Triple) :
    p.contact = p.c+2*p.f+p.room+p.gainAt p.floorChoice := by
  have h : p.floorChoice ≤ p.fourthCap := min_le_left _ _
  rw [Triple.fourthCap] at h
  simp only [Triple.contact, Triple.packet, Groups.gain, fourth_eq_floor, Triple.gainAt]
  omega

end ExpandedPivotOpt6970

end Merged_Z6970ExpandedPivotContact
