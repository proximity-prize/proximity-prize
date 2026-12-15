import ProximityPrize.SubmissionLower.Finish14Window
import ProximityPrize.SubmissionLower.Solve12ModestStrategy

/-! Close the two geometric inputs to the low bound at overhead 2399.
The Boolean witness selects the cost vector verified for each cut. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979

theorem Solve12.packed_bounds : Solve12.PackedBounds := by
  constructor
  · intro w Γ s hm H D full branches avoid hzero
    exact Solve12.Retarget.empty_head_price D full branches avoid hzero
  · intro w Γ s hm H cap D full branches avoid ht htest
    apply Solve12.Retarget.modest_head_price D full branches avoid ht
    rcases htest with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

theorem Finish14.through2399 : Part01.WindowBound 1 2399 274782774821945686 :=
  Finish14.through2399_of_packed Solve12.packed_bounds

#print axioms Finish14.through2399

end Koala6979
