import ProximityPrize.SubmissionLower.Coupon18
set_option linter.all false
set_option Elab.async false
namespace aaa.aap
/-- The two coordinates of successive nodes use fixed-width unsigned increments.
The certificates check the unpacked list with the original page predicate. -/
def hWO(start base width levelWidth:ℕ):
  ℕ→ℕ→ℕ→ℕ→ List Node→ List Node
 | 0,_,_,_,tail=>tail
 | n+1,x,y,z,tail=>
  ⟨x,y⟩ :: hWO start base width levelWidth n
   (x+start+z%(1 <<< width))
   (y+base+(z >>> width)%(1 <<< levelWidth))
   (z >>> (width+levelWidth)) tail
end aaa.aap
