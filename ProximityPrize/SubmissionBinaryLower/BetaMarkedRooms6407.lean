import ProximityPrize.SubmissionBinaryLower.BetaMarkedPrice6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

set_option autoImplicit false
set_option maxHeartbeats 1800000


/-- Both stored room predicates follow from the native shell and marker
bounds, without restricting the factor to the old weight interval. -/
theorem native_rectangle_rooms (t n₀ n₁ n₃ E f tau l : ℤ)
    (nonnegativeThree : 0≤n₃) (finite : f≤n₁) (low : l=n₀+n₁)
    (tangent : 6*n₀+3*(n₁-f)≤20999) (alphabet : f+2*E+6*n₃≤59999)
    (shell : t≤275668+2*n₃) (derivative : 3*t+4*l<1048576)
    (degree : 27*tau≤-3984642+25*t+42*n₀+16*n₁-16*n₃+16*E+16*f) :
    0≤1201747786-3354*n₀-3354*n₁-3354*E+184*f-4953*tau ∧
    0≤1201747787-t-3354*n₀-3354*n₁-3354*E+184*f-4952*tau := by
  constructor <;>
    linarith only [nonnegativeThree,finite,low,tangent,alphabet,shell,derivative,degree]

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
