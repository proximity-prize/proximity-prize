import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.BandCollarShear6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
set_option maxHeartbeats 4000000
theorem pass_of_cross_zero_window {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5242874≤wf) (wfhi : wf≤5517600)
    (z0 : 0≤n₀) (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (zt : 0≤tau)
    (gl : 0≤g) (gu : g≤21789) (charge : e+3*n₃≤44420)
    (high : 271390≤wf-5242874+2*n₀+n₁-n₃) (low : n₀+n₁≤8000)
    (tax : 3*tau≤wf-5242874+2*(n₀+n₁+n₃+e+g)) :
    B6411BandCollarShear.AffinePass q (wf-5242874) n₀ n₁ n₃ e 0 tau := by
  by_contra fail
  rw [B6411BandCollarShear.affine_failure q hq] at fail
  rcases hq with rfl|rfl <;> rcases fail with f|f|f|f|f
  all_goals norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
  all_goals linarith only [wflo,wfhi,z0,z1,z3,ze,zt,gl,gu,charge,high,low,tax,f]

end ProximityPrize.SubmissionBinaryLower.B6411BandCollar
