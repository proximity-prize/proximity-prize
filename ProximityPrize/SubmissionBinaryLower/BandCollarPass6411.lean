import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.BandCollarShear6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
set_option maxHeartbeats 4000000
theorem pass_of_pure_tax {q : ℕ} (hq : q=1 ∨ q=2) {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5516446)
    (z0 : 0≤n₀) (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (zt : 0≤tau)
    (gl : 20972≤g) (gu : g≤21789) (charge : e+3*n₃≤40659)
    (fit : 3*1482028+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (mid : mid0 wf n₀ n₁ n₃ e≤0 ∨ mid1 wf n₀ n₁ n₃ e≤0 ∨ mid2 wf n₀ n₁ n₃ e≤0 ∨ mid3 wf n₀ n₁ n₃ e≤0)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g) :
    B6411BandCollarShear.AffinePass q (wf-5242874) n₀ n₁ n₃ e 0 tau := by
  by_contra fail
  rw [B6411BandCollarShear.affine_failure q hq] at fail
  rcases hq with rfl|rfl <;> rcases fail with f|f|f|f|f
  all_goals norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
  all_goals rcases mid with h|h|h|h <;> rcases upper with k|k|k|k
  all_goals simp only [mid0,mid1,mid2,mid3,upper0,upper1,upper2,upper3] at h k
  all_goals linarith only [wflo,wfhi,z0,z1,z3,ze,zt,gl,gu,charge,fit,h,k,tax,f]

end ProximityPrize.SubmissionBinaryLower.B6411BandCollar
