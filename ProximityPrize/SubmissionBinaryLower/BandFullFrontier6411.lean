import ProximityPrize.SubmissionBinaryLower.BandCollarGeometry6411
import ProximityPrize.SubmissionBinaryLower.H16Total6410
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407ExteriorNative B6407NativeLabelAssembly
open B6401FactorBound (G_val)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem weight_of_upper_failure {wf n₀ n₁ n₃ e g : ℤ}
    (z0 : 0≤n₀) (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e)
    (gl : 20972≤g)
    (fit : 3*1482028+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : wf≤5517295 := by
  rcases upper with h|h|h|h
  all_goals simp only [upper0,upper1,upper2,upper3] at h
  all_goals linarith only [z0,z1,z3,ze,gl,fit,h]

theorem full_frontier_of_failed {wf n₀ n₁ n₃ e g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5517295)
    (z0 : 0≤n₀) (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e)
    (gl : 20972≤g) (gu : g≤26999) (charge : e+3*n₃≤44420)
    (fit : 3*1482028+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (mid : mid0 wf n₀ n₁ n₃ e≤0 ∨ mid1 wf n₀ n₁ n₃ e≤0 ∨ mid2 wf n₀ n₁ n₃ e≤0 ∨ mid3 wf n₀ n₁ n₃ e≤0)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    : n₀+n₁≤8300 ∧ ¬B6407H16Total.EncodedPass wf n₀ n₁ n₃ e := by
  constructor
  · rcases mid with h|h|h|h <;> rcases upper with k|k|k|k
    all_goals simp only [mid0,mid1,mid2,mid3,upper0,upper1,upper2,upper3] at h k
    all_goals linarith only [wflo,wfhi,z0,z1,z3,ze,gl,gu,charge,fit,h,k]
  · intro valid
    have pos := valid.2.2 1 (Or.inl rfl) false
    norm_num [B6407H16Total.encodedMargin] at pos
    rcases mid with h|h|h|h <;> rcases upper with k|k|k|k
    all_goals simp only [mid0,mid1,mid2,mid3,upper0,upper1,upper2,upper3] at h k
    all_goals linarith only [wflo,wfhi,z0,z1,z3,ze,gl,gu,charge,fit,h,k,pos]


#print axioms full_frontier_of_failed
end ProximityPrize.SubmissionBinaryLower.B6411BandCollar
