import ProximityPrize.SubmissionBinaryLower.BandTiltDimension6412
import ProximityPrize.SubmissionBinaryLower.PureTiltBounds6412
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
open B6412PureTiltBounds
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

theorem affine_of_encoded {q : ℕ} (hq : q=1 ∨ q=2) (wf n₀ n₁ n₃ e tau : ℤ) (p : encodedPass q wf n₀ n₁ n₃ e tau) :
    AffinePass q (wf-5242874) n₀ n₁ n₃ e 0 tau := by
  let t := wf-5242874
  obtain ⟨r0,r1,h0,h1,h2⟩ := p
  have c0 := raw_margin_eq_corner q hq 0 t n₀ n₁ n₃ e 0 tau
  have c1 := raw_margin_eq_corner q hq 1 t n₀ n₁ n₃ e 0 tau
  have c2 := raw_margin_eq_corner q hq 2 t n₀ n₁ n₃ e 0 tau
  change rawMargin q (5*q) 0 t n₀ n₁ n₃ e 0 tau = _ at c0
  change rawMargin q (40*q) 0 t n₀ n₁ n₃ e 0 tau = _ at c1
  change rawMargin q (40*q) (35*q) t n₀ n₁ n₃ e 0 tau = _ at c2
  change AffinePass q t n₀ n₁ n₃ e 0 tau
  unfold AffinePass
  rw [c0,c1,c2]
  refine ⟨?_,?_,?_,?_,?_⟩
  · change 0≤room0 t n₀ n₁ n₃ e tau at r0
    unfold affineWeight; unfold room0 at r0; linarith only [r0]
  · change 0≤room1 t n₀ n₁ n₃ e tau at r1
    unfold affineWeight; unfold room1 at r1; linarith only [r1]
  · change 0<(if q=1 then height0 t n₀ n₁ n₃ e tau else height3 t n₀ n₁ n₃ e tau) at h0
    rcases hq with rfl|rfl <;> simpa [cornerScale,encodedCorner,height0,height3] using h0
  · change 0<(if q=1 then height1 t n₀ n₁ n₃ e tau else height4 t n₀ n₁ n₃ e tau) at h1
    rcases hq with rfl|rfl <;> simpa [cornerScale,encodedCorner,height1,height4] using h1
  · change 0<(if q=1 then height2 t n₀ n₁ n₃ e tau else height5 t n₀ n₁ n₃ e tau) at h2
    rcases hq with rfl|rfl <;> simpa [cornerScale,encodedCorner,height2,height5] using h2

#print axioms affine_of_encoded
end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
