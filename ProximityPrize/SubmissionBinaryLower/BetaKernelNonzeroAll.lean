import Mathlib.Tactic
set_option Elab.async false

set_option maxHeartbeats 30000000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NonzeroP0













theorem fourth_factor_monotone (H g : ℚ) (hH : 32 ≤ H) (hg : 0 ≤ g) :
    (31 / 32 : ℚ) * g ≤ ((H - 1) / H) * g := by
  have Hpos : 0 < H := by linarith
  have factor : (31 / 32 : ℚ) ≤ (H - 1) / H := (le_div_iff₀ Hpos).2 (by linarith)
  exact mul_le_mul_of_nonneg_right factor hg

structure Assignment where
  «t» : ℚ
  «l» : ℚ
  «a» : ℚ
  «h» : ℚ
  «ph» : ℚ
  «eps» : ℚ
  «k» : ℚ
  «r» : ℚ
  «E» : ℚ
  «xi» : ℚ
  «d1» : ℚ
  «dy» : ℚ
  «dp» : ℚ
  «fo» : ℚ
  «dz» : ℚ
  «d2» : ℚ
  «mm» : ℚ
  «B» : ℚ
  «delta» : ℚ
  «zero» : ℚ
  «n0» : ℚ
  «n1» : ℚ
  «n3» : ℚ
  «exceptional» : ℚ
  «wf» : ℚ
  «tax» : ℚ
  «z0» : ℚ
  «z1» : ℚ
  «z2» : ℚ
  «z3» : ℚ
  «z4» : ℚ
  «z5» : ℚ
  «z6» : ℚ
  «z7» : ℚ
  «z8» : ℚ
  «z9» : ℚ
  «z10» : ℚ
  «z11» : ℚ
  «z12» : ℚ
  «z13» : ℚ
  «z14» : ℚ
  «z15» : ℚ
  «z16» : ℚ
  «z17» : ℚ
  «z18» : ℚ
  «z19» : ℚ
  «z20» : ℚ
  «z21» : ℚ
  «z22» : ℚ








































































































































end ProximityPrize.SubmissionBinaryLower.BetaKernel.NonzeroP0
