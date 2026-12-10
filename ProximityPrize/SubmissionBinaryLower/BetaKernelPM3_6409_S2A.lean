import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6409_Base

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409

namespace PM3

private abbrev projectedRows := rows ++ derivedRows

namespace Seed2

private def leaf0Dual : Dual := [
  (97, 139518), (124, 172100), (254, 139518), (763, 112682),
  (764, 1178846), (765, 9700), (766, 79341), (767, 4477),
  (796, 108)]

theorem leaf0 (x : ℕ → ℚ) (one : x 0 = 1)
    (base : Satisfies projectedRows x)
    (h0 : failure00.Holds x)
    : False := by
  apply positive_constant x one 3489352525 (by decide)
  have checked := checked_nonpos x (projectedRows ++ #[failure00]) leaf0Dual [(0, 3489352525)]
    (base.append (Satisfies.singleton h0)) (by decide +kernel)
  exact checked

private def leaf1Dual : Dual := [
  (97, 139500), (124, 172084), (254, 139500), (763, 112648),
  (764, 1178638), (765, 9698), (766, 79329), (767, 4517),
  (796, 54)]

theorem leaf1 (x : ℕ → ℚ) (one : x 0 = 1)
    (base : Satisfies projectedRows x)
    (h0 : failure01.Holds x)
    : False := by
  apply positive_constant x one 3484274591 (by decide)
  have checked := checked_nonpos x (projectedRows ++ #[failure01]) leaf1Dual [(0, 3484274591)]
    (base.append (Satisfies.singleton h0)) (by decide +kernel)
  exact checked


end Seed2

end PM3
end ProximityPrize.SubmissionBinaryLower.BetaKernel6409
