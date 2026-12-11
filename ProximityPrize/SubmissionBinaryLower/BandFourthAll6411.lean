import ProximityPrize.SubmissionBinaryLower.BandFourthAdapterExt6411
import ProximityPrize.SubmissionBinaryLower.BandFourthAdapterHigh6411
import ProximityPrize.SubmissionBinaryLower.BandFourthAdapterExc6411
import ProximityPrize.SubmissionBinaryLower.BandFourthAdapterThree6411
import ProximityPrize.SubmissionBinaryLower.BandFourthAdapterOne6411
import ProximityPrize.SubmissionBinaryLower.BandFourthAdapterZero6411
import ProximityPrize.SubmissionBinaryLower.BandFourthPhysical6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open B6407NativePlace
theorem band_fourth_arithmetic : BandFourthArithmetic := by
  intro k n pr g d den comb
  cases k
  · exact nativeBandCutExt n pr g d den comb
  · exact nativeBandCutHigh n pr g d den comb
  · exact nativeBandCutExc n pr g d den comb
  · exact nativeBandCutThree n pr g d den comb
  · exact nativeBandCutOne n pr g d den comb
  · exact nativeBandCutZero n pr g d den comb
#print axioms band_fourth_arithmetic
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
