import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockEight63_3 {i b e:ℤ}
 (hypC:0≤ -1+b) (hyph:0≤ i-b) (hypj:0≤ -e)
 (hypn:0≤ -i+e):False:=by
 linarith only[hypC,hyph,hypj,hypn]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
