import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_5 {k s a d o z i b yy R H T v g xr rA rE W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:b≤0) (hypE:0≤ g)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa7:0≤ xr-rE) (hypc5:0≤ -s) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypj3:0≤ rE) (hypp:0≤ 1+2*d-o)
 (hyprUend:rU≤2) (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hypu:0≤ -4+R-T) (hypuA:0≤rU+2*W):False:=by
 linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypS,hypV,hypa2,hypa7,hypc5,hypd0,hypd3,hypj3,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
