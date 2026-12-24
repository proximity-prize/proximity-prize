import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockEight63_10 {k l s a d o z i b R H g m xr yr:ℤ}
 (hypB:0≤ 1-z) (hypC:0≤ -1+b) (hypE:0≤ k-2*a-4*R+4*H-2*xr)
 (hypG:0≤ a-z) (hypa4:0≤ -k+2*a+4*R-4*H+2*xr) (hypa7:0≤ -a-2*d+3*o+i)
 (hypb4:0≤ g) (hypb8:0≤ 1+2*d-o) (hypc:0≤ -1+k+2*i-m)
 (hypc5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr) (hypd0:0≤ l+2*a-o+4*R-2*g+2*yr) (hypd2:0≤ m)
 (hypd4:0≤ b) (hyph:0≤ i-b) (hypj:0≤ -g∧0≤ 2*d-o)
 (hypp:0≤ -s) (hypr:0≤ 1-i-H) (hyptargetBad:5*k-6*s+3*a+2*d-10*z+25*i-16*b+2*R+25*H≤ -1)
 (hyptx0:xr≤0∨yr≤0) (hyptx2:yr≤xr∨0≤xr) (hypv:0≤ -l+2*s-o)
 (hypw:0≤ H):False:=by
 rcases hyptx2 with hyptx2|hyptx2;{rcases hyptx0 with hyptx0|hyptx0;{linarith only[hypB,hypC,hypE,hypG,hypa7,hypb4,hypd0,hyph,hypj,hypp,hyptargetBad,hyptx0,hyptx2,hypv,hypw]};{linarith only[hypB,hypC,hypE,hypG,hypa7,hypb4,hypd0,hyph,hypj,hypp,hyptargetBad,hyptx0,hyptx2,hypv,hypw]}};{rcases hyptx0 with hyptx0|hyptx0;{rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypG,hypa4,hypa7,hypb8,hypc5,hypd4,hyph,hypp,hyptargetBad,hyptx2,hypw]};{linarith only[hypG,hypa4,hypa7,hypc,hypc5,hypd2,hyph,hypj,hypp,hypr,hyptargetBad,hyptx0,hypw]}};{linarith only[hypB,hypC,hypE,hypG,hypa7,hypb4,hypd0,hyph,hypj,hypp,hyptargetBad,hyptx0,hyptx2,hypv,hypw]}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
