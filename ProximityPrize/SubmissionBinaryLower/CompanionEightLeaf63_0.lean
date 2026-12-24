import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockEight63_0 {k l s a d o z i b R H g m xr yr:ℤ}
 (hypA:0≤ -2*d+o) (hypB:0≤ 1-z) (hypC:0≤ -b)
 (hypE:0≤ k-2*a-4*R+4*H-2*xr) (hypG:0≤ a-z) (hypa4:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypa7:0≤ -a-2*d+3*o+i) (hypb2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H) (hypb4:0≤ g)
 (hypb5:0≤ -1-d∨0≤ d) (hypb8:0≤ 1+2*d-o) (hypc5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (hypd0:0≤ l+2*a-o+4*R-2*g+2*yr) (hypd2:0≤ m) (hypd4:0≤ b)
 (hyph:0≤ i-b) (hypp:0≤ -s) (hypr:0≤ 1-i-H)
 (hyptargetBad:5*k-6*s+3*a+2*d-10*z+25*i-16*b+2*R+25*H≤ -1) (hyptx0:xr≤0∨yr≤0) (hyptx2:yr≤xr∨0≤xr)
 (hypv:0≤ -l+2*s-o) (hypw:0≤ H) (hypx:0≤ -4-xr∨0≤ xr)
 (hypy:0≤ k+2*i-m):False:=by
 rcases hyptx2 with hyptx2|hyptx2;{rcases hyptx0 with hyptx0|hyptx0;{rcases hypb5 with hypb5|hypb5;{linarith only[hypC,hypG,hypa4,hypa7,hypb5,hypb8,hypd2,hyph,hypp,hyptargetBad,hyptx0,hypw,hypy]};{rcases hypc5 with hypc5|hypc5;{rcases hypx with hypx|hypx;{linarith only[hypB,hypE,hypG,hypa7,hypb4,hypb5,hypd0,hypd4,hyph,hypp,hyptargetBad,hyptx2,hypv,hypw,hypx]};{linarith only[hypB,hypG,hypa4,hypb5,hypc5,hypd4,hyph,hypp,hyptargetBad,hypw,hypx]}};{linarith only[hypE,hypG,hypa7,hypb4,hypb5,hypc5,hypd0,hypd2,hypd4,hyph,hypp,hyptargetBad,hyptx0,hyptx2,hypv,hypy]}}};{rcases hypb5 with hypb5|hypb5;{linarith only[hypC,hypE,hypG,hypa7,hypb2,hypb4,hypb5,hypb8,hypd0,hyph,hypp,hyptargetBad,hyptx0,hyptx2,hypw]};{rcases hypx with hypx|hypx;{linarith only[hypB,hypE,hypG,hypa7,hypb4,hypb5,hypd0,hypd4,hyph,hypp,hyptargetBad,hyptx2,hypv,hypw,hypx]};{rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypG,hypa4,hypb5,hypc5,hypd4,hyph,hypp,hyptargetBad,hypw,hypx]};{linarith only[hypE,hypG,hypa7,hypb4,hypb5,hypc5,hypd0,hypd2,hypd4,hyph,hypp,hypr,hyptargetBad,hyptx0,hyptx2,hypv,hypy]}}}}};{rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypG,hypa4,hypa7,hypb8,hypc5,hypd4,hyph,hypp,hyptargetBad,hyptx2,hypw]};{rcases hyptx0 with hyptx0|hyptx0;{rcases hypb5 with hypb5|hypb5;{linarith only[hypC,hypG,hypa4,hypa7,hypb5,hypb8,hypd2,hyph,hypp,hyptargetBad,hyptx0,hypw,hypy]};{linarith only[hypC,hypG,hypa4,hypb5,hypc5,hypd2,hyph,hypp,hyptargetBad,hyptx0,hypw,hypy]}};{rcases hypb5 with hypb5|hypb5;{linarith only[hypC,hypE,hypG,hypa7,hypb2,hypb4,hypb5,hypb8,hypd0,hyph,hypp,hyptargetBad,hyptx0,hyptx2,hypw]};{linarith only[hypA,hypC,hypE,hypG,hypb4,hypb5,hypc5,hypd0,hypd2,hyph,hypp,hyptargetBad,hyptx0,hypv,hypw,hypy]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
