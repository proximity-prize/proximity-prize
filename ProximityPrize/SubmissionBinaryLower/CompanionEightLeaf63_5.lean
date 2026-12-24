import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockEight63_5 {k l s a d o z i b R H g e m π₀ xr yr:ℤ}
 (hypB:0≤ 1-z) (hypC:0≤ -1+b) (hypE:0≤ k-2*a-4*R+4*H-2*xr)
 (hypF:0≤ -4-k-2*z∨0≤ k+2*z) (hypG:0≤ a-z) (hypJ:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (hypL:0≤ 1+4*R-e+π₀) (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (hypa4:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypa7:0≤ -a-2*d+3*o+i) (hypb4:0≤ g) (hypb8:0≤ 1+2*d-o)
 (hypc:0≤ -m) (hypc5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr) (hypd0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypd2:0≤ m) (hypd4:0≤ b) (hyph:0≤ i-b)
 (hypj:0≤ -g∧0≤ 2*d-o) (hypn:0≤ -i+e) (hypp:0≤ -s)
 (hypr:0≤ 1-i-H) (hyptargetBad:5*k-6*s+3*a+2*d-10*z+25*i-16*b+2*R+25*H≤ -1) (hyptx0:xr≤0∨yr≤0)
 (hyptx2:yr≤xr∨0≤xr) (hypv:0≤ -l+2*s-o) (hypw:0≤ H)
 (hypy:0≤ k+2*i-m):False:=by
 rcases hyptx2 with hyptx2|hyptx2;{rcases hypJ with hypJ|hypJ;{linarith only[hypB,hypC,hypE,hypG,hypJ,hypL,hypa7,hypb4,hypc,hypd0,hyph,hypj,hypn,hypp,hyptargetBad,hyptx2,hypv,hypw]};{linarith only[hypB,hypC,hypE,hypG,hypJ,hypL,hypa7,hypb4,hypc,hypd0,hyph,hypj,hypn,hypp,hyptargetBad,hyptx2,hypv,hypw]}};{rcases hyptx0 with hyptx0|hyptx0;{rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypG,hypa4,hypa7,hypb8,hypc5,hypd4,hyph,hypp,hyptargetBad,hyptx2,hypw]};{rcases hypF with hypF|hypF;{linarith only[hypF,hypG,hypa4,hypa7,hypd2,hyph,hypj,hypp,hypr,hyptargetBad,hyptx0,hypw,hypy]};{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{linarith only[hypC,hypONE]};{linarith only[hypC,hypF,hypG,hypONE,hypa4,hypa7,hyph,hypj,hypp,hyptargetBad,hyptx0,hypw]};{rcases hypJ with hypJ|hypJ;{linarith only[hypC,hypE,hypJ,hypL,hypONE,hypa7,hypc,hypc5,hyph,hypj,hypn,hypp,hypr,hyptargetBad,hyptx2]};{linarith only[hypC,hypE,hypJ,hypL,hypONE,hypa7,hypc,hypc5,hyph,hypj,hypn,hypp,hypr,hyptargetBad,hyptx2]}};{linarith only[hypC,hypG,hypONE,hypa4,hypa7,hypc5,hyph,hypj,hypp,hyptargetBad,hyptx0,hypw]};{linarith only[hypC,hypE,hypG,hypONE,hypa7,hypd2,hyph,hypj,hypp,hyptargetBad,hyptx2,hypw,hypy]}}}};{linarith only[hypB,hypC,hypE,hypG,hypa7,hypb4,hypd0,hyph,hypj,hypp,hyptargetBad,hyptx0,hyptx2,hypv,hypw]}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
