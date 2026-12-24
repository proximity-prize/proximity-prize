import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockEight63_16 {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (hypB:0≤ 1-z) (hypC:0≤ -1+b) (hypE:0≤ k-2*a-4*R+4*H-2*xr)
 (hypEZ:0≤a-o-yy+R-g+zz) (hypF:0≤ -4-k-2*z∨0≤ k+2*z) (hypG:0≤ a-z)
 (hypI:0≤ -8+R-T) (hypJ:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypL:0≤ 1+4*R-e+π₀)
 (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (hypU:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypW:0≤ k+3*i+T)
 (hypa4:0≤ -k+2*a+4*R-4*H+2*xr) (hypa7:0≤ -a-2*d+3*o+i) (hypa9:0≤ yy)
 (hypb5:0≤ -1-d∨0≤ d) (hypb8:0≤ 1+2*d-o) (hypc:0≤ -m)
 (hypc3:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypc5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr) (hypcutRNTA2:R-T≤ 8∨16≤ R-T)
 (hypcutkP2zNxrA2:k+2*z-xr≤ 4∨8≤ k+2*z-xr) (hypd0:0≤ l+2*a-o+4*R-2*g+2*yr) (hypd2:0≤ m)
 (hypd6:0≤ a-o+2*R-T-2*g+uu) (hyph:0≤ i-b) (hypj:0≤ -1+g∧0≤ -1-2*d+o)
 (hypn:0≤ -i+e) (hypp:0≤ l-2*s+o) (hypr:0≤ 1-i-H)
 (hyptargetBad:5*k-6*s+3*a+2*d-10*z+25*i-16*b+2*R+25*H≤ -1) (hyptu0:uu≤yr∨zz≤yr) (hyptx0:xr≤0∨yr≤0)
 (hyptx2:yr≤xr∨0≤xr) (hypw:0≤ H) (hypy:0≤ k+2*i-m):False:=by
 rcases hypU with hypU|hypU;{rcases hyptx2 with hyptx2|hyptx2;{linarith only[hypB,hypE,hypG,hypI,hypU,hypW,hypb8,hypd0,hypd2,hyph,hypj,hypp,hypr,hyptargetBad,hyptx2,hypw,hypy]};{rcases hyptx0 with hyptx0|hyptx0;{rcases hyptu0 with hyptu0|hyptu0;{rcases hypcutkP2zNxrA2 with hypcutkP2zNxrA2|hypcutkP2zNxrA2;{linarith only[hypE,hypG,hypI,hypU,hypW,hypa4,hypb8,hypc3,hypcutkP2zNxrA2,hypd6,hyph,hypj,hypp,hypr,hyptargetBad,hyptu0,hyptx0,hypw]};{rcases hypcutRNTA2 with hypcutRNTA2|hypcutRNTA2;{linarith only[hypB,hypC,hypU,hypa4,hypb8,hypc3,hypcutRNTA2,hypcutkP2zNxrA2,hypd6,hyph,hypj,hypp,hyptargetBad,hyptu0,hyptx2,hypw]};{linarith only[hypB,hypG,hypU,hypW,hypa4,hypb8,hypc3,hypcutRNTA2,hypd6,hyph,hypj,hypp,hypr,hyptargetBad,hyptu0,hyptx0,hypw]}}};{linarith only[hypB,hypEZ,hypG,hypI,hypW,hypa4,hypa7,hypa9,hypb8,hypc3,hyph,hypp,hypr,hyptargetBad,hyptu0,hyptx0,hypw]}};{linarith only[hypB,hypE,hypG,hypI,hypU,hypW,hypb8,hypd0,hyph,hypj,hypp,hypr,hyptargetBad,hyptx0,hyptx2,hypw]}}};{rcases hyptx2 with hyptx2|hyptx2;{rcases hypJ with hypJ|hypJ;{linarith only[hypB,hypE,hypG,hypJ,hypL,hypU,hypa7,hypb8,hypc,hypd0,hyph,hypj,hypn,hypp,hypr,hyptargetBad,hyptx2,hypw]};{linarith only[hypB,hypE,hypG,hypJ,hypL,hypU,hypa7,hypb8,hypc,hypd0,hyph,hypj,hypn,hypp,hypr,hyptargetBad,hyptx2,hypw]}};{rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypC,hypG,hypU,hypa4,hypa7,hypb8,hypc,hypc5,hyph,hypj,hypp,hyptargetBad,hyptx2,hypw]};{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{linarith only[hypC,hypONE]};{rcases hypF with hypF|hypF;{rcases hypJ with hypJ|hypJ;{linarith only[hypF,hypG,hypJ,hypL,hypU,hypa7,hypb8,hypd2,hyph,hypj,hypn,hypp,hypr,hyptargetBad,hypw,hypy]};{linarith only[hypF,hypG,hypJ,hypL,hypU,hypa7,hypb8,hypd2,hyph,hypj,hypn,hypp,hypr,hyptargetBad,hypw,hypy]}};{rcases hypJ with hypJ|hypJ;{linarith only[hypC,hypF,hypG,hypJ,hypL,hypONE,hypU,hypa7,hypb8,hypc,hyph,hypj,hypn,hypp,hyptargetBad,hypw]};{linarith only[hypC,hypF,hypG,hypJ,hypL,hypONE,hypU,hypa7,hypb8,hypc,hyph,hypj,hypn,hypp,hyptargetBad,hypw]}}};{rcases hypb5 with hypb5|hypb5;{linarith only[hypONE,hypa7,hypb5,hypb8,hypr,hypw]};{rcases hypJ with hypJ|hypJ;{linarith only[hypE,hypJ,hypL,hypONE,hypU,hypb5,hypc,hypc5,hyph,hypj,hypn,hypp,hypr,hyptargetBad,hyptx2,hypw]};{linarith only[hypB,hypE,hypJ,hypL,hypONE,hypU,hypb5,hypc,hyph,hypj,hypn,hypp,hypr,hyptargetBad,hyptx2,hypw]}}};{rcases hypJ with hypJ|hypJ;{linarith only[hypE,hypG,hypJ,hypL,hypONE,hypU,hypa7,hypb8,hypc,hypc5,hyph,hypj,hypn,hypp,hypr,hyptargetBad,hypw]};{linarith only[hypE,hypG,hypJ,hypL,hypONE,hypU,hypa7,hypb8,hypc,hypc5,hyph,hypj,hypn,hypp,hypr,hyptargetBad,hypw]}};{linarith only[hypE,hypG,hypONE,hypU,hypa7,hypb8,hypc,hyph,hypj,hypp,hypr,hyptargetBad,hyptx2,hypw,hypy]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
