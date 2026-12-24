import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockEight63_9 {k l s a d o z i b yy R H T g m xr yr uu zz:ℤ}
 (hypB:0≤ 1-z) (hypC:0≤ -1+b) (hypE:0≤ k-2*a-4*R+4*H-2*xr)
 (hypEU:0≤ -a+o-2*R+T+2*g-uu) (hypEZ:0≤a-o-yy+R-g+zz) (hypG:0≤ a-z)
 (hypI:0≤ -8+R-T) (hypU:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypW:0≤ k+3*i+T)
 (hypa4:0≤ -k+2*a+4*R-4*H+2*xr) (hypa7:0≤ -a-2*d+3*o+i) (hypa9:0≤ yy)
 (hypb4:0≤ g) (hypc:0≤ -m) (hypc3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypcutRNTA2:R-T≤ 8∨16≤ R-T) (hypcutkP2zNxrA2:k+2*z-xr≤ 4∨8≤ k+2*z-xr) (hypd0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypd2:0≤ m) (hypd6:0≤ a-o+2*R-T-2*g+uu) (hyph:0≤ i-b)
 (hypj:0≤ -g∧0≤ 2*d-o) (hypp:0≤ l-2*s+o) (hypr:0≤ 1-i-H)
 (hyptargetBad:5*k-6*s+3*a+2*d-10*z+25*i-16*b+2*R+25*H≤ -1) (hyptu0:uu≤yr∨zz≤yr) (hyptu2:zz≤uu∨yr≤uu)
 (hyptx0:xr≤0∨yr≤0) (hyptx2:yr≤xr∨0≤xr) (hypw:0≤ H)
 (hypy:0≤ k+2*i-m):False:=by
 rcases hypU with hypU|hypU;{rcases hyptx2 with hyptx2|hyptx2;{linarith only[hypB,hypE,hypG,hypI,hypU,hypW,hypb4,hypd0,hypd2,hyph,hypj,hypp,hypr,hyptargetBad,hyptx2,hypw,hypy]};{rcases hyptu2 with hyptu2|hyptu2;{linarith only[hypEU,hypEZ,hypI,hypa9,hypj,hyptu2]};{rcases hyptu0 with hyptu0|hyptu0;{rcases hyptx0 with hyptx0|hyptx0;{rcases hypcutRNTA2 with hypcutRNTA2|hypcutRNTA2;{rcases hypcutkP2zNxrA2 with hypcutkP2zNxrA2|hypcutkP2zNxrA2;{linarith only[hypE,hypG,hypI,hypU,hypW,hypb4,hypc3,hypcutkP2zNxrA2,hypd6,hyph,hypj,hypp,hypr,hyptargetBad,hyptu0,hyptx0,hypw]};{linarith only[hypB,hypC,hypU,hypa4,hypb4,hypc3,hypcutRNTA2,hypcutkP2zNxrA2,hypd6,hyph,hypj,hypp,hyptargetBad,hyptu0,hyptx2,hypw]}};{linarith only[hypB,hypG,hypU,hypW,hypa4,hypb4,hypc3,hypcutRNTA2,hypd6,hyph,hypj,hypp,hypr,hyptargetBad,hyptu0,hyptx0,hypw]}};{linarith only[hypB,hypE,hypEU,hypG,hypI,hypU,hypb4,hypd0,hyph,hypj,hypp,hypr,hyptargetBad,hyptu2,hyptx0,hyptx2,hypw]}};{linarith only[hypEU,hypEZ,hypI,hypa9,hypj,hyptu0,hyptu2]}}}};{linarith only[hypB,hypG,hypI,hypU,hypW,hypa7,hypb4,hypc,hyph,hypj,hypp,hypr,hyptargetBad,hypw,hypy]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
