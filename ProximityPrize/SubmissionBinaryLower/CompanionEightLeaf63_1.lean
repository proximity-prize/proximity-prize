import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockEight63_1_aux0 {k l s a d o z i b yy R H T g m xr yr uu zz:ℤ}
 (hypB:0≤ 1-z) (hypC:0≤ -b) (hypE:0≤ k-2*a-4*R+4*H-2*xr)
 (hypEZ:0≤a-o-yy+R-g+zz) (hypG:0≤ a-z) (hypI:0≤ -R+T)
 (hypU:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypW:0≤ k+3*i+T) (hypa4:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypa7:0≤ -a-2*d+3*o+i) (hypa9:0≤ yy) (hypb2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (hypb4:0≤ g) (hypb8:0≤ 1+2*d-o) (hypc3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypc5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr) (hypd0:0≤ l+2*a-o+4*R-2*g+2*yr) (hypd2:0≤ m)
 (hypd4:0≤ b) (hypd6:0≤ a-o+2*R-T-2*g+uu) (hyph:0≤ i-b)
 (hypp:0≤ l-2*s+o) (hypt:0≤ 2*o+4*g-3*m) (hyptargetBad:5*k-6*s+3*a+2*d-10*z+25*i-16*b+2*R+25*H≤ -1)
 (hyptu0:uu≤yr∨zz≤yr) (hyptx0:xr≤0∨yr≤0) (hyptx2:yr≤xr∨0≤xr)
 (hypv:0≤ -l+2*s-o) (hypw:0≤ H) (hypx:0≤ -4-xr∨0≤ xr)
 (hypy:0≤ k+2*i-m):False:=by
 rcases hypU with hypU|hypU;{rcases hyptx2 with hyptx2|hyptx2;{rcases hypc5 with hypc5|hypc5;{rcases hypx with hypx|hypx;{rcases hyptu0 with hyptu0|hyptu0;{linarith only[hypB,hypC,hypE,hypI,hypW,hypa7,hypb4,hypb8,hypc3,hypd6,hyph,hypp,hyptargetBad,hyptu0,hyptx2,hypw,hypx]};{linarith only[hypB,hypC,hypEZ,hypU,hypa4,hypa9,hypb8,hypc3,hypd2,hyph,hypp,hyptargetBad,hyptu0,hypw,hypx,hypy]}};{rcases hyptu0 with hyptu0|hyptu0;{linarith only[hypB,hypI,hypU,hypa4,hypb4,hypb8,hypc3,hypc5,hypd4,hypd6,hyph,hypp,hyptargetBad,hyptu0,hypw,hypx]};{linarith only[hypB,hypEZ,hypU,hypa4,hypa9,hypb8,hypc3,hypc5,hypd4,hyph,hypp,hyptargetBad,hyptu0,hypw,hypx]}}};{rcases hyptx0 with hyptx0|hyptx0;{linarith only[hypC,hypG,hypa4,hypb2,hypc5,hypd2,hypp,hyptargetBad,hyptx0,hypw,hypy]};{linarith only[hypC,hypE,hypG,hypU,hypa7,hypb2,hypc5,hypd0,hypd2,hypt,hyptargetBad,hyptx0,hypv,hypw]}}};{rcases hyptx0 with hyptx0|hyptx0;{rcases hypc5 with hypc5|hypc5;{rcases hyptu0 with hyptu0|hyptu0;{linarith only[hypB,hypI,hypU,hypa4,hypb4,hypb8,hypc3,hypc5,hypd4,hypd6,hyph,hypp,hyptargetBad,hyptu0,hyptx2,hypw]};{linarith only[hypB,hypEZ,hypU,hypa4,hypa9,hypb8,hypc3,hypc5,hypd4,hyph,hypp,hyptargetBad,hyptu0,hyptx2,hypw]}};{linarith only[hypC,hypG,hypa4,hypb2,hypc5,hypd2,hypp,hyptargetBad,hyptx0,hypw,hypy]}};{rcases hypc5 with hypc5|hypc5;{rcases hyptu0 with hyptu0|hyptu0;{linarith only[hypB,hypI,hypU,hypa4,hypb4,hypb8,hypc3,hypc5,hypd4,hypd6,hyph,hypp,hyptargetBad,hyptu0,hyptx2,hypw]};{linarith only[hypB,hypEZ,hypU,hypa4,hypa9,hypb8,hypc3,hypc5,hypd4,hyph,hypp,hyptargetBad,hyptu0,hyptx2,hypw]}};{linarith only[hypC,hypE,hypG,hypU,hypa7,hypb2,hypc5,hypd0,hypd2,hypt,hyptargetBad,hyptx0,hypv,hypw]}}}};{rcases hyptx2 with hyptx2|hyptx2;{rcases hypc5 with hypc5|hypc5;{rcases hyptu0 with hyptu0|hyptu0;{rcases hypx with hypx|hypx;{linarith only[hypB,hypC,hypE,hypI,hypW,hypa7,hypb4,hypb8,hypc3,hypd6,hyph,hypp,hyptargetBad,hyptu0,hyptx2,hypw,hypx]};{linarith only[hypB,hypI,hypW,hypa4,hypa7,hypb4,hypb8,hypc3,hypc5,hypd4,hypd6,hyph,hypp,hyptargetBad,hyptu0,hypw,hypx]}};{rcases hypx with hypx|hypx;{linarith only[hypB,hypC,hypE,hypEZ,hypU,hypa7,hypa9,hypb4,hypb8,hypc3,hyph,hypp,hyptargetBad,hyptu0,hyptx2,hypw,hypx,hypy]};{linarith only[hypB,hypEZ,hypU,hypa4,hypa9,hypb8,hypc3,hypc5,hypd4,hyph,hypp,hypt,hyptargetBad,hyptu0,hypw,hypx,hypy]}}};{rcases hyptx0 with hyptx0|hyptx0;{linarith only[hypC,hypG,hypa4,hypb2,hypc5,hypd2,hypp,hyptargetBad,hyptx0,hypw,hypy]};{linarith only[hypC,hypE,hypG,hypU,hypb2,hypc5,hypd0,hypd2,hypp,hypt,hyptargetBad,hyptx0,hypw,hypy]}}};{rcases hypx with hypx|hypx;{linarith only[hyptx2,hypx]};{rcases hyptx0 with hyptx0|hyptx0;{rcases hypc5 with hypc5|hypc5;{rcases hyptu0 with hyptu0|hyptu0;{linarith only[hypB,hypI,hypW,hypa4,hypa7,hypb4,hypb8,hypc3,hypc5,hypd4,hypd6,hyph,hypp,hyptargetBad,hyptu0,hypw,hypx]};{linarith only[hypB,hypEZ,hypU,hypa4,hypa9,hypb8,hypc3,hypc5,hypd4,hyph,hypp,hypt,hyptargetBad,hyptu0,hypw,hypx,hypy]}};{linarith only[hypC,hypG,hypa4,hypb2,hypc5,hypd2,hypp,hyptargetBad,hyptx0,hypw,hypy]}};{rcases hypc5 with hypc5|hypc5;{rcases hyptu0 with hyptu0|hyptu0;{linarith only[hypB,hypI,hypW,hypa4,hypa7,hypb4,hypb8,hypc3,hypc5,hypd4,hypd6,hyph,hypp,hyptargetBad,hyptu0,hypw,hypx]};{linarith only[hypB,hypEZ,hypU,hypa4,hypa9,hypb8,hypc3,hypc5,hypd4,hyph,hypp,hypt,hyptargetBad,hyptu0,hypw,hypx,hypy]}};{linarith only[hypC,hypE,hypG,hypU,hypb2,hypc5,hypd0,hypd2,hypp,hypt,hyptargetBad,hyptx0,hypw,hypy]}}}}}

theorem blockEight63_1 {k l s a d o z i b yy R H T g m xr yr uu zz:ℤ}
 (hypB:0≤ 1-z) (hypC:0≤ -b) (hypE:0≤ k-2*a-4*R+4*H-2*xr)
 (hypEZ:0≤a-o-yy+R-g+zz) (hypG:0≤ a-z) (hypI:0≤ -R+T∨0≤ -8+R-T)
 (hypU:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypW:0≤ k+3*i+T) (hypa4:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypa7:0≤ -a-2*d+3*o+i) (hypa9:0≤ yy) (hypb2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (hypb4:0≤ g) (hypb8:0≤ 1+2*d-o) (hypc3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypc5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr) (hypd0:0≤ l+2*a-o+4*R-2*g+2*yr) (hypd2:0≤ m)
 (hypd4:0≤ b) (hypd6:0≤ a-o+2*R-T-2*g+uu) (hyph:0≤ i-b)
 (hypp:0≤ l-2*s+o) (hypt:0≤ 2*o+4*g-3*m) (hyptargetBad:5*k-6*s+3*a+2*d-10*z+25*i-16*b+2*R+25*H≤ -1)
 (hyptu0:uu≤yr∨zz≤yr) (hyptx0:xr≤0∨yr≤0) (hyptx2:yr≤xr∨0≤xr)
 (hypv:0≤ -l+2*s-o) (hypw:0≤ H) (hypx:0≤ -4-xr∨0≤ xr)
 (hypy:0≤ k+2*i-m):False:=by
 rcases hypI with hypI|hypI;{exact blockEight63_1_aux0 hypB hypC hypE hypEZ hypG hypI hypU hypW hypa4 hypa7 hypa9 hypb2 hypb4 hypb8 hypc3 hypc5 hypd0 hypd2 hypd4 hypd6 hyph hypp hypt hyptargetBad hyptu0 hyptx0 hyptx2 hypv hypw hypx hypy};{rcases hyptx0 with hyptx0|hyptx0;{linarith only[hypB,hypC,hypG,hypI,hypW,hypa4,hypb2,hyph,hypp,hyptargetBad,hyptx0,hypw]};{rcases hypU with hypU|hypU;{linarith only[hypB,hypC,hypG,hypI,hypU,hypW,hypb2,hypb4,hypb8,hypd0,hyph,hypp,hyptargetBad,hyptx0,hypw]};{linarith only[hypB,hypC,hypG,hypI,hypU,hypW,hypb2,hypb4,hypb8,hypd0,hyph,hypp,hypt,hyptargetBad,hyptx0,hypw]}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
