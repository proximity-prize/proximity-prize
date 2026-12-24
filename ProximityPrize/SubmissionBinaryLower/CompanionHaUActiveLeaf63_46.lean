import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUActive63_46_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rD rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:m+1≤k+2*i) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ -4-xr+rE∨0≤ xr-rE) (hypb1:0≤ 1-e)
 (hypb6:0≤ -1-d∨0≤ d) (hypb7:0≤ -k+2*z) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc3:0≤ -rA∨0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc5:0≤ -s) (hypcutRNTPxrPuuN4gNrDA1:R-T+xr+uu-4*g-rD≤ -8∨-4≤ R-T+xr+uu-4*g-rD) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf1:0≤ yr-rF) (hypf4:0≤ xr-yr∨0≤ xr)
 (hypf6:0≤ 2*a+2*i+4*R+m) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hyph9:0≤ 2-rB)
 (hypk3:0≤ rF) (hyplift28cut1:R-T+uu-rU≤ -4∨0≤ R-T+uu-rU) (hyplift5cut1:rU-rB-rE≤ 0)
 (hypm2:0≤ -a∨0≤ -1+a) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypn1:0≤ -rB+rD)
 (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o) (hyprUend:rU≤2)
 (hypt:0≤ yy) (hypt3:0≤ rB-rD) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hyptu1:yr≤zz) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e):False:=by
 rcases hypb6 with hypb6|hypb6;{rcases hyplift28cut1 with hyplift28cut1|hyplift28cut1;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA]};{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA]}};{rcases hyph6 with hyph6|hyph6;{rcases hypf4 with hypf4|hypf4;{linarith only[hypBOOST,hypF0,hypG,hypI,hypM,hypa2,hypa5,hypb1,hypb6,hypc2,hypc5,hypf1,hypf4,hypf6,hyph6,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hypuA,hypx]};{linarith only[hypBOOST,hypF0,hypG,hypI,hypM,hypS,hypV,hypa2,hypa5,hypb1,hypb6,hypc2,hypc4,hypc5,hypf4,hypf6,hyph6,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA,hypx]}};{linarith only[hypB,hypF0,hypI,hypM,hypS,hypV,hypa2,hypa5,hypb6,hypc0,hypc2,hypc4,hypc5,hypd0,hyph6,hyplift28cut1,hypp,hypq,hyprUend,hypt,hyptargetBad,hyptu1,hypuA]}}};{rcases hypn with hypn|hypn;{rcases hyplift28cut1 with hyplift28cut1|hyplift28cut1;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA]};{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA]}};{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypS,hypV,hypa5,hypc5,hypd0,hypd3,hypf1,hypf4,hypf6,hypk3,hyplift28cut1,hypn,hypp,hyptargetBad,hypuA]};{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypS,hypV,hypa5,hypc5,hypd0,hypd3,hypf4,hypf6,hyplift28cut1,hypn,hypp,hyptargetBad,hypuA]}}};{rcases hyplift28cut1 with hyplift28cut1|hyplift28cut1;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA]};{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA]}};{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypV,hypa2,hypa5,hypb6,hypb7,hypc2,hypc5,hypd3,hypf1,hypf4,hypf6,hypk3,hyplift28cut1,hypn,hypq,hypt,hyptargetBad,hypuA]};{rcases hypc3 with hypc3|hypc3;{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypV,hypa2,hypa5,hypb6,hypc3,hypc5,hypd0,hypd3,hypf4,hypf6,hyplift28cut1,hyprUend,hypt,hyptargetBad,hypuA]};{rcases hypa7 with hypa7|hypa7;{linarith only[hypa3,hypa7,hypf4]};{rcases hypcutRNTPxrPuuN4gNrDA1 with hypcutRNTPxrPuuN4gNrDA1|hypcutRNTPxrPuuN4gNrDA1;{rcases hypm2 with hypm2|hypm2;{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypa7,hypb6,hypb7,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypf4,hypf6,hyph9,hyplift5cut1,hypm2,hypt,hypt3,hyptargetBad,hypuA]};{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypa7,hypb6,hypc2,hypc4,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypd3,hypf4,hypf6,hyph9,hyplift5cut1,hypm2,hypq,hypt3,hyptargetBad,hyptu1,hypuA]}};{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypV,hypa5,hypa7,hypc2,hypc3,hypc4,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypd0,hypd3,hypf6,hyplift5cut1,hypn,hypn1,hypp,hypq,hyptargetBad,hyptu1,hypuA]}}}}}}}

theorem blockHaUActive63_46 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rD rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:m+1≤k+2*i) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ -4-xr+rE∨0≤ xr-rE) (hypb1:0≤ 1-e)
 (hypb6:0≤ -1-d∨0≤ d) (hypb7:0≤ -k+2*z∨0≤ -4+k-2*z) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc3:0≤ -rA∨0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc5:0≤ -s) (hypcutRNTPxrPuuN4gNrDA1:R-T+xr+uu-4*g-rD≤ -8∨-4≤ R-T+xr+uu-4*g-rD) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf1:0≤ yr-rF) (hypf4:0≤ xr-yr∨0≤ xr)
 (hypf6:0≤ 2*a+2*i+4*R+m) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hyph9:0≤ 2-rB)
 (hypj3:0≤ rE) (hypk3:0≤ rF) (hypl9:0≤ rB)
 (hyplift28cut1:R-T+uu-rU≤ -4∨0≤ R-T+uu-rU) (hyplift5cut1:rU-rB-rE≤ 0∨4≤ rU-rB-rE) (hypm2:0≤ -a∨0≤ -1+a)
 (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypn1:0≤ -rB+rD) (hypp:0≤ 1+2*d-o)
 (hypq:0≤ -l+2*s-o) (hyprUend:rU≤2) (hypt:0≤ yy)
 (hypt3:0≤ rB-rD) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hyptu1:yr≤zz)
 (hypuA:0≤rU+2*W) (hypx:0≤ -i+e):False:=by
 rcases hyplift5cut1 with hyplift5cut1|hyplift5cut1;{rcases hypb7 with hypb7|hypb7;{exact blockHaUActive63_46_aux0 hypB hypBOOST hypE hypF0 hypG hypI hypM hypQ hypS hypV hypa2 hypa3 hypa5 hypa7 hypb1 hypb6 hypb7 hypc0 hypc2 hypc3 hypc4 hypc5 hypcutRNTPxrPuuN4gNrDA1 hypd0 hypd3 hypf1 hypf4 hypf6 hyph6 hyph9 hypk3 hyplift28cut1 hyplift5cut1 hypm2 hypn hypn1 hypp hypq hyprUend hypt hypt3 hyptargetBad hyptu1 hypuA hypx};{linarith only[hypB,hypE,hypF0,hypI,hypS,hypV,hypa2,hypb7,hypc2,hypc4,hypc5,hypd0,hypd3,hypp,hypq,hyprUend,hypt,hyptargetBad,hyptu1,hypuA]}};{linarith only[hypj3,hypl9,hyplift5cut1,hyprUend]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
