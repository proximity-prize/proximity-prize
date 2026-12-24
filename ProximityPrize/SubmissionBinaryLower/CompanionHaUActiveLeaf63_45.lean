import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUActive63_45_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rD rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:m+1≤k+2*i) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypI:0≤ a-z)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa3:0≤ 2-rE) (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ -4-xr+rE∨0≤ xr-rE)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb6:0≤ d)
 (hypb7:0≤ -k+2*z∨0≤ -4+k-2*z) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc3:0≤ -rA∨0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc5:0≤ -s∨0≤ l-2*s+o) (hypcutRNTPxrPuuN4gNrDA1:R-T+xr+uu-4*g-rD≤ -8∨-4≤ R-T+xr+uu-4*g-rD) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf1:0≤ yr-rF) (hypf4:0≤ xr-yr∨0≤ xr)
 (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg5:0≤ -2*d+o)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hyph9:0≤ 2-rB)
 (hypk3:0≤ rF) (hyplift28cut1:0≤ R-T+uu-rU) (hyplift5cut1:rU-rB-rE≤ 0)
 (hypm2:0≤ -a∨0≤ -1+a) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypn1:0≤ -rB+rD)
 (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o) (hyprUend:rU≤2)
 (hypt:0≤ yy) (hypt3:0≤ rB-rD) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hyptu1:yr≤zz) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e)
 (hypy:0≤ yr-zz):False:=by
 rcases hypc5 with hypc5|hypc5;{rcases hypn with hypn|hypn;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypS,hypV,hypa5,hypc5,hypd0,hypd3,hypf1,hypf4,hypf6,hypk3,hyplift28cut1,hypn,hypp,hyptargetBad,hypuA]};{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypS,hypV,hypa5,hypc5,hypd0,hypd3,hypf4,hypf6,hyplift28cut1,hypn,hypp,hyptargetBad,hypuA]}};{rcases hypb7 with hypb7|hypb7;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypM,hypV,hypa2,hypa5,hypb0,hypb6,hypb7,hypc5,hypd3,hypf4,hypf6,hyplift28cut1,hypn,hypt,hyptargetBad,hypuA,hypy]};{rcases hypc3 with hypc3|hypc3;{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypV,hypa2,hypa5,hypb6,hypc3,hypc5,hypd0,hypd3,hypf4,hypf6,hyplift28cut1,hyprUend,hypt,hyptargetBad,hypuA]};{rcases hypa7 with hypa7|hypa7;{linarith only[hypa3,hypa7,hypf4]};{rcases hypcutRNTPxrPuuN4gNrDA1 with hypcutRNTPxrPuuN4gNrDA1|hypcutRNTPxrPuuN4gNrDA1;{rcases hypm2 with hypm2|hypm2;{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypa7,hypb6,hypb7,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypf4,hypf6,hyph9,hyplift5cut1,hypm2,hypt,hypt3,hyptargetBad,hypuA]};{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypa7,hypb6,hypc2,hypc4,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypd3,hypf4,hypf6,hyph9,hyplift5cut1,hypm2,hypq,hypt3,hyptargetBad,hyptu1,hypuA]}};{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypV,hypa5,hypa7,hypc2,hypc3,hypc4,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypd0,hypd3,hypf6,hyplift5cut1,hypn,hypn1,hypp,hypq,hyptargetBad,hyptu1,hypuA]}}}}};{linarith only[hypB,hypF0,hypI,hypV,hypa3,hypb6,hypb7,hypc2,hypc4,hypc5,hypd0,hypd3,hypg5,hyph9,hyplift5cut1,hypn,hypq,hypt,hyptargetBad,hyptu1,hypuA]}}};{rcases hypn with hypn|hypn;{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypI,hypS,hypV,hypa5,hypb0,hypb1,hypb6,hypc5,hypf6,hypg0,hyph,hyplift28cut1,hypn,hyprUend,hyptargetBad,hypuA,hypx,hypy]};{rcases hypf4 with hypf4|hypf4;{rcases hyph6 with hyph6|hyph6;{linarith only[hypBOOST,hypF,hypF0,hypM,hypV,hypa2,hypa5,hypb0,hypb1,hypb6,hypc5,hypf1,hypf4,hypf6,hyph,hyph6,hypk3,hyplift28cut1,hypn,hypp,hypt,hyptargetBad,hypuA,hypx,hypy]};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypF,hypF0,hypV,hypa2,hypa5,hypb6,hypc1,hypc5,hypd3,hypf4,hypf6,hypg0,hyph,hyph6,hyplift28cut1,hypn,hypt,hyptargetBad,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypF,hypF0,hypV,hypa2,hypa5,hypb6,hypc1,hypc5,hypd3,hypf6,hypg0,hyph,hyph6,hyplift28cut1,hypn,hypt,hyptargetBad,hypuA,hypy]}}};{rcases hypc3 with hypc3|hypc3;{rcases hyph6 with hyph6|hyph6;{linarith only[hypBOOST,hypF,hypF0,hypI,hypM,hypV,hypa5,hypb0,hypb1,hypb6,hypc3,hypc5,hypf4,hypf6,hypg5,hyph,hyph6,hyplift28cut1,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypV,hypa5,hypb6,hypc0,hypc1,hypc3,hypc5,hypd3,hypf6,hypg5,hyph,hyph6,hyplift28cut1,hyprUend,hypt,hyptargetBad,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypF,hypF0,hypV,hypa2,hypa5,hypb6,hypc1,hypc5,hypd3,hypf6,hypg0,hyph,hyph6,hyplift28cut1,hypn,hypt,hyptargetBad,hypuA,hypy]}}};{rcases hypc1 with hypc1|hypc1;{rcases hypa1 with hypa1|hypa1;{rcases hypa7 with hypa7|hypa7;{linarith only[hypa3,hypa7,hypf4]};{rcases hypcutRNTPxrPuuN4gNrDA1 with hypcutRNTPxrPuuN4gNrDA1|hypcutRNTPxrPuuN4gNrDA1;{rcases hyph6 with hyph6|hyph6;{linarith only[hypBOOST,hypF,hypF0,hypM,hypQ,hypS,hypV,hypa1,hypa2,hypa7,hypb0,hypb1,hypb6,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypf4,hypf6,hyph,hyph6,hyph9,hyplift5cut1,hypt,hypt3,hyptargetBad,hypuA,hypx,hypy]};{rcases hypm2 with hypm2|hypm2;{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypb6,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypd3,hypf4,hypf6,hyph,hyph9,hypm2,hyprUend,hypt,hypt3,hyptargetBad,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypF,hypF0,hypM,hypQ,hypS,hypV,hypa1,hypb6,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypd3,hypf4,hypf6,hyph,hyph6,hyph9,hypm2,hyprUend,hypt,hypt3,hyptargetBad,hypuA,hypy]}}};{rcases hyph6 with hyph6|hyph6;{linarith only[hypBOOST,hypF,hypF0,hypI,hypM,hypV,hypa5,hypa7,hypb0,hypb1,hypc3,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypf4,hypf6,hyph,hyph6,hyplift5cut1,hypn,hypn1,hypp,hypt,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypM,hypV,hypa5,hypa7,hypb0,hypc1,hypc3,hypc5,hypcutRNTPxrPuuN4gNrDA1,hypd0,hypf6,hyph,hyph6,hyplift5cut1,hypn,hypn1,hypp,hypt,hyptargetBad,hypuA,hypy]}}}};{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypV,hypa1,hypb0,hypb1,hypb6,hypc0,hypc1,hypc3,hypc5,hypg5,hyph,hypn,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypB,hypF,hypF0,hypM,hypV,hypa2,hypb0,hypb6,hypc1,hypc3,hypc5,hypf4,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypy]}}}}}

theorem blockHaUActive63_45 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rD rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:m+1≤k+2*i) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE) (hypa5:0≤ -a+o-2*R+T+2*g-uu)
 (hypa7:0≤ -4-xr+rE∨0≤ xr-rE) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb6:0≤ -1-d∨0≤ d) (hypb7:0≤ -k+2*z∨0≤ -4+k-2*z) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc3:0≤ -rA∨0≤ -2+rA)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s∨0≤ l-2*s+o) (hypcutRNTPxrPuuN4gNrDA1:R-T+xr+uu-4*g-rD≤ -8∨-4≤ R-T+xr+uu-4*g-rD)
 (hypd0:0≤ z) (hypd3:0≤ i) (hypf1:0≤ yr-rF)
 (hypf4:0≤ xr-yr∨0≤ xr) (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hypg5:0≤ -2*d+o) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z)
 (hyph9:0≤ 2-rB) (hypj3:0≤ rE) (hypk3:0≤ rF)
 (hypl9:0≤ rB) (hyplift28cut1:0≤ R-T+uu-rU) (hyplift5cut1:rU-rB-rE≤ 0∨4≤ rU-rB-rE)
 (hypm2:0≤ -a∨0≤ -1+a) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypn1:0≤ -rB+rD)
 (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o) (hyprUend:rU≤2)
 (hypt:0≤ yy) (hypt3:0≤ rB-rD) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hyptu1:yr≤zz) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e)
 (hypy:0≤ yr-zz):False:=by
 rcases hypb6 with hypb6|hypb6;{rcases hypc5 with hypc5|hypc5;{rcases hyph6 with hyph6|hyph6;{rcases hypf4 with hypf4|hypf4;{linarith only[hypBOOST,hypF0,hypG,hypI,hypM,hypa2,hypa5,hypb1,hypb6,hypc2,hypc5,hypf1,hypf4,hypf6,hyph6,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hypuA,hypx]};{linarith only[hypBOOST,hypF0,hypG,hypI,hypM,hypS,hypV,hypa2,hypa5,hypb1,hypb6,hypc2,hypc4,hypc5,hypf4,hypf6,hyph6,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA,hypx]}};{linarith only[hypB,hypF0,hypI,hypM,hypS,hypV,hypa2,hypa5,hypb6,hypc0,hypc2,hypc4,hypc5,hypd0,hyph6,hyplift28cut1,hypp,hypq,hyprUend,hypt,hyptargetBad,hyptu1,hypuA]}};{rcases hypn with hypn|hypn;{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypI,hypS,hypV,hypa2,hypb1,hypb6,hypc5,hypf6,hypg0,hyph,hypn,hypp,hyprUend,hyptargetBad,hypuA,hypx,hypy]};{rcases hypc1 with hypc1|hypc1;{rcases hyph6 with hyph6|hyph6;{rcases hypf4 with hypf4|hypf4;{linarith only[hypBOOST,hypF0,hypG,hypI,hypM,hypa2,hypb1,hypb6,hypc5,hypf1,hypf4,hypf6,hypg0,hypg5,hyph6,hypk3,hypp,hyprUend,hyptargetBad,hypuA,hypx]};{linarith only[hypBOOST,hypF0,hypG,hypI,hypM,hypa2,hypb1,hypb6,hypc5,hypf4,hypf6,hypg0,hypg5,hyph6,hypp,hyprUend,hyptargetBad,hypuA,hypx]}};{linarith only[hypB,hypF,hypF0,hypI,hypV,hypa2,hypb6,hypc0,hypc1,hypc5,hypd0,hyph,hyph6,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypy]}};{rcases hyph6 with hyph6|hyph6;{rcases hypf4 with hypf4|hypf4;{linarith only[hypBOOST,hypF0,hypG,hypI,hypM,hypa2,hypb1,hypb6,hypc5,hypf1,hypf4,hypf6,hypg0,hypg5,hyph6,hypk3,hypp,hyprUend,hyptargetBad,hypuA,hypx]};{linarith only[hypBOOST,hypF0,hypG,hypI,hypM,hypa2,hypb1,hypb6,hypc5,hypf4,hypf6,hypg0,hypg5,hyph6,hypp,hyprUend,hyptargetBad,hypuA,hypx]}};{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypV,hypa2,hypa5,hypb6,hypc1,hypc5,hypd0,hypf6,hyph,hyph6,hyplift28cut1,hypn,hypp,hypt,hyptargetBad,hypuA,hypy]}}}}};{rcases hyplift5cut1 with hyplift5cut1|hyplift5cut1;{exact blockHaUActive63_45_aux0 hypB hypBOOST hypE hypF hypF0 hypI hypM hypQ hypS hypV hypa1 hypa2 hypa3 hypa5 hypa7 hypb0 hypb1 hypb6 hypb7 hypc0 hypc1 hypc2 hypc3 hypc4 hypc5 hypcutRNTPxrPuuN4gNrDA1 hypd0 hypd3 hypf1 hypf4 hypf6 hypg0 hypg5 hyph hyph6 hyph9 hypk3 hyplift28cut1 hyplift5cut1 hypm2 hypn hypn1 hypp hypq hyprUend hypt hypt3 hyptargetBad hyptu1 hypuA hypx hypy};{linarith only[hypj3,hypl9,hyplift5cut1,hyprUend]}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
