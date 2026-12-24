import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUActive63_36_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rE rF W rZ rU:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypBOOST:m+1≤k+2*i)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b)
 (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypW:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypa1:0≤ -l-o+2*i-2*g+2*m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE) (hypa5:0≤ -a+o-2*R+T+2*g-uu)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy)
 (hypb6:0≤ -1-d∨0≤ d) (hypb7:0≤ -4+k-2*z) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc5:0≤ l-2*s+o) (hypcutxrPuuP4RNrBA1:xr+uu+4*R-rB≤ -4∨0≤ xr+uu+4*R-rB) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf1:0≤ -4-yr+rF∨0≤ yr-rF) (hypf6:0≤ 2*a+2*i+4*R+m)
 (hypg5:0≤ -2*d+o) (hypg8:0≤ 2-rF) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hyph9:0≤ 2-rB) (hypk3:0≤ rF) (hypk7:0≤ 1-d∨0≤ -2+d)
 (hypl9:0≤ rB) (hyplift17cut2:yr-uu-rF+rU≤ 0) (hyplift1cut0:rU-rZ+rA≤ -4∨0≤ rU-rZ+rA)
 (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypn0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA) (hypp:0≤ 1+2*d-o)
 (hypparity2:m≤0∨m≤a+e-i∨m≤k+2*i-2∨k+2*i≤m∨1≤z+e-i∧z+e-i≤1) (hyprUfrom:0≤rU) (hyprZend:rZ≤2)
 (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypuA:0≤rU+2*W)
 (hypuB:xr-rE≤2*W+uu∨zz-rZ≤2*W+uu) (hypx:0≤ -i+e) (hypy:0≤ yr-uu):False:=by
 rcases hypf1 with hypf1|hypf1;{rcases hypA with hypA|hypA;{rcases hypuB with hypuB|hypuB;{rcases hypn with hypn|hypn;{linarith only[hypA,hypB,hypBOOST,hypE,hypF0,hypI,hypS,hypV,hypa1,hypa3,hypb1,hypb7,hypc0,hypc5,hypd0,hypf1,hypg8,hyph,hypn,hypp,hyptargetBad,hypuB,hypx,hypy]};{linarith only[hypB,hypBOOST,hypF0,hypI,hypV,hypW,hypa1,hypa3,hypb1,hypb7,hypc0,hypc5,hypd0,hyph,hypn,hypp,hypt,hyptargetBad,hypuB,hypx,hypy]}};{linarith only[hypA,hypB,hypE,hypF,hypF0,hypG,hypI,hypa1,hypa2,hypb1,hypb7,hypc5,hypd0,hypf1,hypg8,hyph,hypp,hyprZend,hypt,hyptargetBad,hypuB,hypx,hypy]}};{linarith only[hypA,hypa1,hypc2,hypf1,hypg8]}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypE,hypF0,hypI,hypS,hypV,hypW,hypa1,hypb1,hypb7,hypc0,hypc1,hypc5,hypd0,hypf1,hyph,hyplift17cut2,hypt,hyptargetBad,hypuA,hypx,hypy]};{rcases hypn with hypn|hypn;{rcases hypb2 with hypb2|hypb2;{linarith only[hypB,hypF0,hypI,hypL,hypQ,hypS,hypV,hypW,hypa1,hypb2,hypb7,hypc5,hypd0,hypd3,hypf1,hypg5,hyph,hyplift17cut2,hypn,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypE,hypS,hypb2,hypn]}};{rcases hypuB with hypuB|hypuB;{linarith only[hypB,hypBOOST,hypF0,hypI,hypV,hypW,hypa1,hypa3,hypb1,hypb7,hypc0,hypc5,hypd0,hyph,hypn,hypp,hypt,hyptargetBad,hypuB,hypx,hypy]};{rcases hyplift1cut0 with hyplift1cut0|hyplift1cut0;{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypV,hypW,hypa1,hypa2,hypb0,hypb1,hypc5,hyph,hyplift1cut0,hypp,hyprUfrom,hyprZend,hypt,hyptargetBad,hypuB,hypx,hypy]};{rcases hypk7 with hypk7|hypk7;{rcases hypb2 with hypb2|hypb2;{linarith only[hypB,hypF,hypF0,hypG,hypI,hypW,hypa2,hypb1,hypb2,hypb7,hypc1,hypc5,hypd0,hypf1,hypf6,hypg5,hyph,hyplift17cut2,hyplift1cut0,hypn,hypt,hyptargetBad,hypuB,hypx,hypy]};{rcases hypparity2 with hypparity2|hypparity2|hypparity2|hypparity2|hypparity2;{linarith only[hypB,hypE,hypF,hypF0,hypI,hypV,hypW,hypa1,hypa2,hypb1,hypb7,hypc1,hypc2,hypc5,hypd0,hypd3,hypf1,hypf6,hypg5,hyph,hyplift17cut2,hyplift1cut0,hypn,hypp,hypparity2,hypt,hyptargetBad,hypuA,hypuB,hypx,hypy]};{linarith only[hypB,hypF0,hypL,hypQ,hypS,hypV,hypW,hypa1,hypa2,hypb1,hypb7,hypc1,hypc2,hypc5,hypd0,hypd3,hypf1,hypg5,hyph,hyplift17cut2,hypparity2,hypt,hyptargetBad,hypuA,hypy]};{rcases hypn0 with hypn0|hypn0;{linarith only[hypB,hypF0,hypI,hypQ,hypS,hypV,hypW,hypa1,hypb0,hypb1,hypb2,hypc1,hypc4,hypc5,hypf1,hypg5,hyph,hyplift17cut2,hyplift1cut0,hypn0,hypparity2,hyptargetBad,hypuB,hypx,hypy]};{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypF,hypF0,hypI,hypV,hypa1,hypa2,hypa5,hypb1,hypb6,hypc5,hypf1,hyph,hypk3,hyplift17cut2,hyplift1cut0,hypn0,hypp,hypparity2,hypt,hyptargetBad,hypuB,hypx]};{linarith only[hypB,hypF,hypF0,hypI,hypV,hypa1,hypa2,hypa5,hypb0,hypb1,hypb6,hypc5,hypf1,hyph,hypk3,hyplift17cut2,hyplift1cut0,hypn0,hypparity2,hypt,hyptargetBad,hypuB,hypx]}}};{linarith only[hypBOOST,hypparity2]};{rcases hypb6 with hypb6|hypb6;{linarith only[hypI,hypa2,hypb1,hypb6,hypp,hypparity2]};{rcases hypn0 with hypn0|hypn0;{rcases hypcutxrPuuP4RNrBA1 with hypcutxrPuuP4RNrBA1|hypcutxrPuuP4RNrBA1;{linarith only[hypB,hypBOOST,hypQ,hypS,hypW,hypa1,hypb1,hypb2,hypc0,hypc1,hypc2,hypc4,hypcutxrPuuP4RNrBA1,hyph9,hypk7,hypn0,hypp,hypx,hypy]};{linarith only[hypB,hypBOOST,hypF0,hypG,hypI,hypM,hypQ,hypS,hypW,hypa1,hypb1,hypb2,hypc1,hypc2,hypc4,hypc5,hypcutxrPuuP4RNrBA1,hyph,hypk7,hypl9,hypn0,hypparity2,hyprZend,hyptargetBad,hypuB,hypy]}};{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypV,hypa1,hypa2,hypa5,hypb1,hypb6,hypc5,hypf1,hyph,hypk3,hyplift17cut2,hyplift1cut0,hypn0,hypparity2,hypt,hyptargetBad,hypuB,hypx]}}}}};{linarith only[hypB,hypF,hypF0,hypG,hypL,hypQ,hypW,hypa1,hypb0,hypb1,hypc1,hypc2,hypc5,hypg5,hyph,hypk7,hyprZend,hypt,hyptargetBad,hypuB,hypx,hypy]}}}}}}

theorem blockHaUActive63_36 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rE rF W rZ rU:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypBOOST:m+1≤k+2*i)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b)
 (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypa1:0≤ -l-o+2*i-2*g+2*m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE) (hypa5:0≤ -a+o-2*R+T+2*g-uu)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy)
 (hypb6:0≤ -1-d∨0≤ d) (hypb7:0≤ -4+k-2*z) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc3:0≤ -rA∨0≤ -2+rA)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ l-2*s+o) (hypcutxrPuuP4RNrBA1:xr+uu+4*R-rB≤ -4∨0≤ xr+uu+4*R-rB)
 (hypd0:0≤ z) (hypd3:0≤ i) (hypf1:0≤ -4-yr+rF∨0≤ yr-rF)
 (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg5:0≤ -2*d+o)
 (hypg8:0≤ 2-rF) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph9:0≤ 2-rB)
 (hypk3:0≤ rF) (hypk7:0≤ 1-d∨0≤ -2+d) (hypl9:0≤ rB)
 (hyplift17cut2:yr-uu-rF+rU≤ 0) (hyplift1cut0:rU-rZ+rA≤ -4∨0≤ rU-rZ+rA) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (hypn0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA) (hypp:0≤ 1+2*d-o) (hypparity2:m≤0∨m≤a+e-i∨m≤k+2*i-2∨k+2*i≤m∨1≤z+e-i∧z+e-i≤1)
 (hyprUfrom:0≤rU) (hyprZend:rZ≤2) (hypt:0≤ yy)
 (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypuA:0≤rU+2*W) (hypuB:xr-rE≤2*W+uu∨zz-rZ≤2*W+uu)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu):False:=by
 rcases hypW with hypW|hypW;{rcases hypuB with hypuB|hypuB;{rcases hypn with hypn|hypn;{linarith only[hypB,hypBOOST,hypE,hypF0,hypI,hypS,hypV,hypW,hypa1,hypa3,hypb1,hypb7,hypc0,hypc5,hypd0,hypg0,hyph,hypn,hyptargetBad,hypuB,hypx,hypy]};{linarith only[hypB,hypBOOST,hypF0,hypI,hypV,hypW,hypa1,hypa2,hypa3,hypb1,hypb7,hypc0,hypc5,hypd0,hypg0,hyph,hypn,hypp,hypt,hyptargetBad,hypuB,hypx,hypy]}};{rcases hypn with hypn|hypn;{linarith only[hypB,hypE,hypF,hypF0,hypI,hypS,hypV,hypW,hypa2,hypb0,hypb1,hypb7,hypc5,hypg0,hypg5,hyph,hypn,hyprZend,hyptargetBad,hypuB,hypx,hypy]};{rcases hypA with hypA|hypA;{linarith only[hypA,hypB,hypBOOST,hypF0,hypI,hypV,hypW,hypa1,hypb1,hypb7,hypc5,hypd0,hypg8,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hypuA,hypx,hypy]};{rcases hypf1 with hypf1|hypf1;{linarith only[hypA,hypa1,hypc2,hypf1,hypg8]};{rcases hyplift1cut0 with hyplift1cut0|hyplift1cut0;{linarith only[hypA,hypB,hypBOOST,hypF,hypF0,hypI,hypV,hypW,hypa1,hypb0,hypb1,hypc5,hypf6,hyph,hyplift1cut0,hypp,hyprUfrom,hyprZend,hypt,hyptargetBad,hypuB,hypx,hypy]};{rcases hypc3 with hypc3|hypc3;{linarith only[hypA,hypB,hypBOOST,hypF,hypF0,hypI,hypV,hypW,hypa1,hypb0,hypb1,hypc3,hypc5,hypf1,hypf6,hyph,hyplift17cut2,hyplift1cut0,hypp,hypt,hyptargetBad,hypuB,hypx,hypy]};{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypBOOST,hypF,hypF0,hypI,hypV,hypa1,hypb7,hypc0,hypc1,hypc3,hypc5,hypd0,hypf1,hyph,hyplift17cut2,hypn,hypp,hyprZend,hypt,hyptargetBad,hypuA,hypuB,hypy]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypb2,hypc3,hypn,hypt]};{rcases hypn0 with hypn0|hypn0;{linarith only[hypA,hypB,hypBOOST,hypF0,hypQ,hypS,hypV,hypW,hypb0,hypb2,hypc1,hypc4,hypc5,hypf6,hypg5,hyph,hypn0,hyprZend,hyptargetBad,hypuB,hypy]};{rcases hypb6 with hypb6|hypb6;{rcases hypparity2 with hypparity2|hypparity2|hypparity2|hypparity2|hypparity2;{linarith only[hypA,hypB,hypF,hypF0,hypI,hypV,hypa1,hypa2,hypb7,hypc5,hypd0,hypd3,hypf6,hyph,hypn,hypp,hypparity2,hyprZend,hypt,hyptargetBad,hypuB,hypy]};{linarith only[hypA,hypB,hypF,hypF0,hypI,hypV,hypa1,hypa2,hypb1,hypb6,hypb7,hypc5,hypd0,hypd3,hypf6,hyph,hypn,hypp,hypparity2,hyprZend,hypt,hyptargetBad,hypuB,hypy]};{linarith only[hypA,hypB,hypF,hypF0,hypI,hypV,hypa1,hypa2,hypa5,hypb1,hypb6,hypc3,hypc5,hypf1,hyplift17cut2,hypn0,hypp,hypparity2,hyprUfrom,hyprZend,hypt,hyptargetBad,hypuB,hypx]};{linarith only[hypBOOST,hypparity2]};{linarith only[hypI,hypa2,hypb1,hypb6,hypp,hypparity2]}};{linarith only[hypA,hypB,hypBOOST,hypF,hypF0,hypI,hypV,hypa1,hypa2,hypa5,hypb0,hypb1,hypb6,hypc3,hypc5,hypf1,hyplift17cut2,hypn0,hyprUfrom,hyprZend,hypt,hyptargetBad,hypuB,hypx]}}}}}}}}}}};{exact blockHaUActive63_36_aux0 hypA hypB hypBOOST hypE hypF hypF0 hypG hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypa3 hypa5 hypb0 hypb1 hypb2 hypb6 hypb7 hypc0 hypc1 hypc2 hypc4 hypc5 hypcutxrPuuP4RNrBA1 hypd0 hypd3 hypf1 hypf6 hypg5 hypg8 hyph hyph9 hypk3 hypk7 hypl9 hyplift17cut2 hyplift1cut0 hypn hypn0 hypp hypparity2 hyprUfrom hyprZend hypt hyptargetBad hypuA hypuB hypx hypy}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
