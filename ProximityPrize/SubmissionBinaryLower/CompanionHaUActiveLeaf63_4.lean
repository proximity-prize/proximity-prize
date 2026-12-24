import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUActive63_4_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:b≤0) (hypE:0≤ g)
 (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ xr-rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc5:0≤ -s∨0≤ l-2*s+o) (hypd0:0≤ z) (hypd3:0≤ i)
 (hypd7:0≤ -d∨0≤ -1+d) (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hypg5:0≤ -2*d+o) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z)
 (hypj3:0≤ rE) (hyplift28cut1:R-T+uu-rU≤ -4∨0≤ R-T+uu-rU) (hypn:0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hypq5:0≤ 2*a-2*o-2*R∨0≤ -4-2*a+2*o+2*R) (hyprUend:rU≤2)
 (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hyptu1:uu≤zz)
 (hypu:0≤ -R+T) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu):False:=by
 rcases hypc5 with hypc5|hypc5;{rcases hyplift28cut1 with hyplift28cut1|hyplift28cut1;{linarith only[hypB,hypBOOST,hypE,hypI,hypM,hypQ,hypS,hypV,hypa2,hypa7,hypc5,hypd0,hypd3,hypj3,hyplift28cut1,hypp,hyprUend,hypt,hyptargetBad,hypuA]};{rcases hypd7 with hypd7|hypd7;{rcases hypq5 with hypq5|hypq5;{rcases hypc1 with hypc1|hypc1;{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypa2,hypb6,hypc4,hypc5,hypd0,hyplift28cut1,hypn,hypp,hyptargetBad,hyptu1,hypu,hypuA]};{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypb6,hypc0,hypc1,hypc4,hypc5,hypd0,hypd3,hyplift28cut1,hypn,hypq5,hyptargetBad,hyptu1,hypu,hypuA]}};{linarith only[hypB,hypBOOST,hypG,hypI,hypQ,hypV,hypa2,hypa5,hypc1,hypc2,hypc4,hypc5,hypd0,hypd3,hypg0,hyplift28cut1,hypn,hypp,hypq5,hyptargetBad,hyptu1,hypu,hypuA,hypy]}};{linarith only[hypB,hypBOOST,hypI,hypM,hypQ,hypV,hypa7,hypc4,hypc5,hypd0,hypd3,hypd7,hypj3,hyplift28cut1,hypn,hypp,hypq5,hyptargetBad,hyptu1,hypu,hypuA]}};{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypQ,hypV,hypa7,hypc4,hypc5,hypd0,hypd3,hypd7,hypj3,hyplift28cut1,hypn,hyprUend,hyptargetBad,hyptu1,hypu,hypuA]}}};{rcases hyplift28cut1 with hyplift28cut1|hyplift28cut1;{linarith only[hypB,hypBOOST,hypE,hypG,hypI,hypM,hypQ,hypa2,hypa7,hypb0,hypb1,hypc5,hyph,hypj3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hypu,hypuA,hypx,hypy]};{rcases hypd7 with hypd7|hypd7;{rcases hypq5 with hypq5|hypq5;{rcases hyph6 with hyph6|hyph6;{rcases hypW with hypW|hypW;{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypQ,hypV,hypW,hypa2,hypa7,hypb0,hypb1,hypc4,hypc5,hyph,hyph6,hypj3,hyplift28cut1,hypn,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypQ,hypV,hypW,hypa7,hypb0,hypb1,hypc4,hypc5,hypf6,hyph,hyph6,hypj3,hyplift28cut1,hypn,hyptargetBad,hyptu1,hypuA,hypx,hypy]}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypE,hypI,hypQ,hypV,hypc0,hypc1,hypc4,hypc5,hypd0,hypd3,hypg0,hyph,hyph6,hyplift28cut1,hypn,hypp,hypq5,hypt,hyptargetBad,hyptu1,hypu,hypuA,hypy]};{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypBOOST,hypE,hypI,hypQ,hypV,hypa2,hypb6,hypc1,hypc4,hypc5,hypd0,hyph,hyph6,hyplift28cut1,hypn,hypp,hyptargetBad,hyptu1,hypu,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypE,hypG,hypI,hypL,hypQ,hypa2,hypb0,hypb6,hypc1,hypc5,hypd0,hyph,hyph6,hyplift28cut1,hyptargetBad,hypu,hypuA,hypy]}}}};{linarith only[hypB,hypBOOST,hypE,hypI,hypM,hypQ,hypV,hypa7,hypc4,hypc5,hypd0,hypd3,hypd7,hyph,hypj3,hyplift28cut1,hypn,hypp,hypq5,hyptargetBad,hyptu1,hypu,hypuA,hypy]}};{rcases hyph6 with hyph6|hyph6;{rcases hypW with hypW|hypW;{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypQ,hypV,hypW,hypa2,hypa7,hypb0,hypb1,hypc4,hypc5,hyph,hyph6,hypj3,hyplift28cut1,hypn,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypQ,hypV,hypW,hypa7,hypb0,hypb1,hypc4,hypc5,hypf6,hyph,hyph6,hypj3,hyplift28cut1,hypn,hyptargetBad,hyptu1,hypuA,hypx,hypy]}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypE,hypI,hypQ,hypV,hypc0,hypc1,hypc4,hypc5,hypd0,hypd3,hypd7,hypg5,hyph,hyph6,hyplift28cut1,hypn,hypp,hyprUend,hypt,hyptargetBad,hyptu1,hypu,hypuA,hypy]};{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypBOOST,hypE,hypI,hypQ,hypV,hypa2,hypb6,hypc1,hypc4,hypc5,hypd0,hyph,hyph6,hyplift28cut1,hypn,hypp,hyptargetBad,hyptu1,hypu,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypE,hypG,hypI,hypL,hypQ,hypa2,hypb0,hypb6,hypc1,hypc5,hypd0,hyph,hyph6,hyplift28cut1,hyptargetBad,hypu,hypuA,hypy]}}}}}}

private theorem blockHaUActive63_4_aux1 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:b≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ xr-rE)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb6:0≤ -1-d∨0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s∨0≤ l-2*s+o) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypd7:0≤ -d∨0≤ -1+d) (hypf6:0≤ 2*a+2*i+4*R+m)
 (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg5:0≤ -2*d+o) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hypj3:0≤ rE) (hyplift28cut1:R-T+uu-rU≤ -4∨0≤ R-T+uu-rU)
 (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hypq5:0≤ 2*a-2*o-2*R∨0≤ -4-2*a+2*o+2*R)
 (hyprUend:rU≤2) (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hyptu1:uu≤zz) (hypu:0≤ -R+T) (hypuA:0≤rU+2*W)
 (hypx:0≤ -i+e) (hypy:0≤ yr-zz):False:=by
 rcases hypd7 with hypd7|hypd7;{rcases hypq5 with hypq5|hypq5;{rcases hyplift28cut1 with hyplift28cut1|hyplift28cut1;{rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypBOOST,hypE,hypI,hypM,hypQ,hypS,hypV,hypa2,hypa7,hypc5,hypd0,hypd3,hypj3,hyplift28cut1,hypp,hyprUend,hypt,hyptargetBad,hypuA]};{linarith only[hypB,hypBOOST,hypE,hypI,hypM,hypQ,hypV,hypa2,hypa7,hypb0,hypc4,hypc5,hypd3,hyph,hypj3,hyplift28cut1,hypn,hypp,hyprUend,hyptargetBad,hyptu1,hypu,hypuA,hypy]}};{rcases hypc1 with hypc1|hypc1;{rcases hypc5 with hypc5|hypc5;{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypa2,hypb6,hypc4,hypc5,hypd0,hyplift28cut1,hypn,hypp,hyptargetBad,hyptu1,hypu,hypuA]};{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypb6,hypc0,hypc1,hypc4,hypc5,hypd0,hypd3,hyplift28cut1,hypn,hypq5,hyptargetBad,hyptu1,hypu,hypuA]}};{rcases hypW with hypW|hypW;{linarith only[hypB,hypBOOST,hypG,hypI,hypL,hypQ,hypV,hypW,hypb1,hypc0,hypc1,hypc4,hypc5,hypd7,hyph,hyplift28cut1,hypn,hypp,hyptargetBad,hyptu1,hypu,hypuA,hypx,hypy]};{rcases hyph6 with hyph6|hyph6;{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypW,hypb0,hypb1,hypc0,hypc1,hypc5,hypf6,hyph,hyph6,hyplift28cut1,hypn,hypp,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypG,hypQ,hypV,hypc0,hypc1,hypc5,hypd0,hypd3,hyph,hyph6,hyplift28cut1,hypn,hypp,hypq5,hypt,hyptargetBad,hyptu1,hypu,hypuA,hypy]}}}};{rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypBOOST,hypG,hypI,hypM,hypa2,hypa5,hypa7,hypc1,hypc2,hypc5,hypd0,hypd3,hypg0,hypj3,hyplift28cut1,hypp,hyptargetBad,hyptu1,hypu,hypuA,hypy]};{rcases hypb6 with hypb6|hypb6;{rcases hyph6 with hyph6|hyph6;{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypQ,hypV,hypa2,hypa7,hypb1,hypb6,hypc4,hypc5,hyph,hyph6,hypj3,hyplift28cut1,hypn,hypp,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypE,hypF,hypI,hypV,hypa2,hypa5,hypb6,hypc1,hypc5,hypd0,hyph,hyph6,hyplift28cut1,hypn,hypp,hypt,hyptargetBad,hypuA,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF,hypG,hypI,hypL,hypV,hypa2,hypa5,hypb0,hypb6,hypc1,hypc5,hyph,hyplift28cut1,hypn,hypt,hyptargetBad,hyptu1,hypuA,hypy]}}}}};{rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypBOOST,hypI,hypM,hypV,hypa7,hypc5,hypd0,hypd3,hypd7,hypj3,hypn,hypp,hypq5,hyprUend,hypt,hyptargetBad,hypuA]};{linarith only[hypB,hypBOOST,hypE,hypI,hypM,hypQ,hypV,hypa7,hypc5,hypd0,hypd3,hypd7,hyph,hypj3,hypn,hypp,hypq5,hyprUend,hypt,hyptargetBad,hyptu1,hypu,hypuA,hypy]}}};{rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypQ,hypV,hypa7,hypc4,hypc5,hypd0,hypd3,hypd7,hypg5,hypj3,hypn,hyprUend,hypt,hyptargetBad,hyptu1,hypuA]};{rcases hyplift28cut1 with hyplift28cut1|hyplift28cut1;{linarith only[hypB,hypBOOST,hypE,hypI,hypM,hypQ,hypV,hypa2,hypa7,hypb0,hypc4,hypc5,hypd3,hyph,hypj3,hyplift28cut1,hypn,hypp,hyprUend,hyptargetBad,hyptu1,hypu,hypuA,hypy]};{rcases hyph6 with hyph6|hyph6;{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypQ,hypV,hypb0,hypb1,hypc0,hypc4,hypc5,hypd7,hypg5,hyph,hyph6,hyplift28cut1,hypn,hypp,hyprUend,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypE,hypF,hypL,hypQ,hypV,hypc0,hypc1,hypc5,hypd0,hypd3,hypd7,hypg5,hyph,hyph6,hypn,hyprUend,hypt,hyptargetBad,hyptu1,hypuA,hypy]};{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypBOOST,hypE,hypF,hypI,hypV,hypa2,hypa5,hypb6,hypc1,hypc5,hypd0,hyph,hyph6,hyplift28cut1,hypn,hypp,hypt,hyptargetBad,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypE,hypF,hypG,hypI,hypL,hypV,hypa2,hypa5,hypb0,hypb6,hypc1,hypc5,hyph,hyplift28cut1,hypn,hypt,hyptargetBad,hyptu1,hypuA,hypy]}}}}}}

theorem blockHaUActive63_4 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:b≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ xr-rE)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb6:0≤ -1-d∨0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s∨0≤ l-2*s+o) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypd7:0≤ -d∨0≤ -1+d) (hypf6:0≤ 2*a+2*i+4*R+m)
 (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg5:0≤ -2*d+o) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hypj3:0≤ rE) (hyplift28cut1:R-T+uu-rU≤ -4∨0≤ R-T+uu-rU)
 (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hypq5:0≤ 2*a-2*o-2*R∨0≤ -4-2*a+2*o+2*R)
 (hyprUend:rU≤2) (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hyptu1:uu≤zz) (hypu:0≤ -R+T) (hypuA:0≤rU+2*W)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypy with hypy|hypy;{exact blockHaUActive63_4_aux0 hypB hypBOOST hypE hypG hypI hypL hypM hypQ hypS hypV hypW hypa2 hypa5 hypa7 hypb0 hypb1 hypb6 hypc0 hypc1 hypc2 hypc4 hypc5 hypd0 hypd3 hypd7 hypf6 hypg0 hypg5 hyph hyph6 hypj3 hyplift28cut1 hypn hypp hypq5 hyprUend hypt hyptargetBad hyptu1 hypu hypuA hypx hypy};{exact blockHaUActive63_4_aux1 hypB hypBOOST hypE hypF hypG hypI hypL hypM hypQ hypS hypV hypW hypa2 hypa5 hypa7 hypb0 hypb1 hypb6 hypc0 hypc1 hypc2 hypc4 hypc5 hypd0 hypd3 hypd7 hypf6 hypg0 hypg5 hyph hyph6 hypj3 hyplift28cut1 hypn hypp hypq5 hyprUend hypt hyptargetBad hyptu1 hypu hypuA hypx hypy}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
