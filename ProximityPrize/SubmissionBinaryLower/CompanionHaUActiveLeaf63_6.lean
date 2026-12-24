import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUActive63_6_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:b≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ xr-rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy) (hypb6:0≤ -1-d∨0≤ d)
 (hypb7:0≤ -k+2*z∨0≤ -4+k-2*z) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc3:0≤ -rA∨0≤ -2+rA) (hypc5:0≤ l-2*s+o) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg5:0≤ -2*d+o)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypj3:0≤ rE) (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hyprUend:rU≤2)
 (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hyptu1:uu≤zz)
 (hypu:0≤ -4+R-T) (hypuA:0≤rU+2*W) (hypuB:xr-rE≤2*W+uu)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypb7 with hypb7|hypb7;{rcases hypb6 with hypb6|hypb6;{linarith only[hypBOOST,hypI,hypL,hypM,hypS,hypV,hypa2,hypa5,hypa7,hypb1,hypb6,hypb7,hypc5,hypg0,hypj3,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypuB,hypx]};{rcases hypy with hypy|hypy;{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypV,hypa7,hypb0,hypc0,hypc1,hypc5,hypd3,hyph,hypn,hypp,hypt,hyptargetBad,hypu,hypuB,hypy]};{rcases hypj5 with hypj5|hypj5;{rcases hypc3 with hypc3|hypc3;{rcases hypW with hypW|hypW;{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypW,hypa7,hypb0,hypb1,hypb7,hypc3,hypc5,hypg0,hypg5,hyph,hypj5,hyptargetBad,hypu,hypuB,hypx,hypy]};{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypa1,hypa7,hypb0,hypb1,hypb6,hypc1,hypc5,hypg0,hyph,hypn,hypt,hyptargetBad,hypu,hypuB,hypx,hypy]};{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypW,hypa1,hypa7,hypb0,hypb1,hypb7,hypc3,hypc5,hypg5,hyph,hypj5,hyptargetBad,hypu,hypuB,hypx,hypy]}}};{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypa3,hypa7,hypb0,hypb1,hypb6,hypb7,hypc0,hypc1,hypc3,hypc5,hyph,hypn,hypt,hyptargetBad,hypuB,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypV,hypa7,hypb0,hypb1,hypb7,hypc5,hyph,hypj5,hypp,hypt,hyptargetBad,hypu,hypuB,hypx,hypy]}}};{linarith only[hypB,hypBOOST,hypF,hypI,hypL,hypS,hypV,hypa7,hypb0,hypb1,hypb7,hypc5,hyph,hypp,hypt,hyptargetBad,hyptu1,hypu,hypuB,hypx,hypy]}}};{rcases hypy with hypy|hypy;{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypV,hypa7,hypb0,hypc0,hypc1,hypc5,hypd3,hyph,hypn,hypp,hypt,hyptargetBad,hypu,hypuB,hypy]};{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypBOOST,hypI,hypV,hypa1,hypa3,hypa7,hypb7,hypc0,hypc1,hypc5,hypd0,hypd3,hypg0,hypn,hypp,hypt,hyptargetBad,hypuB,hypy]};{rcases hypj5 with hypj5|hypj5;{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypa2,hypa3,hypb6,hypb7,hypc0,hypc1,hypc5,hypd0,hypg0,hyph,hypn,hypp,hypt,hyptargetBad,hypuB,hypy]};{rcases hypc3 with hypc3|hypc3;{rcases hypW with hypW|hypW;{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypW,hypa3,hypa7,hypb7,hypc0,hypc3,hypc5,hypd0,hypd3,hypg0,hypg5,hyph,hypj3,hypj5,hyptargetBad,hypuB,hypy]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypW,hypa1,hypa7,hypb2,hypb7,hypc3,hypc5,hypd3,hypg5,hyph,hypt,hyptargetBad,hypu,hypuB,hypx,hypy]};{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypW,hypa1,hypa7,hypb2,hypb7,hypc3,hypc5,hypd3,hypg5,hyph,hypj5,hypt,hyptargetBad,hypu,hypuB,hypx,hypy]}}};{linarith only[hypB,hypBOOST,hypG,hypI,hypL,hypQ,hypV,hypa3,hypb6,hypb7,hypc0,hypc1,hypc3,hypc5,hypd3,hyph,hypn,hypp,hypt,hyptargetBad,hypuB,hypy]}}};{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypV,hypa2,hypa3,hypb0,hypc0,hypc1,hypc5,hypd3,hyph,hypj5,hypp,hypt,hyptargetBad,hypuB,hypy]}}}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypF,hypI,hypL,hypS,hypV,hypa3,hypb0,hypc0,hypc1,hypc5,hypd3,hyph,hypp,hypt,hyptargetBad,hyptu1,hypu,hypuB,hypy]};{linarith only[hypB,hypBOOST,hypF,hypI,hypL,hypS,hypV,hypa2,hypa3,hypa5,hypb0,hypc0,hypc1,hypc5,hypd3,hyph,hypp,hypt,hyptargetBad,hyptu1,hypu,hypuB,hypy]}}}

theorem blockHaUActive63_6 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:b≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ xr-rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy) (hypb6:0≤ -1-d∨0≤ d)
 (hypb7:0≤ -k+2*z∨0≤ -4+k-2*z) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc3:0≤ -rA∨0≤ -2+rA) (hypc5:0≤ l-2*s+o)
 (hypd0:0≤ z) (hypd3:0≤ i) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hypg5:0≤ -2*d+o) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypj3:0≤ rE)
 (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o)
 (hyprUend:rU≤2) (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hyptu1:uu≤zz) (hypu:0≤ -4+R-T) (hypuA:0≤rU+2*W)
 (hypuB:xr-rE≤2*W+uu) (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypn with hypn|hypn;{rcases hypb2 with hypb2|hypb2;{rcases hypc1 with hypc1|hypc1;{rcases hypy with hypy|hypy;{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypS,hypV,hypa7,hypb0,hypc0,hypc1,hypc5,hypd3,hyph,hypn,hypp,hyptargetBad,hypu,hypuB,hypy]};{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypS,hypV,hypa7,hypb0,hypc0,hypc1,hypc5,hypd3,hyph,hypn,hypp,hyptargetBad,hyptu1,hypu,hypuB,hypy]}};{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypBOOST,hypE,hypI,hypM,hypS,hypV,hypa1,hypa5,hypa7,hypb1,hypc1,hypc2,hypc5,hypd0,hypg0,hypj3,hypn,hypp,hyptargetBad,hypu,hypuB,hypx]};{rcases hypy with hypy|hypy;{rcases hypW with hypW|hypW;{linarith only[hypB,hypBOOST,hypI,hypS,hypV,hypW,hypa2,hypa5,hypa7,hypb0,hypb2,hypc5,hypd3,hypg0,hypg5,hyph,hypn,hyptargetBad,hypu,hypuB,hypy]};{rcases hypb7 with hypb7|hypb7;{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypS,hypV,hypW,hypa1,hypa7,hypb0,hypb2,hypb7,hypc5,hypg5,hyph,hypn,hyptargetBad,hypu,hypuB,hypx,hypy]};{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypS,hypV,hypW,hypa1,hypa7,hypb2,hypb7,hypc5,hypd0,hypd3,hypg5,hyph,hypn,hyptargetBad,hypuB,hypx,hypy]}}};{linarith only[hypB,hypBOOST,hypE,hypF,hypI,hypL,hypQ,hypS,hypV,hypa2,hypa7,hypb0,hypc1,hypc5,hypd3,hyph,hypn,hypp,hyptargetBad,hyptu1,hypuB,hypy]}}}};{linarith only[hypE,hypS,hypb2,hypn]}};{exact blockHaUActive63_6_aux0 hypB hypBOOST hypE hypF hypG hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypa3 hypa5 hypa7 hypb0 hypb1 hypb2 hypb6 hypb7 hypc0 hypc1 hypc3 hypc5 hypd0 hypd3 hypg0 hypg5 hyph hypj3 hypj5 hypn hypp hyprUend hypt hyptargetBad hyptu1 hypu hypuA hypuB hypx hypy}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
