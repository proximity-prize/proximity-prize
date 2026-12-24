import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUFlat63_3_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu rA rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (hypa1:0≤ -l-o+2*i-2*g+2*m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g) (hypb6:0≤ -1-d∨0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc7:0≤ -yr+uu)
 (hypcutoN2dA0:o-2*d≤ 0∨1≤ o-2*d) (hypd0:0≤ z) (hypd4:0≤ -xr+yr∨0≤ yr)
 (hype4:0≤ m) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypg4:0≤ 4*R)
 (hypg7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (hypj:0≤ b) (hyplift1cut1:rU-rZ+rA≤ 0)
 (hypn:0≤ -4+yy-g+rA) (hypp:0≤ 1+2*d-o) (hyprUfrom:0≤rU)
 (hyprZend:rZ≤2) (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1) (hypw8:0≤ l-2*a-o-2*g)
 (hypx:0≤ -i+e):False:=by
 rcases hypW with hypW|hypW;{rcases hypf with hypf|hypf|hypf;{rcases hypb6 with hypb6|hypb6;{linarith only[hypI,hypa2,hypb6,hypd0,hypf,hypp,hypx]};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypE,hypI,hypS,hypV,hypXh,hypa2,hypa6,hypb1,hypb6,hypd0,hypj,hypn,hyptargetBad,hypx]};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa2,hypd0,hype4,hypg4,hypj,hyplift1cut1,hypn,hypp,hyprUfrom,hyprZend,hyptargetBad]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypC,hypE,hypF0,hypI,hypL,hypV,hypXh,hypa1,hypa5,hypb6,hypc0,hypc7,hypd0,hypd4,hypf,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypw8,hypx]};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypL,hypV,hypW,hypXh,hypa1,hypa2,hypa5,hypc7,hypd4,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypw8]}}}};{rcases hypXh with hypXh|hypXh|hypXh;{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa2,hypb6,hypd0,hype4,hyplift1cut1,hypn,hypp,hyprUfrom,hyprZend,hyptargetBad]};{linarith only[hypB,hypE,hypI,hypS,hypV,hypXh,hypa2,hypa6,hypb1,hypb6,hypd0,hypj,hypn,hyptargetBad,hypx]}};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa2,hypd0,hype4,hypg4,hypj,hyplift1cut1,hypn,hypp,hyprUfrom,hyprZend,hyptargetBad]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa5,hypb1,hypc0,hypc7,hypd0,hypd4,hype4,hypf,hypg7,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypx]};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypL,hypV,hypW,hypXh,hypa1,hypa2,hypa5,hypc7,hypd4,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypw8]}}};{linarith only[hypb2,hypf]}};{rcases hypf with hypf|hypf|hypf;{rcases hypb6 with hypb6|hypb6;{linarith only[hypI,hypa2,hypb6,hypd0,hypf,hypp,hypx]};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypE,hypI,hypS,hypV,hypXh,hypa2,hypa6,hypb1,hypb6,hypd0,hypj,hypn,hyptargetBad,hypx]};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa2,hypd0,hype4,hypg4,hypj,hyplift1cut1,hypn,hypp,hyprUfrom,hyprZend,hyptargetBad]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypC,hypE,hypF0,hypI,hypL,hypV,hypXh,hypa1,hypa5,hypb6,hypc0,hypc7,hypd0,hypd4,hypf,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypw8,hypx]};{rcases hypcutoN2dA0 with hypcutoN2dA0|hypcutoN2dA0;{linarith only[hypB,hypE,hypG,hypI,hypV,hypXh,hypa5,hypc2,hypc7,hypcutoN2dA0,hypd0,hypd4,hypf,hypg4,hypj,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypx]};{linarith only[hypB,hypC,hypF0,hypI,hypV,hypW,hypXh,hypa1,hypa5,hypb2,hypb6,hypc7,hypcutoN2dA0,hypd0,hypd4,hypf,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypw8,hypx]}}}}};{rcases hypb6 with hypb6|hypb6;{linarith only[hypI,hypa2,hypb1,hypb6,hypd0,hypf,hypx]};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypE,hypI,hypS,hypV,hypXh,hypa2,hypa6,hypb1,hypb6,hypd0,hypj,hypn,hyptargetBad,hypx]};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa2,hypd0,hype4,hypg4,hypj,hyplift1cut1,hypn,hypp,hyprUfrom,hyprZend,hyptargetBad]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa5,hypb1,hypc0,hypc7,hypd0,hypd4,hype4,hypf,hypg7,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypx]};{linarith only[hypB,hypE,hypF0,hypG,hypI,hypV,hypXh,hypa5,hypc2,hypc7,hypd0,hypd4,hypf,hypg4,hypg7,hypj,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad]}}}};{linarith only[hypb2,hypf]}}

theorem blockHaUFlat63_3 {k l s a d o z i b yy R H T v g e m xr yr uu rA rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (hypa1:0≤ -l-o+2*i-2*g+2*m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy)
 (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc7:0≤ -yr+uu) (hypcutoN2dA0:o-2*d≤ 0∨1≤ o-2*d) (hypd0:0≤ z)
 (hypd4:0≤ -xr+yr∨0≤ yr) (hype4:0≤ m) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (hypg4:0≤ -4-4*R∨0≤ 4*R) (hypg5:0≤ -2*d+o) (hypg7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (hypj:0≤ b) (hyplift1cut1:rU-rZ+rA≤ 0) (hypn:0≤ -4+yy-g+rA)
 (hypp:0≤ 1+2*d-o) (hyprUfrom:0≤rU) (hyprZend:rZ≤2)
 (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1) (hypw8:0≤ l-2*a-o-2*g) (hypx:0≤ -i+e):False:=by
 rcases hypg4 with hypg4|hypg4;{rcases hypb2 with hypb2|hypb2;{rcases hypb6 with hypb6|hypb6;{rcases hypW with hypW|hypW;{linarith only[hypW,hypa2,hypb1,hypb2,hypb6,hypg4,hypp,hypx]};{linarith only[hypW,hypa2,hypb1,hypb2,hypb6,hype4,hypg4,hypp,hypx]}};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypE,hypI,hypS,hypV,hypXh,hypa2,hypa6,hypb1,hypb6,hypd0,hypj,hypn,hyptargetBad,hypx]};{rcases hypW with hypW|hypW;{linarith only[hypB,hypC,hypE,hypF0,hypS,hypV,hypW,hypXh,hypa2,hypb0,hype4,hypg7,hypj,hypn,hypp,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypS,hypV,hypW,hypXh,hypa2,hypb0,hype4,hypj,hypn,hypp,hyptargetBad,hypx]}};{rcases hypW with hypW|hypW;{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypE,hypF0,hypL,hypV,hypW,hypXh,hypa2,hypa5,hypb0,hypb1,hypb6,hypc0,hypc7,hypd4,hypg4,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypx]};{linarith only[hypB,hypE,hypG,hypL,hypV,hypW,hypXh,hypa2,hypa5,hypb0,hypb6,hypc2,hypc7,hypd4,hypg4,hypj,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad]}};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypE,hypI,hypL,hypV,hypW,hypXh,hypa1,hypa2,hypa5,hypb0,hypb1,hypc0,hypc7,hypd4,hypg4,hypg7,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypw8,hypx]};{linarith only[hypB,hypF0,hypL,hypV,hypW,hypXh,hypa1,hypa2,hypa5,hypb0,hypb1,hypb2,hypc2,hypc7,hypd4,hypg4,hypg5,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad,hypx]}}}}};{linarith only[hypE,hypb2,hyplift1cut1,hypn,hyprUfrom,hyprZend]}};{rcases hypb2 with hypb2|hypb2;{exact blockHaUFlat63_3_aux0 hypB hypC hypE hypF0 hypG hypI hypL hypS hypV hypW hypXh hypa1 hypa2 hypa5 hypa6 hypb1 hypb2 hypb6 hypc0 hypc2 hypc7 hypcutoN2dA0 hypd0 hypd4 hype4 hypf hypg4 hypg7 hypj hyplift1cut1 hypn hypp hyprUfrom hyprZend hyptargetBad hypw8 hypx};{linarith only[hypE,hypb2,hyplift1cut1,hypn,hyprUfrom,hyprZend]}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
