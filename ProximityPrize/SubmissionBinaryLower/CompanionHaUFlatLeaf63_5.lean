import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUFlat63_5_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu rA rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypP:0≤ -i∨0≤ -1+i) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (hypa1:0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypb0:0≤ 1-z)
 (hypb6:0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc7:0≤ -yr+uu) (hypcutoN2dA0:o-2*d≤ 0) (hypd0:0≤ z)
 (hypd4:0≤ -xr+yr∨0≤ yr) (hype4:0≤ m) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (hypg4:0≤ -4-4*R∨0≤ 4*R) (hypg5:0≤ -2*d+o) (hypg7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (hypj:0≤ b) (hypj7:0≤ -g∨0≤ a+2*d-i+4*g+e-m) (hyplift1cut1:rU-rZ+rA≤ 0)
 (hypn:0≤ -yy+g-rA) (hyprUfrom:0≤rU) (hyprZsplit:rZ≤0)
 (hypt:0≤ yy) (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1) (hypw8:0≤ l-2*a-o-2*g)
 (hypx:0≤ -i+e):False:=by
 rcases hypg4 with hypg4|hypg4;{rcases hypP with hypP|hypP;{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{rcases hypW with hypW|hypW;{linarith only[hypB,hypE,hypP,hypV,hypW,hypXh,hypa2,hypa6,hypb0,hypcutoN2dA0,hypg4,hypj,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]};{linarith only[hypB,hypI,hypP,hypV,hypW,hypXh,hypa1,hypa2,hypa6,hypcutoN2dA0,hypd0,hypg4,hypj,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]}};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypE,hypG,hypI,hypP,hypV,hypXh,hypa5,hypb6,hypc0,hypc2,hypc7,hypcutoN2dA0,hypd0,hypd4,hypj,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]};{rcases hypW with hypW|hypW;{linarith only[hypB,hypG,hypP,hypV,hypW,hypXh,hypa2,hypa5,hypb6,hypc2,hypc7,hypcutoN2dA0,hypd0,hypd4,hypj,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]};{rcases hypj7 with hypj7|hypj7;{linarith only[hypB,hypC,hypG,hypP,hypV,hypW,hypXh,hypa1,hypa2,hypa5,hypb6,hypc2,hypc7,hypcutoN2dA0,hypd0,hypd4,hypg4,hypg5,hypj,hypj7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypx]};{rcases hypf with hypf|hypf|hypf;{linarith only[hypB,hypG,hypP,hypV,hypW,hypXh,hypa1,hypa2,hypa5,hypc2,hypc7,hypcutoN2dA0,hypd4,hypf,hypg7,hypj,hypj7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]};{linarith only[hypB,hypG,hypP,hypV,hypW,hypXh,hypa1,hypa2,hypa5,hypc2,hypc7,hypcutoN2dA0,hypd4,hypf,hypg4,hypg7,hypj,hypj7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]};{linarith only[hypcutoN2dA0,hypf]}}}}}};{rcases hypf with hypf|hypf|hypf;{linarith only[hypP,hypf,hypx]};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{rcases hypW with hypW|hypW;{linarith only[hypB,hypC,hypE,hypP,hypV,hypW,hypXh,hypa2,hypa6,hypb0,hypcutoN2dA0,hype4,hypj,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypF0,hypI,hypP,hypV,hypW,hypXh,hypa2,hypb0,hypcutoN2dA0,hype4,hypf,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypx]}};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypC,hypE,hypI,hypV,hypXh,hypa1,hypa5,hypb6,hypc0,hypc2,hypc7,hypcutoN2dA0,hypd4,hypg7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]};{rcases hypW with hypW|hypW;{linarith only[hypB,hypF0,hypP,hypV,hypW,hypXh,hypa2,hypa5,hypb0,hypb6,hypc7,hypd4,hypg5,hypg7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]};{linarith only[hypB,hypF0,hypI,hypP,hypV,hypW,hypXh,hypa5,hypc7,hypd0,hypd4,hype4,hypf,hypg5,hypg7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypx]}}}};{linarith only[hypcutoN2dA0,hypf]}}};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg4,hypg5,hypj,hypn,hypt,hyptargetBad]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypC,hypE,hypI,hypV,hypXh,hypa1,hypa5,hypb6,hypc0,hypc2,hypc7,hypcutoN2dA0,hypd4,hypg7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa1,hypa5,hypc7,hypcutoN2dA0,hypd0,hypd4,hypg4,hypj,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8]}}}

private theorem blockHaUFlat63_5_aux1 {k l s a d o z i b yy R H T v g e m xr yr uu rA rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypP:0≤ -i∨0≤ -1+i) (hypV:0≤ yy+v-g+rA)
 (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (hypa1:0≤ -l-o+2*i-2*g+2*m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb6:0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc7:0≤ -yr+uu)
 (hypcutoN2dA0:1≤ o-2*d) (hypd0:0≤ z) (hypd4:0≤ -xr+yr∨0≤ yr)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypg5:0≤ -2*d+o) (hypg9:0≤ -z∨0≤ -1+z)
 (hypj:0≤ b) (hypj7:0≤ -g∨0≤ a+2*d-i+4*g+e-m) (hyplift1cut1:rU-rZ+rA≤ 0)
 (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hyprUfrom:0≤rU)
 (hyprZsplit:rZ≤0) (hypt:0≤ yy) (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1)
 (hypw8:0≤ l-2*a-o-2*g) (hypx:0≤ -i+e):False:=by
 rcases hypW with hypW|hypW;{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypF0,hypV,hypW,hypXh,hypa1,hypa2,hypb0,hypb6,hypcutoN2dA0,hypj,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8]};{rcases hypd4 with hypd4|hypd4;{rcases hypf with hypf|hypf|hypf;{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa1,hypa5,hypb6,hypc0,hypc7,hypcutoN2dA0,hypd0,hypd4,hypf,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]};{linarith only[hypcutoN2dA0,hypf]};{linarith only[hypB,hypC,hypF0,hypI,hypV,hypXh,hypa1,hypa5,hypb1,hypb6,hypc0,hypc7,hypcutoN2dA0,hypd0,hypd4,hypf,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]}};{linarith only[hypB,hypF0,hypL,hypV,hypW,hypXh,hypa2,hypa5,hypb0,hypb6,hypc7,hypcutoN2dA0,hypd4,hypj,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]}}};{rcases hypg9 with hypg9|hypg9;{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypW,hypXh,hypa1,hypb6,hypcutoN2dA0,hypd0,hypj,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]};{rcases hypf with hypf|hypf|hypf;{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa1,hypa5,hypb6,hypc0,hypc7,hypcutoN2dA0,hypd0,hypd4,hypf,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]};{rcases hypj7 with hypj7|hypj7;{linarith only[hypB,hypC,hypF0,hypI,hypV,hypW,hypXh,hypa1,hypa5,hypb6,hypc7,hypcutoN2dA0,hypd0,hypd4,hypf,hypj7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]};{linarith only[hypB,hypV,hypW,hypXh,hypa1,hypa5,hypa6,hypb6,hypc2,hypc7,hypcutoN2dA0,hypd4,hypf,hypg9,hypj,hypj7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypx]}}};{linarith only[hypcutoN2dA0,hypf]};{rcases hypj7 with hypj7|hypj7;{linarith only[hypf,hypj7]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypC,hypF0,hypI,hypV,hypXh,hypa1,hypa5,hypb1,hypb6,hypc0,hypc7,hypcutoN2dA0,hypd0,hypd4,hypf,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]};{rcases hypP with hypP|hypP;{linarith only[hypB,hypI,hypP,hypV,hypW,hypXh,hypa1,hypa5,hypa6,hypb6,hypc2,hypc7,hypcutoN2dA0,hypd4,hypg9,hypj,hypj7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypF0,hypI,hypP,hypV,hypW,hypXh,hypa1,hypa5,hypb6,hypc2,hypc7,hypcutoN2dA0,hypd4,hypg9,hypj7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad]}}}}}};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypW,hypXh,hypa1,hypb6,hypcutoN2dA0,hypd0,hypj,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]};{rcases hypd4 with hypd4|hypd4;{rcases hypf with hypf|hypf|hypf;{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypa1,hypa5,hypb6,hypc0,hypc7,hypcutoN2dA0,hypd0,hypd4,hypf,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]};{linarith only[hypcutoN2dA0,hypf]};{linarith only[hypB,hypC,hypF0,hypI,hypV,hypXh,hypa1,hypa5,hypb1,hypb6,hypc0,hypc7,hypcutoN2dA0,hypd0,hypd4,hypf,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]}};{rcases hypP with hypP|hypP;{linarith only[hypB,hypG,hypI,hypP,hypV,hypW,hypXh,hypa1,hypa5,hypb6,hypc2,hypc7,hypd4,hypg9,hypj,hyplift1cut1,hypp,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypx]};{linarith only[hypB,hypC,hypF0,hypI,hypP,hypV,hypW,hypXh,hypa1,hypa5,hypb6,hypc2,hypc7,hypcutoN2dA0,hypd4,hypg9,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypx]}}}}}

theorem blockHaUFlat63_5 {k l s a d o z i b yy R H T v g e m xr yr uu rA rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypP:0≤ -i∨0≤ -1+i) (hypV:0≤ yy+v-g+rA)
 (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (hypa1:0≤ -l-o+2*i-2*g+2*m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb6:0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc7:0≤ -yr+uu)
 (hypcutoN2dA0:o-2*d≤ 0∨1≤ o-2*d) (hypd0:0≤ z) (hypd4:0≤ -xr+yr∨0≤ yr)
 (hype4:0≤ m) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypg4:0≤ -4-4*R∨0≤ 4*R)
 (hypg5:0≤ -2*d+o) (hypg7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (hypg9:0≤ -z∨0≤ -1+z)
 (hypj:0≤ b) (hypj7:0≤ -g∨0≤ a+2*d-i+4*g+e-m) (hyplift1cut1:rU-rZ+rA≤ 0)
 (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hyprUfrom:0≤rU)
 (hyprZsplit:rZ≤0) (hypt:0≤ yy) (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1)
 (hypw8:0≤ l-2*a-o-2*g) (hypx:0≤ -i+e):False:=by
 rcases hypcutoN2dA0 with hypcutoN2dA0|hypcutoN2dA0;{exact blockHaUFlat63_5_aux0 hypB hypC hypE hypF0 hypG hypI hypP hypV hypW hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb6 hypc0 hypc2 hypc7 hypcutoN2dA0 hypd0 hypd4 hype4 hypf hypg4 hypg5 hypg7 hypj hypj7 hyplift1cut1 hypn hyprUfrom hyprZsplit hypt hyptargetBad hypw8 hypx};{exact blockHaUFlat63_5_aux1 hypB hypC hypE hypF0 hypG hypI hypL hypP hypV hypW hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb1 hypb6 hypc0 hypc2 hypc7 hypcutoN2dA0 hypd0 hypd4 hypf hypg5 hypg9 hypj hypj7 hyplift1cut1 hypn hypp hyprUfrom hyprZsplit hypt hyptargetBad hypw8 hypx}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
