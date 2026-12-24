import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUFlat63_1_aux0 {k l s a d o z i b yy R H T v g e m yr uu zz rA rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypV:0≤ yy+v-g+rA) (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (hypa1:0≤ -l+2*i) (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu)
 (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb6:0≤ -1-d∨0≤ d) (hypc1:0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc7:0≤ uu-zz∨0≤ -yr+uu) (hypd0:0≤ z) (hype4:0≤ m)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypg4:0≤ -4-4*R∨0≤ 4*R) (hypg5:0≤ -2*d+o)
 (hypg7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (hypj:0≤ b) (hyplift1cut0:rU-rZ+rA≤ -4∨0≤ rU-rZ+rA)
 (hyplift1cut1:rU-rZ+rA≤ 0) (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o)
 (hyprUfrom:0≤rU) (hyprZend:rZ≤2) (hyprZsplit:rZ≤0∨2≤rZ)
 (hypt:0≤ yy) (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1) (hypuA:rU≤0)
 (hypw8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g) (hypx:0≤ -i+e):False:=by
 rcases hypg4 with hypg4|hypg4;{rcases hypb6 with hypb6|hypb6;{linarith only[hypE,hypa1,hypa2,hypb1,hypb6,hypc1,hypc2,hypg4,hypp,hypx]};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypE,hypF0,hypV,hypXh,hypa1,hypb0,hypb6,hypc1,hypc2,hypg4,hypg5,hypg7,hypn,hypt,hyptargetBad]};{rcases hypc7 with hypc7|hypc7;{linarith only[hypB,hypE,hypF,hypF0,hypV,hypXh,hypa1,hypa5,hypb0,hypb6,hypc1,hypc2,hypc7,hypg4,hypg5,hypg7,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypL,hypV,hypXh,hypa1,hypa5,hypa6,hypb0,hypb1,hypb6,hypc1,hypc2,hypc7,hype4,hypg4,hypn,hypt,hyptargetBad,hypx]}}}};{rcases hypb6 with hypb6|hypb6;{rcases hypf with hypf|hypf|hypf;{linarith only[hypI,hypa2,hypb6,hypd0,hypf,hypp,hypx]};{linarith only[hypI,hypa2,hypb1,hypb6,hypd0,hypf,hypx]};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypC,hypF0,hypI,hypV,hypXh,hypa2,hypb6,hypd0,hype4,hypn,hypp,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypF0,hypI,hypV,hypXh,hypa2,hypb6,hypd0,hype4,hypg4,hypn,hypp,hypt,hyptargetBad]};{rcases hypc7 with hypc7|hypc7;{linarith only[hypB,hypC,hypF,hypF0,hypI,hypV,hypXh,hypa2,hypa5,hypb6,hypc7,hypd0,hype4,hypg4,hypn,hypp,hypt,hyptargetBad]};{rcases hyprZsplit with hyprZsplit|hyprZsplit;{linarith only[hypB,hypC,hypF0,hypI,hypV,hypXh,hypa1,hypa5,hypb1,hypc2,hypc7,hypd0,hype4,hypf,hyplift1cut1,hypp,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypx]};{rcases hyplift1cut0 with hyplift1cut0|hyplift1cut0;{linarith only[hypB,hypE,hypF0,hypI,hypV,hypXh,hypa1,hypa2,hypa5,hypb1,hypc2,hypc7,hypd0,hypg7,hyplift1cut0,hypp,hyprUfrom,hyprZend,hypt,hyptargetBad,hypx]};{linarith only[hypB,hypF0,hypI,hypL,hypV,hypXh,hypa1,hypa2,hypa5,hypb1,hypc2,hypc7,hypd0,hyplift1cut0,hypn,hypp,hyprZsplit,hypt,hyptargetBad,hypuA,hypx]}}}}}};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg4,hypg5,hypj,hypn,hypt,hyptargetBad]};{rcases hypc7 with hypc7|hypc7;{linarith only[hypB,hypF,hypI,hypV,hypXh,hypa5,hypa6,hypb6,hypc7,hypg4,hypg5,hypj,hypn,hypt,hyptargetBad]};{rcases hypw8 with hypw8|hypw8;{rcases hyprZsplit with hyprZsplit|hyprZsplit;{rcases hypf with hypf|hypf|hypf;{linarith only[hypB,hypE,hypI,hypV,hypXh,hypa1,hypa5,hypa6,hypb1,hypb6,hypc2,hypc7,hypd0,hypf,hypg7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypw8,hypx]};{linarith only[hypB,hypE,hypI,hypV,hypXh,hypa1,hypa5,hypa6,hypb1,hypb6,hypc2,hypc7,hypd0,hypf,hypg7,hyplift1cut1,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypx]};{linarith only[hypB,hypC,hypF0,hypI,hypV,hypXh,hypa1,hypa5,hypb1,hypc2,hypc7,hypd0,hype4,hypf,hyplift1cut1,hypp,hyprUfrom,hyprZsplit,hypt,hyptargetBad,hypx]}};{rcases hyplift1cut0 with hyplift1cut0|hyplift1cut0;{linarith only[hypB,hypE,hypF0,hypI,hypV,hypXh,hypa1,hypa2,hypa5,hypb1,hypc2,hypc7,hypd0,hypg7,hyplift1cut0,hypp,hyprUfrom,hyprZend,hypt,hyptargetBad,hypx]};{linarith only[hypI,hypa1,hypa2,hypb1,hypd0,hyplift1cut0,hypn,hypp,hyprZsplit,hypt,hypuA,hypw8,hypx]}}};{linarith only[hypB,hypF0,hypL,hypV,hypXh,hypa1,hypa2,hypa5,hypa6,hypb0,hypc2,hypc7,hypj,hypn,hypp,hypt,hyptargetBad,hypw8]}}}}}

theorem blockHaUFlat63_1 {k l s a d o z i b yy R H T v g e m yr uu zz rA rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (hypa1:0≤ -l+2*i) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy) (hypb6:0≤ -1-d∨0≤ d)
 (hypc1:0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc7:0≤ uu-zz∨0≤ -yr+uu)
 (hypd0:0≤ z) (hype4:0≤ m) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (hypg4:0≤ -4-4*R∨0≤ 4*R) (hypg5:0≤ -2*d+o) (hypg7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (hypj:0≤ b) (hyplift1cut0:rU-rZ+rA≤ -4∨0≤ rU-rZ+rA) (hyplift1cut1:rU-rZ+rA≤ 0)
 (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hyprUfrom:0≤rU)
 (hyprZend:rZ≤2) (hyprZsplit:rZ≤0∨2≤rZ) (hypt:0≤ yy)
 (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1) (hypuA:rU≤0) (hypw8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (hypx:0≤ -i+e):False:=by
 rcases hypn with hypn|hypn;{rcases hypb2 with hypb2|hypb2;{rcases hypf with hypf|hypf|hypf;{rcases hypb6 with hypb6|hypb6;{linarith only[hypI,hypa2,hypb6,hypd0,hypf,hypp,hypx]};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypE,hypI,hypS,hypV,hypXh,hypa2,hypa6,hypb1,hypb6,hypd0,hypj,hypn,hyptargetBad,hypx]};{linarith only[hypB,hypC,hypE,hypF0,hypV,hypXh,hypa1,hypa2,hypb0,hypb6,hypc1,hypc2,hype4,hypg5,hypj,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad]};{rcases hypc7 with hypc7|hypc7;{linarith only[hypB,hypC,hypE,hypF,hypF0,hypV,hypXh,hypa1,hypa2,hypa5,hypb0,hypb6,hypc1,hypc2,hypc7,hype4,hypg5,hypj,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad]};{rcases hypw8 with hypw8|hypw8;{linarith only[hypB,hypE,hypI,hypS,hypV,hypXh,hypa1,hypa5,hypa6,hypb6,hypc2,hypc7,hypd0,hypf,hypj,hypn,hyptargetBad,hypw8,hypx]};{linarith only[hypB,hypE,hypF0,hypL,hypS,hypV,hypXh,hypa1,hypa2,hypa5,hypb0,hypc2,hypc7,hypj,hypn,hypp,hyptargetBad,hypw8]}}}}};{rcases hypb6 with hypb6|hypb6;{linarith only[hypI,hypa2,hypb1,hypb6,hypd0,hypf,hypx]};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypE,hypI,hypS,hypV,hypXh,hypa2,hypa6,hypb1,hypb6,hypd0,hypj,hypn,hyptargetBad,hypx]};{linarith only[hypB,hypC,hypE,hypF0,hypV,hypXh,hypa1,hypa2,hypb0,hypb6,hypc1,hypc2,hype4,hypg5,hypj,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad]};{rcases hypc7 with hypc7|hypc7;{linarith only[hypB,hypC,hypE,hypF,hypF0,hypV,hypXh,hypa1,hypa2,hypa5,hypb0,hypb6,hypc1,hypc2,hypc7,hype4,hypg5,hypj,hyplift1cut1,hypn,hyprUfrom,hyprZend,hyptargetBad]};{linarith only[hypB,hypE,hypI,hypS,hypV,hypXh,hypa1,hypa5,hypa6,hypb1,hypb6,hypc2,hypc7,hypd0,hypf,hypg7,hypn,hyptargetBad,hypx]}}}};{linarith only[hypb2,hypf]}};{linarith only[hypE,hypb2,hyplift1cut1,hypn,hyprUfrom,hyprZend]}};{exact blockHaUFlat63_1_aux0 hypB hypC hypE hypF hypF0 hypI hypL hypV hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb1 hypb6 hypc1 hypc2 hypc7 hypd0 hype4 hypf hypg4 hypg5 hypg7 hypj hyplift1cut0 hyplift1cut1 hypn hypp hyprUfrom hyprZend hyprZsplit hypt hyptargetBad hypuA hypw8 hypx}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
