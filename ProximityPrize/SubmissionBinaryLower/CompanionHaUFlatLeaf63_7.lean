import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUFlat63_7_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (hypa1:0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu)
 (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb2:0≤ -yy) (hypb6:0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc7:0≤ -yr+uu) (hypcutxrNrEA2:xr-rE≤ 4∨8≤ xr-rE) (hypd0:0≤ z)
 (hypd4:0≤ yr) (hypg1:0≤ -a+z∨0≤ -2+a-z) (hypg4:0≤ -4-4*R)
 (hypg5:0≤ -2*d+o) (hypg7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (hypj:0≤ b)
 (hypj3:0≤ rE) (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (hypk7:0≤ -2+d)
 (hyplift18cut2:xr-zz-rE+rZ≤ 0) (hyplift1cut0:0≤ rU-rZ+rA) (hyplift1cut1:rU-rZ+rA≤ 0)
 (hypm1:0≤ 3-d∨0≤ -4+d) (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o)
 (hyprUfrom:0≤rU) (hyprZend:rZ≤2) (hyprZsplit:2≤rZ)
 (hypt:0≤ yy) (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1) (hypuA:rU≤0)
 (hypuB:rE≤0) (hypuC:xr≤zz) (hypv0:0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz)
 (hypw8:0≤ l-2*a-o-2*g) (hypx:0≤ -i+e):False:=by
 rcases hypg1 with hypg1|hypg1;{rcases hypv0 with hypv0|hypv0;{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypG,hypI,hypV,hypXh,hypa1,hypa2,hypb0,hypb6,hypc1,hypc2,hypg7,hypj,hypn,hypt,hyptargetBad]};{rcases hypW with hypW|hypW;{linarith only[hypB,hypF0,hypI,hypL,hypV,hypW,hypXh,hypb0,hypc0,hypc4,hypg5,hypj,hyplift18cut2,hyplift1cut1,hyprUfrom,hyprZend,hyptargetBad,hypuB,hypv0]};{rcases hypj5 with hypj5|hypj5;{linarith only[hypB,hypC,hypF0,hypV,hypW,hypXh,hypa1,hypb0,hypb1,hypb2,hypc1,hypc2,hypc4,hypg1,hypg4,hypg5,hypj5,hyplift1cut1,hyprUfrom,hyprZend,hyptargetBad,hypv0,hypx]};{linarith only[hypB,hypF0,hypI,hypL,hypV,hypW,hypXh,hypa1,hypa5,hypc0,hypc2,hypc4,hypc7,hypd0,hypd4,hypj,hypj5,hyplift18cut2,hyplift1cut1,hypp,hyprUfrom,hyprZend,hypt,hyptargetBad,hypuB,hypx]}}}};{rcases hypm1 with hypm1|hypm1;{rcases hypj5 with hypj5|hypj5;{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypG,hypI,hypV,hypXh,hypa1,hypa2,hypb0,hypb6,hypc1,hypc2,hypg7,hypj,hypn,hypt,hyptargetBad]};{rcases hypcutxrNrEA2 with hypcutxrNrEA2|hypcutxrNrEA2;{linarith only[hypB,hypF0,hypL,hypV,hypXh,hypb0,hypb1,hypc0,hypc4,hypcutxrNrEA2,hypg1,hypg4,hypk7,hyplift18cut2,hyplift1cut0,hypn,hyprZsplit,hypt,hyptargetBad,hypuA,hypuB,hypx]};{rcases hypW with hypW|hypW;{linarith only[hypW,hypb2,hypc4,hypcutxrNrEA2,hypj5,hyplift18cut2,hyplift1cut1,hypm1,hyprUfrom,hyprZend]};{linarith only[hypF0,hypI,hypM,hypV,hypW,hypXh,hypa1,hypa5,hypb2,hypc1,hypc2,hypc4,hypc7,hypcutxrNrEA2,hypd0,hypj3,hypj5,hyplift18cut2,hyplift1cut1,hypm1,hypp,hyprUfrom,hyprZend,hyptargetBad,hypx]}}}};{linarith only[hypB,hypI,hypV,hypa6,hypb0,hypb1,hypc0,hypc4,hypg4,hypj,hypj5,hyplift18cut2,hyplift1cut1,hypm1,hypp,hyprUfrom,hypt,hyptargetBad,hypuB,hypx]}};{rcases hypcutxrNrEA2 with hypcutxrNrEA2|hypcutxrNrEA2;{linarith only[hypB,hypC,hypa1,hypb0,hypb1,hypc0,hypc1,hypc2,hypcutxrNrEA2,hypg1,hypg4,hypg5,hyplift1cut0,hypm1,hypn,hyprZsplit,hypt,hypuA,hypuB,hypx]};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypG,hypI,hypV,hypXh,hypa1,hypa2,hypb0,hypb6,hypc1,hypc2,hypg7,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypF,hypF0,hypM,hypV,hypXh,hypa5,hypb0,hypc7,hypcutxrNrEA2,hypd4,hypg1,hypg5,hypj,hypj3,hyplift1cut1,hypm1,hyprUfrom,hyprZend,hypt,hyptargetBad,hypv0]}}}}};{rcases hypW with hypW|hypW;{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypG,hypI,hypV,hypXh,hypa1,hypa2,hypb0,hypb6,hypc1,hypc2,hypg7,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypF0,hypL,hypV,hypW,hypXh,hypa1,hypa5,hypc0,hypc4,hypc7,hypd4,hypg1,hypk7,hyplift1cut1,hypn,hyprUfrom,hyprZend,hypt,hyptargetBad,hypuC,hypw8]}};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypG,hypI,hypV,hypXh,hypa1,hypa2,hypb0,hypb6,hypc1,hypc2,hypg7,hypj,hypn,hypt,hyptargetBad]};{rcases hypm1 with hypm1|hypm1;{rcases hypcutxrNrEA2 with hypcutxrNrEA2|hypcutxrNrEA2;{linarith only[hypB,hypC,hypF0,hypV,hypXh,hypa1,hypa5,hypb1,hypc0,hypc4,hypc7,hypcutxrNrEA2,hypd0,hypd4,hypg1,hypk7,hyplift18cut2,hyplift1cut0,hypn,hyprZsplit,hypt,hyptargetBad,hypuA,hypuB,hypw8,hypx]};{linarith only[hypB,hypC,hypF0,hypV,hypXh,hypa1,hypa5,hypb1,hypb2,hypc0,hypc4,hypc7,hypcutxrNrEA2,hypd0,hypd4,hypg1,hyplift18cut2,hyplift1cut1,hypm1,hypp,hyprUfrom,hyprZsplit,hyptargetBad,hypuB,hypw8,hypx]}};{linarith only[hypB,hypC,hypF0,hypL,hypV,hypW,hypXh,hypa1,hypa5,hypc0,hypc4,hypc7,hypd0,hypd4,hypg1,hyplift18cut2,hyplift1cut1,hypm1,hypp,hyprUfrom,hyprZend,hypt,hyptargetBad,hypuB,hypw8,hypx]}}}}

private theorem blockHaUFlat63_7_aux1 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypF0:0≤ i-b)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypP:0≤ -i∨0≤ -1+i) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (hypa1:0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypb1:0≤ 1-e)
 (hypb6:0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc7:0≤ -yr+uu) (hypcutoN2dA0:o-2*d≤ 0∨1≤ o-2*d) (hypcutxrNrEA2:xr-rE≤ 4∨8≤ xr-rE)
 (hypd0:0≤ z) (hypd4:0≤ -xr+yr∨0≤ yr) (hypg4:0≤ 4*R)
 (hypg5:0≤ -2*d+o) (hypj:0≤ b) (hypj3:0≤ rE)
 (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (hypk7:0≤ 1-d∨0≤ -2+d) (hyplift18cut2:xr-zz-rE+rZ≤ 0)
 (hyplift1cut0:0≤ rU-rZ+rA) (hyplift1cut1:rU-rZ+rA≤ 0) (hypn:0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hypp1:0≤ 5-d∨0≤ -6+d) (hyprUfrom:0≤rU)
 (hyprZend:rZ≤2) (hyprZsplit:2≤rZ) (hypt:0≤ yy)
 (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1) (hypuA:rU≤0) (hypuB:rE≤0)
 (hypw8:0≤ l-2*a-o-2*g) (hypx:0≤ -i+e):False:=by
 rcases hypk7 with hypk7|hypk7;{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg4,hypg5,hypj,hypn,hypt,hyptargetBad]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypF0,hypI,hypL,hypV,hypXh,hypa2,hypa5,hypb1,hypc0,hypc7,hypd0,hypd4,hyplift1cut0,hypn,hypp,hyprZsplit,hypt,hyptargetBad,hypuA,hypx]};{rcases hypP with hypP|hypP;{linarith only[hypB,hypC,hypF0,hypI,hypP,hypV,hypXh,hypa1,hypa5,hypc0,hypc4,hypc7,hypd0,hypd4,hypk7,hyplift18cut2,hypn,hypp,hyprZsplit,hyptargetBad,hypuB,hypw8]};{linarith only[hypB,hypF0,hypI,hypL,hypP,hypV,hypXh,hypa5,hypc7,hypd0,hypd4,hypg4,hypn,hypp,hypt,hyptargetBad]}}}};{rcases hypj5 with hypj5|hypj5;{rcases hypcutxrNrEA2 with hypcutxrNrEA2|hypcutxrNrEA2;{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg4,hypg5,hypj,hypn,hypt,hyptargetBad]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypF0,hypI,hypL,hypV,hypXh,hypa2,hypa5,hypb1,hypc0,hypc7,hypd0,hypd4,hyplift1cut0,hypn,hypp,hyprZsplit,hypt,hyptargetBad,hypuA,hypx]};{rcases hypcutoN2dA0 with hypcutoN2dA0|hypcutoN2dA0;{linarith only[hypB,hypF0,hypI,hypL,hypV,hypXh,hypa5,hypc0,hypc7,hypcutoN2dA0,hypcutxrNrEA2,hypd0,hypd4,hypg4,hypk7,hyplift1cut0,hypn,hyprZsplit,hypt,hyptargetBad,hypuA,hypuB]};{rcases hypP with hypP|hypP;{linarith only[hypB,hypC,hypF0,hypI,hypP,hypV,hypXh,hypa1,hypa5,hypc0,hypc7,hypcutoN2dA0,hypcutxrNrEA2,hypd0,hypd4,hypk7,hyplift1cut0,hypn,hyprZsplit,hypt,hyptargetBad,hypuA,hypuB,hypw8]};{linarith only[hypB,hypF0,hypI,hypL,hypP,hypV,hypXh,hypa5,hypc7,hypd0,hypd4,hypg4,hypn,hypp,hypt,hyptargetBad]}}}}};{rcases hypd4 with hypd4|hypd4;{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg4,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypF0,hypI,hypL,hypV,hypXh,hypa2,hypa5,hypb1,hypc0,hypc7,hypd0,hypd4,hyplift1cut0,hypn,hypp,hyprZsplit,hypt,hyptargetBad,hypuA,hypx]}};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg4,hypg5,hypj,hypn,hypt,hyptargetBad]};{rcases hypW with hypW|hypW;{linarith only[hypF0,hypI,hypM,hypV,hypW,hypXh,hypa5,hypc7,hypcutxrNrEA2,hypd0,hypd4,hypg4,hypg5,hypj,hypj3,hypj5,hyplift1cut1,hyprUfrom,hyprZend,hyptargetBad]};{rcases hypp1 with hypp1|hypp1;{linarith only[hypF0,hypI,hypM,hypV,hypXh,hypa5,hypc7,hypcutxrNrEA2,hypd0,hypd4,hypg4,hypj,hypj3,hyplift1cut1,hypp,hypp1,hyprUfrom,hyprZend,hypt,hyptargetBad]};{rcases hypcutoN2dA0 with hypcutoN2dA0|hypcutoN2dA0;{linarith only[hypB,hypI,hypV,hypXh,hypa5,hypa6,hypc7,hypcutoN2dA0,hypd0,hypd4,hypg4,hypj,hyplift1cut1,hypn,hypp1,hyprUfrom,hyprZend,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypI,hypL,hypV,hypW,hypXh,hypa1,hypa5,hypa6,hypc7,hypcutoN2dA0,hypd0,hypd4,hypj,hypj5,hyplift1cut1,hypp1,hyprUfrom,hyprZend,hyptargetBad,hypw8,hypx]}}}}}}};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg4,hypg5,hypj,hypn,hypt,hyptargetBad]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypF0,hypI,hypL,hypV,hypXh,hypa2,hypa5,hypb1,hypc0,hypc7,hypd0,hypd4,hyplift1cut0,hypn,hypp,hyprZsplit,hypt,hyptargetBad,hypuA,hypx]};{linarith only[hypB,hypF0,hypI,hypL,hypV,hypXh,hypa5,hypc7,hypd0,hypd4,hypg4,hypj,hypj5,hypp,hypt,hyptargetBad]}}}}

theorem blockHaUFlat63_7 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypP:0≤ -i∨0≤ -1+i) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (hypa1:0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy) (hypb6:0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc7:0≤ -yr+uu) (hypcutoN2dA0:o-2*d≤ 0∨1≤ o-2*d)
 (hypcutxrNrEA2:xr-rE≤ 4∨8≤ xr-rE) (hypd0:0≤ z) (hypd4:0≤ -xr+yr∨0≤ yr)
 (hypg1:0≤ -a+z∨0≤ -2+a-z) (hypg4:0≤ -4-4*R∨0≤ 4*R) (hypg5:0≤ -2*d+o)
 (hypg7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (hypj:0≤ b) (hypj3:0≤ rE)
 (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (hypk7:0≤ 1-d∨0≤ -2+d) (hyplift18cut2:xr-zz-rE+rZ≤ 0∨4≤ xr-zz-rE+rZ)
 (hyplift1cut0:0≤ rU-rZ+rA) (hyplift1cut1:rU-rZ+rA≤ 0) (hypm1:0≤ 3-d∨0≤ -4+d)
 (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hypp1:0≤ 5-d∨0≤ -6+d)
 (hyprUfrom:0≤rU) (hyprZend:rZ≤2) (hyprZsplit:2≤rZ)
 (hypt:0≤ yy) (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1) (hypuA:rU≤0)
 (hypuB:rE≤0) (hypuC:rZ≤0∨xr≤zz) (hypv0:0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz)
 (hypw8:0≤ l-2*a-o-2*g) (hypx:0≤ -i+e):False:=by
 rcases hypuC with hypuC|hypuC;{linarith only[hyprZsplit,hypuC]};{rcases hyplift18cut2 with hyplift18cut2|hyplift18cut2;{rcases hypg4 with hypg4|hypg4;{rcases hypb2 with hypb2|hypb2;{linarith only[hypb2,hyplift1cut0,hypn,hyprZsplit,hypt,hypuA]};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypC,hypa1,hypb1,hypc0,hypc1,hypc4,hypg4,hyplift18cut2,hyplift1cut0,hypn,hyprZsplit,hypuA,hypuB,hypw8,hypx]};{rcases hypk7 with hypk7|hypk7;{linarith only[hypB,hypC,hypa1,hypb1,hypb2,hypc0,hypc1,hypc2,hypc4,hypg4,hypk7,hyplift18cut2,hypp,hyprZsplit,hypuB,hypw8,hypx]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypC,hypa1,hypb1,hypc0,hypc1,hypc4,hypd4,hypg4,hyplift18cut2,hyplift1cut0,hypn,hyprZsplit,hypuA,hypuB,hypw8,hypx]};{exact blockHaUFlat63_7_aux0 hypB hypC hypE hypF hypF0 hypG hypI hypL hypM hypV hypW hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb1 hypb2 hypb6 hypc0 hypc1 hypc2 hypc4 hypc7 hypcutxrNrEA2 hypd0 hypd4 hypg1 hypg4 hypg5 hypg7 hypj hypj3 hypj5 hypk7 hyplift18cut2 hyplift1cut0 hyplift1cut1 hypm1 hypn hypp hyprUfrom hyprZend hyprZsplit hypt hyptargetBad hypuA hypuB hypuC hypv0 hypw8 hypx}}}}};{exact blockHaUFlat63_7_aux1 hypB hypC hypF0 hypI hypL hypM hypP hypV hypW hypXh hypa1 hypa2 hypa5 hypa6 hypb1 hypb6 hypc0 hypc4 hypc7 hypcutoN2dA0 hypcutxrNrEA2 hypd0 hypd4 hypg4 hypg5 hypj hypj3 hypj5 hypk7 hyplift18cut2 hyplift1cut0 hyplift1cut1 hypn hypp hypp1 hyprUfrom hyprZend hyprZsplit hypt hyptargetBad hypuA hypuB hypw8 hypx}};{linarith only[hypj3,hyplift18cut2,hyprZend,hypuC]}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
