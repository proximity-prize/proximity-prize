import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUFlat63_6 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypI:0≤ a-z) (hypV:0≤ yy+v-g+rA)
 (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (hypa1:0≤ -l-o+2*i-2*g+2*m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb6:0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc7:0≤ -yr+uu) (hypd0:0≤ z) (hypd4:0≤ -xr+yr∨0≤ yr)
 (hype4:0≤ m) (hypg5:0≤ -2*d+o) (hypg7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (hypj:0≤ b) (hyplift1cut0:rU-rZ+rA≤ -4) (hypn:0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hyprUfrom:0≤rU) (hyprZend:rZ≤2)
 (hyprZsplit:2≤rZ) (hypt:0≤ yy) (hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1)
 (hypuC:rZ≤0∨xr≤zz) (hypx:0≤ -i+e):False:=by
 rcases hypuC with hypuC|hypuC;{linarith only[hyprZsplit,hypuC]};{rcases hypXh with hypXh|hypXh|hypXh;{linarith only[hypB,hypI,hypV,hypXh,hypa6,hypb6,hypg5,hypj,hypn,hypt,hyptargetBad]};{linarith only[hypB,hypC,hypE,hypF0,hypI,hypV,hypXh,hypb1,hypc0,hypc4,hypd0,hype4,hypg7,hyplift1cut0,hypp,hyprUfrom,hyprZend,hypt,hyptargetBad,hypuC,hypx]};{rcases hypd4 with hypd4|hypd4;{linarith only[hypB,hypE,hypI,hypV,hypXh,hypa2,hypa5,hypb1,hypc0,hypc7,hypd0,hypd4,hypg7,hypj,hyplift1cut0,hypp,hyprUfrom,hyprZend,hypt,hyptargetBad,hypx]};{rcases hypW with hypW|hypW;{linarith only[hypB,hypC,hypI,hypV,hypW,hypXh,hypa5,hypa6,hypb0,hypb1,hypc0,hypc4,hypc7,hypd4,hype4,hypj,hyplift1cut0,hypp,hyprUfrom,hyprZend,hypt,hyptargetBad,hypuC,hypx]};{linarith only[hypB,hypI,hypV,hypW,hypXh,hypa1,hypa5,hypa6,hypb1,hypc0,hypc2,hypc4,hypc7,hypd0,hypd4,hype4,hypj,hyplift1cut0,hypp,hyprUfrom,hyprZend,hypt,hyptargetBad,hypuC,hypx]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
