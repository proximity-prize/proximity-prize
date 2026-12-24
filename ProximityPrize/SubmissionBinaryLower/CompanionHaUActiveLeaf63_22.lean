import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_22 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rF W rZ rU:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypBOOST:b≤0)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa3:0≤ 2-rE) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ l-2*s+o) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hypg5:0≤ -2*d+o) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypk3:0≤ rF)
 (hyplift17cut2:4≤ yr-uu-rF+rU) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o)
 (hyprUend:rU≤2) (hyprZend:rZ≤2) (hypt:0≤ yy)
 (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hyptu1:yr≤zz) (hypuA:0≤rU+2*W)
 (hypuB:xr-rE≤2*W+uu∨zz-rZ≤2*W+uu) (hypx:0≤ -i+e):False:=by
 rcases hypn with hypn|hypn;{rcases hypA with hypA|hypA;{rcases hypuB with hypuB|hypuB;{linarith only[hypA,hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypS,hypV,hypa3,hypb0,hypc0,hypc4,hypc5,hypd3,hypf6,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hyptargetBad,hyptu1,hypuA,hypuB]};{linarith only[hypA,hypB,hypBOOST,hypE,hypF,hypI,hypL,hypQ,hypS,hypV,hypa2,hypb0,hypc5,hypd3,hypf6,hypg0,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hyprZend,hyptargetBad,hypuB]}};{rcases hypuB with hypuB|hypuB;{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypS,hypV,hypa3,hypb0,hypc0,hypc1,hypc5,hypd3,hypf6,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hyptargetBad,hypuA,hypuB]};{linarith only[hypA,hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypS,hypV,hypa3,hypb0,hypc0,hypc1,hypc5,hypd3,hypf6,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hyptargetBad,hypuA,hypuB]}};{linarith only[hypA,hypB,hypBOOST,hypE,hypF,hypI,hypL,hypQ,hypS,hypV,hypa2,hypb0,hypc5,hypd3,hypf6,hypg0,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hyprZend,hyptargetBad,hypuB]}}};{rcases hypb6 with hypb6|hypb6;{rcases hypuB with hypuB|hypuB;{linarith only[hypB,hypBOOST,hypE,hypG,hypI,hypL,hypQ,hypV,hypa3,hypb1,hypb6,hypc0,hypc4,hypc5,hypd0,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hypt,hyptargetBad,hyptu1,hypuB,hypx]};{rcases hypA with hypA|hypA;{linarith only[hypA,hypB,hypBOOST,hypE,hypF,hypI,hypL,hypQ,hypV,hypa2,hypb1,hypb6,hypc5,hypf6,hypg0,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hyprZend,hypt,hyptargetBad,hypuB,hypx]};{linarith only[hypA,hypB,hypBOOST,hypF,hypG,hypI,hypL,hypQ,hypS,hypV,hypa2,hypb1,hypb6,hypc5,hypf6,hyph,hypk3,hyplift17cut2,hypp,hyprUend,hyprZend,hypt,hyptargetBad,hypuB,hypx]}}};{rcases hypA with hypA|hypA;{rcases hypuB with hypuB|hypuB;{linarith only[hypA,hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypV,hypa3,hypb0,hypb6,hypc0,hypc5,hypd3,hypf6,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypuB]};{linarith only[hypA,hypB,hypBOOST,hypE,hypF,hypI,hypL,hypQ,hypV,hypb0,hypb6,hypc5,hypd3,hypf6,hypg0,hypg5,hyph,hypk3,hyplift17cut2,hypn,hyprUend,hyprZend,hypt,hyptargetBad,hypuB]}};{rcases hypuB with hypuB|hypuB;{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypV,hypa3,hypb0,hypc0,hypc1,hypc5,hypd3,hypf6,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypuB]};{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypV,hypa3,hypb0,hypb6,hypc0,hypc1,hypc5,hypd3,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuB]}};{linarith only[hypA,hypB,hypBOOST,hypF,hypG,hypI,hypL,hypQ,hypS,hypV,hypb0,hypc5,hypd3,hypf6,hyph,hypk3,hyplift17cut2,hypp,hyprUend,hyprZend,hypt,hyptargetBad,hypuB]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
