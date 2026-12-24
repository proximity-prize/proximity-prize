import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_42 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rF W rZ rU:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypBOOST:m+1≤k+2*i)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b)
 (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc5:0≤ l-2*s+o) (hypd0:0≤ z)
 (hypf1:0≤ -4-yr+rF) (hypf4:0≤ xr-yr∨0≤ xr) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hypg8:0≤ 2-rF) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hyprUend:rU≤2) (hyprZend:rZ≤2)
 (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypu:0≤ -R+T∨0≤ -4+R-T)
 (hypuA:0≤rU+2*W) (hypuB:zz-rZ≤2*W+uu) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypn with hypn|hypn;{rcases hypy with hypy|hypy;{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypE,hypF,hypF0,hypG,hypI,hypS,hypa1,hypa2,hypb0,hypb1,hypc5,hypf1,hypg0,hypg8,hyph,hypn,hypp,hyprZend,hyptargetBad,hypuB,hypx,hypy]};{rcases hypA with hypA|hypA;{linarith only[hypA,hypB,hypBOOST,hypE,hypF,hypF0,hypI,hypS,hypV,hypa1,hypa2,hypb0,hypb1,hypc5,hypf1,hypg8,hyph,hypn,hypp,hyprZend,hyptargetBad,hypuB,hypx,hypy]};{linarith only[hypA,hypa1,hypc2,hypf1,hypg8]}}};{linarith only[hypB,hypE,hypF,hypF0,hypI,hypS,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypg0,hypg8,hyph,hypn,hypp,hyprUend,hyptargetBad,hypuA,hypx,hypy]}};{rcases hypA with hypA|hypA;{rcases hypu with hypu|hypu;{rcases hypf4 with hypf4|hypf4;{rcases hypy with hypy|hypy;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx,hypy]};{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]}};{rcases hypy with hypy|hypy;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx,hypy]};{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]}}};{rcases hypa1 with hypa1|hypa1;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypF,hypF0,hypI,hypL,hypM,hypV,hypa1,hypa2,hypa5,hypb1,hypc2,hypc5,hypd0,hypf4,hypg0,hypn,hypp,hyprZend,hypt,hyptargetBad,hypu,hypuB,hypx]};{linarith only[hypB,hypF,hypF0,hypI,hypL,hypM,hypV,hypa1,hypa2,hypa5,hypb1,hypc2,hypc5,hypd0,hypf1,hypf4,hypg0,hypg8,hypn,hypp,hyprZend,hypt,hyptargetBad,hypu,hypuB,hypx]}};{linarith only[hypA,hypB,hypBOOST,hypF,hypF0,hypI,hypV,hypa1,hypa2,hypa5,hypb0,hypb1,hypc2,hypc5,hypf1,hypg8,hypn,hypp,hyprZend,hypt,hyptargetBad,hypu,hypuB,hypx]}}};{rcases hypa1 with hypa1|hypa1;{rcases hypf4 with hypf4|hypf4;{rcases hypy with hypy|hypy;{rcases hypu with hypu|hypu;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx,hypy]};{linarith only[hypB,hypF,hypF0,hypI,hypL,hypM,hypV,hypa1,hypa2,hypa5,hypb1,hypc2,hypc5,hypd0,hypf4,hypg0,hypn,hypp,hyprZend,hypt,hyptargetBad,hypu,hypuB,hypx]}};{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypB,hypE,hypF0,hypI,hypM,hypV,hypa1,hypa2,hypb1,hypc2,hypc5,hypd0,hypf1,hypf4,hypg8,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx]}};{linarith only[hypA,hypa1,hypc2,hypf1,hypg8]}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
