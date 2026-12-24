import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_19 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rF W rU:ℤ}
 (hypA:0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypBOOST:b≤0)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ -4-xr+rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb7:0≤ -k+2*z∨0≤ -4+k-2*z) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc5:0≤ l-2*s+o) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf1:0≤ -4-yr+rF∨0≤ yr-rF) (hypf4:0≤ xr-yr∨0≤ xr)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypk3:0≤ rF) (hypk7:0≤ 1-d∨0≤ -2+d)
 (hyplift28cut1:0≤ R-T+uu-rU) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o)
 (hyprUend:rU≤2) (hyprUfrom:0≤rU) (hypt:0≤ yy)
 (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypu:0≤ -R+T∨0≤ -4+R-T) (hypuA:0≤rU+2*W)
 (hypv5:0≤ 4-k+2*a∨0≤ -8+k-2*a) (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz)
 (hypy4:0≤ 4-R+T∨0≤ -8+R-T):False:=by
 rcases hypf4 with hypf4|hypf4;{rcases hypy with hypy|hypy;{rcases hypf1 with hypf1|hypf1;{rcases hypu with hypu|hypu;{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypS,hypV,hypa3,hypa7,hypb0,hypc0,hypc5,hypd3,hyph,hyplift28cut1,hypp,hypt,hyptargetBad,hypu,hypuA,hypy]};{rcases hypa1 with hypa1|hypa1;{rcases hypn with hypn|hypn;{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypS,hypV,hypa1,hypa5,hypb1,hypc2,hypc5,hypd0,hypf4,hyplift28cut1,hypn,hypp,hyprUend,hyptargetBad,hypu,hypuA,hypx]};{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypM,hypV,hypa1,hypa5,hypb1,hypc2,hypc5,hypd0,hypf4,hyplift28cut1,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx]}};{rcases hypb7 with hypb7|hypb7;{rcases hypk7 with hypk7|hypk7;{linarith only[hypA,hypa1,hypa3,hypa7,hypc2,hypf4]};{linarith only[hypA,hypa1,hypa3,hypa7,hypc2,hypf4]}};{rcases hypy4 with hypy4|hypy4;{linarith only[hypB,hypBOOST,hypE,hypI,hypQ,hypS,hypV,hypa3,hypa7,hypb7,hypc0,hypc5,hypd0,hypd3,hyph,hyplift28cut1,hypp,hypt,hyptargetBad,hypuA,hypy,hypy4]};{rcases hypn with hypn|hypn;{linarith only[hypA,hypa1,hypa3,hypa7,hypc2,hypf4]};{rcases hypv5 with hypv5|hypv5;{linarith only[hypA,hypa1,hypa3,hypa7,hypc2,hypf4]};{linarith only[hypA,hypa1,hypa3,hypa7,hypc2,hypf4]}}}}}}};{linarith only[hypa3,hypa7,hypf1,hypf4,hypk3]}};{linarith only[hypB,hypBOOST,hypF,hypG,hypI,hypM,hypa2,hypa3,hypa5,hypa7,hypb0,hypb1,hypc5,hypf4,hyph,hyplift28cut1,hypp,hyprUfrom,hypt,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypa3,hypa7,hypf4]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
