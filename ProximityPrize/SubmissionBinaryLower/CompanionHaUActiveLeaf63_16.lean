import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_16 {k l s a d o z i b yy R H T v g e yr uu zz rA W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:b≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypa1:0≤ -l+2*i) (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu)
 (hypb1:0≤ 1-e) (hypc5:0≤ l-2*s+o) (hypd0:0≤ z)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypk7:0≤ 1-d∨0≤ -2+d)
 (hyplift28cut1:0≤ R-T+uu-rU) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o)
 (hyprUend:rU≤2) (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hypu:0≤ -4+R-T) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypy with hypy|hypy;{rcases hypn with hypn|hypn;{rcases hypk7 with hypk7|hypk7;{linarith only[hypB,hypBOOST,hypI,hypL,hypS,hypV,hypa1,hypa5,hypb1,hypc5,hypd0,hypk7,hyplift28cut1,hypn,hypp,hyptargetBad,hypu,hypuA,hypx]};{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypS,hypV,hypa1,hypc5,hyph,hypk7,hypn,hypp,hyprUend,hyptargetBad,hypu,hypuA,hypy]}};{rcases hypk7 with hypk7|hypk7;{rcases hypf with hypf|hypf|hypf;{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypa1,hypc5,hypd0,hypf,hyph,hypk7,hyplift28cut1,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypa1,hypb1,hypc5,hypd0,hypf,hyph,hypk7,hyplift28cut1,hypn,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypI,hypL,hypQ,hypV,hypa1,hypa2,hypb1,hypc5,hypd0,hypf,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypI,hypL,hypQ,hypV,hypa1,hypc5,hyph,hypk7,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypy]}}};{linarith only[hypB,hypBOOST,hypE,hypF,hypI,hypL,hypS,hypV,hypa1,hypa2,hypb1,hypc5,hypd0,hyph,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx,hypy]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
