import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_13 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rF W rU:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypBOOST:b≤0)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypL:0≤ k+3*i+T)
 (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypa1:0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypb0:0≤ 1-z) (hypb2:0≤ -g∨0≤ -yy)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc5:0≤ l-2*s+o) (hypcutxrPuuP4RNrBA1:xr+uu+4*R-rB≤ -4)
 (hypd3:0≤ i) (hypg5:0≤ -2*d+o) (hypg8:0≤ 2-rF)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph6:0≤ k-2*z) (hyph9:0≤ 2-rB)
 (hyplift17cut2:yr-uu-rF+rU≤ 0) (hypn:0≤ -4+yy-g+rA) (hypp:0≤ 1+2*d-o)
 (hyprUfrom:0≤rU) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypu:0≤ -4+R-T)
 (hypuA:0≤rU+2*W) (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypb2 with hypb2|hypb2;{rcases hypy with hypy|hypy;{rcases hypW with hypW|hypW;{rcases hypA with hypA|hypA;{linarith only[hypA,hypB,hypBOOST,hypE,hypL,hypQ,hypS,hypV,hypW,hypa1,hypb0,hypc0,hypc5,hypcutxrPuuP4RNrBA1,hypg8,hyph,hyph6,hyph9,hyplift17cut2,hypn,hypp,hyptargetBad,hypu,hypuA,hypy]};{linarith only[hypA,hypB,hypBOOST,hypL,hypQ,hypS,hypV,hypW,hypa1,hypa2,hypb0,hypb2,hypc5,hypd3,hypg5,hypg8,hyph,hyplift17cut2,hypn,hyptargetBad,hypu,hypuA,hypy]}};{rcases hypA with hypA|hypA;{linarith only[hypA,hypB,hypBOOST,hypE,hypL,hypQ,hypS,hypV,hypW,hypa1,hypb0,hypc0,hypc5,hypcutxrPuuP4RNrBA1,hypg8,hyph,hyph6,hyph9,hyplift17cut2,hypn,hypp,hyptargetBad,hypu,hypuA,hypx,hypy]};{linarith only[hypA,hypB,hypBOOST,hypL,hypQ,hypS,hypV,hypW,hypa1,hypb0,hypb2,hypc0,hypc5,hypcutxrPuuP4RNrBA1,hypg5,hypg8,hyph,hyph6,hyph9,hyplift17cut2,hypn,hyptargetBad,hypu,hypuA,hypx,hypy]}}};{linarith only[hypF,hypS,hypa5,hypg8,hyplift17cut2,hypn,hyprUfrom,hypu,hypy]}};{linarith only[hypE,hypS,hypb2,hypn]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
