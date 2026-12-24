import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockPb63_0 {k l s a d o z i b R H T v g e m π₀ xr yr rA:ℤ}
 (hypB:0≤ l+2*a-o+4*R-2*g+2*yr) (hypI:0≤ -i+e) (hypL:0≤ 1-rA)
 (hypM:0≤ -l+2*s-o) (hypN:0≤ -k+2*a+4*R-4*H+2*xr) (hypQ:0≤ g)
 (hypV:0≤ -2*d+o) (hypX:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypa0:0≤ -H∨0≤ -1+H)
 (hypa2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA) (hypa6:0≤ i) (hypa9:0≤ -R-T+v+rA)
 (hypb0:0≤ m) (hypb7:0≤ 1+4*R-e+π₀) (hypcutRPzPoN2dPrAFrom2A2:R+z+o-2*d+rA≤ 0∨2≤ R+z+o-2*d+rA)
 (hypcutaP2RNzN2rAFrom2A0:a+2*R-z-2*rA≤ -4∨-2≤ a+2*R-z-2*rA) (hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1:k+2*o-4*d+a-z+2*R+4*i-2*rA≤ -2∨0≤ k+2*o-4*d+a-z+2*R+4*i-2*rA) (hypd6:0≤ xr-yr∨0≤ xr)
 (hype4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (hypf1:0≤ k-2*a-4*R+4*H-2*xr) (hyph:0≤ -a-2*d+3*o+i)
 (hyph4:0≤ a-z) (hyph8:0≤ 1-z) (hypp:0≤ -xr∨0≤ -yr)
 (hyptargetBad:k+a-4*d+2*o-z+4*i-2*T+2*v≤ -1) (hypu:0≤ b) (hypw:0≤ H)
 (hypx:0≤ k+2*i-m):False:=by
 rcases hypp with hypp|hypp;{rcases hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1 with hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1|hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1;{rcases hypa0 with hypa0|hypa0;{rcases hypX with hypX|hypX;{rcases hypcutRPzPoN2dPrAFrom2A2 with hypcutRPzPoN2dPrAFrom2A2|hypcutRPzPoN2dPrAFrom2A2;{linarith only[hypI,hypL,hypN,hypV,hypX,hypa6,hypb0,hypb7,hypcutRPzPoN2dPrAFrom2A2,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hypp,hypw,hypx]};{rcases hypd6 with hypd6|hypd6;{linarith only[hypB,hypI,hypL,hypM,hypQ,hypX,hypa0,hypa6,hypb7,hypcutRPzPoN2dPrAFrom2A2,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hypd6,hype4,hypf1,hyph,hyph4,hyph8,hypu,hypx]};{rcases hypcutaP2RNzN2rAFrom2A0 with hypcutaP2RNzN2rAFrom2A0|hypcutaP2RNzN2rAFrom2A0;{linarith only[hypI,hypL,hypX,hypa6,hypb7,hypcutRPzPoN2dPrAFrom2A2,hypcutaP2RNzN2rAFrom2A0,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hyph4,hyph8,hypx]};{linarith only[hypa0,hypa6,hypcutRPzPoN2dPrAFrom2A2,hypcutaP2RNzN2rAFrom2A0,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hypd6,hypf1,hyph4]}}}};{rcases hypcutRPzPoN2dPrAFrom2A2 with hypcutRPzPoN2dPrAFrom2A2|hypcutRPzPoN2dPrAFrom2A2;{linarith only[hypI,hypL,hypN,hypV,hypX,hypa6,hypb0,hypb7,hypcutRPzPoN2dPrAFrom2A2,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hypp,hypw,hypx]};{rcases hypd6 with hypd6|hypd6;{linarith only[hypB,hypI,hypL,hypM,hypQ,hypX,hypa0,hypa6,hypb7,hypcutRPzPoN2dPrAFrom2A2,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hypd6,hype4,hypf1,hyph,hyph4,hyph8,hypu,hypx]};{linarith only[hypI,hypL,hypX,hypa0,hypa6,hypb7,hypcutRPzPoN2dPrAFrom2A2,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hypd6,hypf1,hyph4,hyph8,hypx]}}}};{linarith only[hypL,hypN,hypV,hypa0,hypa6,hypb0,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hyph8,hypp,hypx]}};{linarith only[hypa9,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hyptargetBad]}};{rcases hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1 with hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1|hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1;{rcases hypa2 with hypa2|hypa2;{linarith only[hypB,hypL,hypM,hypQ,hypV,hypa2,hypa6,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hype4,hyph,hyph4,hyph8,hypp,hypu]};{linarith only[hypV,hypa2,hypa6,hypb0,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hyph,hyph8,hypx]}};{linarith only[hypa9,hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1,hyptargetBad]}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
