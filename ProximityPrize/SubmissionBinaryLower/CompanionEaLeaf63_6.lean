import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockEa63_6 {k l a d o z i b yy R H T v w g e m π₀ xr yr rA rD rE:ℤ}
 (hypB1:b≤ i) (hypC:0≤ -yr) (hypD:0≤ k+3*i+T)
 (hypE:0≤ k+2*i-m) (hypK:0≤ -2*d+o) (hypM:0≤ -i+e)
 (hypU:0≤ 2-rD) (hypa4:0≤ k-2*a-4*R+4*H-2*xr) (hypa7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypa8:0≤ -k+2*a+4*R-4*H+2*xr) (hypb1:0≤ 1-e) (hypb7:0≤ 1+2*d+i)
 (hypb9:0≤ 1+4*T+π₀) (hypboostB:b≤0∨m≤0∨m+1≤k+2*i) (hypc4:0≤ 2-rA)
 (hypd5:0≤ -l-o+2*i-2*g+2*m) (hypd8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypg0:0≤ z)
 (hypg3:0≤ -xr-rD∨0≤ -4+xr+rD) (hyph:0≤ a-z) (hyph2:0≤ rE)
 (hyph3:0≤ -4-9*yy+g-rE) (hyph6:0≤ -R-T+2*v+rA) (hypn:0≤ H)
 (hypq:0≤ -a-2*d+3*o+i) (hypr:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypt:0≤ k-2*a-4*R+4*H)
 (hyptargetBad:4*k-l-4*d+3*o+3*z+12*i-3*b-2*R+12*H+4*v+4*w≤ -1) (hypu:0≤ 2*w+yr+rD) (hypy:0≤ yy):False:=by
 rcases hypd8 with hypd8|hypd8;{linarith only[hypB1,hypC,hypE,hypK,hypM,hypU,hypa7,hypb1,hypb9,hypc4,hypd5,hypd8,hypg0,hyph,hyph2,hyph3,hyph6,hypn,hypq,hypt,hyptargetBad,hypu,hypy]};{rcases hypg3 with hypg3|hypg3;{linarith only[hypB1,hypC,hypD,hypE,hypK,hypM,hypa8,hypb1,hypc4,hypd5,hypg0,hypg3,hyph,hyph2,hyph3,hyph6,hypn,hypq,hypt,hyptargetBad,hypu,hypy]};{rcases hypr with hypr|hypr|hypr;{linarith only[hypB1,hypC,hypD,hypE,hypK,hypM,hypU,hypc4,hypd5,hypg0,hyph,hyph2,hyph3,hyph6,hypn,hypq,hypr,hyptargetBad,hypu,hypy]};{linarith only[hyph2,hyph3,hypr,hypy]};{rcases hypboostB with hypboostB|hypboostB|hypboostB;{linarith only[hypC,hypD,hypE,hypM,hypU,hypb1,hypboostB,hypc4,hypd5,hypg0,hyph,hyph2,hyph3,hyph6,hypn,hypq,hypr,hyptargetBad,hypu,hypy]};{linarith only[hypB1,hypC,hypD,hypE,hypM,hypU,hypa4,hypa7,hypb1,hypboostB,hypc4,hypd5,hypg0,hypg3,hyph,hyph2,hyph3,hyph6,hypn,hypq,hyptargetBad,hypu,hypy]};{linarith only[hypB1,hypC,hypM,hypU,hypb1,hypb7,hypb9,hypboostB,hypc4,hypd5,hypd8,hypg0,hyph2,hyph3,hyph6,hypn,hypr,hyptargetBad,hypu,hypy]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
