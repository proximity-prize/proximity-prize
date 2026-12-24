import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockEa63_5_aux0 {k l s a d o z i b R H T v w g e m π₀ xr yr rA rD:ℤ}
 (hypB1:b≤ i) (hypC:0≤ -yr) (hypD:0≤ k+3*i+T)
 (hypE:0≤ k+2*i-m) (hypK:0≤ -2*d+o) (hypM:0≤ -i+e)
 (hypU:0≤ 2-rD) (hypa4:0≤ k-2*a-4*R+4*H-2*xr) (hypa7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypa8:0≤ -k+2*a+4*R-4*H+2*xr) (hypb1:0≤ 1-e) (hypb6:0≤ g)
 (hypb7:0≤ 1+2*d+i) (hypb9:0≤ 1+4*T+π₀) (hypboostB:b≤0∨m≤0∨m+1≤k+2*i)
 (hypc4:0≤ 2-rA) (hypc5:0≤ -1-d∨0≤ d) (hypd5:0≤ -l+2*i)
 (hypd8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypf:0≤ -l+2*s-o) (hypf9:0≤ -R+T+rA)
 (hypg0:0≤ z) (hypg3:0≤ -xr-rD∨0≤ -4+xr+rD) (hyph:0≤ a-z)
 (hyph6:0≤ -R-T+2*v+rA) (hypj:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v) (hypj3:0≤ -4-k-2*z∨0≤ k+2*z)
 (hypn:0≤ H) (hypn4:0≤ -k-2*i∨0≤ -2+k+2*i) (hypp:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypq:0≤ -a-2*d+3*o+i) (hypr:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hyprDLo:0≤rD)
 (hypt:0≤ k-2*a-4*R+4*H) (hyptargetBad:4*k-l-4*d+3*o+3*z+12*i-3*b-2*R+12*H+4*v+4*w≤ -1) (hypu:0≤ 2*w+yr+rD)
 (hypv9:0≤ 1+4*R-e+π₀):False:=by
 rcases hypc5 with hypc5|hypc5;{rcases hypr with hypr|hypr|hypr;{linarith only[hypM,hypb7,hypc5,hypr]};{linarith only[hypM,hypb1,hypc5,hypg0,hyph,hypq,hypr]};{rcases hypj3 with hypj3|hypj3;{linarith only[hypB1,hypC,hypM,hypU,hypa7,hypb1,hypc5,hypd5,hypf,hypg0,hyph,hypj,hypj3,hypp,hypq,hypr,hypt,hyptargetBad,hypu]};{rcases hypg3 with hypg3|hypg3;{rcases hypn4 with hypn4|hypn4;{linarith only[hypB1,hypC,hypa7,hypa8,hypc5,hypd5,hypf,hypg3,hyph,hypj,hypj3,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{linarith only[hypB1,hypC,hypa7,hypa8,hypc4,hypc5,hypd5,hypf9,hypg3,hyph6,hypj3,hypn,hypn4,hypp,hypq,hyprDLo,hypt,hyptargetBad,hypu]}};{linarith only[hypB1,hypC,hypM,hypU,hypa4,hypa7,hypb1,hypc4,hypd5,hypf9,hypg0,hypg3,hyph,hyph6,hypj3,hypn,hypq,hypr,hyptargetBad,hypu]}}}};{rcases hypd8 with hypd8|hypd8;{rcases hypj3 with hypj3|hypj3;{linarith only[hypB1,hypC,hypD,hypE,hypK,hypM,hypU,hypb1,hypc4,hypc5,hypd5,hypd8,hypg0,hyph,hyph6,hypj3,hypt,hyptargetBad,hypu,hypv9]};{rcases hypg3 with hypg3|hypg3;{rcases hypn4 with hypn4|hypn4;{linarith only[hypB1,hypC,hypK,hypa7,hypa8,hypc5,hypd5,hypf,hypg3,hyph,hypj,hypj3,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{rcases hypboostB with hypboostB|hypboostB|hypboostB;{linarith only[hypC,hypE,hypK,hypa7,hypa8,hypb9,hypboostB,hypc4,hypd5,hypd8,hypg0,hypg3,hyph6,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{linarith only[hypB1,hypC,hypK,hypa7,hypa8,hypb9,hypboostB,hypc4,hypd5,hypd8,hypg3,hyph6,hypj3,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{linarith only[hypB1,hypC,hypK,hypa7,hypa8,hypb9,hypboostB,hypc4,hypd5,hypd8,hypg3,hyph6,hypj3,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]}}};{linarith only[hypB1,hypC,hypE,hypK,hypM,hypU,hypa4,hypa7,hypb1,hypb6,hypb9,hypc4,hypc5,hypd5,hypd8,hypg0,hypg3,hyph6,hypq,hyptargetBad,hypu]}}};{rcases hypj3 with hypj3|hypj3;{linarith only[hypB1,hypC,hypE,hypK,hypM,hypU,hypb1,hypc5,hypd5,hypd8,hypf,hypg0,hyph,hypj,hypj3,hypt,hyptargetBad,hypu,hypv9]};{rcases hypg3 with hypg3|hypg3;{rcases hypn4 with hypn4|hypn4;{linarith only[hypB1,hypC,hypK,hypa7,hypa8,hypc5,hypd5,hypf,hypg3,hyph,hypj,hypj3,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{rcases hypr with hypr|hypr|hypr;{linarith only[hypB1,hypC,hypD,hypK,hypM,hypa8,hypc4,hypd5,hypf,hypg0,hypg3,hyph,hyph6,hypj,hypn,hypq,hypr,hypt,hyptargetBad,hypu]};{rcases hypboostB with hypboostB|hypboostB|hypboostB;{linarith only[hypD,hypK,hypa8,hypboostB,hypc4,hypg0,hypg3,hyph6,hypn,hypn4,hypp,hypr,hyptargetBad,hypu]};{linarith only[hypB1,hypK,hypM,hypa8,hypb9,hypboostB,hypc4,hypd8,hypg0,hypg3,hyph6,hypj3,hypn,hypn4,hypp,hypr,hyptargetBad,hypu]};{linarith only[hypB1,hypK,hypM,hypa8,hypb1,hypb9,hypboostB,hypc4,hypd8,hypg0,hypg3,hyph6,hypn,hypn4,hypp,hypr,hyptargetBad,hypu]}};{linarith only[hypB1,hypC,hypD,hypM,hypa7,hypa8,hypb1,hypc4,hypc5,hypd5,hypg0,hypg3,hyph6,hypn,hypr,hypt,hyptargetBad,hypu]}}};{rcases hypn4 with hypn4|hypn4;{linarith only[hypB1,hypC,hypD,hypK,hypM,hypU,hypa4,hypa7,hypb1,hypb6,hypc4,hypc5,hypd5,hypg0,hypg3,hyph6,hypn4,hyptargetBad,hypu]};{rcases hypboostB with hypboostB|hypboostB|hypboostB;{linarith only[hypC,hypD,hypK,hypU,hypa4,hypa7,hypb6,hypboostB,hypc4,hypc5,hypd5,hypg0,hypg3,hyph6,hypn,hyptargetBad,hypu]};{linarith only[hypB1,hypC,hypK,hypM,hypU,hypa4,hypa7,hypb1,hypb6,hypb9,hypboostB,hypc4,hypc5,hypd5,hypd8,hypg0,hypg3,hyph6,hypn4,hyptargetBad,hypu]};{linarith only[hypB1,hypC,hypK,hypM,hypU,hypa4,hypa7,hypb1,hypb6,hypb9,hypboostB,hypc4,hypc5,hypd5,hypd8,hypf9,hypg0,hypg3,hyph6,hypq,hyptargetBad,hypu]}}}}}}

theorem blockEa63_5 {k l s a d o z i b R H T v w g e m π₀ xr yr rA rD:ℤ}
 (hypB1:b≤ i) (hypC:0≤ -yr) (hypD:0≤ k+3*i+T)
 (hypE:0≤ k+2*i-m) (hypK:0≤ -2*d+o) (hypM:0≤ -i+e)
 (hypU:0≤ 2-rD) (hypa4:0≤ k-2*a-4*R+4*H-2*xr) (hypa7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypa8:0≤ -k+2*a+4*R-4*H+2*xr) (hypb1:0≤ 1-e) (hypb6:0≤ g)
 (hypb7:0≤ 1+2*d+i) (hypb9:0≤ 1+4*T+π₀) (hypboostB:b≤0∨m≤0∨m+1≤k+2*i)
 (hypc4:0≤ 2-rA) (hypc5:0≤ -1-d∨0≤ d) (hypd5:0≤ -l+2*i)
 (hypd8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypf:0≤ -l+2*s-o) (hypf9:0≤ -R+T+rA∨0≤ -4+R-T-rA)
 (hypg0:0≤ z) (hypg3:0≤ -xr-rD∨0≤ -4+xr+rD) (hyph:0≤ a-z)
 (hyph6:0≤ -R-T+2*v+rA) (hypj:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v) (hypj3:0≤ -4-k-2*z∨0≤ k+2*z)
 (hypn:0≤ H) (hypn4:0≤ -k-2*i∨0≤ -2+k+2*i) (hypp:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypq:0≤ -a-2*d+3*o+i) (hypr:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hyprDLo:0≤rD)
 (hypt:0≤ k-2*a-4*R+4*H) (hyptargetBad:4*k-l-4*d+3*o+3*z+12*i-3*b-2*R+12*H+4*v+4*w≤ -1) (hypu:0≤ 2*w+yr+rD)
 (hypv9:0≤ 1+4*R-e+π₀):False:=by
 rcases hypf9 with hypf9|hypf9;{exact blockEa63_5_aux0 hypB1 hypC hypD hypE hypK hypM hypU hypa4 hypa7 hypa8 hypb1 hypb6 hypb7 hypb9 hypboostB hypc4 hypc5 hypd5 hypd8 hypf hypf9 hypg0 hypg3 hyph hyph6 hypj hypj3 hypn hypn4 hypp hypq hypr hyprDLo hypt hyptargetBad hypu hypv9};{rcases hypg3 with hypg3|hypg3;{linarith only[hypB1,hypC,hypD,hypK,hypM,hypa8,hypb1,hypc4,hypd5,hypf9,hypg0,hypg3,hyph,hyph6,hypn,hypq,hypt,hyptargetBad,hypu]};{rcases hypr with hypr|hypr|hypr;{linarith only[hypB1,hypC,hypD,hypK,hypM,hypU,hypb7,hypc4,hypd5,hypf9,hypg0,hyph,hyph6,hypn,hypr,hypt,hyptargetBad,hypu]};{linarith only[hypB1,hypC,hypD,hypK,hypM,hypU,hypb1,hypd5,hypf9,hypg0,hyph,hyph6,hypn,hypp,hypq,hypr,hyptargetBad,hypu]};{linarith only[hypB1,hypC,hypD,hypM,hypU,hypa4,hypb1,hypc4,hypd5,hypf9,hypg0,hypg3,hyph,hyph6,hypn,hypq,hypr,hyptargetBad,hypu]}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
