import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockEa63_13_aux0 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rD:ℤ}
 (hypB:0≤ a-o-yy+R-g+zz) (hypB1:b≤ i) (hypD:0≤ k+3*i+T)
 (hypE:0≤ k+2*i-m) (hypK:0≤ -2*d+o) (hypL:0≤ a-o+2*R-T-2*g+uu)
 (hypM:0≤ -i+e) (hypU:0≤ 2-rD) (hypa8:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypa9:0≤ -a+o-2*R+T+2*g-uu) (hypb1:0≤ 1-e) (hypb6:0≤ g)
 (hypb9:0≤ 1+4*T+π₀) (hypboostB:b≤0∨m≤0∨m+1≤k+2*i) (hypc4:0≤ 2-rA)
 (hypc5:0≤ -1-d∨0≤ d) (hypd5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypd8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (hype5:0≤ i) (hypf:0≤ -l+2*s-o) (hypf6:0≤ -R+T-rA∨0≤ -4+R-T+rA)
 (hypf9:0≤ -R+T+rA∨0≤ -4+R-T-rA) (hypg0:0≤ z) (hypg3:0≤ -xr-rD)
 (hyph:0≤ a-z) (hyph4:0≤ k-2*z-2*zz) (hyph6:0≤ -R-T+2*v+rA)
 (hypj:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v) (hypj3:0≤ -4-k-2*z∨0≤ k+2*z) (hypn:0≤ H)
 (hypn4:0≤ -k-2*i∨0≤ -2+k+2*i) (hypp:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypp4:0≤ -2-uu+zz∨0≤ uu-zz)
 (hypq:0≤ -a-2*d+3*o+i) (hypr:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hyprDLo:0≤rD)
 (hypt:0≤ k+l-o+4*H-2*g) (hyptargetBad:4*k-l-4*d+3*o+3*z+12*i-3*b-2*R+12*H+4*v+4*w≤ -1) (hypu:0≤ 2*w+yr+rD)
 (hypy:0≤ yy):False:=by
 rcases hypd5 with hypd5|hypd5;{rcases hypj3 with hypj3|hypj3;{linarith only[hypB,hypB1,hypM,hypU,hypb1,hypb6,hypd5,hypf,hypg0,hyph,hyph4,hypj,hypj3,hypn,hypp,hypq,hypt,hyptargetBad,hypu,hypy]};{rcases hypf6 with hypf6|hypf6;{linarith only[hypB1,hypK,hypa8,hypb6,hypd5,hypf,hypf6,hypg3,hyph,hyph6,hypj,hypj3,hypn,hypp,hypq,hypt,hyptargetBad,hypu]};{rcases hypn4 with hypn4|hypn4;{linarith only[hypB1,hypD,hypK,hypU,hypc4,hypd5,hypf,hypf6,hyph,hypj,hypj3,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{rcases hypboostB with hypboostB|hypboostB|hypboostB;{linarith only[hypD,hypK,hypM,hypa8,hypb1,hypboostB,hypc4,hypd5,hypg0,hypg3,hyph,hyph6,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{rcases hypd8 with hypd8|hypd8;{linarith only[hypB1,hypK,hypM,hypa8,hypb1,hypb9,hypboostB,hypc4,hypd5,hypd8,hypg0,hypg3,hyph6,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{linarith only[hypB1,hypK,hypM,hypa8,hypb1,hypb9,hypboostB,hypc4,hypd5,hypd8,hypg0,hypg3,hyph,hyph6,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]}};{rcases hypd8 with hypd8|hypd8;{linarith only[hypB1,hypK,hypM,hypa8,hypb1,hypb9,hypboostB,hypc4,hypd5,hypd8,hypg0,hypg3,hyph6,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{rcases hypc5 with hypc5|hypc5;{linarith only[hypB1,hypM,hypa8,hypb1,hypb9,hypboostB,hypc4,hypc5,hypd5,hypd8,hypg0,hypg3,hyph,hyph6,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{rcases hypr with hypr|hypr|hypr;{linarith only[hypB1,hypK,hypM,hypU,hypa8,hypb9,hypboostB,hypc4,hypc5,hypd5,hypd8,hypf6,hypg0,hypg3,hyph,hyph6,hypn,hypp,hypr,hypt,hyptargetBad,hypu]};{linarith only[hypB1,hypK,hypM,hypa8,hypb1,hypb9,hypboostB,hypc4,hypd8,hypg0,hypg3,hyph6,hypn,hypn4,hypp,hypr,hyptargetBad,hypu]};{linarith only[hypB1,hypM,hypa8,hypb1,hypb9,hypboostB,hypc4,hypc5,hypd5,hypd8,hypg0,hypg3,hyph6,hypn,hypp,hypr,hypt,hyptargetBad,hypu]}}}}}}}};{rcases hypj3 with hypj3|hypj3;{linarith only[hypB1,hypE,hypM,hypU,hypa8,hypb1,hypb6,hypd5,hypf,hypg0,hypg3,hyph,hypj,hypj3,hypn,hypp,hypq,hypt,hyptargetBad,hypu]};{rcases hypf6 with hypf6|hypf6;{linarith only[hypB1,hypE,hypK,hypa8,hypb6,hypd5,hypf6,hypg3,hyph,hyph6,hypj3,hypn,hypp,hypq,hyprDLo,hypt,hyptargetBad,hypu]};{rcases hypp4 with hypp4|hypp4;{rcases hypn4 with hypn4|hypn4;{linarith only[hypB1,hypD,hypE,hypK,hypU,hypc4,hypd5,hypf,hypf6,hyph,hypj,hypj3,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{rcases hypd8 with hypd8|hypd8;{rcases hypboostB with hypboostB|hypboostB|hypboostB;{linarith only[hypE,hypK,hypa8,hypb9,hypboostB,hypc4,hypd5,hypd8,hypg0,hypg3,hyph6,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{linarith only[hypB1,hypK,hypa8,hypb9,hypboostB,hypc4,hypd5,hypd8,hypg3,hyph6,hypj3,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{linarith only[hypB1,hypK,hypa8,hypb9,hypboostB,hypc4,hypd5,hypd8,hypg3,hyph6,hypj3,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]}};{rcases hypboostB with hypboostB|hypboostB|hypboostB;{rcases hypf9 with hypf9|hypf9;{linarith only[hypD,hypK,hypL,hypU,hypa8,hypboostB,hypc4,hype5,hypf9,hypg0,hypg3,hyph4,hyph6,hypn,hypn4,hypp,hypp4,hypq,hyptargetBad,hypu]};{linarith only[hypD,hypE,hypK,hypM,hypU,hypa8,hypb1,hypboostB,hypc4,hypd5,hypf9,hypg0,hypg3,hyph,hyph6,hypn,hypp,hypq,hypt,hyptargetBad,hypu]}};{linarith only[hypB1,hypK,hypM,hypU,hypb1,hypb9,hypboostB,hypc4,hypd5,hypd8,hypf6,hypg0,hyph,hyph6,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu]};{rcases hypf9 with hypf9|hypf9;{linarith only[hypB1,hypK,hypL,hypM,hypa8,hypb6,hypb9,hypboostB,hypc4,hypd5,hypd8,hypf9,hypg0,hypg3,hyph,hyph4,hyph6,hypj3,hypn,hypn4,hypp,hypp4,hypq,hypt,hyptargetBad,hypu]};{linarith only[hypB1,hypK,hypM,hypU,hypa8,hypb1,hypb9,hypboostB,hypc4,hypd5,hypd8,hypf9,hypg0,hypg3,hyph,hyph6,hypn,hypp,hypq,hypt,hyptargetBad,hypu]}}}}};{linarith only[hypB,hypB1,hypE,hypa8,hypa9,hypc4,hypd5,hype5,hypf6,hypg0,hypg3,hyph4,hyph6,hypj3,hypn,hypp,hypp4,hypq,hypt,hyptargetBad,hypu,hypy]}}}}

private theorem blockEa63_13_aux1 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rD rE:ℤ}
 (hypB:0≤ a-o-yy+R-g+zz) (hypB1:b≤ i) (hypD:0≤ k+3*i+T)
 (hypE:0≤ k+2*i-m) (hypK:0≤ -2*d+o) (hypL:0≤ a-o+2*R-T-2*g+uu)
 (hypM:0≤ -i+e) (hypa8:0≤ -k+2*a+4*R-4*H+2*xr) (hypa9:0≤ -a+o-2*R+T+2*g-uu)
 (hypb1:0≤ 1-e) (hypb6:0≤ g) (hypb7:0≤ 1+2*d+i)
 (hypb9:0≤ 1+4*T+π₀) (hypboostB:b≤0∨m≤0∨m+1≤k+2*i) (hypc4:0≤ 2-rA)
 (hypc5:0≤ -1-d∨0≤ d) (hypc6:0≤ -yy+g-rE) (hypd5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (hypd8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hype5:0≤ i) (hypf:0≤ -l+2*s-o)
 (hypf6:0≤ -R+T-rA∨0≤ -4+R-T+rA) (hypg0:0≤ z) (hypg3:0≤ -xr-rD)
 (hyph:0≤ a-z) (hyph4:0≤ k-2*z-2*zz) (hyph6:0≤ -R-T+2*v+rA)
 (hypj:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v) (hypj3:0≤ -4-k-2*z∨0≤ k+2*z) (hypn:0≤ H)
 (hypn4:0≤ -k-2*i∨0≤ -2+k+2*i) (hypp:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypp4:0≤ -2-uu+zz∨0≤ uu-zz)
 (hypq:0≤ -a-2*d+3*o+i) (hyprDLo:0≤rD) (hypt:0≤ k+l-o+4*H-2*g)
 (hyptargetBad:4*k-l-4*d+3*o+3*z+12*i-3*b-2*R+12*H+4*v+4*w≤ -1) (hypu:0≤ 2*w+yr-zz+rE) (hypy:0≤ yy):False:=by
 rcases hypp4 with hypp4|hypp4;{rcases hypd8 with hypd8|hypd8;{rcases hypj3 with hypj3|hypj3;{rcases hypd5 with hypd5|hypd5;{linarith only[hypB,hypB1,hypM,hypb1,hypb6,hypc6,hypd5,hypf,hypg0,hyph,hypj,hypj3,hypn,hypp,hypq,hypt,hyptargetBad,hypu,hypy]};{linarith only[hypB,hypB1,hypE,hypM,hypb1,hypb6,hypb7,hypc6,hypd5,hypf,hypg0,hyph,hypj,hypj3,hypp,hypq,hypt,hyptargetBad,hypu,hypy]}};{linarith only[hypB1,hypD,hypE,hypK,hypL,hypb9,hypc4,hypc6,hypd8,hyph,hyph6,hypj3,hypn,hypp,hypp4,hypq,hyptargetBad,hypu,hypy]}};{rcases hypj3 with hypj3|hypj3;{rcases hypd5 with hypd5|hypd5;{linarith only[hypB,hypB1,hypM,hypb1,hypb6,hypc6,hypd5,hypf,hypg0,hyph,hypj,hypj3,hypn,hypp,hypq,hypt,hyptargetBad,hypu,hypy]};{linarith only[hypB,hypB1,hypE,hypM,hypb1,hypb6,hypb7,hypc6,hypd5,hypf,hypg0,hyph,hypj,hypj3,hypp,hypq,hypt,hyptargetBad,hypu,hypy]}};{rcases hypn4 with hypn4|hypn4;{linarith only[hypB1,hypD,hypK,hypL,hypc4,hypc6,hyph,hyph6,hypj3,hypn,hypn4,hypp,hypp4,hypq,hyptargetBad,hypu,hypy]};{rcases hypboostB with hypboostB|hypboostB|hypboostB;{rcases hypc5 with hypc5|hypc5;{linarith only[hypD,hypL,hypM,hypb1,hypboostB,hypc4,hypc5,hypc6,hypg0,hyph,hyph6,hypn,hypp,hypp4,hypq,hyptargetBad,hypu,hypy]};{linarith only[hypD,hypK,hypL,hypboostB,hypc4,hypc5,hypc6,hypg0,hyph6,hypn,hypp,hypp4,hyptargetBad,hypu,hypy]}};{linarith only[hypB1,hypK,hypL,hypM,hypb9,hypboostB,hypc4,hypc6,hypd8,hype5,hyph,hyph6,hypj3,hypn,hypn4,hypp,hypp4,hypq,hyptargetBad,hypu,hypy]};{linarith only[hypB1,hypK,hypL,hypM,hypb1,hypb9,hypboostB,hypc4,hypc6,hypd8,hypg0,hyph,hyph6,hypn,hypp,hypp4,hypq,hyptargetBad,hypu,hypy]}}}}};{rcases hypd5 with hypd5|hypd5;{rcases hypf6 with hypf6|hypf6;{rcases hypj3 with hypj3|hypj3;{linarith only[hypB,hypB1,hypM,hypb1,hypb6,hypc6,hypd5,hypf,hypg0,hyph,hypj,hypj3,hypn,hypp,hypq,hypt,hyptargetBad,hypu,hypy]};{linarith only[hypB,hypB1,hypM,hypa8,hypb1,hypb6,hypb7,hypc6,hypd5,hypf6,hypg3,hyph,hyph6,hypj3,hypn,hypp,hypq,hyprDLo,hypt,hyptargetBad,hypu,hypy]}};{linarith only[hypB,hypB1,hypM,hypa8,hypa9,hypb1,hypb7,hypc4,hypc6,hypd5,hypf6,hypg0,hypg3,hyph4,hyph6,hypn,hypp,hypp4,hypq,hyprDLo,hypt,hyptargetBad,hypu,hypy]}};{rcases hypj3 with hypj3|hypj3;{linarith only[hypB,hypB1,hypE,hypM,hypb1,hypb6,hypb7,hypc6,hypd5,hypf,hypg0,hyph,hypj,hypj3,hypp,hypq,hypt,hyptargetBad,hypu,hypy]};{rcases hypf6 with hypf6|hypf6;{linarith only[hypB,hypB1,hypE,hypK,hypa8,hypb6,hypc6,hypd5,hypf,hypf6,hypg3,hyph6,hypj,hypj3,hypn,hypp,hypq,hyprDLo,hypt,hyptargetBad,hypu,hypy]};{rcases hypn4 with hypn4|hypn4;{linarith only[hypB,hypB1,hypE,hypK,hypc6,hypd5,hypf,hyph,hypj,hypj3,hypn,hypn4,hypp,hypq,hypt,hyptargetBad,hypu,hypy]};{rcases hypboostB with hypboostB|hypboostB|hypboostB;{linarith only[hypB,hypE,hypa8,hypa9,hypb7,hypboostB,hypc4,hypc6,hypd5,hype5,hypf6,hypg0,hypg3,hyph4,hyph6,hypn,hypp,hypp4,hypq,hyprDLo,hypt,hyptargetBad,hypu,hypy]};{linarith only[hypB,hypB1,hypM,hypa8,hypa9,hypb1,hypboostB,hypc4,hypc6,hypd5,hypg0,hypg3,hyph6,hypn,hypn4,hypp,hypp4,hypq,hyprDLo,hypt,hyptargetBad,hypu,hypy]};{linarith only[hypB,hypB1,hypM,hypa8,hypa9,hypb1,hypb7,hypboostB,hypc4,hypc6,hypd5,hypf6,hypg0,hypg3,hyph4,hyph6,hypn,hypp,hypp4,hypq,hyprDLo,hypt,hyptargetBad,hypu,hypy]}}}}}}

theorem blockEa63_13 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rD rE:ℤ}
 (hypB:0≤ a-o-yy+R-g+zz) (hypB1:b≤ i) (hypD:0≤ k+3*i+T)
 (hypE:0≤ k+2*i-m) (hypK:0≤ -2*d+o) (hypL:0≤ a-o+2*R-T-2*g+uu)
 (hypM:0≤ -i+e) (hypU:0≤ 2-rD) (hypa8:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypa9:0≤ -a+o-2*R+T+2*g-uu) (hypb1:0≤ 1-e) (hypb6:0≤ g)
 (hypb7:0≤ 1+2*d+i) (hypb9:0≤ 1+4*T+π₀) (hypboostB:b≤0∨m≤0∨m+1≤k+2*i)
 (hypc4:0≤ 2-rA) (hypc5:0≤ -1-d∨0≤ d) (hypc6:0≤ -yy+g-rE∨0≤ -4+yy-g+rE)
 (hypd5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypd8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hype5:0≤ i)
 (hypf:0≤ -l+2*s-o) (hypf6:0≤ -R+T-rA∨0≤ -4+R-T+rA) (hypf9:0≤ -R+T+rA∨0≤ -4+R-T-rA)
 (hypg0:0≤ z) (hypg3:0≤ -xr-rD) (hyph:0≤ a-z)
 (hyph4:0≤ k-2*z-2*zz) (hyph6:0≤ -R-T+2*v+rA) (hypj:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (hypj3:0≤ -4-k-2*z∨0≤ k+2*z) (hypn:0≤ H) (hypn4:0≤ -k-2*i∨0≤ -2+k+2*i)
 (hypp:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypp4:0≤ -2-uu+zz∨0≤ uu-zz) (hypq:0≤ -a-2*d+3*o+i)
 (hypr:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hyprDLo:0≤rD) (hypt:0≤ k+l-o+4*H-2*g)
 (hyptargetBad:4*k-l-4*d+3*o+3*z+12*i-3*b-2*R+12*H+4*v+4*w≤ -1) (hypu:0≤ 2*w+yr+rD∨0≤ 2*w+yr-zz+rE) (hypx:0≤ 2-rE)
 (hypy:0≤ yy):False:=by
 rcases hypu with hypu|hypu;{exact blockEa63_13_aux0 hypB hypB1 hypD hypE hypK hypL hypM hypU hypa8 hypa9 hypb1 hypb6 hypb9 hypboostB hypc4 hypc5 hypd5 hypd8 hype5 hypf hypf6 hypf9 hypg0 hypg3 hyph hyph4 hyph6 hypj hypj3 hypn hypn4 hypp hypp4 hypq hypr hyprDLo hypt hyptargetBad hypu hypy};{rcases hypc6 with hypc6|hypc6;{exact blockEa63_13_aux1 hypB hypB1 hypD hypE hypK hypL hypM hypa8 hypa9 hypb1 hypb6 hypb7 hypb9 hypboostB hypc4 hypc5 hypc6 hypd5 hypd8 hype5 hypf hypf6 hypg0 hypg3 hyph hyph4 hyph6 hypj hypj3 hypn hypn4 hypp hypp4 hypq hyprDLo hypt hyptargetBad hypu hypy};{rcases hypj3 with hypj3|hypj3;{rcases hypd5 with hypd5|hypd5;{linarith only[hypB,hypB1,hypM,hypb1,hypb6,hypb7,hypc6,hypd5,hypf,hypg0,hyph,hypj,hypj3,hypp,hypq,hypt,hyptargetBad,hypu,hypx]};{linarith only[hypB,hypB1,hypE,hypM,hypb1,hypb6,hypb7,hypc6,hypd5,hypf,hypg0,hyph,hypj,hypj3,hypp,hypq,hypt,hyptargetBad,hypu,hypx]}};{linarith only[hypB,hypB1,hypD,hypb6,hypc4,hypc6,hype5,hypg0,hyph4,hyph6,hypj3,hypn,hypp,hypq,hyptargetBad,hypu,hypx]}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
