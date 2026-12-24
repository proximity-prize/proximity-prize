import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockFourActive63_2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA w rU:ℤ}
 (hypA:0≤ l+2*a-o+4*R-2*g+2*yr) (hypC:0≤ k+2*i-m) (hypD:0≤ -i+e)
 (hypE:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (hypI:0≤ -k+2*a+4*R-4*H+2*xr) (hypJ:0≤ -l+2*s-o)
 (hypK:0≤ i-b) (hypN:0≤ -a+o-2*R+T+2*g-uu) (hypP:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypQ:0≤ -xr) (hypS:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypU:0≤ -R+T∨0≤ -4+R-T)
 (hypa0:0≤ k-2*a-4*R+4*H-2*xr) (hypa5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H) (hypb0:0≤ 4-rA)
 (hypb2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g) (hypb3:0≤ -H+e) (hypb4:0≤ -R-T+v+rA)
 (hypb6:0≤ -a-2*d+3*o+i) (hypb7:0≤ 1+4*R-e+π₀) (hypc0:0≤ a-o+2*R-T-2*g+uu)
 (hypc2:0≤ -a+z∨0≤ -2+a-z) (hypd8:0≤ -H∨0≤ -1+H) (hypd9:0≤ -i)
 (hype0:0≤ a) (hype7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr) (hypextra44s1:uu-2*yr-rU≤ -8∨0≤ uu-2*yr-rU)
 (hypf:0≤ yy) (hypf7:0≤ z) (hypg0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (hyph1:0≤ -m∨0≤ -1+m) (hyph6:0≤ -2*l+4*i+3*m) (hyphiU:rU≤4)
 (hypj:0≤ H) (hypl7:0≤ -4-k-2*z+R-T∨0≤ k+2*z-R+T) (hypm3:0≤ yr)
 (hypn4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr) (hypp9:0≤ m) (hypr:0≤ 1+2*d-o)
 (hypt:0≤ 1-z) (hyptargetBad:13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w≤ -1) (hypu:0≤ k+3*i+T)
 (hypul0:-rU≤4*w) (hypw:0≤ i) (hypx:0≤ g)
 (hypy:0≤ a-z):False:=by
 rcases hypd8 with hypd8|hypd8;{rcases hypU with hypU|hypU;{rcases hype7 with hype7|hype7;{linarith only[hypC,hypQ,hypd9,hype7,hypp9,hypt]};{rcases hypg0 with hypg0|hypg0;{rcases hypS with hypS|hypS;{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypC,hypD,hypI,hypK,hypP,hypS,hypb0,hypb4,hypb7,hypc0,hype7,hypextra44s1,hypf7,hypg0,hyphiU,hypj,hypp9,hyptargetBad,hypul0,hypw]};{rcases hypc2 with hypc2|hypc2;{linarith only[hypA,hypC,hypI,hypK,hypN,hypb0,hypb4,hypc2,hypd9,hype0,hype7,hypextra44s1,hypg0,hyph6,hypj,hypp9,hyptargetBad,hypul0,hypw]};{rcases hyph1 with hyph1|hyph1;{rcases hypE with hypE|hypE;{linarith only[hypA,hypD,hypE,hypK,hypN,hypS,hypb0,hypb4,hypb7,hypc2,hypd8,hypd9,hypextra44s1,hypf7,hypg0,hyph1,hyph6,hyptargetBad,hypul0]};{linarith only[hypA,hypD,hypE,hypI,hypK,hypN,hypS,hypb0,hypb4,hypb6,hypb7,hypc2,hypd8,hypd9,hype7,hypextra44s1,hypf7,hypg0,hyph1,hyph6,hypr,hyptargetBad,hypul0,hypx]}};{linarith only[hypA,hypC,hypD,hypI,hypJ,hypK,hypN,hypS,hypa5,hypb0,hypb4,hypb6,hypb7,hypd9,hype7,hypextra44s1,hypg0,hyph1,hypj,hyptargetBad,hypul0]}}}};{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypC,hypD,hypI,hypK,hypP,hypS,hypb0,hypb4,hypb7,hypc0,hype0,hype7,hypextra44s1,hypf7,hypg0,hyphiU,hypj,hyptargetBad,hypul0,hypw]};{rcases hypc2 with hypc2|hypc2;{linarith only[hypA,hypC,hypI,hypK,hypN,hypb0,hypb4,hypc2,hypd9,hype0,hype7,hypextra44s1,hypg0,hyph6,hypj,hypp9,hyptargetBad,hypul0,hypw]};{linarith only[hypA,hypC,hypD,hypI,hypJ,hypK,hypN,hypQ,hypS,hypa5,hypb0,hypb4,hypb6,hypb7,hypc2,hypd9,hypextra44s1,hypf7,hypg0,hypj,hypt,hyptargetBad,hypul0]}}}};{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypI,hypK,hypP,hypQ,hypU,hypb4,hypc0,hypd9,hype0,hypextra44s1,hypg0,hyphiU,hypj,hyptargetBad,hypu,hypul0,hypy]};{linarith only[hypA,hypC,hypI,hypK,hypN,hypQ,hypU,hypb4,hypd9,hypextra44s1,hypg0,hyph6,hypj,hypt,hyptargetBad,hypu,hypul0,hypy]}}}};{rcases hypl7 with hypl7|hypl7;{linarith only[hypC,hypK,hypU,hypb0,hypb4,hypd9,hype0,hypf7,hyph6,hyphiU,hypl7,hyptargetBad,hypu,hypul0]};{rcases hypn4 with hypn4|hypn4;{linarith only[hypQ,hypU,hypa0,hypd8,hypd9,hypn4,hypt,hypu,hypy]};{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypI,hypK,hypP,hypU,hypb0,hypb4,hypc0,hypextra44s1,hypf7,hyphiU,hypj,hypl7,hypn4,hyptargetBad,hypu,hypul0,hypw]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypI,hypK,hypN,hypU,hypb0,hypb2,hypb4,hypb6,hypextra44s1,hypf,hypf7,hypj,hypl7,hypn4,hypr,hyptargetBad,hypu,hypul0,hypw]};{linarith only[hypI,hypK,hypN,hypU,hypb0,hypb2,hypb4,hypextra44s1,hypf7,hypj,hypl7,hypm3,hypn4,hyptargetBad,hypu,hypul0,hypw]}}}}}};{rcases hypg0 with hypg0|hypg0;{rcases hypS with hypS|hypS;{linarith only[hypC,hypI,hypK,hypQ,hypS,hypb0,hypb3,hypb4,hypb7,hypd8,hypd9,hypg0,hyph6,hyphiU,hypp9,hypt,hyptargetBad,hypul0,hypw]};{linarith only[hypC,hypI,hypK,hypQ,hypS,hypb0,hypb3,hypb4,hypb7,hypd8,hypd9,hypg0,hyph6,hyphiU,hypp9,hypt,hyptargetBad,hypul0,hypw]}};{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypI,hypK,hypP,hypQ,hypb0,hypb4,hypc0,hypd8,hypd9,hype0,hypextra44s1,hypg0,hyphiU,hyptargetBad,hypu,hypul0,hypy]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypI,hypK,hypN,hypQ,hypb2,hypb4,hypb6,hypd8,hypd9,hype0,hypextra44s1,hypf,hypg0,hypr,hypt,hyptargetBad,hypu,hypul0]};{linarith only[hypI,hypK,hypN,hypQ,hypb0,hypb2,hypb4,hypd8,hypd9,hype0,hypextra44s1,hypg0,hypm3,hyptargetBad,hypu,hypul0,hypy]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
