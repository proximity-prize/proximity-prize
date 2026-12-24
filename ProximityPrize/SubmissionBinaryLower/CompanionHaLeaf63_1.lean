import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHa63_1_aux0 {k l s a d o z i yy R H T v g e m xr yr uu zz rA:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb5:0≤ a) (hypb6:0≤ -1-d∨0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc3:0≤ -rA∨0≤ -2+rA)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s) (hypcutzzA2:zz≤ 2∨4≤ zz)
 (hypcutzzA3:zz≤ 4∨6≤ zz) (hypd3:0≤ i) (hypd7:0≤ -d∨0≤ -1+d)
 (hype4:0≤ m) (hypf4:0≤ xr-yr∨0≤ xr) (hypg1:0≤ -a+z∨0≤ -2+a-z)
 (hyph3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g) (hypl2:0≤ -4-k+2*a∨0≤ k-2*a) (hypn:0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o) (hypq5:0≤ 2*a-2*o-2*R∨0≤ -4-2*a+2*o+2*R)
 (hyps2:0≤ rA) (hypt:0≤ yy) (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypq5 with hypq5|hypq5;{rcases hypc1 with hypc1|hypc1;{rcases hypg1 with hypg1|hypg1;{rcases hypb6 with hypb6|hypb6;{rcases hypl2 with hypl2|hypl2;{linarith only[hypC,hypa2,hypb1,hypb6,hype4,hypl2,hypp,hypx]};{linarith only[hypB,hypI,hypV,hypa2,hypb5,hypb6,hypc5,hypl2,hypn,hypp,hypt,hyptargetBad]}};{rcases hypl2 with hypl2|hypl2;{linarith only[hypB,hypC,hypV,hypb0,hypb6,hypc5,hype4,hypg1,hypl2,hypn,hypp,hypt,hyptargetBad]};{linarith only[hypB,hypI,hypV,hypb6,hypc0,hypc1,hypc5,hypd3,hypl2,hypn,hypq5,hypt,hyptargetBad]}}};{linarith only[hypB,hypC,hypE,hypS,hypV,hypa2,hypb0,hypc5,hypd3,hype4,hypg1,hypp,hypt,hyptargetBad]}};{rcases hypy with hypy|hypy;{rcases hypg1 with hypg1|hypg1;{rcases hypb6 with hypb6|hypb6;{rcases hypl2 with hypl2|hypl2;{linarith only[hypC,hypa2,hypb1,hypb6,hype4,hypl2,hypp,hypx]};{linarith only[hypB,hypI,hypV,hypa2,hypb5,hypb6,hypc5,hypl2,hypn,hypp,hypt,hyptargetBad]}};{rcases hypl2 with hypl2|hypl2;{linarith only[hypB,hypC,hypV,hypb0,hypb6,hypc5,hype4,hypg1,hypl2,hypn,hypp,hypt,hyptargetBad]};{rcases hyph3 with hyph3|hyph3;{linarith only[hypB,hypE,hypI,hypM,hypQ,hypV,hypb6,hypc0,hypc1,hypc5,hypd3,hyph3,hypl2,hypn,hypq,hypq5,hypt,hyptargetBad,hypy]};{linarith only[hypB,hypE,hypF,hypI,hypQ,hypV,hypb6,hypc1,hypc4,hypc5,hypd3,hyph3,hypl2,hypn,hypq5,hypt,hyptargetBad,hypy]}}}};{linarith only[hypB,hypC,hypE,hypS,hypV,hypa2,hypb0,hypc5,hypd3,hype4,hypg1,hypp,hypt,hyptargetBad]}};{rcases hypg1 with hypg1|hypg1;{rcases hypl2 with hypl2|hypl2;{rcases hypb6 with hypb6|hypb6;{linarith only[hypC,hypa2,hypb1,hypb6,hype4,hypl2,hypp,hypx]};{linarith only[hypB,hypC,hypV,hypb0,hypb6,hypc5,hype4,hypg1,hypl2,hypn,hypp,hypt,hyptargetBad]}};{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypI,hypV,hypa2,hypb5,hypb6,hypc5,hypl2,hypn,hypp,hypt,hyptargetBad]};{linarith only[hypB,hypE,hypF,hypI,hypV,hypb6,hypc1,hypc5,hypd3,hypl2,hypn,hypq5,hypt,hyptargetBad,hypy]}}};{linarith only[hypB,hypC,hypE,hypS,hypV,hypa2,hypb0,hypc5,hypd3,hype4,hypg1,hypp,hypt,hyptargetBad]}}}};{rcases hypf4 with hypf4|hypf4;{rcases hypy with hypy|hypy;{rcases hyph3 with hyph3|hyph3;{rcases hypb6 with hypb6|hypb6;{rcases hypl2 with hypl2|hypl2;{linarith only[hypC,hypa2,hypb1,hypb6,hype4,hypl2,hypp,hypx]};{linarith only[hypB,hypI,hypV,hypa2,hypb5,hypb6,hypc5,hypl2,hypn,hypp,hypt,hyptargetBad]}};{linarith only[hypE,hypI,hypM,hypQ,hypV,hypa2,hypb0,hypb6,hypc5,hypd3,hypf4,hyph3,hypn,hypq,hypt,hyptargetBad,hypy]}};{linarith only[hypE,hypF,hypI,hypM,hypQ,hypV,hypa2,hypb5,hypc4,hypc5,hypd3,hypf4,hyph3,hypn,hypp,hypq5,hypt,hyptargetBad,hypy]}};{linarith only[hypE,hypF,hypI,hypM,hypV,hypa2,hypb5,hypc5,hypd3,hypf4,hypn,hypp,hypq5,hypt,hyptargetBad,hypy]}};{rcases hypd7 with hypd7|hypd7;{linarith only[hypI,hypM,hypV,hypb5,hypc5,hypd3,hypd7,hypf4,hypn,hypp,hypq5,hypt,hyptargetBad]};{rcases hypl2 with hypl2|hypl2;{linarith only[hypB,hypC,hypM,hypV,hypb0,hypc5,hype4,hypf4,hypl2,hypn,hypp,hypq5,hypt,hyptargetBad]};{rcases hypcutzzA2 with hypcutzzA2|hypcutzzA2;{linarith only[hypB,hypF,hypI,hypM,hypV,hypc5,hypcutzzA2,hypd3,hypd7,hypf4,hypl2,hypn,hyps2,hypt,hyptargetBad]};{rcases hypc1 with hypc1|hypc1;{rcases hypcutzzA3 with hypcutzzA3|hypcutzzA3;{rcases hypc3 with hypc3|hypc3;{linarith only[hypB,hypI,hypV,hypb5,hypc0,hypc1,hypc3,hypc4,hypc5,hypcutzzA2,hypd3,hypl2,hypp,hyptargetBad]};{linarith only[hypB,hypF,hypI,hypM,hypV,hypc3,hypc5,hypcutzzA3,hypd3,hypd7,hypf4,hypl2,hypn,hypt,hyptargetBad]}};{linarith only[hypB,hypI,hypS,hypV,hypb5,hypc0,hypc1,hypc4,hypc5,hypcutzzA3,hypd3,hypl2,hypp,hyptargetBad]}};{rcases hypy with hypy|hypy;{linarith only[hypB,hypI,hypL,hypQ,hypV,hypb5,hypc1,hypc4,hypc5,hypcutzzA2,hypd3,hypl2,hypn,hypp,hyptargetBad,hypy]};{linarith only[hypc1,hypcutzzA2,hypy]}}}}}}}

theorem blockHa63_1 {k l s a d o z i yy R H T v g e m xr yr uu zz rA:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -yy) (hypb5:0≤ a)
 (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc3:0≤ -rA∨0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s)
 (hypcutzzA2:zz≤ 2∨4≤ zz) (hypcutzzA3:zz≤ 4∨6≤ zz) (hypd3:0≤ i)
 (hypd7:0≤ -d∨0≤ -1+d) (hype4:0≤ m) (hypf4:0≤ xr-yr∨0≤ xr)
 (hypg1:0≤ -a+z∨0≤ -2+a-z) (hyph3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g) (hypl2:0≤ -4-k+2*a∨0≤ k-2*a)
 (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o)
 (hypq5:0≤ 2*a-2*o-2*R∨0≤ -4-2*a+2*o+2*R) (hyps2:0≤ rA) (hypt:0≤ yy)
 (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1) (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypn with hypn|hypn;{linarith only[hypE,hypS,hypb2,hypn]};{exact blockHa63_1_aux0 hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypa2 hypb0 hypb1 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutzzA2 hypcutzzA3 hypd3 hypd7 hype4 hypf4 hypg1 hyph3 hypl2 hypn hypp hypq hypq5 hyps2 hypt hyptargetBad hypx hypy}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
