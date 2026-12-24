import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_0
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_1
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_2
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_3
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_4
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_5
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_6
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_7
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_8
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_9
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_10
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_11
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_12
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_13
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_14
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_15
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_16
import ProximityPrize.SubmissionBinaryLower.CompanionHaLeaf63_17
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem iTree63 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypA2:0≤ 2-d∨0≤ -3+d) (hypB:0≤ H)
 (hypC:0≤ k+2*i-m) (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa3:0≤ 2-rE) (hypa8:0≤ -k+2*a∨0≤ -4+k-2*a) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy) (hypb5:0≤ a)
 (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc3:0≤ -rA∨0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s∨0≤ l-2*s+o)
 (hypcutkN2zNxrA1:k-2*z-xr≤ -2∨0≤ k-2*z-xr) (hypcutkN2zNxrA2:k-2*z-xr≤ 0∨2≤ k-2*z-xr) (hypcutkN4gN2zA1:k-4*g-2*z≤ -4∨0≤ k-4*g-2*z)
 (hypcutkN4gN2zA2:k-4*g-2*z≤ 0∨4≤ k-4*g-2*z) (hypcutkN4gN2zA3:k-4*g-2*z≤ 4∨8≤ k-4*g-2*z) (hypcutkP2iNmA0:k+2*i-m≤ 0∨1≤ k+2*i-m)
 (hypcutzzA2:zz≤ 2∨4≤ zz) (hypcutzzA3:zz≤ 4∨6≤ zz) (hypd3:0≤ i)
 (hypd7:0≤ -d∨0≤ -1+d) (hype1:0≤ -s∨0≤ -1+s) (hype4:0≤ m)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf4:0≤ xr-yr∨0≤ xr) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hypg1:0≤ -a+z∨0≤ -2+a-z) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (hypj:0≤ b) (hypj3:0≤ rE) (hypj4:0≤ -e∨0≤ -1+e)
 (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (hypk7:0≤ 1-d∨0≤ -2+d) (hypk8:0≤ -4-3*R-T∨0≤ 3*R+T)
 (hypl0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE) (hypl2:0≤ -4-k+2*a∨0≤ k-2*a) (hypm1:0≤ 3-d∨0≤ -4+d)
 (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypn0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA) (hypp:0≤ 1+2*d-o)
 (hypp0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (hypparity:m≤0∨m≤a+e-i∨m≤k+2*i-1∨z+e-i≤0∨2≤z+e-i) (hypq:0≤ -l+2*s-o)
 (hypq5:0≤ 2*a-2*o-2*R∨0≤ -4-2*a+2*o+2*R) (hyps2:0≤ rA) (hyps9:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA)
 (hypt:0≤ yy) (hypx:0≤ -i+e) (hypx1:0≤ yy-R+T-g+2*zz+rA∨0≤ -4-yy+R-T+g-2*zz-rA)
 (hypy:0≤ yr-uu∨0≤ yr-zz):0≤2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v:=by
 by_contra! hneg
 have hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1:=by clear * - hneg;omega
 rcases hypc5 with hypc5|hypc5;{rcases hypb2 with hypb2|hypb2;{exact blockHa63_0 hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypa2 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc4 hypc5 hypcutkN4gN2zA1 hypcutzzA2 hypcutzzA3 hypd3 hypd7 hype4 hypf4 hypg1 hyph3 hypl2 hypn hypp hypq hypq5 hypt hyptargetBad hypx hypy};{exact blockHa63_1 hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypa2 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutzzA2 hypcutzzA3 hypd3 hypd7 hype4 hypf4 hypg1 hyph3 hypl2 hypn hypp hypq hypq5 hyps2 hypt hyptargetBad hypx hypy}};{rcases hypf4 with hypf4|hypf4;{rcases hypy with hypy|hypy;{rcases hypk8 with hypk8|hypk8;{rcases hypa1 with hypa1|hypa1;{exact blockHa63_2 hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypb0 hypb1 hypb6 hypc0 hypc1 hypc4 hypc5 hypd3 hype4 hypf4 hypg1 hyph3 hypk8 hypn hypp hypt hyptargetBad hypx hypy};{rcases hypn with hypn|hypn;{exact blockHa63_3 hypA hypB hypC hypE hypI hypL hypS hypV hypW hypa1 hypa2 hypb0 hypb1 hypb2 hypb6 hypc5 hypcutkN4gN2zA1 hypd3 hype4 hypk8 hypn hypp hypparity hyptargetBad hypx};{rcases hypcutkN2zNxrA1 with hypcutkN2zNxrA1|hypcutkN2zNxrA1;{exact blockHa63_4 hypA hypB hypC hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutkN2zNxrA1 hypcutkN4gN2zA1 hypd3 hype4 hypf4 hypg0 hyph hypj hypj5 hypk8 hypn hypn0 hypp hypparity hyps2 hypt hyptargetBad hypx hypx1 hypy};{rcases hyph3 with hyph3|hyph3;{rcases hypA with hypA|hypA;{exact blockHa63_5 hypA hypB hypC hypE hypI hypQ hypV hypW hypa1 hypb0 hypb1 hypb5 hypc0 hypc1 hypc5 hypcutkN2zNxrA1 hypd3 hypf4 hypg0 hyph3 hypj hypk8 hypn hypp hypparity hypt hyptargetBad hypx hypy};{exact blockHa63_6 hypA hypB hypC hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypa3 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutkN2zNxrA1 hypcutkN2zNxrA2 hypcutkN4gN2zA1 hypcutkN4gN2zA2 hypcutkN4gN2zA3 hypcutkP2iNmA0 hypd3 hypd7 hypg0 hypg1 hyph hyph3 hypj hypj3 hypj4 hypk7 hypk8 hypl0 hypm1 hypn hypn0 hypp hypp0 hypparity hypq hyps2 hyps9 hypt hyptargetBad hypx hypx1 hypy}};{exact blockHa63_7 hypB hypC hypE hypF hypQ hypV hypa1 hypa2 hypb0 hypb1 hypc0 hypc1 hypc4 hypc5 hypcutkN2zNxrA1 hypd3 hypg0 hyph hyph3 hypj hypk8 hypn hypp hypt hyptargetBad hypx hypy}}}}};{rcases hypcutkN4gN2zA2 with hypcutkN4gN2zA2|hypcutkN4gN2zA2;{exact blockHa63_8 hypA hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypa1 hypa2 hypa8 hypb0 hypb1 hypb2 hypb5 hypb6 hypc3 hypc4 hypc5 hypcutkN4gN2zA2 hypd3 hypd7 hype1 hype4 hypf hypf4 hypg0 hypg1 hyph hyph3 hypj hypj5 hypk8 hypn hypp hypparity hypq hyps2 hypt hyptargetBad hypx hypy};{exact blockHa63_9 hypA hypA2 hypB hypC hypE hypI hypL hypM hypQ hypS hypV hypa1 hypa2 hypb0 hypb2 hypb5 hypc3 hypc5 hypcutkN4gN2zA2 hypcutkN4gN2zA3 hypcutkP2iNmA0 hypd3 hypf hypf4 hypg0 hyph hypj hypj5 hypk8 hypn hypp hypparity hyps2 hypt hyptargetBad hypx hypy}}};{exact blockHa63_10 hypB hypC hypE hypF hypI hypM hypS hypV hypa2 hypb0 hypb1 hypb5 hypb6 hypc0 hypc1 hypc5 hypcutkN4gN2zA1 hypd3 hype4 hypf4 hypg0 hyph hypj hypl2 hypn hypp hypt hyptargetBad hypx hypy}};{rcases hype1 with hype1|hype1;{exact blockHa63_11 hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypa2 hypb0 hypb1 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutzzA2 hypcutzzA3 hypd3 hypd7 hype1 hype4 hypf4 hypg1 hyph hyph3 hypl2 hypn hypp hypq hypq5 hypt hyptargetBad hypx hypy};{rcases hypg1 with hypg1|hypg1;{rcases hypcutkN4gN2zA1 with hypcutkN4gN2zA1|hypcutkN4gN2zA1;{exact blockHa63_12 hypA hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutkN2zNxrA1 hypcutkN2zNxrA2 hypcutkN4gN2zA1 hypcutzzA2 hypcutzzA3 hypd3 hypd7 hype1 hype4 hypf4 hypg0 hypg1 hyph hyph3 hypj hypj5 hypn hypn0 hypp hypparity hyps2 hypt hyptargetBad hypx hypx1 hypy};{rcases hypj4 with hypj4|hypj4;{rcases hypn with hypn|hypn;{exact blockHa63_13 hypA hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypa8 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc5 hypcutkN4gN2zA1 hypd3 hypd7 hype1 hype4 hypf4 hypg0 hypg1 hyph hypj hypj4 hypk8 hypn hypp hypparity hyptargetBad hypx hypy};{exact blockHa63_14 hypA hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypa3 hypa8 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutkN4gN2zA1 hypcutkN4gN2zA2 hypcutkN4gN2zA3 hypcutkP2iNmA0 hypd3 hypd7 hype1 hype4 hypf hypf4 hypg0 hypg1 hyph hyph3 hypj hypj3 hypj4 hypj5 hypk7 hypk8 hypl0 hypl2 hypm1 hypn hypn0 hypp hypp0 hypparity hypq hyps2 hyps9 hypt hyptargetBad hypx hypy}};{rcases hypW with hypW|hypW;{exact blockHa63_15 hypA hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypa8 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutkN4gN2zA1 hypd3 hypd7 hype1 hype4 hypf hypf4 hypg1 hyph hyph3 hypj5 hypl2 hypn hypn0 hypp hyps2 hypt hyptargetBad hypx hypy};{exact blockHa63_16 hypA hypA2 hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypa3 hypa8 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutkN4gN2zA1 hypcutkN4gN2zA2 hypcutkN4gN2zA3 hypd3 hype1 hype4 hypf4 hypg0 hypg1 hyph hyph3 hypj hypj3 hypj4 hypj5 hypk7 hypk8 hypl0 hypm1 hypn hypn0 hypp hypp0 hypparity hyps2 hyps9 hypt hyptargetBad hypx hypy}}}};{exact blockHa63_17 hypA hypB hypC hypE hypF hypI hypQ hypS hypV hypW hypa1 hypa2 hypb0 hypb1 hypb5 hypb6 hypc0 hypc1 hypc4 hypc5 hypcutkN4gN2zA1 hypcutkP2iNmA0 hypd3 hype1 hype4 hypg0 hypg1 hyph hyph3 hypj hypl2 hypn hypp hypq hypt hyptargetBad hypx hypy}}}}

section
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63i (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v):
 0≤2*k-3*s+3*a+8*d-3*o-4*(a%2)+8*i+2*yy+8*H+v:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 refine iTree63 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rE:=((xr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r20 r8;omega
 ·clear * - ;omega
 ·clear * - r34;omega
 ·clear * - r11;omega
 ·clear * - r27;omega
 ·clear * - ez;omega
 ·clear * - r5;omega
 ·clear * - r38;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r12 r8;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - red;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - tz;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ez;omega
 ·clear * - r47;omega
 ·clear * - r32 nc;omega
 ·clear * - r32 nc;omega
 ·clear * - ex nc;omega
 ·clear * - ex nc;omega
 ·clear * - ex nc;omega
 ·clear * - ;omega
 ·clear * - nf;omega
 ·clear * - nf;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - tx;omega
 ·clear * - pa;omega
 ·clear * - ;omega
 ·clear * - ey;omega
 ·clear * - la;omega
 ·clear * - r3;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r15 r18;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·by_cases pm:0<m
  ·by_cases lt:a+e-i<m
   ·have even63:=r26 pm lt
    clear * - r11 r32 even63;omega
   ·clear * - lt;omega
  ·clear * - pm;omega
 ·clear * - r45;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r17;omega
 ·clear * - r0;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - tw;omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
