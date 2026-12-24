import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_0
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_1
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_2
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_3
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_4
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_5
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_6
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_7
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_8
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_9
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_10
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_11
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_12
import ProximityPrize.SubmissionBinaryLower.CompanionHbLeaf63_13
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem jTree63 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypE:0≤ -a+o+yy-R+g-zz)
 (hypF:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypG:0≤ 1+4*T+π₀) (hypI:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (hypJ:0≤ 1-z) (hypK:0≤ H) (hypN:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (hypP:0≤ -s∨0≤ l-2*s+o) (hypQ:0≤ k-2*a-4*R+4*H-2*xr) (hypS:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypU:0≤ -a-2*d+3*o+i) (hypV:0≤ g) (hypW:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypX:0≤ -d∨0≤ -1+d) (hypa2:0≤ -R+T∨0≤ -4+R-T) (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypa4:0≤ -xr∨0≤ -yr) (hypa9:0≤ k+2*i-m) (hypb0:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (hypb1:0≤ 2+yy+v-g+xr-yr+zz) (hypb2:0≤ -xr+yr∨0≤ yr) (hypb5:0≤ -1-d∨0≤ d)
 (hypb6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypc0:0≤ -g∨0≤ -yy) (hypc1:0≤ a-o-yy+R-g+zz)
 (hypc2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypc3:0≤ -a+o-2*R+T+2*g-uu) (hypc4:0≤ a-o+2*R-T-2*g+uu)
 (hypc6:0≤ 2*o+4*g-m) (hypc9:0≤ 2*a+2*i+4*R+m) (hypcutRNTA2:R-T≤ 4∨8≤ R-T)
 (hypcutRNTPxrPuuN2zzA3:R-T+xr+uu-2*zz≤ 0∨4≤ R-T+xr+uu-2*zz) (hypcutaNzA0:a-z≤ 0∨2≤ a-z) (hypcutaNzA1:a-z≤ 2∨4≤ a-z)
 (hypcutkN2zNxrNuuA1:k-2*z-xr-uu≤ -4∨0≤ k-2*z-xr-uu) (hypcutkP2zA2:k+2*z≤ 4∨8≤ k+2*z) (hypcutsA1:s≤ 1∨2≤ s)
 (hypd3:0≤ -4-yy+g+rA∨0≤ yy-g-rA) (hypd5:0≤ yy+v-g+rA) (hypd8:0≤ yr-uu∨0≤ yr-zz)
 (hypd9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hype4:0≤ uu-zz∨0≤ -yr+uu) (hype6:0≤ yy+v-g+zz+rB)
 (hype7:0≤ -k-2*z∨0≤ -4+k+2*z) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypg3:0≤ 2-rA)
 (hypg4:0≤ -4-k+2*a+2*zz∨0≤ k-2*a-2*zz) (hypg6:0≤ -z∨0≤ -1+z) (hyph:0≤ i-b)
 (hyph3:0≤ 2-rB) (hyph8:0≤ z) (hypj:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (hypk6:0≤ -8-xr-rB∨0≤ 4+xr+rB) (hypp:0≤ a-z) (hypq:0≤ -i+e)
 (hypr:0≤ 1-i-H) (hypt:0≤ -l+2*s-o) (hypx:0≤ yy):0≤3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v:=by
 by_contra! hneg
 have hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1:=by clear * - hneg;omega
 rcases hypc0 with hypc0|hypc0;{rcases hypj with hypj|hypj|hypj;{exact blockHb63_0 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypW hypX hypa2 hypa3 hypa9 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypcutRNTPxrPuuN2zzA3 hypcutaNzA0 hypcutkN2zNxrNuuA1 hypcutkP2zA2 hypd3 hypd5 hypd8 hypd9 hype4 hype6 hype7 hypf hypg3 hypg6 hyph hyph3 hyph8 hypj hypk6 hypp hypq hypr hypt hyptargetBad hypx};{rcases hypI with hypI|hypI;{exact blockHb63_1 hypA hypB0 hypF hypI hypJ hypK hypN hypP hypS hypU hypV hypX hypa2 hypa3 hypa9 hypb2 hypb5 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypd3 hypd5 hypd8 hypd9 hype4 hype7 hypf hypg3 hypg6 hyph hyph8 hypj hypp hypq hypr hyptargetBad hypx};{exact blockHb63_2 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypN hypP hypQ hypS hypU hypV hypW hypX hypa2 hypa3 hypa9 hypb1 hypb5 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypcutRNTA2 hypcutsA1 hypd3 hypd5 hypd8 hypd9 hype4 hype6 hype7 hypf hypg3 hypg6 hyph hyph3 hyph8 hypj hypk6 hypp hypq hypr hypt hyptargetBad hypx}};{exact blockHb63_3 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypW hypX hypa2 hypa3 hypa9 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypd3 hypd5 hypd8 hypd9 hype4 hype6 hype7 hypf hypg3 hypg6 hyph hyph3 hyph8 hypj hypk6 hypp hypq hypr hypt hyptargetBad hypx}};{rcases hypj with hypj|hypj|hypj;{rcases hypI with hypI|hypI;{exact blockHb63_4 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypW hypX hypa3 hypa4 hypa9 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypcutRNTPxrPuuN2zzA3 hypcutaNzA1 hypcutkN2zNxrNuuA1 hypd3 hypd5 hypd8 hypd9 hype4 hype7 hypf hypg3 hypg4 hypg6 hyph hyph8 hypj hypp hypq hypr hypt hyptargetBad hypx};{rcases hypX with hypX|hypX;{exact blockHb63_5 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypW hypX hypa2 hypa3 hypa4 hypa9 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypcutRNTPxrPuuN2zzA3 hypcutaNzA1 hypcutkN2zNxrNuuA1 hypcutsA1 hypd3 hypd5 hypd8 hypd9 hype4 hype6 hype7 hypf hypg3 hypg4 hypg6 hyph hyph3 hyph8 hypj hypk6 hypp hypq hypr hypt hyptargetBad hypx};{exact blockHb63_6 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypW hypX hypa3 hypa9 hypb0 hypb1 hypb2 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypcutRNTPxrPuuN2zzA3 hypcutaNzA0 hypcutkP2zA2 hypd3 hypd5 hypd8 hypd9 hype6 hype7 hypf hypg3 hypg6 hyph hyph3 hyph8 hypj hypk6 hypp hypq hypr hypt hyptargetBad hypx}}};{rcases hypI with hypI|hypI;{exact blockHb63_7 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypN hypP hypQ hypS hypU hypV hypW hypa2 hypa3 hypa9 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc6 hypc9 hypcutRNTPxrPuuN2zzA3 hypcutaNzA0 hypcutsA1 hypd3 hypd5 hypd8 hypd9 hype6 hype7 hypf hypg3 hypg6 hyph hyph3 hyph8 hypj hypp hypq hypr hypt hyptargetBad hypx};{rcases hypX with hypX|hypX;{exact blockHb63_8 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypN hypP hypQ hypS hypU hypV hypW hypX hypa2 hypa3 hypa4 hypa9 hypb1 hypb5 hypb6 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypcutRNTA2 hypcutsA1 hypd3 hypd5 hypd8 hypd9 hype4 hype6 hype7 hypf hypg3 hypg6 hyph hyph3 hyph8 hypj hypk6 hypp hypq hypr hypt hyptargetBad hypx};{exact blockHb63_9 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypU hypV hypW hypX hypa3 hypa9 hypb1 hypb6 hypc1 hypc4 hypc9 hypd3 hypd5 hypd8 hypd9 hypg3 hyph hyph8 hypj hypp hypq hypr hypt hyptargetBad hypx}}};{rcases hypI with hypI|hypI;{rcases hypX with hypX|hypX;{exact blockHb63_10 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypW hypX hypa2 hypa3 hypa4 hypa9 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc6 hypc9 hypcutRNTPxrPuuN2zzA3 hypcutaNzA0 hypcutkN2zNxrNuuA1 hypd3 hypd5 hypd8 hypd9 hype4 hype7 hypg3 hypg4 hypg6 hyph hyph8 hypj hypp hypq hypr hypt hyptargetBad hypx};{exact blockHb63_11 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypX hypa2 hypa3 hypa4 hypa9 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypcutRNTPxrPuuN2zzA3 hypcutkN2zNxrNuuA1 hypd3 hypd5 hypd8 hypd9 hype4 hype7 hypg3 hypg6 hyph hyph8 hypj hypp hypq hypr hyptargetBad hypx}};{rcases hypX with hypX|hypX;{exact blockHb63_12 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypW hypX hypa2 hypa3 hypa4 hypa9 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypcutaNzA0 hypcutkN2zNxrNuuA1 hypd3 hypd5 hypd8 hypd9 hype4 hype6 hype7 hypf hypg3 hypg4 hypg6 hyph hyph3 hyph8 hypj hypk6 hypp hypq hypr hypt hyptargetBad hypx};{exact blockHb63_13 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypW hypX hypa3 hypa4 hypa9 hypb1 hypb2 hypb6 hypc1 hypc2 hypc4 hypc6 hypc9 hypcutkN2zNxrNuuA1 hypd3 hypd5 hypd8 hypd9 hype4 hype6 hype7 hypf hypg3 hypg6 hyph hyph3 hyph8 hypj hypk6 hypp hypq hypr hypt hyptargetBad hypx}}}}

section
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63j (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤3*k-5*s+a+6*d-3*(a%2)+12*i-4*b+4*yy-R+12*H+2*v:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine jTree63 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r15 r18;omega
 ·clear * - r3;omega
 ·clear * - ez;omega
 ·clear * - pc;omega
 ·clear * - r24;omega
 ·clear * - r8 tr;omega
 ·clear * - ;omega
 ·clear * - r34;omega
 ·clear * - r0 r11 r3 r40 r9;omega
 ·clear * - r47;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - ey;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - r11;omega
 ·clear * - r0 r26 r5;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - ty;omega
 ·clear * - ;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - red;omega
 ·clear * - ez;omega
 ·clear * - pe;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - r10 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - op;omega
 ·clear * - op ng nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ng ex nc;omega
 ·clear * - ex nc;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - tw;omega
 ·clear * - pa;omega
 ·clear * - tu;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - ex nc;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je nf op we;omega
 ·clear * - ;omega
 ·clear * - r3;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r5;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - r45;omega
 ·clear * - r17;omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
