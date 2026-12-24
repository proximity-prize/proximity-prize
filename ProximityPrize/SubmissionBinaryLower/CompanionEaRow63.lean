import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_0
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_1
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_2
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_3
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_4
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_5
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_6
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_7
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_8
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_9
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_10
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_11
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_12
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_13
import ProximityPrize.SubmissionBinaryLower.CompanionEaLeaf63_14
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem fTree63 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rD rE rG:ℤ}
 (hypA:0≤ -g∨0≤ -yy) (hypB:0≤ a-o-yy+R-g+zz) (hypB1:b≤ i)
 (hypC:0≤ -xr∨0≤ -yr) (hypD:0≤ k+3*i+T) (hypE:0≤ k+2*i-m)
 (hypJ:0≤ 2*w+rG∨0≤ 2*w+yr-uu+rE) (hypK:0≤ -2*d+o) (hypL:0≤ a-o+2*R-T-2*g+uu)
 (hypM:0≤ -i+e) (hypU:0≤ 2-rD) (hypa4:0≤ k-2*a-4*R+4*H-2*xr)
 (hypa7:0≤ l+2*a-o+4*R-2*g+2*yr) (hypa8:0≤ -k+2*a+4*R-4*H+2*xr) (hypa9:0≤ -a+o-2*R+T+2*g-uu)
 (hypb1:0≤ 1-e) (hypb6:0≤ g) (hypb7:0≤ 1+2*d+i)
 (hypb9:0≤ 1+4*T+π₀) (hypboostB:b≤0∨m≤0∨m+1≤k+2*i) (hypc0:0≤ -a+o+yy-R+g-zz)
 (hypc2:0≤ -a+z∨0≤ -2+a-z) (hypc4:0≤ 2-rA) (hypc5:0≤ -1-d∨0≤ d)
 (hypc6:0≤ -yy+g-rE∨0≤ -4+yy-g+rE) (hypd3:0≤ 2-rG) (hypd5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (hypd8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hype5:0≤ i) (hype6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypf:0≤ -l+2*s-o) (hypf6:0≤ -R+T-rA∨0≤ -4+R-T+rA) (hypf9:0≤ -R+T+rA∨0≤ -4+R-T-rA)
 (hypg0:0≤ z) (hypg3:0≤ -xr-rD∨0≤ -4+xr+rD) (hypg9:0≤ -k-2*a+4*o∨0≤ -4+k+2*a-4*o)
 (hyph:0≤ a-z) (hyph2:0≤ rE) (hyph3:0≤ -4-9*yy+g-rE∨0≤ 9*yy-g+rE)
 (hyph4:0≤ -4-k+2*z+2*zz∨0≤ k-2*z-2*zz) (hyph6:0≤ -R-T+2*v+rA) (hypj:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (hypj3:0≤ -4-k-2*z∨0≤ k+2*z) (hypn:0≤ H) (hypn4:0≤ -k-2*i∨0≤ -2+k+2*i)
 (hypp:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypp4:0≤ -2-uu+zz∨0≤ uu-zz) (hypq:0≤ -a-2*d+3*o+i)
 (hypq8:0≤ -z∨0≤ -1+z) (hypr:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hyprDLo:0≤rD)
 (hyps8:0≤ -k-6*z+xr-rD∨0≤ -4+k+6*z-xr+rD) (hypt:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (hypu:0≤ 2*w+yr+rD∨0≤ 2*w+yr-zz+rE)
 (hypu2:0≤ -xr+rD∨0≤ -4+xr-rD) (hypu9:0≤ -4-yy+g-xr-yr+rG∨0≤ yy-g+xr+yr-rG) (hypv9:0≤ 1+4*R-e+π₀)
 (hypx:0≤ 2-rE) (hypy:0≤ yy):0≤4*k-l-4*d+3*o+3*z+12*i-3*b-2*R+12*H+4*v+4*w:=by
 by_contra! hneg
 have hyptargetBad:4*k-l-4*d+3*o+3*z+12*i-3*b-2*R+12*H+4*v+4*w≤ -1:=by clear * - hneg;omega
 rcases hypC with hypC|hypC;{rcases hypg3 with hypg3|hypg3;{rcases hypt with hypt|hypt;{rcases hypu with hypu|hypu;{exact blockEa63_0 hypA hypB hypB1 hypC hypD hypE hypJ hypK hypL hypM hypa4 hypa7 hypa8 hypb1 hypb6 hypb7 hypb9 hypboostB hypc0 hypc2 hypc4 hypc5 hypc6 hypd3 hypd5 hypd8 hype5 hypf hypf6 hypf9 hypg0 hypg3 hyph hyph2 hyph3 hyph4 hyph6 hypj hypj3 hypn hypn4 hypp hypq hypq8 hypr hypt hyptargetBad hypu hypu9 hypv9 hypx hypy};{exact blockEa63_1 hypA hypB hypB1 hypC hypD hypE hypJ hypK hypL hypM hypU hypa4 hypa7 hypa8 hypa9 hypb1 hypb6 hypb7 hypb9 hypboostB hypc0 hypc2 hypc4 hypc5 hypc6 hypd3 hypd5 hypd8 hype5 hypf hypf6 hypf9 hypg0 hypg3 hyph hyph2 hyph3 hyph4 hyph6 hypj hypj3 hypn hypn4 hypp hypp4 hypq hypq8 hypr hyprDLo hyps8 hypt hyptargetBad hypu hypu9 hypv9 hypx hypy}};{rcases hypd5 with hypd5|hypd5;{exact blockEa63_2 hypB hypB1 hypC hypD hypE hypK hypL hypM hypU hypa8 hypa9 hypb1 hypb6 hypb7 hypb9 hypboostB hypc4 hypc5 hypc6 hypd5 hypd8 hype5 hypf hypf6 hypg0 hypg3 hyph hyph6 hypj hypj3 hypn hypn4 hypp hypp4 hypq hypr hypt hyptargetBad hypu hypv9 hypx hypy};{exact blockEa63_3 hypA hypB hypB1 hypC hypD hypE hypK hypL hypM hypU hypa8 hypa9 hypb1 hypb6 hypb7 hypb9 hypboostB hypc0 hypc4 hypc5 hypc6 hypd5 hypd8 hype5 hypf hypf6 hypf9 hypg0 hypg3 hyph hyph6 hypj hypj3 hypn hypn4 hypp hypp4 hypq hypt hyptargetBad hypu hypx hypy}}};{exact blockEa63_4 hypC hypU hypg3}};{rcases hypt with hypt|hypt;{rcases hypu with hypu|hypu;{rcases hypd5 with hypd5|hypd5;{exact blockEa63_5 hypB1 hypC hypD hypE hypK hypM hypU hypa4 hypa7 hypa8 hypb1 hypb6 hypb7 hypb9 hypboostB hypc4 hypc5 hypd5 hypd8 hypf hypf9 hypg0 hypg3 hyph hyph6 hypj hypj3 hypn hypn4 hypp hypq hypr hyprDLo hypt hyptargetBad hypu hypv9};{rcases hyph3 with hyph3|hyph3;{exact blockEa63_6 hypB1 hypC hypD hypE hypK hypM hypU hypa4 hypa7 hypa8 hypb1 hypb7 hypb9 hypboostB hypc4 hypd5 hypd8 hypg0 hypg3 hyph hyph2 hyph3 hyph6 hypn hypq hypr hypt hyptargetBad hypu hypy};{rcases hyps8 with hyps8|hyps8;{exact blockEa63_7 hypA hypB hypB1 hypC hypD hypE hypK hypM hypU hypa4 hypa7 hypb1 hypb6 hypb7 hypb9 hypboostB hypc0 hypc2 hypc4 hypc5 hypd5 hypd8 hype5 hype6 hypf hypf6 hypf9 hypg0 hypg9 hyph hyph3 hyph4 hyph6 hypj hypj3 hypn hypp hypq hypr hyprDLo hyps8 hypt hyptargetBad hypu hypu2 hypv9 hypx hypy};{exact blockEa63_8 hypA hypB hypB1 hypC hypD hypE hypK hypL hypM hypU hypa4 hypa7 hypa8 hypa9 hypb1 hypb6 hypb9 hypboostB hypc0 hypc4 hypd5 hypd8 hype5 hype6 hypf hypf6 hypf9 hypg0 hypg3 hyph hyph3 hyph6 hypj hypn hypn4 hypp hypp4 hypq hypq8 hypr hyps8 hypt hyptargetBad hypu hypu2 hypv9 hypx hypy}}}};{exact blockEa63_9 hypB hypB1 hypC hypD hypE hypK hypL hypM hypa7 hypa9 hypb1 hypb6 hypb7 hypb9 hypboostB hypc0 hypc4 hypc5 hypc6 hypd5 hypd8 hype5 hypf hypf6 hypg0 hyph hyph2 hyph4 hyph6 hypj hypj3 hypn hypn4 hypp hypp4 hypq hypt hyptargetBad hypu hypv9 hypx hypy}};{rcases hyph4 with hyph4|hyph4;{rcases hypd5 with hypd5|hypd5;{exact blockEa63_10 hypA hypB hypB1 hypC hypD hypE hypK hypM hypU hypa4 hypa7 hypa8 hypb1 hypb6 hypb7 hypb9 hypboostB hypc0 hypc4 hypc5 hypc6 hypd5 hypd8 hypf hypf6 hypg0 hypg3 hyph hyph2 hyph4 hyph6 hypj hypj3 hypn hypn4 hypp hypq hypr hyprDLo hyps8 hypt hyptargetBad hypu hypx};{rcases hyps8 with hyps8|hyps8;{exact blockEa63_11 hypA hypB hypB1 hypC hypD hypE hypK hypM hypU hypa4 hypa7 hypa8 hypb1 hypb6 hypb7 hypb9 hypboostB hypc0 hypc4 hypc6 hypd5 hypd8 hype5 hype6 hypf hypf6 hypg0 hypg3 hypg9 hyph hyph4 hyph6 hypj hypj3 hypn hypp hypq hypq8 hypr hyprDLo hyps8 hypt hyptargetBad hypu hypu2 hypx hypy};{exact blockEa63_12 hypA hypB hypB1 hypC hypD hypE hypK hypM hypU hypa4 hypa7 hypa8 hypb1 hypb6 hypb7 hypb9 hypboostB hypc0 hypc4 hypc6 hypd5 hypd8 hype5 hype6 hypf hypf6 hypg0 hypg3 hyph hyph2 hyph4 hyph6 hypj hypj3 hypn hypn4 hypp hypq hypq8 hypr hyprDLo hyps8 hypt hyptargetBad hypu hypx}}};{rcases hypg3 with hypg3|hypg3;{exact blockEa63_13 hypB hypB1 hypD hypE hypK hypL hypM hypU hypa8 hypa9 hypb1 hypb6 hypb7 hypb9 hypboostB hypc4 hypc5 hypc6 hypd5 hypd8 hype5 hypf hypf6 hypf9 hypg0 hypg3 hyph hyph4 hyph6 hypj hypj3 hypn hypn4 hypp hypp4 hypq hypr hyprDLo hypt hyptargetBad hypu hypx hypy};{exact blockEa63_14 hypA hypB hypB1 hypC hypD hypE hypK hypL hypM hypU hypa4 hypa7 hypa8 hypa9 hypb1 hypb6 hypb7 hypb9 hypboostB hypc0 hypc4 hypc6 hypd5 hypd8 hype5 hype6 hypf hypf6 hypf9 hypg0 hypg3 hypg9 hyph hyph2 hyph3 hyph4 hyph6 hypj hypj3 hypn hypp hypp4 hypq hypq8 hyprDLo hyps8 hypt hyptargetBad hypu hypu2 hypx hypy}}}}

section
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63f (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤4*k-l-4*d+3*o+3*(a%2)+12*i-3*b-2*R+12*H+4*v+4*w:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine fTree63 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - red;omega
 ·clear * - ez;omega
 ·clear * - r3;omega
 ·clear * - tz;omega
 ·clear * - r38;omega
 ·clear * - r11;omega
 ·clear * - na nb nc nd ne nf nk;omega
 ·clear * - r15 r18;omega
 ·clear * - eu;omega
 ·clear * - r0;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - r0;omega
 ·clear * - r27;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r24;omega
 ·clear * - r33 r3 r0;omega
 ·clear * - ez;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r12 r8;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r0;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r45;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r5;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je nf op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pe;omega
 ·clear * - ex nc;omega
 ·clear * - r34;omega
 ·clear * - r32;omega
 ·clear * - ey;omega
 ·clear * - ne nf;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - ;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - ;omega
 ·clear * - ex na nb nc nd ne nf;omega
 ·clear * - r8 tr;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r39;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r17;omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
