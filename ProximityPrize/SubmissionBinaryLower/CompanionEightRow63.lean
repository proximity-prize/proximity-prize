import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_0
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_1
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_2
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_3
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_4
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_5
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_6
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_7
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_8
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_9
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_10
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_11
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_12
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_13
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_14
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_15
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_16
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_17
import ProximityPrize.SubmissionBinaryLower.CompanionEightLeaf63_18
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem lTree63 {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (hypA:0≤ -2*d+o) (hypB:0≤ 1-z) (hypC:0≤ -b∨0≤ -1+b)
 (hypE:0≤ k-2*a-4*R+4*H-2*xr) (hypEU:0≤ -a+o-2*R+T+2*g-uu) (hypEZ:0≤a-o-yy+R-g+zz)
 (hypF:0≤ -4-k-2*z∨0≤ k+2*z) (hypG:0≤ a-z) (hypI:0≤ -R+T∨0≤ -8+R-T)
 (hypJ:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypL:0≤ 1+4*R-e+π₀) (hypM:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (hypU:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypW:0≤ k+3*i+T)
 (hypa2:0≤ -g∨0≤ -yy) (hypa4:0≤ -k+2*a+4*R-4*H+2*xr) (hypa5:0≤ -d∨0≤ -1+d)
 (hypa7:0≤ -a-2*d+3*o+i) (hypa9:0≤ yy) (hypb2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (hypb4:0≤ g) (hypb5:0≤ -1-d∨0≤ d) (hypb8:0≤ 1+2*d-o)
 (hypc:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (hypc3:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypc5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (hypcut2RN2TN6gP6yyA1:2*R-2*T-6*g+6*yy≤ -8∨0≤ 2*R-2*T-6*g+6*yy) (hypcutRNTA2:R-T≤ 8∨16≤ R-T) (hypcutRNTN3gP3yyA2:R-T-3*g+3*yy≤ 0∨4≤ R-T-3*g+3*yy)
 (hypcutaNzA0:a-z≤ 0∨2≤ a-z) (hypcutkP2iNmA0:k+2*i-m≤ 0∨1≤ k+2*i-m) (hypcutkP2zNxrA2:k+2*z-xr≤ 4∨8≤ k+2*z-xr)
 (hypcutkP2zNxrA3:k+2*z-xr≤ 8∨12≤ k+2*z-xr) (hypcutxrN4gP4yyA1:xr-4*g+4*yy≤ -4∨0≤ xr-4*g+4*yy) (hypcutzA0:z≤ 0∨1≤ z)
 (hypd0:0≤ l+2*a-o+4*R-2*g+2*yr) (hypd2:0≤ m) (hypd4:0≤ b)
 (hypd6:0≤ a-o+2*R-T-2*g+uu) (hyph:0≤ i-b) (hypj:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (hypn:0≤ -i+e) (hypp:0≤ -s∨0≤ l-2*s+o) (hypr:0≤ 1-i-H)
 (hypt:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hyptu0:uu≤yr∨zz≤yr) (hyptu2:zz≤uu∨yr≤uu)
 (hyptx0:xr≤0∨yr≤0) (hyptx2:yr≤xr∨0≤xr) (hypv:0≤ -l+2*s-o)
 (hypw:0≤ H) (hypx:0≤ -4-xr∨0≤ xr) (hypy:0≤ k+2*i-m):0≤5*k-6*s+3*a+2*d-10*z+25*i-16*b+2*R+25*H:=by
 by_contra! hneg
 have hyptargetBad:5*k-6*s+3*a+2*d-10*z+25*i-16*b+2*R+25*H≤ -1:=by clear * - hneg;omega
 rcases hypC with hypC|hypC;{rcases hypp with hypp|hypp;{exact blockEight63_0 hypA hypB hypC hypE hypG hypa4 hypa7 hypb2 hypb4 hypb5 hypb8 hypc5 hypd0 hypd2 hypd4 hyph hypp hypr hyptargetBad hyptx0 hyptx2 hypv hypw hypx hypy};{rcases hypt with hypt|hypt;{exact blockEight63_1 hypB hypC hypE hypEZ hypG hypI hypU hypW hypa4 hypa7 hypa9 hypb2 hypb4 hypb8 hypc3 hypc5 hypd0 hypd2 hypd4 hypd6 hyph hypp hypt hyptargetBad hyptu0 hyptx0 hyptx2 hypv hypw hypx hypy};{exact blockEight63_2 hypA hypB hypC hypE hypEZ hypG hypI hypM hypU hypW hypa2 hypa4 hypa7 hypa9 hypb2 hypb4 hypb8 hypc3 hypc5 hypcut2RN2TN6gP6yyA1 hypcutRNTN3gP3yyA2 hypcutaNzA0 hypcutkP2iNmA0 hypcutkP2zNxrA2 hypcutxrN4gP4yyA1 hypd0 hypd2 hypd4 hypd6 hyph hypn hypp hypt hyptargetBad hyptu0 hyptx0 hyptx2 hypv hypw hypx hypy}}};{rcases hypj with hypj|hypj|hypj;{exact blockEight63_3 hypC hyph hypj hypn};{rcases hypc with hypc|hypc|hypc;{exact blockEight63_4 hypC hypc};{rcases hypp with hypp|hypp;{exact blockEight63_5 hypB hypC hypE hypF hypG hypJ hypL hypONE hypa4 hypa7 hypb4 hypb8 hypc hypc5 hypd0 hypd2 hypd4 hyph hypj hypn hypp hypr hyptargetBad hyptx0 hyptx2 hypv hypw hypy};{rcases hypI with hypI|hypI;{rcases hypU with hypU|hypU;{rcases hyptx2 with hyptx2|hyptx2;{exact blockEight63_6 hypB hypC hypE hypEZ hypF hypG hypI hypJ hypL hypONE hypU hypW hypa4 hypa7 hypa9 hypb4 hypc hypc3 hypc5 hypcutaNzA0 hypd0 hypd2 hypd6 hyph hypj hypn hypp hypr hyptargetBad hyptu0 hyptx0 hyptx2 hypw hypx hypy};{exact blockEight63_7 hypB hypC hypE hypEZ hypF hypG hypI hypJ hypL hypONE hypU hypa4 hypa7 hypa9 hypb4 hypb8 hypc hypc3 hypc5 hypcutaNzA0 hypd0 hypd2 hypd4 hypd6 hyph hypj hypn hypp hypr hyptargetBad hyptu0 hyptx0 hyptx2 hypw hypy}};{exact blockEight63_8 hypB hypC hypE hypEZ hypF hypG hypI hypJ hypL hypONE hypU hypW hypa4 hypa7 hypa9 hypb4 hypc hypc3 hypc5 hypcutaNzA0 hypd0 hypd2 hypd6 hyph hypj hypn hypp hypr hyptargetBad hyptu0 hyptx0 hyptx2 hypw hypy}};{exact blockEight63_9 hypB hypC hypE hypEU hypEZ hypG hypI hypU hypW hypa4 hypa7 hypa9 hypb4 hypc hypc3 hypcutRNTA2 hypcutkP2zNxrA2 hypd0 hypd2 hypd6 hyph hypj hypp hypr hyptargetBad hyptu0 hyptu2 hyptx0 hyptx2 hypw hypy}}};{rcases hypp with hypp|hypp;{exact blockEight63_10 hypB hypC hypE hypG hypa4 hypa7 hypb4 hypb8 hypc hypc5 hypd0 hypd2 hypd4 hyph hypj hypp hypr hyptargetBad hyptx0 hyptx2 hypv hypw};{rcases hypt with hypt|hypt;{exact blockEight63_11 hypA hypB hypC hypE hypEU hypEZ hypF hypG hypI hypU hypW hypa4 hypa7 hypa9 hypb2 hypb4 hypc hypc3 hypc5 hypcutRNTA2 hypcutkP2zNxrA2 hypcutkP2zNxrA3 hypcutzA0 hypd0 hypd2 hypd6 hyph hypj hypp hypr hypt hyptargetBad hyptu0 hyptu2 hyptx0 hyptx2 hypw hypx hypy};{exact blockEight63_12 hypA hypB hypC hypE hypEU hypEZ hypF hypG hypI hypM hypU hypW hypa4 hypa7 hypa9 hypb2 hypb4 hypb8 hypc hypc3 hypc5 hypcutRNTA2 hypcutkP2zNxrA2 hypcutzA0 hypd0 hypd2 hypd4 hypd6 hyph hypj hypn hypp hypr hypt hyptargetBad hyptu0 hyptu2 hyptx0 hyptx2 hypw hypy}}}};{rcases hypc with hypc|hypc|hypc;{exact blockEight63_13 hypC hypc};{rcases hypp with hypp|hypp;{exact blockEight63_14 hypB hypC hypE hypF hypG hypJ hypL hypONE hypa4 hypa7 hypb8 hypc hypc5 hypcutzA0 hypd0 hypd2 hypd4 hyph hypj hypn hypp hypr hyptargetBad hyptx0 hyptx2 hypv hypw hypy};{rcases hypI with hypI|hypI;{exact blockEight63_15 hypB hypC hypE hypEZ hypF hypG hypI hypJ hypL hypONE hypU hypW hypa4 hypa7 hypa9 hypb4 hypb5 hypb8 hypc hypc3 hypc5 hypcutzA0 hypd0 hypd2 hypd4 hypd6 hyph hypj hypn hypp hypr hyptargetBad hyptu0 hyptx2 hypw hypy};{exact blockEight63_16 hypB hypC hypE hypEZ hypF hypG hypI hypJ hypL hypONE hypU hypW hypa4 hypa7 hypa9 hypb5 hypb8 hypc hypc3 hypc5 hypcutRNTA2 hypcutkP2zNxrA2 hypd0 hypd2 hypd6 hyph hypj hypn hypp hypr hyptargetBad hyptu0 hyptx0 hyptx2 hypw hypy}}};{rcases hypa2 with hypa2|hypa2;{exact blockEight63_17 hypa2 hypj};{exact blockEight63_18 hypB hypC hypE hypEU hypEZ hypG hypI hypM hypU hypW hypa2 hypa4 hypa5 hypa7 hypa9 hypb4 hypb5 hypb8 hypc hypc3 hypc5 hypcutRNTA2 hypcutRNTN3gP3yyA2 hypcutkP2zNxrA2 hypcutxrN4gP4yyA1 hypcutzA0 hypd0 hypd2 hypd4 hypd6 hyph hypj hypn hypp hypr hypt hyptargetBad hyptu0 hyptu2 hyptx0 hyptx2 hypv hypw hypy}}}}

section
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63l (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0≤5*k-6*s+3*a+2*d-10*(a%2)+25*i-16*b+2*R+25*H:=by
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
 have na:=he
 subst zd
 refine lTree63 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r5;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r39;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·by_cases hb:b=1
  ·by_cases ha:a=1
   ·by_cases hk:k= -2
    ·exact Or.inr (Or.inr (Or.inr (Or.inr (r40 hb ha hk))))
    ·clear * - hk r32 r0 r9 r11;omega
   ·clear * - ha;omega
  ·clear * - hb r3 r0;omega
 ·clear * - r12 r8;omega
 ·clear * - r38;omega
 ·clear * - red;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - pa;omega
 ·clear * - r27;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - ey;omega
 ·clear * - ex ey je op we;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex op we;omega
 ·clear * - ex op we;omega
 ·clear * - ex op we;omega
 ·clear * - ;omega
 ·clear * - ey;omega
 ·clear * - r9;omega
 ·clear * - r3;omega
 ·clear * - eu;omega
 ·clear * - r3;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r0;omega
 ·clear * - r47;omega
 ·clear * - r35;omega
 ·clear * - r20 r8;omega
 ·clear * - tw;omega
 ·clear * - tu;omega
 ·clear * - tz;omega
 ·clear * - tx;omega
 ·clear * - r45;omega
 ·clear * - r34;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r11;omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
