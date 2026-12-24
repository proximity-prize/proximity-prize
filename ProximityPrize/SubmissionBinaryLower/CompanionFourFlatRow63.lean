import ProximityPrize.SubmissionBinaryLower.CompanionFourDefs63
import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.CompanionFourFlatLeaf63_0
import ProximityPrize.SubmissionBinaryLower.CompanionFourFlatLeaf63_1
import ProximityPrize.SubmissionBinaryLower.CompanionFourFlatLeaf63_2
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem fourFlatTree63 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz rA rZ:ℤ}
 (hypA:0≤ l+2*a-o+4*R-2*g+2*yr) (hypC:0≤ k+2*i-m) (hypD:0≤ -i+e)
 (hypI:0≤ -k+2*a+4*R-4*H+2*xr) (hypJ:0≤ -l+2*s-o) (hypQ:0≤ -xr∨0≤ -yr)
 (hypS:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypa0:0≤ k-2*a-4*R+4*H-2*xr) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (hypa9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypb0:0≤ 4-rA) (hypb1:0≤ 1+4*T+π₀)
 (hypb4:0≤ -R-T+v+rA) (hypb6:0≤ -a-2*d+3*o+i) (hypb7:0≤ 1+4*R-e+π₀)
 (hypc6:0≤ 1-i-H) (hypd0:0≤ -k-2*z∨0≤ -4+k+2*z) (hypd6:0≤ -2*d+o)
 (hypd7:0≤ -1-R∨0≤ R) (hypd9:0≤ -i∨0≤ -1+i) (hype4:0≤ -a+o+yy-R+g-zz)
 (hype6:0≤ -z∨0≤ -1+z) (hype7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr) (hypextra32s2:k+2*i-m≤ 0∨1≤ k+2*i-m)
 (hypextra38s2:zz-rZ≤ 0∨8≤ zz-rZ) (hypextra42s1:zz-g+yy-rA≤ -8∨0≤ zz-g+yy-rA) (hypextra6s2:R-T+rA≤ 0∨8≤ R-T+rA)
 (hypextra9s2:yy≤ 0∨4≤ yy) (hypf:0≤ yy) (hypf7:0≤ z)
 (hypg6:0≤ -g∨0≤ -yy) (hyph:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v) (hyph6:0≤ -2*l+4*i+3*m)
 (hyph7:0≤ xr-yr∨0≤ xr) (hypj:0≤ H) (hypk6:0≤ a-o-yy+R-g+zz)
 (hyploZ:0≤rZ) (hypm2:0≤ b) (hypn4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr)
 (hypoddz:rZ≤0∨xr≤zz) (hypq:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypr:0≤ 1+2*d-o)
 (hypt:0≤ 1-z) (hypu:0≤ k+3*i+T) (hypw:0≤ i)
 (hypx:0≤ g) (hypy:0≤ a-z):0≤5*k+a+o+16*i+2*yy+4*H-T+4*v:=by
 by_contra! hneg
 have hyptargetBad:5*k+a+o+16*i+2*yy+4*H-T+4*v≤ -1:=by clear * - hneg;omega
 rcases hypQ with hypQ|hypQ;{exact blockFourFlat63_0 hypA hypC hypD hypI hypJ hypQ hypS hypa0 hypa1 hypb0 hypb4 hypb6 hypb7 hypc6 hypd0 hypd6 hypd7 hypd9 hype4 hype7 hypextra42s1 hypextra6s2 hypextra9s2 hypf hypf7 hyph hyph6 hyph7 hypj hypk6 hypm2 hypn4 hypq hypr hypt hyptargetBad hypu hypw hypx hypy};{rcases hyph7 with hyph7|hyph7;{exact blockFourFlat63_1 hypA hypC hypD hypI hypJ hypQ hypS hypa0 hypa1 hypa9 hypb0 hypb1 hypb4 hypb6 hypb7 hypc6 hypd0 hypd6 hypd9 hype4 hype6 hype7 hypextra32s2 hypextra38s2 hypextra42s1 hypextra6s2 hypextra9s2 hypf hypf7 hypg6 hyph hyph6 hyph7 hypj hypk6 hyploZ hypm2 hypn4 hypoddz hypq hypr hypt hyptargetBad hypu hypw hypx hypy};{exact blockFourFlat63_2 hypA hypC hypD hypI hypJ hypQ hypS hypa0 hypa9 hypb0 hypb1 hypb4 hypb6 hypb7 hypc6 hypd0 hypd6 hypd9 hype4 hype6 hype7 hypextra32s2 hypextra38s2 hypextra42s1 hypextra6s2 hypextra9s2 hypf hypf7 hypg6 hyph hyph6 hyph7 hypj hypk6 hyploZ hypm2 hypn4 hypoddz hypq hypr hypt hyptargetBad hypu hypw hypx hypy}}

section
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63kf {w₀:ℤ} (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w₀) (pr:Prior .four k l s a d o i b yy P R H T v)
 (aux:FourAt63 true (k+4*H) o l a g yy R T w):
 0≤5*k+a+o+16*i+2*yy+4*H-T+4*v:=by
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
 have extra:=aux xr yr uu zz ex ey eu ez
 change xr%4=0 ∧ yr%4=0 ∧ zz%4=0 ∧ uu%8=0 ∧ (zz%8≤0 ∨ xr≤zz) at extra
 obtain ⟨dx,dy4,dz,du,oz⟩:=extra
 refine fourFlatTree63 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (zz:=zz) (rA:=((R-T)%8)) (rZ:=(zz%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - ey;omega
 ·clear * - r11;omega
 ·clear * - r0;omega
 ·clear * - ex;omega
 ·clear * - r45;omega
 ·clear * - tz;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - ex;omega
 ·clear * - r12 r8;omega
 ·clear * - r20 r8;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r24;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r39;omega
 ·clear * - r35;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ez;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - du eu ez op;omega
 ·clear * - op;omega
 ·clear * - op red;omega
 ·clear * - r17;omega
 ·clear * - ;omega
 ·clear * - red;omega
 ·clear * - pe;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - tx;omega
 ·clear * - r34;omega
 ·clear * - ez;omega
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - ex ey je op we;omega
 ·exact oz
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - r38;omega
 ·clear * - r0;omega
 ·clear * - r27;omega
 ·clear * - r5;omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
