import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.CompanionPbLeaf63_0
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem bTree63 {k l s a d o z i b R H T v g e m π₀ xr yr rA:ℤ}
 (hypB:0≤ l+2*a-o+4*R-2*g+2*yr) (hypI:0≤ -i+e) (hypL:0≤ 1-rA)
 (hypM:0≤ -l+2*s-o) (hypN:0≤ -k+2*a+4*R-4*H+2*xr) (hypQ:0≤ g)
 (hypV:0≤ -2*d+o) (hypX:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypa0:0≤ -H∨0≤ -1+H)
 (hypa2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA) (hypa6:0≤ i) (hypa9:0≤ -R-T+v+rA)
 (hypb0:0≤ m) (hypb7:0≤ 1+4*R-e+π₀) (hypcutRPzPoN2dPrAFrom2A2:R+z+o-2*d+rA≤ 0∨2≤ R+z+o-2*d+rA)
 (hypcutaP2RNzN2rAFrom2A0:a+2*R-z-2*rA≤ -4∨-2≤ a+2*R-z-2*rA) (hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1:k+2*o-4*d+a-z+2*R+4*i-2*rA≤ -2∨0≤ k+2*o-4*d+a-z+2*R+4*i-2*rA) (hypd6:0≤ xr-yr∨0≤ xr)
 (hype4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (hypf1:0≤ k-2*a-4*R+4*H-2*xr) (hyph:0≤ -a-2*d+3*o+i)
 (hyph4:0≤ a-z) (hyph8:0≤ 1-z) (hypp:0≤ -xr∨0≤ -yr)
 (hypu:0≤ b) (hypw:0≤ H) (hypx:0≤ k+2*i-m):0≤k+a-4*d+2*o-z+4*i-2*T+2*v:=by
 by_contra! hneg
 have hyptargetBad:k+a-4*d+2*o-z+4*i-2*T+2*v≤ -1:=by clear * - hneg;omega
 exact blockPb63_0 hypB hypI hypL hypM hypN hypQ hypV hypX hypa0 hypa2 hypa6 hypa9 hypb0 hypb7 hypcutRPzPoN2dPrAFrom2A2 hypcutaP2RNzN2rAFrom2A0 hypcutkP2oN4dPaNzP2RP4iN2rAFrom2A1 hypd6 hype4 hypf1 hyph hyph4 hyph8 hypp hyptargetBad hypu hypw hypx

section
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63b (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤k+a-4*d+2*o-(a%2)+4*i-2*T+2*v:=by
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine bTree63 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - ey;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ex;omega
 ·clear * - r27;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - r0;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r9;omega
 ·clear * - r39;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - tx;omega
 ·clear * - previous;omega
 ·clear * - ex;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - tz;omega
 ·clear * - r3;omega
 ·clear * - r34;omega
 ·clear * - r11;omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
