import ProximityPrize.SubmissionBinaryLower.CompanionEight63
import ProximityPrize.SubmissionBinaryLower.CompanionEight65
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66beight {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (w:0≤ H)
 (B:0≤ 1-z)
 (y:0≤ k+2*i-m)
 (v:0≤ -l+2*s-o)
 (D:0≤ 2*a+2*i+4*R+m)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusnnI:0≤ i):
 0≤7*k-5*l+1*s+2*a+3*d-5*o-4*z+26*i-8*b+1*R+4*H:=by
 by_contra! bad62
 rcases plusaug30 with plusaug30|plusaug30
 ·rcases c5 with c5|c5
  ·linarith only[B,a4,b2,bad62,c5,plusaug30,plusnnI,v,w]
  ·linarith only[D,E,bad62,c5,old62,v,y]
 ·linarith only[B,bad62,old62,plusaug30,v,w]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66beight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0≤7*k-5*l+1*s+2*a+3*d-5*o-4*(a%2)+26*i-8*b+1*R+4*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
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
 refine tree66beight (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r34;omega
 ·clear * - ;omega
 ·clear * - r11;omega
 ·clear * - r45;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - r3 r0;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
