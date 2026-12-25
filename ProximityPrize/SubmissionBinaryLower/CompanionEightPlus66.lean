import ProximityPrize.SubmissionBinaryLower.CompanionEight63
import ProximityPrize.SubmissionBinaryLower.CompanionEight65
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 1)) (.v 6)) (.mul 10 (.v 7))) (.mul 2 (.v 2))) (.mul 4 (.v 8))) (.v 9)) (.mul 3 (.v 0))) (.mul 31 (.v 10))) (.mul 3 (.v 4)))
private noncomputable def fr3:FQ.R:=.lt (.add (.add (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.mul 7 (.v 1)) (.mul 5 (.v 6))) (.mul 1 (.v 7))) (.mul 2 (.v 2))) (.mul 3 (.v 8))) (.mul 5 (.v 9))) (.mul 4 (.v 0))) (.mul 26 (.v 10))) (.mul 8 (.v 11))) (.mul 1 (.v 3))) (.mul 4 (.v 4))) (.k 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 4)) (.v 1)) (.mul 2 (.v 0))) (.v 5))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 9))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 10))) (.mul 4 (.v 3))) (.v 12))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.v 5))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 7 (.v 1)) (.v 6)) (.mul 7 (.v 7))) (.mul 2 (.v 2))) (.mul 3 (.v 8))) (.v 9)) (.v 0)) (.mul 23 (.v 10))) (.mul 8 (.v 11))) (.v 4)) (.v 3))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 12))
private noncomputable def fr14:FQ.R:=.lt (.add (.add (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.mul 7 (.v 1)) (.mul 5 (.v 5))) (.mul 1 (.v 6))) (.mul 2 (.v 2))) (.mul 3 (.v 7))) (.mul 5 (.v 8))) (.mul 4 (.v 0))) (.mul 26 (.v 9))) (.mul 8 (.v 10))) (.mul 1 (.v 3))) (.mul 4 (.v 4))) (.k 0)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 7 (.v 1)) (.v 5)) (.mul 7 (.v 6))) (.mul 2 (.v 2))) (.mul 3 (.v 7))) (.v 8)) (.v 0)) (.mul 23 (.v 9))) (.mul 8 (.v 10))) (.v 4)) (.v 3))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 1))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 8))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8],[11,1,3,4,2,32,11,17,11]⟩]
private theorem frk0:FQ.allOk 12 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr9,fr10,fr3,fr11,fr12,fr7,fr13],[3,3,4,6,4,16,3]⟩]
private theorem frk1:FQ.allOk 13 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr14,fr15,fr16,fr17,fr8],[3,1,1,3,4,3]⟩]
private theorem frk2:FQ.allOk 11 frc2=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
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
  ·exact FQ.f12 frk0 0 ⟨B,a4,b2,bad62,c5,plusaug30,plusnnI,v,w,trivial⟩
  ·exact FQ.f13 frk1 0 ⟨D,E,bad62,c5,old62,v,y,trivial⟩
 ·exact FQ.f11 frk2 0 ⟨B,bad62,old62,plusaug30,v,w,trivial⟩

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
