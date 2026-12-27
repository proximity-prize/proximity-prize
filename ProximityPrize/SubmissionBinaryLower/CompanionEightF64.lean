import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

set_option linter.all false

set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64eightF {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz fee:ℤ}
 (w:0≤ H)
 (G:0≤ a-z)
 (V:0≤ z)
 (B:0≤ 1-z)
 (d2:0≤ m)
 (b6:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (b8:0≤ 1+2*d-o)
 (a7:0≤ -a-2*d+3*o+i)
 (a2:0≤ -g∨0≤ -yy)
 (p:0≤ -s∨0≤ l-2*s+o)
 (W:0≤ k+3*i+T)
 (D:0≤ 2*a+2*i+4*R+m)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ a-o+2*R-T-2*g+uu)
 (d1:0≤ -a+o+yy-R+g-zz)
 (b9:0≤ -uu+zz∨0≤ -yr+zz)
 (d3:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusgflat3:0≤ 0-g+yy∨0≤ g-yy-8)
 (plusnnI:0≤ i):
 0≤7*k-9*s+2*a+3*d-2*z+24*i-8*b+1*R+2*H:=by
 by_contra! bad62
 rcases plusaug30 with plusaug30|plusaug30
 ·rcases p with p|p
  ·rcases c5 with c5|c5
   ·linarith only[B,G,a4,b8,bad62,c5,d2,d3,p,plusaug30,plusnnI,w,y]
   ·linarith only[D,E,G,b8,bad62,c5,d2,d3,p,plusaug30,plusnnI,w,y]
  ·linarith only[D,b2,bad62,old62,p,plusaug30,y]
 ·rcases p with p|p
  ·rcases a2 with a2|a2
   ·linarith only[B,D,G,a2,b6,b8,bad62,d2,p,plusaug29,plusaug30,w,y]
   ·rcases plusgflat3 with plusgflat3|plusgflat3
    ·linarith only[B,D,G,a2,b6,b8,bad62,d2,p,plusaug29,plusaug30,plusgflat3,w,y]
    ·rcases b9 with b9|b9
     ·linarith only[G,W,a7,b8,b9,bad62,d1,d2,d3,d6,p,plusaug29,plusaug30,plusgflat3,w,y]
     ·linarith only[G,V,a2,a7,b8,b9,bad62,d0,d1,d2,old62,p,plusaug29,plusaug30,w,y]
  ·linarith only[B,bad62,old62,p,plusaug30,w]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64eightF (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v) {flag:Bool}
 (det0:BonusSite64 .eight flag false (k+4*H) o l a g yy R T v w fee):
 0≤7*k-9*s+2*a+3*d-2*(a%2)+24*i-8*b+1*R+2*H:=by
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail64,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂⟩:=det
 refine tree64eightF (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - red;omega
 ·clear * - r47;omega
 ·clear * - r38;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
