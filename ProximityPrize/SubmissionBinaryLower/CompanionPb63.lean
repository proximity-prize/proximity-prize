import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (u:0≤ b)
 (I:0≤ -i+e)
 (A:0≤ 1-i-H)
 (P:0≤ a)
 (h4:0≤ a-z)
 (b0:0≤ m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (b1:0≤ 2*a+2*i+4*R+m)
 (q:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (D:0≤ -1-d∨0≤ d)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusred:0≤ -g∨0≤ -yy):
 0≤k+a-d+2*o-z+4*i-2*T+2*v:=by
 by_contra! bad62
 rcases a2 with a2|a2
 ·linarith only[L,V,a2,b0,b1,bad62,h4,h6,j,x]
 ·rcases plusaug80 with plusaug80|plusaug80
  ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
   ·rcases D with D|D
    ·linarith only[D,I,P,c7,h,plusaug2]
    ·linarith only[D,a2,a9,b0,bad62,h,h6,x]
   ·linarith only[a2,a9,b0,bad62,h,h4,h6,plusaug2,x]
   ·rcases q with q|q
    ·rcases D with D|D
     ·rcases f2 with f2|f2
      ·rcases plusred with plusred|plusred
       ·linarith only[plusaug2,plusred]
       ·linarith only[D,a2,a8,a9,bad62,c7,f2,h,h4,h9,j,old62,plusaug2,plusred]
      ·rcases plusred with plusred|plusred
       ·linarith only[plusaug2,plusred]
       ·linarith only[A,B,D,M,P,a2,a9,bad62,c7,f2,h,h4,h9,plusaug80,plusred,q]
     ·linarith only[D,a2,a9,b0,bad62,h,h6,x]
    ·rcases D with D|D
     ·linarith only[A,D,M,P,a2,a9,bad62,c7,h,h4,plusaug2,plusaug80,q]
     ·linarith only[D,a2,a9,b0,bad62,h,h6,x]
  ·rcases D with D|D
   ·linarith only[D,a2,a9,bad62,c7,e4,h,h4,plusaug26,plusaug80,u]
   ·linarith only[D,a2,a9,b0,bad62,h,h6,x]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤k+a-d+2*o-(a%2)+4*i-2*T+2*v:=by
 have old62:=row_b r pr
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
 refine tree63pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
