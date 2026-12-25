import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66bpb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (r:0≤ z)
 (b0:0≤ m)
 (x:0≤ k+2*i-m)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (d1:0≤ -g∨0≤ -yy)
 (M:0≤ -l+2*s-o)
 (b6:0≤ 1+2*d+i)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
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
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusparK:0≤ -k-2∨0≤ k)
 (plusparK2:0≤ -k∨0≤ k-2):
 0≤1*k+2*o+4*i-2*T+2*v:=by
 by_contra! bad62
 rcases a2 with a2|a2
 ·linarith only[L,a2,b1,bad62,j,x]
 ·rcases plusaug24 with plusaug24|plusaug24
  ·linarith only[a2,a9,b0,bad62,h,plusaug24,x]
  ·rcases plusaug80 with plusaug80|plusaug80
   ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
    ·rcases D with D|D
     ·linarith only[D,I,b6,plusaug2]
     ·rcases q with q|q
      ·rcases rowX63 with rowX63|rowX63
       ·rcases plusaug37 with plusaug37|plusaug37
        ·linarith only[a2,a9,bad62,c7,h,plusaug37]
        ·linarith only[D,rowX63,a2,a9,b5,b7,bad62,h,plusaug2,plusaug24,plusaug37,q]
       ·rcases plusaug37 with plusaug37|plusaug37
        ·linarith only[a2,a9,bad62,c7,h,plusaug37]
        ·linarith only[D,rowX63,a2,a9,b5,b7,bad62,plusaug2,plusaug24,plusaug37,q]
      ·linarith only[D,M,Q,a2,a6,a9,b5,bad62,h,plusaug2,plusaug80,q]
    ·linarith only[plusaug2,plusaug24]
    ·rcases d1 with d1|d1
     ·linarith only[d1,plusaug2]
     ·rcases q with q|q
      ·rcases D with D|D
       ·rcases f2 with f2|f2
        ·rcases plusparK with plusparK|plusparK
         ·linarith only[A,a8,b6,bad62,c7,d1,f2,h,h9,old62,plusaug2,plusaug26,plusparK,q]
         ·linarith only[D,a2,a9,b6,bad62,c7,h,plusparK]
        ·linarith only[A,B,D,M,P,a2,a9,b6,bad62,d1,f2,h,h9,plusaug80,q]
       ·rcases f2 with f2|f2
        ·linarith only[D,a2,a8,a9,bad62,c7,d1,f2,h,h9,j,old62,plusaug2]
        ·linarith only[B,D,M,a6,b0,bad62,d1,f2,h9,j,plusaug24,plusaug80,x]
      ·rcases f2 with f2|f2
       ·rcases D with D|D
        ·linarith only[A,D,M,a2,a9,b6,bad62,h,plusaug2,plusaug80,q]
        ·linarith only[D,a2,a8,a9,bad62,c7,d1,f2,h,h9,j,old62,plusaug2]
       ·rcases D with D|D
        ·linarith only[A,D,M,a2,a9,b6,bad62,h,plusaug2,plusaug80,q]
        ·linarith only[B,D,M,a6,b0,bad62,d1,f2,h9,j,plusaug24,plusaug80,x]
   ·rcases plusaug37 with plusaug37|plusaug37
    ·linarith only[a2,a9,bad62,c7,h,plusaug37]
    ·rcases plusparK2 with plusparK2|plusparK2
     ·rcases D with D|D
      ·rcases plusparK with plusparK|plusparK
       ·linarith only[D,c7,e4,h,plusaug26,plusaug80,plusparK,r,u]
       ·linarith only[D,a2,a9,b6,bad62,c7,h,plusparK]
      ·rcases rowX63 with rowX63|rowX63
       ·rcases a0 with a0|a0
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·rcases q with q|q
          ·linarith only[I,rowX63,a0,a2,a9,b7,bad62,e4,plusaug2,plusaug24,plusaug37,plusaug80,plusparK2,q,r,u]
          ·linarith only[I,M,Q,a0,e4,h,plusaug2,plusaug80,plusparK2,q,r,u]
         ·linarith only[plusaug2,plusaug24]
         ·rcases q with q|q
          ·linarith only[D,I,rowX63,a0,a2,a9,b7,bad62,plusaug24,plusaug37,plusparK2,q]
          ·linarith only[D,I,M,rowX63,a0,b7,bad62,e4,h,j,plusaug2,plusaug24,plusaug37,plusparK2,q,r,u]
        ·linarith only[A,rowX63,a0,b5,b7,bad62,c7,e4,h,j,plusaug37,plusaug80,plusparK2,r,u]
       ·linarith only[D,I,rowX63,b7,bad62,e4,h,j,plusaug24,plusaug37,plusaug80,r,u,x]
     ·linarith only[a2,a6,a9,bad62,c7,h,plusparK2]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66bpb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤1*k+2*o+4*i-2*T+2*v:=by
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
 refine tree66bpb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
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
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
