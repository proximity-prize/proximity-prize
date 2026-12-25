import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (u:0≤ k+3*i+T)
 (b1:0≤ 1+4*T+π₀)
 (c1:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (Q:0≤ -xr∨0≤ -yr)
 (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (d0:0≤ -k-2*z∨0≤ -4+k+2*z)
 (m8:0≤ -4-k+2*a∨0≤ k-2*a)
 (d9:0≤ -i∨0≤ -1+i)
 (c5:0≤ -rA∨0≤ -4+rA)
 (n3:0≤ -k+2*a∨0≤ -4+k-2*a)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (plusplG:0≤ -(g-yy)∨0≤ (g-yy)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail28:0≤ -(xr+(1)*(R-T-rA))+(-8)∨0≤ (xr+(1)*(R-T-rA))-(0))
 (plustail29:0≤ -(xr+(1)*(R-T-rA))+(0)∨0≤ (xr+(1)*(R-T-rA))-(8)):
 0≤3*k+2*a-4*z+12*i+2*v:=by
 by_contra! bad62
 rcases d0 with d0|d0
 ·rcases plustail28 with plustail28|plustail28
  ·linarith only[C,I,b0,b4,bad62,d0,j,p9,plustail28]
  ·rcases plusplX with plusplX|plusplX
   ·linarith only[b4,bad62,d0,plusplX,plustail28,u,y]
   ·linarith only[C,a0,b0,b3,b4,bad62,c1,c6,d0,e0,g9,plusplX,u]
 ·rcases plustail28 with plustail28|plustail28
  ·linarith only[I,b0,b4,bad62,d0,j,plustail28,t,w]
  ·rcases plusplG with plusplG|plusplG
   ·rcases g6 with g6|g6
    ·rcases rowX63 with rowX63|rowX63
     ·rcases plusplX with plusplX|plusplX
      ·rcases plustail29 with plustail29|plustail29
       ·rcases c5 with c5|c5
        ·linarith only[I,b4,bad62,c5,d0,j,plustail29,t,w]
        ·rcases n3 with n3|n3
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·rcases d9 with d9|d9
           ·linarith only[a0,c5,c6,d9,n3,plusparA2,plusplX,plustail28,u]
           ·linarith only[I,b0,b4,bad62,d0,d9,j,plustail29,t]
          ·rcases m8 with m8|m8
           ·linarith only[b4,bad62,m8,plusplX,plustail28,t,u]
           ·linarith only[I,b0,b4,bad62,j,m8,plusparA2,plustail29,t,w]
          ·linarith only[b4,bad62,n3,plusparA2,plusplX,plustail28,u]
         ·linarith only[I,b0,b4,bad62,d0,j,n3,plustail29,w,y]
       ·linarith only[I,b0,b4,bad62,j,plusplX,plustail29,t,u,w,y]
      ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
       ·linarith only[rowX63,a0,b0,b3,b4,bad62,c1,d6,f3,g6,g9,plusparA2,plusplX,t,u,w]
       ·rcases plustail29 with plustail29|plustail29
        ·linarith only[C,a0,b0,b3,b4,bad62,c1,g9,plusplX,plustail29,t,w]
        ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
         ·linarith only[C,a0,b1,b3,b4,bad62,c1,g9,plusaug33,plusparA2,plusplX,plustail29,t,w]
         ·linarith only[rowX63,a0,b0,b1,b3,b4,bad62,d6,f3,g6,g9,plusaug33,plustail29,t,u,w]
         ·linarith only[C,rowX63,a0,b1,b3,b4,bad62,c1,d6,f3,g6,g9,plusaug33,plustail29,t,w]
       ·linarith only[C,rowX63,a0,b0,b3,b4,bad62,c1,d6,f3,g6,g9,plusparA2,plusplX,u,w]
     ·rcases plusplX with plusplX|plusplX
      ·rcases plustail29 with plustail29|plustail29
       ·rcases n3 with n3|n3
        ·rcases c5 with c5|c5
         ·linarith only[I,b4,bad62,c5,d0,j,plustail29,t,w]
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·rcases d9 with d9|d9
           ·linarith only[a0,c5,c6,d9,n3,plusparA2,plusplX,plustail28,u]
           ·linarith only[I,b0,b4,bad62,d0,d9,j,plustail29,t]
          ·rcases m8 with m8|m8
           ·linarith only[b4,bad62,m8,plusplX,plustail28,t,u]
           ·linarith only[I,b0,b4,bad62,j,m8,plusparA2,plustail29,t,w]
          ·linarith only[b4,bad62,n3,plusparA2,plusplX,plustail28,u]
        ·linarith only[I,b0,b4,bad62,d0,j,n3,plustail29,w,y]
       ·linarith only[I,b0,b4,bad62,j,plusplX,plustail29,t,u,w,y]
      ·linarith only[rowX63,a0,b0,b3,b4,bad62,c1,d6,g6,g9,plusplX,t,u,w,y]
    ·rcases plusplX with plusplX|plusplX
     ·rcases plustail29 with plustail29|plustail29
      ·rcases n3 with n3|n3
       ·rcases c5 with c5|c5
        ·linarith only[I,b4,bad62,c5,d0,j,plustail29,t,w]
        ·rcases d9 with d9|d9
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[a0,c5,c6,d9,n3,plusparA2,plusplX,plustail28,u]
          ·rcases m8 with m8|m8
           ·linarith only[b4,bad62,m8,plusplX,plustail28,t,u]
           ·linarith only[I,b0,b4,bad62,j,m8,plusparA2,plustail29,t,w]
          ·linarith only[b4,bad62,n3,plusparA2,plusplX,plustail28,u]
         ·linarith only[I,b0,b4,bad62,d0,d9,j,plustail29,t]
       ·linarith only[I,b0,b4,bad62,d0,j,n3,plustail29,w,y]
      ·linarith only[I,b0,b4,bad62,j,plusplX,plustail29,t,u,w,y]
     ·rcases rowX63 with rowX63|rowX63
      ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
       ·linarith only[rowX63,a0,b0,b3,b4,bad62,c1,d6,f3,g6,g9,plusparA2,plusplG,plusplX,t,u,w]
       ·rcases plustail29 with plustail29|plustail29
        ·linarith only[C,a0,b0,b3,b4,bad62,c1,g9,plusplX,plustail29,t,w]
        ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
         ·linarith only[C,a0,b1,b3,b4,bad62,c1,g9,plusaug33,plusparA2,plusplX,plustail29,t,w]
         ·linarith only[rowX63,a0,b0,b1,b3,b4,bad62,d6,f3,g6,g9,plusaug33,plusplG,plustail29,t,u,w]
         ·linarith only[C,rowX63,a0,b1,b3,b4,bad62,c1,d6,f3,g6,g9,plusaug33,plusplG,plustail29,t,w]
       ·linarith only[C,rowX63,a0,b0,b3,b4,bad62,c1,d6,f3,g6,g9,plusparA2,plusplG,plusplX,u,w]
      ·linarith only[rowX63,a0,b0,b3,b4,bad62,c1,d6,g6,g9,plusplG,plusplX,t,u,w,y]
   ·rcases b2 with b2|b2
    ·rcases Q with Q|Q
     ·rcases plustail29 with plustail29|plustail29
      ·rcases n3 with n3|n3
       ·rcases c5 with c5|c5
        ·linarith only[I,b4,bad62,c5,d0,j,plustail29,t,w]
        ·rcases d9 with d9|d9
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[Q,a0,c5,c6,d9,n3,plusparA2,plustail28,u]
          ·rcases m8 with m8|m8
           ·linarith only[Q,b4,bad62,m8,plustail28,t,u]
           ·linarith only[I,b0,b4,bad62,j,m8,plusparA2,plustail29,t,w]
          ·linarith only[Q,b4,bad62,n3,plusparA2,plustail28,u]
         ·linarith only[I,b0,b4,bad62,d0,d9,j,plustail29,t]
       ·linarith only[I,b0,b4,bad62,d0,j,n3,plustail29,w,y]
      ·linarith only[I,Q,b0,b4,bad62,j,plustail29,t,u,w,y]
     ·linarith only[A,Q,a0,b0,b2,b4,b6,bad62,c6,f,plusplG,plustail28,r,t,u,w,y]
    ·rcases Q with Q|Q
     ·rcases plustail29 with plustail29|plustail29
      ·rcases n3 with n3|n3
       ·rcases c5 with c5|c5
        ·linarith only[I,b4,bad62,c5,d0,j,plustail29,t,w]
        ·rcases d9 with d9|d9
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[Q,a0,c5,c6,d9,n3,plusparA2,plustail28,u]
          ·rcases m8 with m8|m8
           ·linarith only[Q,b4,bad62,m8,plustail28,t,u]
           ·linarith only[I,b0,b4,bad62,j,m8,plusparA2,plustail29,t,w]
          ·linarith only[Q,b4,bad62,n3,plusparA2,plustail28,u]
         ·linarith only[I,b0,b4,bad62,d0,d9,j,plustail29,t]
       ·linarith only[I,b0,b4,bad62,d0,j,n3,plustail29,w,y]
      ·linarith only[I,Q,b0,b4,bad62,j,plustail29,t,u,w,y]
     ·linarith only[A,Q,b0,b2,b4,b6,bad62,f,plusplG,r,t,u,w,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤3*k+2*a-4*(a%2)+12*i+2*v:=by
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
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine tree64fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r23 r6;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
