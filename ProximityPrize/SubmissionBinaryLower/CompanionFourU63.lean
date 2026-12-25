import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (m3:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -xr∨0≤ -yr)
 (c9:0≤ uu-zz∨0≤ -yr+uu)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (d9:0≤ -i∨0≤ -1+i)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug26:0≤ 1-i)
 (plushirestU:0≤ 4-restU)
 (plushirestZ:0≤ 4-restZ)
 (plusintz:0≤ -z∨0≤ z-1)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plustail2:0≤ -(rA-restZ+restU)+(0)∨0≤ (rA-restZ+restU)-(8))
 (plustail35:0≤ -(yr+(-1)*(uu-restU))+(0)∨0≤ (yr+(-1)*(uu-restU))-(8))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0)∨0≤ (g-yy+(-1)*(R-T-rA))-(8)):
 0≤2*k-s+a+d+6*i+v:=by
 by_contra! bad62
 rcases g0 with g0|g0
 ·linarith only[C,L,b0,b6,bad62,c1,g0,m2,p7,p9,r,score62,t,y]
 ·rcases m3 with m3|m3
  ·rcases c9 with c9|c9
   ·rcases plustail75 with plustail75|plustail75
    ·rcases Q with Q|Q
     ·linarith only[I,N,Q,b4,b6,bad62,c9,g0,j,k6,m2,p7,plustail75,r,score62,t,u,y]
     ·linarith only[A,I,N,Q,a5,b4,b6,bad62,c1,c9,f3,g0,j,k6,m3,plustail75,r,score62,u,y]
    ·rcases plusintz with plusintz|plusintz
     ·rcases n with n|n|n
      ·rcases Q with Q|Q
       ·rcases j0 with j0|j0
        ·rcases c5 with c5|c5
         ·linarith only[C,I,Q,b4,b6,bad62,c1,c5,j,j0,r,score62,u,y]
         ·linarith only[Q,a0,c5,c6,e0,f7,g0,j0,plusaug26,u]
        ·linarith only[I,L,b4,b6,bad62,e0,g0,j,j0,n,r,score62,u,y]
       ·linarith only[A,J,L,Q,b0,b6,bad62,f,plusintz,plustail75,r,score62,w,y]
      ·rcases Q with Q|Q
       ·rcases c5 with c5|c5
        ·linarith only[C,I,Q,b4,b6,bad62,c1,c5,j,plusintz,r,score62,u,w,y]
        ·linarith only[I,Q,b4,b6,bad62,c5,e0,f,g0,j,n,plusaug26,r,u]
       ·linarith only[A,C,J,L,Q,b0,b6,bad62,f,g0,n,p9,plustail75,r,u]
      ·linarith only[C,L,b0,b6,bad62,c1,e0,f,g0,n,plusaug26,plustail75,r,u]
     ·rcases n with n|n|n
      ·linarith only[b4,b6,bad62,g0,n,plusaug26,plusintz,r,u,y]
      ·rcases Q with Q|Q
       ·linarith only[I,Q,b4,b6,bad62,f,g0,j,n,plusaug26,plusintz,r,score62,u,y]
       ·linarith only[A,C,J,L,Q,b0,b6,bad62,f,g0,n,p9,plustail75,r,u]
      ·linarith only[C,L,b0,b6,bad62,c1,f,g0,n,plusaug26,plusintz,plustail75,r,u,y]
   ·rcases plustail75 with plustail75|plustail75
    ·rcases g6 with g6|g6
     ·linarith only[A,C,I,J,L,N,a5,b4,bad62,c1,c9,g0,g6,j,m3,r,score62,y]
     ·rcases n with n|n|n
      ·linarith only[I,N,b4,bad62,c9,e0,g6,j,m3,n,plustail75,r,score62,u,y]
      ·linarith only[C,I,N,b4,bad62,c1,c9,e0,g6,j,m3,n,plusaug26,plustail75,r,score62,u,y]
      ·rcases Q with Q|Q<;>linarith only[I,L,N,Q,b4,bad62,c9,e0,g6,j,m3,n,plusaug26,plustail75,r,score62,u,y]
    ·rcases Q with Q|Q
     ·rcases j0 with j0|j0
      ·rcases c5 with c5|c5
       ·linarith only[C,I,Q,b4,b6,bad62,c1,c5,j,j0,r,score62,u,y]
       ·linarith only[Q,a0,c5,c6,e0,f7,g0,j0,plusaug26,u]
      ·rcases n with n|n|n
       ·linarith only[I,L,b4,b6,bad62,e0,g0,j,j0,n,r,score62,u,y]
       ·linarith only[I,L,Q,b4,b6,bad62,f,g0,j,j0,n,r,u,y]
       ·linarith only[I,L,Q,b0,b6,bad62,f,g0,j,j0,n,plustail75,r,u,y]
     ·linarith only[A,J,L,Q,a5,b0,b6,bad62,c6,f,g0,m2,p7,plustail75,r,score62,u,y]
  ·rcases c9 with c9|c9
   ·rcases plustail75 with plustail75|plustail75
    ·rcases n with n|n|n
     ·linarith only[C,N,b4,b6,bad62,c1,c9,k6,n,plustail75,r,score62,u,w,y]
     ·linarith only[C,N,b4,b6,bad62,c1,c9,f,f3,k6,n,plustail75,r,score62,u,y]
     ·linarith only[C,N,b4,b6,bad62,c1,c9,f,k6,m2,n,p7,plustail75,r,score62,t,u,y]
    ·rcases plusintz with plusintz|plusintz
     ·rcases n with n|n|n
      ·rcases Q with Q|Q
       ·rcases j0 with j0|j0
        ·rcases c5 with c5|c5
         ·linarith only[C,I,Q,b4,b6,bad62,c1,c5,j,j0,r,score62,u,y]
         ·linarith only[Q,a0,c5,c6,e0,f7,g0,j0,plusaug26,u]
        ·linarith only[I,L,b4,b6,bad62,e0,g0,j,j0,n,r,score62,u,y]
       ·linarith only[A,J,L,Q,b0,b6,bad62,f,plusintz,plustail75,r,score62,w,y]
      ·rcases Q with Q|Q
       ·rcases c5 with c5|c5
        ·linarith only[C,I,Q,b4,b6,bad62,c1,c5,j,plusintz,r,score62,u,w,y]
        ·linarith only[I,Q,b4,b6,bad62,c5,e0,f,g0,j,n,plusaug26,r,u]
       ·linarith only[A,C,J,L,Q,b0,b6,bad62,f,g0,n,p9,plustail75,r,u]
      ·linarith only[C,L,b0,b6,bad62,c1,e0,f,g0,n,plusaug26,plustail75,r,u]
     ·rcases n with n|n|n
      ·linarith only[b4,b6,bad62,g0,n,plusaug26,plusintz,r,u,y]
      ·rcases Q with Q|Q
       ·linarith only[I,Q,b4,b6,bad62,f,g0,j,n,plusaug26,plusintz,r,score62,u,y]
       ·linarith only[A,C,J,L,Q,b0,b6,bad62,f,g0,n,p9,plustail75,r,u]
      ·linarith only[C,L,b0,b6,bad62,c1,f,g0,n,plusaug26,plusintz,plustail75,r,u,y]
   ·rcases c5 with c5|c5
    ·rcases d9 with d9|d9
     ·linarith only[C,b4,b6,bad62,c1,c5,d9,e0,f7,m2,p7,r,u]
     ·rcases plusintz with plusintz|plusintz
      ·rcases plusaug198 with plusaug198|plusaug198
       ·rcases Q with Q|Q
        ·linarith only[C,I,Q,b4,b6,bad62,c1,c5,d9,j,plusintz,r,score62,u,y]
        ·linarith only[A,C,Q,b4,b6,bad62,c5,e0,f,f7,h6,k6,m2,p7,plusaug198,plusaug26,plushirestZ,r,u]
       ·rcases g6 with g6|g6
        ·linarith only[A,J,N,b4,bad62,c1,c5,c9,d9,f3,g6,plusintz,r,score62,y]
        ·linarith only[A,C,J,N,b4,bad62,c1,c5,c9,e0,e4,f7,g6,m2,p7,plusaug198,plusaug26,pluslorestZ,r,u]
      ·linarith only[C,b4,b6,bad62,c1,c5,m2,p7,plusaug26,plusintz,r,u,y]
    ·rcases plustail2 with plustail2|plustail2
     ·rcases plusaug198 with plusaug198|plusaug198
      ·rcases plustail75 with plustail75|plustail75
       ·rcases n with n|n|n
        ·linarith only[N,b4,b6,bad62,c5,c9,e0,k6,m3,n,plusaug198,plusaug26,plushirestZ,plustail75,r,u]
        ·linarith only[A,J,N,c5,c9,n,plustail75]
        ·rcases j0 with j0|j0
         ·rcases Q with Q|Q
          ·linarith only[N,Q,a0,c5,c6,c9,e0,f7,j0,k6,m3,plusaug198,plusaug26,plushirestZ,plustail75,u]
          ·linarith only[A,J,Q,a0,b6,c6,e0,f,f7,j0,k6,n,plusaug198,plusaug26,plushirestZ,r,u]
         ·rcases plusintz with plusintz|plusintz
          ·linarith only[I,L,N,bad62,c9,j,j0,m3,n,plusintz,r,u,w,y]
          ·rcases d9 with d9|d9
           ·linarith only[L,b6,bad62,d9,f,k6,n,plusaug198,plushirestZ,plusintz,r,u,y]
           ·linarith only[I,L,N,bad62,c9,d9,j,j0,m3,n,r,t,u,y]
       ·rcases Q with Q|Q
        ·rcases j0 with j0|j0
         ·linarith only[Q,a0,c5,c6,e0,f7,g0,j0,plusaug26,u]
         ·rcases n with n|n|n
          ·linarith only[I,L,b4,b6,bad62,e0,g0,j,j0,n,r,score62,u,y]
          ·linarith only[I,L,Q,b4,b6,bad62,f,g0,j,j0,n,r,u,y]
          ·linarith only[I,L,Q,b0,b6,bad62,f,g0,j,j0,n,plustail75,r,u,y]
        ·linarith only[A,J,L,Q,a5,b0,b6,bad62,c6,f,g0,m2,p7,plustail75,r,score62,u,y]
      ·rcases g6 with g6|g6
       ·rcases rowX63 with rowX63|rowX63
        ·linarith only[A,N,rowX63,a5,b4,bad62,c5,c6,c9,d6,g0,g6,m3,score62,u,w,y]
        ·linarith only[A,J,L,N,rowX63,a5,b3,b4,bad62,c9,d6,g0,g6,h6,m3,score62,u,y]
       ·rcases rowX63 with rowX63|rowX63
        ·rcases Q with Q|Q
         ·linarith only[A,I,N,Q,rowX63,a5,b4,bad62,c5,c9,e4,g0,g6,j,plusaug198,pluslorestU,plustail2,r,score62,u,y]
         ·linarith only[A,J,Q,rowX63,a5,b4,bad62,c5,c6,d6,e0,e4,f7,g6,plusaug198,plusaug26,pluslorestU,plustail2,u]
        ·rcases plustail75 with plustail75|plustail75
         ·rcases Q with Q|Q
          ·linarith only[A,I,J,L,N,Q,a5,b4,bad62,c9,e4,g6,j,plusaug198,pluslorestU,plustail2,plustail75,r,score62,u,y]
          ·rcases j0 with j0|j0
           ·linarith only[A,D,J,Q,rowX63,a0,a5,b3,c5,c6,d6,e0,e4,f7,g6,h6,j0,plusaug198,pluslorestU,plustail2]
           ·linarith only[A,I,J,L,N,Q,a5,b4,bad62,c9,e4,g6,j,j0,plusaug198,pluslorestU,plustail2,r,u,y]
         ·linarith only[C,L,bad62,c1,e4,g6,plusaug198,pluslorestU,plustail2,plustail75,r,score62,t,u,w,y]
     ·rcases plustail35 with plustail35|plustail35
      ·rcases plusaug198 with plusaug198|plusaug198
       ·rcases plustail75 with plustail75|plustail75
        ·rcases n with n|n|n
         ·linarith only[N,b4,b6,bad62,e0,k6,m3,n,plusaug198,plusaug26,plustail2,plustail35,plustail75,r,u]
         ·linarith only[A,J,N,n,pluslorestZ,plustail2,plustail35,plustail75]
         ·linarith only[A,J,N,b0,n,pluslorestZ,plustail2,plustail35]
        ·rcases Q with Q|Q
         ·rcases j0 with j0|j0
          ·linarith only[Q,a0,c5,c6,e0,f7,g0,j0,plusaug26,u]
          ·rcases n with n|n|n
           ·linarith only[I,L,b4,b6,bad62,e0,g0,j,j0,n,r,score62,u,y]
           ·linarith only[I,L,Q,b4,b6,bad62,f,g0,j,j0,n,r,u,y]
           ·linarith only[A,J,N,b0,n,pluslorestZ,plustail2,plustail35]
         ·linarith only[A,J,L,Q,a5,b0,b6,bad62,c6,f,g0,m2,p7,plustail75,r,score62,u,y]
       ·rcases g6 with g6|g6
        ·linarith only[A,C,J,L,N,a5,b0,bad62,c1,c6,e0,f3,f7,g0,g6,pluslorestZ,plustail2,plustail35,r,score62]
        ·rcases Q with Q|Q
         ·linarith only[A,I,J,L,N,Q,a5,b0,bad62,e4,g0,g6,j,plusaug198,pluslorestZ,plustail2,plustail35,r,score62,u,y]
         ·linarith only[A,J,L,N,Q,b0,bad62,c1,e0,e4,f3,f7,g6,m2,p7,plusaug198,plusaug26,pluslorestZ,plustail2,plustail35,r]
      ·linarith only[c9,plushirestU,plustail35]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤2*k-s+a+d+6*i+v:=by
 have score62:=row62k r pr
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
 refine tree63fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restU:=((uu)%8)) (restZ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
