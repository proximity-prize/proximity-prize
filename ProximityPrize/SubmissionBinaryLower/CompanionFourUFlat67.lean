import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67FourUFlat {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0≤ i)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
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
 (a8:0≤ -d+o-z+i)
 (u:0≤ k+3*i+T)
 (h6:0≤ -2*l+4*i+3*m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (Q:0≤ -xr∨0≤ -yr)
 (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (L:0≤ 4-R-T+v)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (e6:0≤ -z∨0≤ -1+z)
 (d9:0≤ -i∨0≤ -1+i)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (n4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv47:0≤ 0-(yr-2*uu)∨0≤ (yr-2*uu)-(8))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug26:0≤ 1-i)
 (pluscongrestU2:0≤ restU-(uu)+(-8)∨0≤ (uu)-restU-(0))
 (plushirestU:0≤ 4-restU)
 (plushirestZ:0≤ 4-restZ)
 (plusintrestZ:0≤ -restZ∨0≤ restZ-4)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0)∨0≤ (rA-restZ+restU)-(8)):
 0≤4*k-1*l+2*a-1*z+13*i+2*v:=by
 by_contra! bad62
 rcases plusplX with plusplX|plusplX
 ·rcases plusadv47 with plusadv47|plusadv47
  ·rcases g0 with g0|g0
   ·linarith only[C,I,J,L,a5,b0,b6,bad62,g0,j,p9,plusplX,t,w]
   ·rcases plustail2 with plustail2|plustail2
    ·rcases n4 with n4|n4
     ·rcases plusaug198 with plusaug198|plusaug198
      ·rcases b2 with b2|b2
       ·linarith only[I,J,b2,b4,b6,bad62,f,g0,j,plusaug14,plusplX,r,score62,u,y]
       ·rcases e6 with e6|e6
        ·linarith only[a0,b2,b4,bad62,c6,e6,f,g0,k6,n4,plusaug14,plusaug198,plusaug26,plushirestZ,plusplX,u,y]
        ·rcases e7 with e7|e7
         ·linarith only[a0,b2,b4,b6,bad62,c6,e7,f,g0,k6,plusaug198,plusaug26,plushirestZ,plusplX,r,t,u,y]
         ·rcases d9 with d9|d9
          ·linarith only[A,N,a8,b2,b4,bad62,d9,e6,f,g0,k6,n4,plusadv47,plusaug198,plushirestZ,plusplX,r,u,y]
          ·linarith only[A,I,L,N,b2,bad62,d9,e6,e7,j,plusadv47,u,y]
      ·rcases pluscongrestU2 with pluscongrestU2|pluscongrestU2
       ·linarith only[A,C,N,b4,bad62,h6,plusadv47,pluscongrestU2,plushirestU,plushirestZ,plustail2,u,y]
       ·rcases b2 with b2|b2
        ·linarith only[A,I,J,N,a5,a8,b2,b4,b6,bad62,e4,g0,j,plusadv47,plusaug198,pluslorestU,plusplX,plustail2,score62,u,y]
        ·rcases d9 with d9|d9
         ·linarith only[I,N,b2,b4,bad62,d9,g0,j,n4,pluscongrestU2,pluslorestU,plusplX,u,y]
         ·rcases g6 with g6|g6
          ·linarith only[A,I,J,L,N,b4,bad62,d6,d9,g0,g6,j,plusadv47,plusplX,score62,t,u,y]
          ·linarith only[A,I,J,L,N,b4,bad62,d6,d9,e4,g0,g6,j,plusadv47,plusaug198,pluslorestU,plusplX,plustail2,score62,t,u,y]
     ·rcases b2 with b2|b2
      ·linarith only[I,L,b2,b4,b6,bad62,e0,f,f7,g0,j,n4,r,u,w]
      ·linarith only[A,I,L,N,b2,bad62,e0,f7,j,n4,plusadv47,u,w]
    ·rcases pluscongrestU2 with pluscongrestU2|pluscongrestU2
     ·linarith only[A,C,L,N,bad62,h6,plusadv47,pluscongrestU2,plushirestU,u,y]
     ·rcases b2 with b2|b2
      ·linarith only[I,b2,b4,bad62,e0,f,g0,j,plusaug14,plusaug26,plushirestU,pluslorestZ,plusplX,plustail2,u,y]
      ·linarith only[I,L,N,b2,b4,bad62,e0,g0,j,plusaug26,pluscongrestU2,pluslorestZ,plusplX,plustail2,u,y]
  ·linarith only[L,P,bad62,c0,f3,h6,plusadv47,u,y]
 ·rcases Q with Q|Q
  ·linarith only[Q,plusplX]
  ·rcases plusadv47 with plusadv47|plusadv47
   ·rcases b2 with b2|b2
    ·linarith only[A,J,L,Q,a0,a5,b2,b3,b6,bad62,f,f3,g9,h6,plusplX,r,t,u,w]
    ·rcases n4 with n4|n4
     ·rcases g0 with g0|g0
      ·linarith only[A,C,J,L,Q,a0,a5,b0,b6,bad62,c6,f3,g0,h6,plusplX,w]
      ·rcases plustail2 with plustail2|plustail2
       ·rcases plusaug198 with plusaug198|plusaug198
        ·rcases e6 with e6|e6
         ·linarith only[A,Q,a0,b2,b6,c6,e6,f,k6,n4,plusaug14,plusaug198,plushirestZ,r,u]
         ·rcases d9 with d9|d9
          ·linarith only[L,a8,b2,bad62,d9,e6,f,k6,plusaug198,plushirestZ,r,u]
          ·rcases e7 with e7|e7
           ·linarith only[A,Q,a0,b2,b6,c6,e7,f,k6,plusaug198,plusaug26,plushirestZ,r,t,u,y]
           ·linarith only[A,I,L,N,b2,bad62,d9,e6,e7,j,plusadv47,u,y]
        ·rcases g6 with g6|g6
         ·rcases rowX63 with rowX63|rowX63
          ·linarith only[A,J,N,rowX63,a0,a5,b3,b4,bad62,d6,f3,g0,g6,g9,h6,plusadv47,plusplX,t,u,w]
          ·linarith only[A,L,N,Q,rowX63,a0,b3,bad62,d6,g6,g9,h6,plusadv47,plusplX,u,y]
         ·rcases plusintrestZ with plusintrestZ|plusintrestZ
          ·linarith only[A,C,Q,b4,bad62,f3,h6,plusintrestZ,pluslorestU,plustail2,u,y]
          ·rcases rowX63 with rowX63|rowX63
           ·linarith only[L,rowX63,b2,bad62,d6,e4,g6,plusaug198,plusintrestZ,t,u,w]
           ·rcases e6 with e6|e6
            ·linarith only[A,D,J,Q,rowX63,a0,a5,b3,c6,d6,e4,e6,g6,h6,n4,plusaug198,plusintrestZ,y]
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·linarith only[A,D,J,Q,rowX63,a0,a5,b3,d6,e4,g6,h6,n4,plusaug0,plusaug198,plusintrestZ,t,y]
             ·linarith only[A,L,N,Q,rowX63,a0,b3,bad62,d6,g9,h6,plusadv47,plusaug0,plusplX,u,y]
             ·linarith only[A,D,J,L,N,Q,rowX63,a5,b3,bad62,c6,e4,e6,g6,h6,plusadv47,plusaug0,plusaug198,plusintrestZ,y]
       ·rcases pluscongrestU2 with pluscongrestU2|pluscongrestU2
        ·linarith only[A,N,b2,plusadv47,pluscongrestU2,plushirestU]
        ·linarith only[A,N,Q,b0,b2,pluscongrestU2,pluslorestZ,plustail2]
     ·linarith only[A,I,L,N,b2,bad62,e0,f7,j,n4,plusadv47,u,w]
   ·linarith only[L,P,bad62,c0,f3,h6,plusadv47,u,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67FourUFlat (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤4*k-1*l+2*a-1*(a%2)+13*i+2*v:=by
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
 refine tree67FourUFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restU:=((uu)%8)) (restZ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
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
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
