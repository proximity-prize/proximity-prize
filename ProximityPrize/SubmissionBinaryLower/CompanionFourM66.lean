import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66fourM {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (K:0≤ i-b)
 (D:0≤ -i+e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (y:0≤ a-z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (J:0≤ -l+2*s-o)
 (p:0≤ -s∨0≤ l-2*s+o)
 (u:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (b1:0≤ 1+4*T+π₀)
 (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (c1:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (E:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (m3:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -xr∨0≤ -yr)
 (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (M:0≤ -xr∨0≤ -4+xr)
 (k9:0≤ -2*k+R-T∨0≤ -4+2*k-R+T)
 (U:0≤ -R+T∨0≤ -4+R-T)
 (n4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug125:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(4))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug93:0≤ -(d)+(1)∨0≤ (d)-(2))
 (pluscut22:0≤ (8)-(4*d-2*uu)∨0≤ (4*d-2*uu)-(12))
 (pluscut9:0≤ (-4)-(4*g-2*zz)∨0≤ (4*g-2*zz)-(0))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy):
 0≤1*k-1*s+1*a-2*z+5*i-4*b+1*R+1*H:=by
 by_contra! bad62
 rcases e7 with e7|e7
 ·rcases M with M|M
  ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
   ·linarith only[plusaug29,plusone62]
   ·rcases p with p|p
    ·linarith only[C,M,a0,bad62,c1,e7,p,p9,plusone62,t,y]
    ·rcases b2 with b2|b2
     ·linarith only[C,M,a0,b2,bad62,c1,e7,f,p,p9,plusone62,t]
     ·linarith only[C,M,a0,b2,bad62,c1,e7,p,plusone62,t,u,x,y]
   ·rcases S with S|S<;>linarith only[C,D,M,S,a0,b7,c6,e7,plusaug26,plusone62,t]
   ·linarith only[C,a0,c1,c6,e7,plusone62,y]
   ·linarith only[M,e7,plusone62,t]
   ·linarith only[C,p9,plusaug26,plusone62]
   ·linarith only[C,M,a0,c6,e7,p9,plusone62,t,y]
  ·rcases plusaug35 with plusaug35|plusaug35
   ·linarith only[M,a0,c1,c6,e7,plusaug35,t,w]
   ·rcases Q with Q|Q
    ·linarith only[M,Q]
    ·linarith only[A,J,K,Q,a0,a5,bad62,c1,c6,d6,e7,f3,plusaug35,t,y]
 ·rcases S with S|S
  ·rcases p with p|p
   ·rcases E with E|E
    ·linarith only[C,E,I,K,bad62,c1,e7,j,p,y]
    ·linarith only[C,E,I,J,K,a5,b6,bad62,e7,f3,p,p9,r,t,y]
   ·rcases b2 with b2|b2
    ·linarith only[C,I,K,b2,bad62,e7,f,j,p,p9]
    ·rcases U with U|U
     ·linarith only[C,I,K,U,b2,bad62,e7,j,p,p9,x]
     ·linarith only[C,K,S,U,b1,b2,bad62,j,p,plusaug29,t,x,y]
  ·rcases p with p|p
   ·rcases E with E|E
    ·linarith only[C,E,I,K,bad62,c1,e7,j,p,y]
    ·linarith only[C,E,I,J,K,a5,b6,bad62,e7,f3,p,p9,r,t,y]
   ·rcases b2 with b2|b2
    ·linarith only[C,I,K,b2,bad62,e7,f,j,p,p9]
    ·rcases U with U|U
     ·linarith only[C,I,K,U,b2,bad62,e7,j,p,p9,x]
     ·rcases plusaug35 with plusaug35|plusaug35
      ·linarith only[D,K,S,U,b1,b2,bad62,j,p,plusaug29,plusaug35,t,u,x,y]
      ·rcases rowX63 with rowX63|rowX63
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[I,K,rowX63,a5,b2,bad62,d6,e7,j,p,plusaug30,t,u,y]
        ·rcases n4 with n4|n4
         ·rcases m3 with m3|m3
          ·rcases pluscut9 with pluscut9|pluscut9
           ·rcases plusred with plusred|plusred
            ·linarith only[D,P,S,U,rowX63,a0,b1,bad62,c6,d6,m3,n4,p,plusaug26,plusaug29,plusaug35,plusred,t,y]
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·linarith only[D,plusaug0,plusaug30]
             ·linarith only[D,P,S,U,rowX63,a0,b1,bad62,c6,d6,e4,m3,n4,p,plusaug0,plusaug26,plusaug29,plusaug35,pluscut9,plusred,t]
             ·linarith only[D,K,S,rowX63,b1,b2,bad62,e4,j,p,plusaug0,plusaug29,plusaug35,pluscut9,plusred,t]
           ·linarith only[D,I,K,P,S,U,b1,b2,bad62,e7,f,j,k6,m3,p,plusaug29,plusaug35,pluscut9,t,y]
          ·rcases pluscut9 with pluscut9|pluscut9
           ·rcases plusred with plusred|plusred
            ·linarith only[D,K,P,S,U,rowX63,b1,bad62,d6,j,m3,p,plusaug29,plusaug35,plusred,t]
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·linarith only[D,plusaug0,plusaug30]
             ·linarith only[D,K,P,S,U,rowX63,b1,bad62,d6,j,m3,p,plusaug0,plusaug29,plusaug35,t]
             ·linarith only[D,K,S,rowX63,b1,b2,bad62,e4,j,p,plusaug0,plusaug29,plusaug35,pluscut9,plusred,t]
           ·linarith only[D,I,K,P,S,b1,b2,bad62,e7,f,j,k6,m3,p,plusaug29,plusaug35,pluscut9,t,y]
         ·linarith only[D,I,K,S,rowX63,a5,b1,b2,bad62,d6,j,n4,p,plusaug29,plusaug35,t,y]
       ·rcases m3 with m3|m3
        ·rcases n4 with n4|n4
         ·rcases pluscut22 with pluscut22|pluscut22
          ·rcases k9 with k9|k9
           ·rcases plusaug125 with plusaug125|plusaug125
            ·rcases plusred with plusred|plusred
             ·linarith only[D,N,S,U,rowX63,a0,b1,b2,bad62,c6,k9,n4,p,plusaug35,pluscut22,plusred,r,y]
             ·linarith only[D,N,S,U,rowX63,a0,b1,b2,bad62,c6,k9,n4,p,plusaug125,plusaug35,pluscut22,plusred,r,y]
            ·linarith only[D,I,K,S,b1,b2,bad62,e7,f,j,k9,p,plusaug125,plusaug29,plusaug35,t,y]
           ·rcases Q with Q|Q
            ·linarith only[Q,U,k9,n4,t]
            ·linarith only[Q,U,k9,m3,n4,t]
          ·rcases Q with Q|Q
           ·linarith only[D,Q,S,a0,b1,b2,bad62,c0,c6,d6,n4,p,plusaug26,plusaug35,pluscut22,t,x,y]
           ·linarith only[D,Q,S,a0,b1,b2,bad62,c0,c6,d6,m3,n4,p,plusaug26,plusaug35,pluscut22,t,x,y]
         ·rcases k9 with k9|k9
          ·linarith only[D,I,K,S,b1,b2,bad62,j,k9,n4,p,plusaug29,plusaug35,t,x,y]
          ·rcases Q with Q|Q
           ·linarith only[D,I,K,Q,S,b1,b2,bad62,j,k9,p,plusaug29,plusaug35,t,x,y]
           ·linarith only[D,I,K,Q,S,b1,b2,bad62,j,k9,m3,p,plusaug29,plusaug35,t,x,y]
        ·rcases pluscut9 with pluscut9|pluscut9
         ·rcases M with M|M
          ·rcases plusaug125 with plusaug125|plusaug125
           ·rcases n4 with n4|n4
            ·rcases plusred with plusred|plusred
             ·rcases pluscut22 with pluscut22|pluscut22
              ·linarith only[D,M,N,S,U,rowX63,a0,b1,b2,bad62,c6,n4,p,plusaug35,pluscut22,plusred,r,y]
              ·linarith only[D,M,S,a0,b1,b2,bad62,c0,c6,d6,n4,p,plusaug26,plusaug35,pluscut22,t,x,y]
             ·rcases pluscut22 with pluscut22|pluscut22
              ·linarith only[D,M,N,S,U,rowX63,a0,b1,b2,bad62,c6,n4,p,plusaug125,plusaug35,pluscut22,plusred,r,y]
              ·linarith only[D,M,S,a0,b1,b2,bad62,c0,c6,d6,n4,p,plusaug26,plusaug35,pluscut22,t,x,y]
            ·rcases k9 with k9|k9
             ·linarith only[D,I,K,S,b1,b2,bad62,j,k9,n4,p,plusaug29,plusaug35,t,x,y]
             ·linarith only[D,I,K,M,S,b1,b2,bad62,j,k9,p,plusaug29,plusaug35,t,x,y]
           ·linarith only[D,I,K,M,S,b1,b2,bad62,e7,f,j,p,plusaug125,plusaug29,plusaug35,t,y]
          ·rcases plusaug125 with plusaug125|plusaug125
           ·rcases plusred with plusred|plusred
            ·linarith only[D,K,M,S,rowX63,a0,b1,b2,bad62,c6,d6,e7,p,plusred,t,u,y]
            ·linarith only[D,K,M,S,rowX63,a0,b1,b2,bad62,c6,d6,e7,p,plusaug125,plusred,t,u,y]
           ·rcases Q with Q|Q
            ·linarith only[M,Q]
            ·rcases n4 with n4|n4
             ·rcases plusaug30 with plusaug30|plusaug30
              ·linarith only[A,D,I,K,Q,S,rowX63,a5,b1,b2,bad62,d6,e7,j,p,plusaug30,t,y]
              ·rcases plusaug93 with plusaug93|plusaug93
               ·rcases plusparA with plusparA|plusparA|plusparA
                ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
                 ·linarith only[D,plusaug0,plusaug30]
                 ·linarith only[f,plusaug0,plusaug125]
                 ·linarith only[D,I,K,S,rowX63,b1,b2,bad62,e7,j,p,plusaug0,plusaug29,plusaug35,plusparA,y]
                ·linarith only[D,I,K,P,S,b1,b2,bad62,e7,j,m3,p,plusaug30,plusaug35,plusaug93,plusparA,r]
                ·rcases plusred with plusred|plusred
                 ·linarith only[f,plusaug125,plusred]
                 ·linarith only[I,K,P,bad62,e4,e7,j,m3,p,plusaug30,plusaug93,pluscut9,plusparA,plusred,r,y]
               ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
                ·linarith only[D,plusaug0,plusaug30]
                ·linarith only[f,plusaug0,plusaug125]
                ·linarith only[A,D,Q,S,rowX63,a0,b1,b2,bad62,c6,n4,p,plusaug0,plusaug30,plusaug35,plusaug93,t,y]
             ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
              ·linarith only[A,D,I,K,Q,S,rowX63,a5,b1,b2,bad62,d6,j,n4,p,plusaug0,t,y]
              ·linarith only[f,plusaug0,plusaug125]
              ·linarith only[D,I,K,S,rowX63,b1,b2,bad62,j,n4,p,plusaug0,plusaug29,plusaug35,t,y]
         ·linarith only[D,I,K,P,S,b1,b2,bad62,e7,f,j,k6,m3,p,plusaug29,plusaug35,pluscut9,t,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66fourM (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four true (k+4*H) o l a g yy R T v fee):
 0≤1*k-1*s+1*a-2*(a%2)+5*i-4*b+1*R+1*H:=by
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
 obtain ⟨a₀,a₁,⟨a₂,a₃,a₄,a₅,a₆⟩⟩:=det
 refine tree66fourM (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r47;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
