import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (D:0≤ -i+e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (y:0≤ a-z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (x:0≤ g)
 (f:0≤ yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (b1:0≤ 1+4*T+π₀)
 (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (h6:0≤ -2*l+4*i+3*m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (Q:0≤ -xr∨0≤ -yr)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (n4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (l7:0≤ -4-k-2*z+R-T∨0≤ k+2*z-R+T)
 (e2:0≤ -4-k+2*z+R-T∨0≤ k-2*z-R+T)
 (plusadv40:0≤ -8-(xr-2*zz)∨0≤ (xr-2*zz)-(0))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut30:0≤ (8)-(4*d-2*uu)∨0≤ (4*d-2*uu)-(12))
 (plusmiX:0≤ (xr)∨0≤ -(xr)-8)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusplG:0≤ -(g-yy)∨0≤ (g-yy)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy):
 0≤1*k-1*s+1*a-3*z+6*i-4*b+1*R+2*H:=by
 by_contra! bad62
 rcases l7 with l7|l7
 ·rcases n with n|n|n
  ·linarith only[C,bad62,j,l7,n,p9,plusaug29,u,w,y]
  ·rcases S with S|S
   ·linarith only[C,S,b1,b3,b7,bad62,f,j,l7,n,p9,plusaug29,y]
   ·linarith only[C,S,b3,b7,bad62,f,j,l7,n,plusaug29,u,y]
  ·linarith only[bad62,j,l7,n,plusaug29,u,x,y]
 ·rcases plusmiX with plusmiX|plusmiX
  ·rcases e7 with e7|e7
   ·rcases S with S|S
    ·rcases Q with Q|Q
     ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
      ·linarith only[plusaug29,plusone62]
      ·rcases n with n|n|n
       ·linarith only[C,D,Q,S,a0,b7,bad62,e7,n,p9,plusone62,t,y]
       ·linarith only[C,D,Q,S,a0,b7,bad62,e7,f,n,plusone62,t,y]
       ·linarith only[C,D,Q,S,a0,b7,bad62,e7,j,n,plusone62,t,u,x,y]
      ·linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,plusone62,t]
      ·linarith only[C,Q,e7,p9,plusaug26,plusone62,y]
      ·linarith only[Q,e7,plusone62,t]
      ·linarith only[C,p9,plusaug26,plusone62]
      ·linarith only[C,Q,a0,c6,e7,p9,plusone62,t,y]
     ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
      ·linarith only[plusaug29,plusone62]
      ·linarith only[A,C,J,Q,a0,a5,bad62,d6,e7,f3,h6,plusone62,t,w,y]
      ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
       ·linarith only[plusaug29,plusboost63]
       ·linarith only[A,C,J,Q,a0,a5,bad62,d6,e7,f3,h6,plusboost63,plusone62,t,w]
       ·linarith only[C,D,S,a0,b7,c6,e7,plusboost63,plusone62,t]
       ·linarith only[A,Q,a0,c6,e7,f3,h6,plusboost63,t]
      ·linarith only[A,C,Q,a0,c6,e7,f3,h6,plusone62,y]
      ·rcases plusplX with plusplX|plusplX
       ·linarith only[e7,plusone62,plusplX,t]
       ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
        ·linarith only[plusaug29,plusboost63]
        ·linarith only[A,C,J,Q,a0,a5,bad62,d6,e7,f3,h6,plusboost63,t,w,y]
        ·linarith only[S,a0,b3,b7,c6,e7,plusboost63,plusplX,t,y]
        ·linarith only[A,Q,a0,c6,e7,f3,h6,plusboost63,t]
      ·linarith only[C,p9,plusaug26,plusone62]
      ·linarith only[C,a0,c6,e7,p9,plusone62,t,w,y]
    ·rcases plusplX with plusplX|plusplX
     ·linarith only[C,D,S,a0,b7,c6,e7,plusaug26,plusplX,t,y]
     ·rcases Q with Q|Q
      ·linarith only[Q,plusplX]
      ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
       ·linarith only[plusaug29,plusboost63]
       ·linarith only[A,C,J,Q,a0,a5,bad62,d6,e7,f3,h6,plusboost63,t,w,y]
       ·linarith only[A,Q,S,a0,b3,b7,c6,e7,f3,h6,plusboost63,plusplX,t,y]
       ·linarith only[A,Q,a0,c6,e7,f3,h6,plusboost63,t]
   ·rcases plusaug30 with plusaug30|plusaug30
    ·rcases n with n|n|n
     ·linarith only[I,bad62,e7,j,n,plusaug30,plusmiX,w,y]
     ·linarith only[I,bad62,e7,f,j,n,plusaug30,plusmiX,w]
     ·rcases e2 with e2|e2
      ·linarith only[bad62,e2,j,n,plusaug30,t,u,x,y]
      ·rcases plusplX with plusplX|plusplX
       ·linarith only[I,bad62,e2,e7,j,n,plusaug30,plusplX,w,x]
       ·rcases Q with Q|Q
        ·linarith only[Q,plusplX]
        ·rcases rowX63 with rowX63|rowX63
         ·rcases S with S|S
          ·linarith only[A,C,J,Q,S,a0,b1,bad62,e7,f3,j,n,plusaug30,plusplX,t,w,x]
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·linarith only[A,J,Q,S,rowX63,a0,b1,b3,bad62,d6,e7,h6,n,plusaug30,plusplX,pluspolar62,t,w,y]
           ·rcases plusadv40 with plusadv40|plusadv40
            ·rcases plusred with plusred|plusred
             ·linarith only[A,D,I,Q,S,rowX63,a5,b1,bad62,d6,e7,j,n,plusaug30,plusplX,pluspolar62,plusred,t,w]
             ·linarith only[C,I,rowX63,bad62,d6,e4,j,n,plusadv40,plusaug30,pluspolar62,plusred,t,u,w,y]
            ·linarith only[D,I,S,b1,bad62,e7,f,j,k6,n,plusadv40,plusaug30,pluspolar62,w]
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[A,D,Q,rowX63,a0,bad62,d3,d6,e2,h6,j,n,plusaug30,plusplX,pluspolar62,t,w,y]
          ·rcases plusadv40 with plusadv40|plusadv40
           ·rcases plusred with plusred|plusred
            ·linarith only[D,rowX63,a0,bad62,d3,d6,f3,j,plusaug30,plusplX,pluspolar62,plusred,t,w,y]
            ·rcases n4 with n4|n4
             ·linarith only[A,D,J,Q,rowX63,a0,a5,bad62,d6,e4,j,n4,plusadv40,plusaug30,pluspolar62,plusred,t,y]
             ·linarith only[A,D,I,Q,rowX63,a5,bad62,d3,d6,j,n4,plusaug30,pluspolar62,t,w,y]
           ·rcases S with S|S
            ·linarith only[A,D,J,Q,S,rowX63,b1,bad62,d6,e7,f3,j,n,plusaug30,plusplX,pluspolar62,t,w]
            ·linarith only[D,I,S,b1,bad62,e7,f,j,k6,n,plusadv40,plusaug30,pluspolar62,w]
    ·rcases n with n|n|n
     ·linarith only[I,bad62,e7,j,n,plusaug29,plusaug30,plusmiX,y]
     ·linarith only[I,bad62,e7,f,j,n,plusaug29,plusaug30,plusmiX]
     ·rcases S with S|S
      ·rcases e2 with e2|e2
       ·linarith only[C,S,a0,b1,c6,e2,e7,plusaug26,plusmiX,t,y]
       ·linarith only[C,I,S,b1,bad62,e2,e7,j,n,plusaug29,plusaug30,t,x,y]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases e2 with e2|e2
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug29,plusboost63]
         ·linarith only[bad62,e2,j,n,plusboost63,t,u,x,y]
         ·linarith only[D,S,a0,b1,b3,c6,e2,e7,plusboost63,plusmiX,y]
         ·rcases plusadv40 with plusadv40|plusadv40
          ·rcases pluscut30 with pluscut30|pluscut30
           ·rcases rowX63 with rowX63|rowX63
            ·rcases plusred with plusred|plusred
             ·linarith only[D,N,S,rowX63,a0,b1,c6,e2,e7,plusaug30,pluscut30,plusmiX,pluspolar62,plusred,t,y]
             ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
              ·linarith only[D,plusaug0,plusaug30]
              ·linarith only[N,rowX63,e2,e4,e7,plusadv40,plusaug0,pluscut30,plusmiX,plusred]
              ·linarith only[D,I,S,rowX63,b1,bad62,e4,e7,j,n,plusadv40,plusaug0,plusaug29,plusaug30,plusboost63,plusred,t,y]
            ·rcases plusred with plusred|plusred
             ·linarith only[D,N,S,rowX63,a0,b1,c6,e2,e7,plusaug30,pluscut30,plusmiX,plusred,y]
             ·rcases plusplG with plusplG|plusplG
              ·linarith only[D,N,S,rowX63,a0,b1,c6,e2,e7,plusaug30,pluscut30,plusmiX,plusplG,plusred,y]
              ·linarith only[D,S,b1,bad62,e2,f,j,n,plusaug29,plusaug30,plusboost63,plusplG,t,y]
           ·rcases n4 with n4|n4
            ·linarith only[D,S,a0,b1,c0,c6,d6,e2,n4,plusaug26,plusboost63,pluscut30,t,x,y]
            ·rcases Q with Q|Q
             ·linarith only[I,Q,bad62,j,l7,n,n4,plusaug29,plusaug30,t,x]
             ·linarith only[A,D,I,J,Q,S,b1,bad62,j,l7,n,n4,plusaug29,plusaug30,pluspolar62,t,x,y]
          ·linarith only[D,S,a0,b1,bad62,e2,e7,f,j,k6,n,plusadv40,plusaug29,plusaug30,plusmiX,pluspolar62,t,y]
        ·rcases Q with Q|Q
         ·linarith only[I,Q,bad62,e2,e7,j,n,plusaug29,plusaug30,x]
         ·linarith only[A,D,I,J,Q,S,b1,bad62,e2,e7,j,n,plusaug29,plusaug30,pluspolar62,t,x,y]
       ·rcases e2 with e2|e2
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug29,plusboost63]
         ·linarith only[C,I,bad62,d3,d6,e2,e7,j,plusaug30,plusboost63,pluspolar62,t,u,x,y]
         ·linarith only[D,S,a0,b1,b3,c6,e2,e7,plusboost63,plusmiX,y]
         ·rcases pluscut30 with pluscut30|pluscut30
          ·rcases rowX63 with rowX63|rowX63
           ·rcases plusadv40 with plusadv40|plusadv40
            ·rcases plusred with plusred|plusred
             ·linarith only[D,N,S,rowX63,b1,e2,e7,plusaug30,pluscut30,plusmiX,pluspolar62,plusred]
             ·linarith only[D,I,N,S,rowX63,b1,bad62,e4,j,n,plusadv40,plusaug29,plusaug30,plusboost63,pluscut30,pluspolar62,plusred,t,y]
            ·linarith only[D,I,S,b1,bad62,e7,f,j,k6,n,plusadv40,plusaug29,plusaug30,pluspolar62]
           ·rcases plusadv40 with plusadv40|plusadv40
            ·rcases plusred with plusred|plusred
             ·linarith only[D,N,S,rowX63,a0,b1,c6,e2,e7,plusaug30,pluscut30,plusmiX,plusred,y]
             ·rcases plusplG with plusplG|plusplG
              ·linarith only[D,N,rowX63,a0,c6,e2,e4,e7,plusadv40,plusaug30,pluscut30,plusmiX,plusplG,pluspolar62,plusred,y]
              ·linarith only[D,S,b1,bad62,e2,f,j,n,plusaug29,plusaug30,plusboost63,plusplG,t,y]
            ·linarith only[D,I,S,b1,bad62,e7,f,j,k6,n,plusadv40,plusaug29,plusaug30,pluspolar62]
          ·rcases n4 with n4|n4
           ·linarith only[D,S,a0,b1,c0,c6,d6,e2,n4,plusaug26,plusboost63,pluscut30,t,x,y]
           ·rcases plusplX with plusplX|plusplX
            ·linarith only[I,bad62,j,l7,n,n4,plusaug29,plusaug30,plusplX,t,x]
            ·rcases rowX63 with rowX63|rowX63
             ·linarith only[D,S,rowX63,a0,b1,bad62,d6,e2,j,n,n4,plusaug29,plusboost63,plusplX,pluspolar62,t,y]
             ·linarith only[D,S,rowX63,a0,b1,bad62,d6,e2,j,n,plusaug29,plusaug30,plusboost63,plusplX,t,y]
        ·rcases Q with Q|Q
         ·linarith only[I,Q,bad62,e2,e7,j,n,plusaug29,plusaug30,x]
         ·rcases plusplX with plusplX|plusplX
          ·linarith only[I,bad62,e2,e7,j,n,plusaug29,plusaug30,plusplX,x]
          ·rcases plusadv40 with plusadv40|plusadv40
           ·rcases rowX63 with rowX63|rowX63
            ·rcases plusred with plusred|plusred
             ·linarith only[D,I,S,rowX63,b1,bad62,d6,e7,j,n,plusaug29,plusaug30,plusplX,pluspolar62,plusred,t,u]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug29,plusboost63]
              ·linarith only[D,I,S,rowX63,b1,bad62,d6,e7,j,n,plusaug30,plusboost63,pluspolar62,t,u,y]
              ·linarith only[S,rowX63,a0,b1,b3,bad62,c6,d6,e4,n,plusadv40,plusaug29,plusaug30,plusboost63,plusplX,pluspolar62,plusred,t,y]
              ·linarith only[D,I,S,rowX63,b1,bad62,d6,e4,j,n,plusadv40,plusaug29,plusaug30,plusboost63,pluspolar62,plusred,t,y]
            ·rcases plusred with plusred|plusred
             ·linarith only[D,S,rowX63,a0,b1,b3,bad62,d6,e7,n,plusaug29,plusaug30,plusplX,plusred,t,y]
             ·rcases plusplG with plusplG|plusplG
              ·linarith only[D,S,rowX63,a0,b1,bad62,c6,d6,e4,n,plusadv40,plusaug29,plusaug30,plusplG,plusplX,pluspolar62,plusred,t,y]
              ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
               ·linarith only[D,plusaug0,plusaug30]
               ·linarith only[f,plusaug0,plusplG]
               ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                ·linarith only[plusaug29,plusboost63]
                ·linarith only[A,D,I,Q,rowX63,a5,bad62,d3,e7,j,plusaug0,plusaug30,plusboost63,pluspolar62,t,y]
                ·linarith only[S,a0,b1,b3,bad62,c6,e4,f,n,plusadv40,plusaug29,plusaug30,plusboost63,plusplG,plusplX,pluspolar62,y]
                ·rcases n4 with n4|n4
                 ·linarith only[D,rowX63,a0,c6,e4,n4,plusadv40,plusaug0,plusaug26,plusboost63,pluspolar62,plusred,t,y]
                 ·linarith only[D,I,S,rowX63,b1,bad62,j,n,n4,plusaug0,plusaug29,plusaug30,plusboost63,t,y]
           ·linarith only[D,I,S,b1,bad62,e7,f,j,k6,n,plusadv40,plusaug29,plusaug30,pluspolar62]
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases n with n|n|n
    ·linarith only[C,I,bad62,j,n,p9,plusaug30,plusmiX,t,w,y]
    ·linarith only[C,I,bad62,f,j,n,p9,plusaug30,plusmiX,t,w]
    ·linarith only[C,I,bad62,j,l7,n,p9,plusaug30,plusmiX,t,w,x]
   ·rcases n with n|n|n
    ·linarith only[C,I,bad62,j,n,p9,plusaug29,plusaug30,plusmiX,t,y]
    ·linarith only[C,I,bad62,f,j,n,p9,plusaug29,plusaug30,plusmiX,t]
    ·linarith only[C,I,bad62,j,l7,n,p9,plusaug29,plusaug30,plusmiX,t,x]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤1*k-1*s+1*a-3*(a%2)+6*i-4*b+1*R+2*H:=by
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
 refine tree65fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r40;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r20 r8;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
