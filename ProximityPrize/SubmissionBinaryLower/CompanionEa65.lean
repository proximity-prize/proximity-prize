import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65ea {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0≤ i)
 (M:0≤ -i+e)
 (n:0≤ H)
 (Q:0≤ 1-i-H)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (K:0≤ -2*d+o)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (e0:0≤ s)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (d5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (G:0≤ -2*l+4*i+3*m)
 (b3:0≤ 2*a+2*i+4*R+m)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (B:0≤ a-o-yy+R-g+zz)
 (c0:0≤ -a+o+yy-R+g-zz)
 (e4:0≤ xr-yr∨0≤ xr)
 (h5:0≤ -xr+yr∨0≤ yr)
 (F:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (U:0≤ 2-rD)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr+rD∨0≤ 2*w+yr-zz+rE)
 (d3:0≤ 2-rG)
 (J:0≤ 2*w+rG∨0≤ 2*w+yr-uu+rE)
 (b4:0≤ -4-yy+g+rE∨0≤ yy-g-rE)
 (j3:0≤ -4-k-2*z∨0≤ k+2*z)
 (s1:0≤ -yy+g+xr-yr-rG∨0≤ -4+yy-g-xr+yr+rG)
 (h4:0≤ -4-k+2*z+2*zz∨0≤ k-2*z-2*zz)
 (p9:0≤ -4+4*g-xr+rD∨0≤ -4*g+xr-rD)
 (g7:0≤ -2+o-z-R-yr∨0≤ -o+z+R+yr)
 (s8:0≤ -k-6*z+xr-rD∨0≤ -4+k+6*z-xr+rD)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug49:0≤ rD)
 (plusaug93:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy):
 0≤2*k-1*l-1*s+1*z+7*i-1*b-1*R+2*H+2*w:=by
 by_contra! bad62
 rcases J with J|J
 ·rcases b4 with b4|b4
  ·rcases s1 with s1|s1
   ·rcases F with F|F
    ·rcases d5 with d5|d5
     ·linarith only[F,J,P,a4,a6,a7,bad62,c8,d5,e0,f,g0,plusaug29,q,s1,y]
     ·linarith only[E,F,J,P,a4,a6,a7,b4,bad62,c8,d3,d5,e5,g0,n,plusaug29,q,s1,x,y]
    ·rcases e4 with e4|e4
     ·rcases u with u|u
      ·rcases plusde with plusde|plusde
       ·linarith only[D,F,J,P,U,a4,a6,a7,b4,bad62,e4,e5,f,g0,plusaug29,plusde,q,s1,u,x,y]
       ·rcases d5 with d5|d5
        ·linarith only[D,F,J,P,U,a4,a6,a7,b4,bad62,d5,e0,e4,g0,plusaug29,plusde,q,s1,u,x,y]
        ·rcases h4 with h4|h4
         ·rcases s8 with s8|s8
          ·rcases plusred with plusred|plusred
           ·linarith only[b4,plusred,x,y]
           ·rcases plusintz with plusintz|plusintz
            ·rcases g7 with g7|g7
             ·rcases plusaug30 with plusaug30|plusaug30
              ·rcases e6 with e6|e6
               ·linarith only[E,J,K,P,a4,bad62,c0,d3,d5,e6,g0,h4,n,p,plusaug26,plusaug30,plusde,plusred,s8,u]
               ·rcases p9 with p9|p9
                ·linarith only[D,F,J,P,bad62,c0,d3,g0,h4,n,p9,plusaug26,plusaug30,plusde,plusred,s8]
                ·linarith only[D,F,J,K,M,P,a4,bad62,c0,d3,d5,e6,g0,h4,n,p,p9,plusaug30,plusde,plusred,s8,u]
              ·rcases p9 with p9|p9
               ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                ·linarith only[plusaug29,plusboost63]
                ·linarith only[D,F,J,P,bad62,c0,d3,g0,h4,n,p9,plusaug26,plusboost63,plusde,plusred,s8]
                ·linarith only[Q,a4,a7,b4,c0,d5,e4,g7,h4,plusboost63,x,y]
                ·linarith only[J,P,bad62,c0,d3,d5,g0,h4,n,p9,plusaug26,plusaug29,plusboost63,plusde,plusred,s8]
               ·rcases e6 with e6|e6
                ·linarith only[D,E,F,J,K,a4,b3,bad62,c0,d3,e6,h4,n,p,p9,plusaug26,plusaug29,plusde,plusintz,plusred,u]
                ·linarith only[D,F,K,M,P,a4,b3,bad62,d5,e6,g0,p,p9,plusaug29,plusaug30,plusde,u]
             ·linarith only[D,E,F,J,P,b3,b4,bad62,c0,d3,g7,h,h4,n,p,plusaug26,plusaug29,plusde,plusred,x]
            ·linarith only[E,Q,a4,b3,plusaug49,plusintz,s8]
          ·rcases plusred with plusred|plusred
           ·linarith only[b4,plusred,x,y]
           ·rcases p9 with p9|p9
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug29,plusboost63]
             ·linarith only[D,F,J,P,U,a8,bad62,c0,d3,g0,h4,n,p,p9,plusboost63,plusde,plusred,u]
             ·linarith only[D,F,J,Q,U,a4,a6,a7,b4,bad62,c0,d5,e4,h,h4,plusaug29,plusboost63,plusde,q,s1,s8,x,y]
             ·linarith only[J,P,U,a8,bad62,c0,d3,d5,g0,h4,n,p,p9,plusaug29,plusboost63,plusde,plusred,u]
            ·rcases e6 with e6|e6
             ·linarith only[D,E,F,J,K,a4,b3,bad62,c0,c8,d3,e6,f,h4,n,p,p9,plusaug26,plusaug29,plusred,u]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug29,plusboost63]
              ·linarith only[D,F,K,M,a4,bad62,d5,e5,e6,h,p,p9,plusboost63,plusde,s8,u]
              ·linarith only[D,F,J,K,a4,b3,b4,bad62,c0,c8,d5,h,h4,p,p9,plusaug29,plusboost63,s1,s8,u,x,y]
              ·linarith only[J,K,M,P,a4,bad62,c0,d3,d5,e5,e6,g0,h4,n,p,p9,plusaug29,plusboost63,plusde,plusred,u]
         ·rcases plusaug30 with plusaug30|plusaug30
          ·rcases s8 with s8|s8
           ·linarith only[B,E,G,a4,b3,bad62,g0,h4,p,plusaug30,plusde,s8,u,y]
           ·rcases plusintz with plusintz|plusintz
            ·rcases h5 with h5|h5
             ·linarith only[D,F,J,P,U,a6,a8,b4,bad62,e5,h5,n,p,plusaug30,plusde,q,s1,s8,u,x,y]
             ·linarith only[B,D,F,U,a8,bad62,e5,h4,h5,n,p,plusaug30,plusde,plusintz,s8,u,y]
            ·linarith only[B,D,F,J,K,U,bad62,c8,d3,e5,f,h4,n,p,plusaug30,plusintz,q,u,y]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[B,E,G,U,bad62,g0,h4,n,p,plusaug30,plusboost63,plusde,u,y]
           ·linarith only[J,P,Q,U,a4,a7,b4,bad62,d5,e4,g0,plusaug14,plusaug29,plusaug30,plusboost63,plusde,s1,u,x,y]
           ·linarith only[B,G,U,bad62,g0,h4,n,p,plusaug29,plusaug30,plusboost63,plusde,u,y]
      ·linarith only[B,D,F,P,a4,a6,b4,bad62,c8,e4,e5,g0,n,p,plusaug29,q,u,x,y]
     ·rcases plusde with plusde|plusde
      ·linarith only[D,F,J,P,a4,a6,a7,b4,bad62,d3,e4,e5,f,g0,plusaug29,plusde,q,s1,x,y]
      ·rcases u with u|u
       ·rcases d5 with d5|d5
        ·linarith only[D,F,J,P,U,a4,a6,a7,b4,bad62,d5,e0,e4,g0,plusaug29,plusde,q,s1,u,x,y]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases g7 with g7|g7
          ·rcases h4 with h4|h4
           ·rcases p9 with p9|p9
            ·rcases plusred with plusred|plusred
             ·linarith only[b4,plusred,x,y]
             ·linarith only[D,F,J,P,U,a8,bad62,c0,d3,g0,h4,n,p,p9,plusaug30,plusde,plusred,u]
            ·rcases plusred with plusred|plusred
             ·linarith only[b4,plusred,x,y]
             ·rcases plusintz with plusintz|plusintz
              ·rcases e6 with e6|e6
               ·linarith only[E,J,K,a4,b3,bad62,c0,d3,d5,e6,h4,n,p,p9,plusaug26,plusaug30,plusde,plusintz,plusred,u]
               ·rcases s8 with s8|s8
                ·linarith only[D,F,J,K,M,P,a4,bad62,c0,d3,d5,e6,g0,h4,n,p,p9,plusaug30,plusde,plusred,s8,u]
                ·linarith only[D,F,K,M,a4,bad62,d5,e5,e6,h,p,p9,plusaug30,plusde,s8,u]
              ·linarith only[D,F,J,K,U,bad62,c8,d3,e5,f,h,n,p,plusaug30,plusintz,u]
           ·rcases s8 with s8|s8
            ·linarith only[B,E,G,a4,b3,bad62,g0,h4,p,plusaug30,plusde,s8,u,y]
            ·rcases plusintz with plusintz|plusintz
             ·rcases h5 with h5|h5
              ·linarith only[B,D,F,U,a8,b4,bad62,e5,g0,g7,h4,h5,n,p,plusaug30,plusde,u,x,y]
              ·linarith only[B,D,F,U,a8,bad62,e5,h4,h5,n,p,plusaug30,plusde,plusintz,s8,u,y]
             ·linarith only[B,D,F,J,K,U,bad62,c8,d3,e5,f,h4,n,p,plusaug30,plusintz,q,u,y]
          ·linarith only[D,F,J,P,a6,b4,bad62,d3,e5,g7,n,p,plusaug30,plusde,q,x,y]
         ·rcases h4 with h4|h4
          ·rcases s8 with s8|s8
           ·rcases plusred with plusred|plusred
            ·linarith only[b4,plusred,x,y]
            ·rcases plusintz with plusintz|plusintz
             ·rcases g7 with g7|g7
              ·rcases p9 with p9|p9
               ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                ·linarith only[plusaug29,plusboost63]
                ·linarith only[D,F,J,P,bad62,c0,d3,g0,h4,n,p9,plusaug26,plusboost63,plusde,plusred,s8]
                ·linarith only[D,F,J,Q,a4,a7,b4,bad62,c0,d5,e4,g0,g7,h4,plusaug26,plusaug29,plusboost63,plusde,s1,x,y]
                ·linarith only[J,P,bad62,c0,d3,d5,g0,h4,n,p9,plusaug26,plusaug29,plusboost63,plusde,plusred,s8]
               ·rcases e6 with e6|e6
                ·linarith only[D,E,F,J,K,a4,b3,bad62,c0,d3,e6,h4,n,p,p9,plusaug26,plusaug29,plusde,plusintz,plusred,u]
                ·linarith only[D,F,K,M,P,a4,b3,bad62,d5,e6,g0,p,p9,plusaug29,plusaug30,plusde,u]
              ·linarith only[D,E,F,J,P,b3,b4,bad62,c0,d3,g7,h,h4,n,p,plusaug26,plusaug29,plusde,plusred,x]
             ·linarith only[E,Q,a4,b3,plusaug49,plusintz,s8]
           ·rcases plusintz with plusintz|plusintz
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug29,plusboost63]
             ·rcases e6 with e6|e6
              ·linarith only[D,F,K,U,a8,bad62,c8,e6,h,n,p,plusaug30,plusboost63,plusde,plusintz,s8,u]
              ·linarith only[D,F,K,M,U,a8,bad62,d5,e6,h,n,p,plusaug30,plusboost63,plusde,s8,u]
             ·linarith only[J,U,a4,a7,b4,bad62,c0,d5,e4,h,h4,n,plusaug29,plusaug30,plusboost63,plusde,plusintz,s1,s8,x,y]
             ·rcases e6 with e6|e6
              ·linarith only[G,K,U,a8,bad62,d5,e6,h,n,p,plusaug29,plusaug30,plusboost63,plusde,plusintz,s8,u]
              ·linarith only[K,M,U,a8,bad62,d5,e6,h,n,p,plusaug29,plusaug30,plusboost63,plusde,s8,u]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug29,plusboost63]
             ·linarith only[D,F,J,K,U,bad62,c8,d3,f,h,n,p,plusaug30,plusboost63,plusintz,u]
             ·linarith only[D,F,J,Q,a4,a6,a7,b4,bad62,c0,d5,e4,h,h4,plusaug29,plusboost63,plusde,plusintz,q,s1,x,y]
             ·linarith only[J,K,U,bad62,c8,d3,d5,f,h,n,p,plusaug29,plusaug30,plusboost63,plusintz,u]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[B,E,G,U,bad62,g0,h4,n,p,plusaug30,plusboost63,plusde,u,y]
           ·linarith only[B,J,Q,a4,a6,a7,b4,bad62,d5,e4,g0,h4,plusaug14,plusaug29,plusaug30,plusboost63,plusde,q,s1,x,y]
           ·linarith only[B,G,U,bad62,g0,h4,n,p,plusaug29,plusaug30,plusboost63,plusde,u,y]
       ·linarith only[B,D,F,P,a6,b4,bad62,e5,g0,n,p,plusaug29,plusde,q,u,x,y]
   ·rcases plusred with plusred|plusred
    ·linarith only[b4,plusred,x,y]
    ·rcases e4 with e4|e4
     ·linarith only[b4,d3,e4,s1,x]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases plusde with plusde|plusde
       ·linarith only[E,J,P,a4,b3,bad62,d3,e4,e5,e8,f,g0,p,plusaug30,plusde,plusred,s1]
       ·rcases F with F|F
        ·rcases plusaug93 with plusaug93|plusaug93
         ·linarith only[E,F,J,a4,b3,bad62,c8,d3,e4,e5,f,g0,n,p,plusaug30,plusaug93,plusred,s1]
         ·linarith only[F,J,K,a4,bad62,c8,d3,e4,e5,f,g0,n,p,plusaug30,plusaug93,s1,y]
        ·linarith only[D,F,J,P,a8,b4,bad62,d3,e0,e4,e5,g0,n,p,plusaug30,plusde,s1,x,y]
      ·rcases j3 with j3|j3
       ·linarith only[E,e8,g0,j3,plusaug26]
       ·rcases F with F|F
        ·linarith only[F,J,K,a8,bad62,c8,d3,e4,f,g0,j3,n,p,plusaug29,plusaug30,plusred,s1]
        ·linarith only[D,F,J,K,P,a8,b4,bad62,c8,d3,e4,g0,j3,n,p,plusaug29,plusaug30,s1,x,y]
  ·rcases s1 with s1|s1
   ·rcases p9 with p9|p9
    ·rcases g7 with g7|g7
     ·rcases u with u|u
      ·rcases h5 with h5|h5
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases F with F|F
         ·linarith only[E,F,G,J,a4,a6,a7,bad62,c8,d3,e5,g0,g7,h5,n,plusaug30,q,s1,y]
         ·linarith only[D,F,J,K,P,U,a8,bad62,c8,e5,g0,g7,h5,n,p,p9,plusaug30,s1,u,y]
        ·rcases j3 with j3|j3
         ·linarith only[E,e8,g0,j3,plusaug26]
         ·rcases plusde with plusde|plusde
          ·linarith only[E,U,bad62,e8,f,g7,j3,n,plusaug29,plusaug30,plusde,u]
          ·rcases s8 with s8|s8
           ·rcases d5 with d5|d5
            ·linarith only[J,P,Q,a4,a7,bad62,d5,g0,j3,plusaug29,plusaug30,plusaug49,plusde,s1,s8,y]
            ·linarith only[E,J,bad62,d5,g0,g7,h5,j3,n,p9,plusaug26,plusaug29,plusde,s1,s8,u,y]
           ·rcases F with F|F
            ·linarith only[E,F,G,J,U,a4,a6,a7,bad62,c8,d3,g7,h5,n,plusaug29,plusaug30,q,s1,s8,y]
            ·rcases d5 with d5|d5
             ·linarith only[D,F,J,U,a4,b6,bad62,d5,h,j3,n,plusaug29,plusaug30,plusde,s1,u,y]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug29,plusboost63]
              ·linarith only[D,F,U,a8,bad62,h,n,p,p9,plusaug30,plusboost63,plusde,s8,u]
              ·linarith only[G,J,K,U,a4,b6,bad62,c8,d5,f,g7,j3,n,plusaug29,plusaug30,plusboost63,s1,u,y]
              ·linarith only[U,a8,bad62,d5,h,n,p,p9,plusaug29,plusaug30,plusboost63,plusde,s8,u]
       ·rcases F with F|F
        ·rcases d5 with d5|d5
         ·linarith only[F,J,a4,a7,bad62,c8,d5,e5,f,g0,g7,h5,plusaug29,q,s1,y]
         ·linarith only[E,F,J,U,a4,a6,a7,bad62,c8,d3,d5,e5,g0,g7,n,p9,plusaug29,q,s1,y]
        ·rcases d5 with d5|d5
         ·linarith only[D,F,J,K,P,U,a4,a7,bad62,c8,d5,e5,g0,g7,h5,n,p9,plusaug29,s1,y]
         ·rcases plusde with plusde|plusde
          ·linarith only[D,F,J,U,a4,a6,a7,bad62,e5,f,g0,g7,h5,n,p9,plusaug29,plusde,q,s1,y]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·rcases h4 with h4|h4
            ·rcases plusred with plusred|plusred
             ·linarith only[D,F,J,P,U,a8,bad62,c0,g0,h4,h5,n,p,p9,plusboost63,plusde,plusred,s1,y]
             ·linarith only[D,F,J,P,U,a8,bad62,c0,d3,g0,h4,n,p,p9,plusboost63,plusde,plusred,u]
            ·rcases s8 with s8|s8
             ·linarith only[B,D,F,P,a4,a6,bad62,g0,h4,h5,p,p9,plusboost63,plusde,q,s8,u,y]
             ·rcases plusintz with plusintz|plusintz
              ·linarith only[B,D,F,U,a8,bad62,e5,h4,h5,n,p,plusboost63,plusde,plusintz,s8,u,y]
              ·linarith only[B,D,F,U,a6,a8,bad62,e5,h4,h5,n,p,p9,plusboost63,plusde,plusintz,q,u,y]
           ·linarith only[D,F,J,U,a4,a7,bad62,c8,d5,g0,g7,h5,n,p9,plusaug26,plusaug29,plusboost63,plusde,q,s1,y]
           ·linarith only[J,P,U,a6,a8,bad62,d3,d5,e5,g0,n,p,p9,plusaug29,plusboost63,plusde,q,u]
      ·rcases F with F|F
       ·linarith only[B,F,J,U,a4,a6,a7,b4,bad62,c8,e5,f,g0,g7,n,p9,plusaug29,q,s1,u,y]
       ·linarith only[B,D,F,b4,b6,bad62,c8,e0,e5,f,g0,n,p,plusaug29,q,u]
     ·rcases u with u|u
      ·rcases F with F|F
       ·rcases plusintz with plusintz|plusintz
        ·rcases j3 with j3|j3
         ·linarith only[E,e8,g0,j3,plusaug26]
         ·rcases s8 with s8|s8
          ·rcases d5 with d5|d5
           ·linarith only[F,J,a4,a7,bad62,c8,d5,e0,f,g0,j3,plusaug29,q,s1,y]
           ·linarith only[E,F,J,P,a4,a6,a7,b3,bad62,c8,d5,g0,p9,plusaug29,q,s1,s8,u,y]
          ·rcases d5 with d5|d5
           ·linarith only[F,J,U,a4,a6,a7,bad62,c8,d5,e5,f,n,plusaug29,plusintz,q,s1,s8,y]
           ·linarith only[E,F,J,U,a4,a6,a7,bad62,c8,d5,e0,e5,g7,n,plusaug29,plusintz,q,s1,s8,y]
        ·linarith only[E,F,J,a4,a6,a7,b3,bad62,c8,d3,e5,f,n,plusaug29,plusintz,q,s1,y]
       ·rcases s8 with s8|s8
        ·rcases j3 with j3|j3
         ·linarith only[E,e8,g0,j3,plusaug26]
         ·rcases h4 with h4|h4
          ·rcases plusred with plusred|plusred
           ·linarith only[g0,j3,p9,plusred,s8]
           ·rcases plusde with plusde|plusde
            ·linarith only[D,E,F,J,a4,a7,b3,bad62,c0,f,h,h4,j3,plusaug29,plusde,plusred,s1]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug29,plusboost63]
             ·linarith only[D,E,F,J,b3,bad62,c0,d3,g7,h,h4,j3,n,p,plusboost63,plusde,plusred]
             ·linarith only[D,F,G,J,P,a4,a7,bad62,c0,g7,h,h4,j3,p9,plusaug29,plusboost63,plusde,s1,s8,y]
             ·linarith only[D,F,G,J,P,a4,b3,bad62,c0,d3,g7,h,h4,n,p,plusaug29,plusboost63,plusde,plusred,s1]
          ·linarith only[B,D,F,P,a4,a6,bad62,c8,e5,g0,h4,p,p9,plusaug29,q,s8,u,y]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases plusintz with plusintz|plusintz
          ·rcases plusde with plusde|plusde
           ·linarith only[D,F,J,U,a4,a6,bad62,e5,g7,h,n,p,plusaug30,plusde,q,s1,s8,u,y]
           ·linarith only[D,F,J,U,a6,a8,bad62,e5,g7,h,n,p,plusaug30,plusde,plusintz,q,s1,s8,u,y]
          ·linarith only[D,F,J,K,U,a8,bad62,c8,d3,e5,h,n,p,p9,plusaug30,plusintz,q,u]
         ·rcases plusintz with plusintz|plusintz
          ·linarith only[D,F,J,K,U,a8,bad62,c8,d3,g7,h,n,p,plusaug29,plusaug30,plusintz,s1,s8,u,y]
          ·linarith only[D,F,J,U,a8,bad62,c8,d3,g7,h,n,p,p9,plusaug29,plusaug30,plusintz,q,s1,u,y]
      ·linarith only[B,J,K,U,a8,b4,bad62,c8,e0,e5,f,g0,g7,n,p,p9,plusaug29,q,s1,u,y]
    ·rcases u with u|u
     ·rcases g7 with g7|g7
      ·rcases d5 with d5|d5
       ·linarith only[J,K,P,a4,a7,b6,bad62,c8,d5,e5,f,g0,g7,p9,plusaug29,s1,u,y]
       ·rcases plusde with plusde|plusde
        ·linarith only[E,J,a4,a7,b6,bad62,c8,d5,e5,f,g0,g7,p9,plusaug29,plusde,q,s1,u,y]
        ·rcases h4 with h4|h4
         ·rcases plusaug30 with plusaug30|plusaug30
          ·rcases s8 with s8|s8
           ·rcases e6 with e6|e6
            ·linarith only[E,G,J,K,a4,b3,bad62,d3,d5,e6,g0,n,p,p9,plusaug30,plusde,s8,u]
            ·linarith only[E,K,M,P,a4,b3,bad62,d5,e6,g0,p,p9,plusaug30,plusde,s8,u]
           ·rcases plusintz with plusintz|plusintz
            ·rcases e6 with e6|e6
             ·linarith only[E,K,U,a8,bad62,c8,d5,e5,e6,f,n,p,p9,plusaug30,plusintz,s8,u]
             ·linarith only[E,K,M,a4,bad62,d5,e5,e6,h,p,p9,plusaug30,plusde,s8,u]
            ·linarith only[E,J,K,U,bad62,c8,d3,d5,e5,f,h,n,p,plusaug30,plusintz,u]
          ·rcases e6 with e6|e6
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug29,plusboost63]
            ·linarith only[E,G,J,K,U,a4,bad62,d3,d5,e6,g0,n,p,p9,plusaug30,plusboost63,plusde,u]
            ·linarith only[G,J,K,a4,a7,bad62,c0,c8,d5,e6,f,g0,g7,h4,p9,plusaug26,plusaug29,plusboost63,s1,u]
            ·linarith only[G,J,K,U,a4,bad62,d3,d5,e6,g0,n,p,p9,plusaug29,plusaug30,plusboost63,plusde,u]
           ·linarith only[E,K,M,P,a4,b3,bad62,d5,e6,g0,p,p9,plusaug29,plusaug30,plusde,u]
         ·rcases s8 with s8|s8
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[B,E,G,a4,b3,bad62,g0,h4,p,plusboost63,plusde,s8,u,y]
           ·linarith only[B,G,J,a4,a7,b6,bad62,c8,d5,f,g0,g7,h4,p9,plusaug29,plusboost63,q,s1,u,y]
           ·linarith only[B,G,a4,b3,bad62,g0,h4,p,plusaug29,plusboost63,plusde,s8,u,y]
          ·rcases plusaug30 with plusaug30|plusaug30
           ·rcases plusintz with plusintz|plusintz
            ·rcases h5 with h5|h5
             ·linarith only[B,E,J,K,a8,b6,bad62,c8,d5,e5,h4,h5,n,p,p9,plusaug30,plusintz,s1,s8,u,y]
             ·linarith only[B,E,U,a8,bad62,d5,e5,h4,h5,n,p,plusaug30,plusde,plusintz,s8,u,y]
            ·linarith only[B,E,J,K,U,bad62,c8,d3,d5,e5,f,h4,n,p,plusaug30,plusintz,q,u,y]
           ·linarith only[B,E,G,K,U,a8,bad62,c8,d5,f,h4,n,p,p9,plusaug29,plusaug30,s8,u,y]
      ·linarith only[E,J,K,P,a3,a4,b3,bad62,c8,e5,f,g7,h,p,p9,plusaug29,s1,u,y]
     ·linarith only[B,J,K,a4,b4,b6,bad62,c8,e0,e5,f,g0,n,p,p9,plusaug29,plusaug49,q,s1,u,y]
   ·rcases u with u|u
    ·rcases p9 with p9|p9
     ·rcases s8 with s8|s8
      ·rcases j3 with j3|j3
       ·linarith only[E,e8,g0,j3,plusaug26]
       ·rcases plusred with plusred|plusred
        ·linarith only[g0,j3,p9,plusred,s8]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases plusde with plusde|plusde
          ·linarith only[E,J,P,a8,bad62,d3,e5,e8,f,j3,n,p,plusaug30,plusaug49,plusde,plusred,s1,s8]
          ·rcases F with F|F
           ·rcases plusaug93 with plusaug93|plusaug93
            ·linarith only[F,J,a8,bad62,c8,d3,e5,f,j3,n,p,plusaug30,plusaug49,plusaug93,plusred,s1,s8]
            ·linarith only[F,J,K,a4,bad62,c8,d3,f,g0,j3,n,p,plusaug30,plusaug49,plusaug93,s1,s8,y]
           ·linarith only[D,F,J,P,a8,bad62,d3,e0,g0,j3,n,p,p9,plusaug30,plusde,plusred,s1,s8,u]
         ·rcases F with F|F
          ·linarith only[F,J,K,a8,bad62,c8,d3,f,g0,j3,n,p,plusaug29,plusaug30,plusaug49,plusred,s1,s8]
          ·linarith only[D,F,J,K,P,a8,bad62,c8,d3,g0,j3,n,p,p9,plusaug29,plusaug30,plusred,s1,s8,u]
      ·rcases F with F|F
       ·rcases e4 with e4|e4
        ·linarith only[E,F,G,J,U,a4,a6,a7,bad62,c8,d3,e4,e5,g0,n,p9,plusaug29,q,s1,u]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·linarith only[E,F,G,J,K,U,a4,b3,bad62,c8,d3,e4,e5,f,n,p,plusaug30,s1,s8]
         ·linarith only[E,F,G,J,K,U,a4,b3,bad62,c8,d3,e4,f,n,p,plusaug29,plusaug30,s1,s8]
       ·rcases plusred with plusred|plusred
        ·rcases e4 with e4|e4
         ·rcases g7 with g7|g7
          ·rcases plusaug30 with plusaug30|plusaug30
           ·linarith only[D,F,K,P,U,a8,bad62,c8,e4,e5,g0,g7,n,p,p9,plusaug30,plusred,u]
           ·rcases j3 with j3|j3
            ·linarith only[E,e8,g0,j3,plusaug26]
            ·rcases plusde with plusde|plusde
             ·linarith only[G,U,a3,a4,a7,bad62,c8,e4,e8,f,g7,j3,plusaug29,plusaug30,plusde,q,u]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug29,plusboost63]
              ·linarith only[D,F,U,a8,bad62,h,n,p,p9,plusaug30,plusboost63,plusde,s8,u]
              ·linarith only[D,F,G,U,a4,a7,bad62,e4,g7,h,j3,p9,plusaug29,plusaug30,plusboost63,plusde,plusred,u]
              ·rcases d5 with d5|d5
               ·linarith only[D,F,G,U,a4,a7,bad62,d5,e4,h,j3,p9,plusaug29,plusaug30,plusboost63,plusde,plusred,u]
               ·linarith only[U,a8,bad62,d5,h,n,p,p9,plusaug29,plusaug30,plusboost63,plusde,s8,u]
          ·linarith only[U,a3,a4,bad62,c8,e0,e4,e5,e8,g7,h,n,p,p9,plusaug29,plusred,q,u]
         ·linarith only[U,e4,p9,plusred]
        ·rcases e4 with e4|e4
         ·linarith only[b6,d3,e4,plusred,s1]
         ·linarith only[D,F,J,K,P,U,a8,bad62,c8,d3,e4,e5,g0,n,p,p9,plusaug29,plusred,s1,s8]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases g7 with g7|g7
       ·rcases s8 with s8|s8
        ·rcases F with F|F
         ·rcases plusaug93 with plusaug93|plusaug93
          ·linarith only[E,F,J,a4,b3,b6,bad62,c8,d3,f,g0,g7,n,p,p9,plusaug30,plusaug93,s1,s8,u]
          ·linarith only[F,J,K,a4,b6,bad62,c8,d3,f,g0,n,p,p9,plusaug30,plusaug49,plusaug93,s8,u,y]
         ·rcases e6 with e6|e6
          ·linarith only[D,E,F,G,J,K,a4,b3,bad62,c8,d3,e6,g0,n,p,p9,plusaug30,s8,u]
          ·linarith only[D,E,F,J,K,M,P,a4,b3,bad62,c8,d3,e6,g0,n,p,p9,plusaug30,s8,u]
        ·rcases F with F|F
         ·linarith only[F,J,K,a4,b6,bad62,c8,d3,e5,f,g7,n,p,p9,plusaug30,s1,s8,u,y]
         ·rcases plusintz with plusintz|plusintz
          ·rcases plusde with plusde|plusde
           ·linarith only[E,a4,b3,b6,bad62,e5,f,g7,p9,plusaug30,plusde,plusintz,s8,u]
           ·rcases h5 with h5|h5
            ·linarith only[D,F,J,a8,b6,bad62,d3,e5,h,h5,n,p,p9,plusaug30,plusde,s8,u]
            ·rcases plusaug93 with plusaug93|plusaug93
             ·linarith only[U,a6,a8,bad62,e5,h,h5,n,p,p9,plusaug30,plusaug93,plusde,plusintz,s8,u]
             ·rcases e6 with e6|e6
              ·linarith only[D,F,K,U,a8,bad62,e5,e6,h5,n,p,p9,plusaug30,plusaug93,plusde,s8,u]
              ·rcases d5 with d5|d5
               ·linarith only[D,F,J,a4,b6,bad62,d3,d5,e5,h,n,p,p9,plusaug30,plusde,plusintz,s8,u]
               ·linarith only[D,F,K,M,a4,bad62,d5,e5,e6,h,p,p9,plusaug30,plusde,s8,u]
          ·linarith only[D,F,J,K,U,bad62,c8,d3,e5,f,h,n,p,plusaug30,plusintz,u]
       ·linarith only[E,J,K,P,a4,b3,b6,bad62,c8,d3,e5,e8,g7,h,n,p,p9,plusaug30,u]
      ·rcases j3 with j3|j3
       ·linarith only[E,e8,g0,j3,plusaug26]
       ·rcases g7 with g7|g7
        ·rcases e6 with e6|e6
         ·rcases plusde with plusde|plusde
          ·linarith only[E,a4,b3,b6,bad62,f,g7,j3,p9,plusaug29,plusaug30,plusde,u]
          ·rcases plusintz with plusintz|plusintz
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug29,plusboost63]
            ·linarith only[E,G,J,K,U,a4,bad62,c8,d3,e6,f,g0,n,p,p9,plusaug30,plusboost63,u]
            ·linarith only[G,J,K,a4,b6,bad62,d3,e6,j3,p9,plusaug29,plusaug30,plusaug49,plusboost63,plusde,plusintz]
            ·rcases d5 with d5|d5
             ·linarith only[J,K,a4,b6,bad62,d3,d5,e6,j3,p9,plusaug29,plusaug30,plusaug49,plusde,plusintz]
             ·linarith only[G,J,K,U,a4,bad62,d3,d5,e6,g0,n,p,p9,plusaug29,plusaug30,plusboost63,plusde,u]
           ·linarith only[E,G,J,K,U,a4,bad62,c8,d3,e6,f,n,p,p9,plusaug29,plusaug30,plusintz,u]
         ·rcases F with F|F
          ·linarith only[F,J,K,a8,b6,bad62,c8,d3,f,g0,j3,n,p,p9,plusaug29,plusaug30,s1,u,y]
          ·rcases plusde with plusde|plusde
           ·linarith only[E,a4,b3,b6,bad62,f,g7,j3,p9,plusaug29,plusaug30,plusde,u]
           ·rcases d5 with d5|d5
            ·linarith only[D,F,J,P,a4,b6,bad62,d3,d5,h,j3,n,p,p9,plusaug29,plusaug30,plusde,u]
            ·linarith only[D,F,K,M,P,a4,b3,bad62,d5,e6,g0,p,p9,plusaug29,plusaug30,plusde,u]
        ·linarith only[E,J,K,a3,a4,b3,b6,bad62,c8,d3,g7,h,j3,n,p,p9,plusaug29,plusaug30,u]
    ·rcases h4 with h4|h4
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[B,E,G,J,K,b3,b4,b6,bad62,c8,d3,e5,e8,g0,h4,n,p,plusaug30,u,x]
      ·linarith only[B,E,G,J,K,b4,b6,bad62,c8,d3,e8,g0,h4,n,p,plusaug29,plusaug30,q,u,x]
     ·rcases e4 with e4|e4
      ·linarith only[B,a4,b4,b6,bad62,c8,e0,e4,e5,f,g0,n,p,plusaug29,q,u]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[B,E,G,J,K,a4,b3,b4,b6,bad62,c8,d3,e4,e5,g0,n,p,plusaug30,q,u]
       ·linarith only[B,E,G,J,K,a4,b4,b6,bad62,c8,d3,e4,g0,h4,n,p,plusaug29,plusaug30,q,s1,u]
 ·rcases b4 with b4|b4
  ·rcases h4 with h4|h4
   ·rcases plusred with plusred|plusred
    ·linarith only[b4,plusred,x,y]
    ·rcases j3 with j3|j3
     ·linarith only[E,e8,g0,j3,plusaug26]
     ·rcases F with F|F
      ·linarith only[D,F,J,K,L,P,b4,bad62,c0,c8,f,g0,h4,j3,n,p,plusaug29,x,y]
      ·rcases plusde with plusde|plusde
       ·linarith only[D,E,F,J,L,P,b4,bad62,c0,e8,h4,n,p,plusaug29,plusde,x]
       ·rcases u with u|u
        ·rcases p9 with p9|p9
         ·rcases plusintz with plusintz|plusintz
          ·rcases d5 with d5|d5
           ·linarith only[D,F,J,L,P,U,b4,bad62,c0,d5,g0,h4,j3,n,p,plusaug29,plusde,u,x,y]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug29,plusboost63]
            ·linarith only[D,F,J,L,P,U,a8,bad62,c0,g0,h4,n,p,p9,plusboost63,plusde,plusred,u,x]
            ·linarith only[D,J,L,b4,bad62,c0,d5,e0,h,h4,j3,n,p,plusaug29,plusboost63,plusde,plusintz,x,y]
            ·linarith only[D,J,L,P,U,a8,bad62,c0,d5,g0,h4,n,p,p9,plusaug29,plusboost63,plusde,plusred,u,x]
          ·linarith only[D,F,J,L,U,a8,bad62,c0,h,h4,n,p,p9,plusaug29,plusde,plusintz,plusred,u,x]
         ·rcases d5 with d5|d5
          ·linarith only[D,E,F,J,L,P,a4,b3,b4,bad62,c0,d5,e5,g0,h4,p,p9,plusaug29,plusaug49,plusde,x,y]
          ·rcases e6 with e6|e6
           ·linarith only[D,E,F,J,K,L,a4,b3,bad62,c0,c8,e6,f,h4,n,p,p9,plusaug26,plusaug29,plusred,u,x]
           ·rcases plusaug30 with plusaug30|plusaug30
            ·rcases s8 with s8|s8
             ·linarith only[D,F,J,K,L,M,P,a4,bad62,c0,d5,e6,g0,h4,n,p,p9,plusaug30,plusde,plusred,s8,u,x]
             ·linarith only[D,F,K,M,a4,bad62,d5,e5,e6,h,p,p9,plusaug30,plusde,s8,u]
            ·linarith only[D,F,K,M,P,a4,b3,bad62,d5,e6,g0,p,p9,plusaug29,plusaug30,plusde,u]
        ·linarith only[D,E,F,b3,b4,bad62,h,h4,j3,n,p,plusaug29,plusde,u,x,y]
   ·rcases F with F|F
    ·rcases e4 with e4|e4<;>linarith only[B,D,F,J,L,P,a4,a6,b4,bad62,c8,e4,e5,g0,h4,n,p,plusaug29,q,x,y]
    ·rcases e4 with e4|e4
     ·rcases u with u|u
      ·rcases plusde with plusde|plusde
       ·linarith only[D,F,J,L,P,U,a4,a6,b4,bad62,e4,e5,f,g0,plusaug29,plusde,q,u,x,y]
       ·rcases d5 with d5|d5
        ·linarith only[D,F,J,L,P,U,a4,a6,b4,bad62,d5,e0,e4,g0,plusaug29,plusde,q,u,x,y]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases s8 with s8|s8
          ·linarith only[B,E,G,a4,b3,bad62,g0,h4,p,plusaug30,plusde,s8,u,y]
          ·rcases plusintz with plusintz|plusintz
           ·rcases h5 with h5|h5
            ·linarith only[D,F,J,L,P,U,a6,a8,b4,bad62,e5,h5,n,p,plusaug30,plusde,q,s8,u,x,y]
            ·linarith only[B,D,F,U,a8,bad62,e5,h4,h5,n,p,plusaug30,plusde,plusintz,s8,u,y]
           ·linarith only[B,D,J,K,L,U,bad62,c8,e5,f,h4,n,p,plusaug30,plusintz,q,u,x,y]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[B,E,G,U,bad62,g0,h4,n,p,plusaug30,plusboost63,plusde,u,y]
          ·linarith only[B,Q,U,a4,a7,b4,bad62,d5,e4,g0,h4,plusaug14,plusaug29,plusaug30,plusboost63,plusde,u,x,y]
          ·linarith only[B,G,U,bad62,g0,h4,n,p,plusaug29,plusaug30,plusboost63,plusde,u,y]
      ·linarith only[B,D,F,P,a4,a6,b4,bad62,c8,e4,e5,g0,n,p,plusaug29,q,u,x,y]
     ·rcases d5 with d5|d5
      ·linarith only[D,J,K,L,P,a4,b4,bad62,c8,d5,e4,e5,g0,n,p,plusaug29,q,x,y]
      ·rcases plusde with plusde|plusde
       ·linarith only[D,F,J,L,P,a4,a6,b4,bad62,e4,e5,f,g0,n,p,plusaug29,plusde,q,x,y]
       ·rcases u with u|u
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases s8 with s8|s8
          ·linarith only[B,E,G,a4,b3,bad62,g0,h4,p,plusaug30,plusde,s8,u,y]
          ·rcases plusintz with plusintz|plusintz
           ·rcases h5 with h5|h5
            ·linarith only[D,F,J,L,P,U,a6,a8,b4,bad62,e5,h5,n,p,plusaug30,plusde,q,s8,u,x,y]
            ·linarith only[B,D,F,U,a8,bad62,e5,h4,h5,n,p,plusaug30,plusde,plusintz,s8,u,y]
           ·linarith only[B,D,J,K,L,U,bad62,c8,e5,f,h4,n,p,plusaug30,plusintz,q,u,x,y]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[B,E,G,U,bad62,g0,h4,n,p,plusaug30,plusboost63,plusde,u,y]
          ·linarith only[B,P,U,a4,a6,b4,bad62,d5,e4,g0,h4,p,plusaug29,plusaug30,plusboost63,plusde,q,u,x,y]
          ·linarith only[B,G,U,bad62,g0,h4,n,p,plusaug29,plusaug30,plusboost63,plusde,u,y]
        ·linarith only[B,D,F,P,a6,b4,bad62,e5,g0,n,p,plusaug29,plusde,q,u,x,y]
  ·rcases u with u|u
   ·rcases s8 with s8|s8
    ·rcases plusred with plusred|plusred
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases F with F|F
       ·linarith only[D,E,F,J,K,L,a3,a4,b3,b4,b6,bad62,c8,e0,f,g0,n,p,plusaug30,q,s8,u]
       ·rcases j3 with j3|j3
        ·linarith only[E,e8,g0,j3,plusaug26]
        ·rcases e6 with e6|e6
         ·linarith only[D,E,F,G,J,K,L,a4,b3,bad62,c8,e6,g0,j3,n,p,plusaug30,plusred,s8,u,x]
         ·linarith only[D,E,F,J,K,L,M,P,a4,b3,bad62,c8,e6,g0,j3,n,p,plusaug30,plusred,s8,u,x]
      ·rcases j3 with j3|j3
       ·linarith only[E,e8,g0,j3,plusaug26]
       ·rcases plusde with plusde|plusde
        ·linarith only[E,P,U,a4,b3,bad62,f,j3,n,p,plusaug29,plusaug30,plusde,plusred,s8,u]
        ·rcases g7 with g7|g7
         ·rcases e6 with e6|e6
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[D,E,G,J,K,L,a4,bad62,e6,g0,j3,n,p,plusaug30,plusboost63,plusde,plusred,s8,u,x]
           ·linarith only[D,G,J,K,L,a4,bad62,e6,g0,j3,n,p,plusaug29,plusaug30,plusboost63,plusde,plusred,s8,u,x]
           ·linarith only[D,G,J,K,L,a4,bad62,e6,g0,j3,n,p,plusaug29,plusaug30,plusboost63,plusde,plusred,s8,u,x]
          ·rcases d5 with d5|d5
           ·rcases F with F|F
            ·linarith only[D,F,G,J,K,L,M,a4,b4,bad62,d5,e6,g0,g7,j3,n,p,plusaug29,plusaug30,plusde,s8,u,y]
            ·linarith only[D,F,J,L,P,a4,b6,bad62,d5,g0,j3,n,p,plusaug29,plusaug30,plusde,s8,u,x]
           ·linarith only[E,K,M,P,a4,bad62,d5,e6,g0,j3,p,plusaug29,plusaug30,plusde,plusred,s8,u]
         ·linarith only[E,P,U,a4,b3,bad62,g7,j3,n,p,plusaug29,plusaug30,plusde,plusred,s8,u]
     ·linarith only[D,J,K,L,P,a3,a4,b3,b4,b6,bad62,c8,f,g0,n,p,plusaug26,plusaug29,plusred,s8,u]
    ·rcases e4 with e4|e4
     ·rcases p9 with p9|p9
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases plusintz with plusintz|plusintz
        ·rcases F with F|F
         ·linarith only[D,F,J,L,U,a3,a4,a6,a7,b4,bad62,c8,e4,e5,e8,n,p9,plusaug30,q,s8,u,y]
         ·rcases h4 with h4|h4
          ·rcases g7 with g7|g7
           ·rcases plusred with plusred|plusred
            ·linarith only[D,F,K,P,U,a8,bad62,c8,e4,e5,g0,g7,n,p,p9,plusaug30,plusred,u]
            ·linarith only[D,F,J,K,L,P,U,a8,b4,bad62,c0,c8,e4,e5,g0,h4,n,p,p9,plusaug30,plusred,u]
           ·rcases plusde with plusde|plusde
            ·linarith only[D,F,U,a6,bad62,e4,e5,g7,h,n,p,plusaug30,plusde,plusintz,q,s8,u]
            ·linarith only[D,F,U,a8,bad62,e0,e5,g7,h,n,p,plusaug30,plusde,plusintz,s8,u]
          ·rcases g7 with g7|g7
           ·rcases h5 with h5|h5
            ·linarith only[B,D,F,J,K,L,P,U,a8,b4,bad62,c8,e5,g0,g7,h4,h5,n,p,p9,plusaug30,u]
            ·linarith only[B,D,J,K,L,U,a8,b4,bad62,c8,e4,e5,g7,h4,h5,n,p,p9,plusaug30,q,s8,u]
           ·linarith only[B,D,J,L,U,a6,a8,b4,bad62,c8,e0,e5,g7,h,h4,n,p,plusaug30,plusintz,q,s8,u]
        ·linarith only[D,J,K,L,U,bad62,c8,e5,f,h,n,p,plusaug30,plusintz,u,x]
       ·rcases j3 with j3|j3
        ·linarith only[E,e8,g0,j3,plusaug26]
        ·rcases d5 with d5|d5
         ·linarith only[D,J,K,L,U,a4,a7,bad62,c8,d5,e4,h,j3,p9,plusaug29,plusaug30,q,s8,u,x]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[D,E,J,K,L,P,U,a8,bad62,c8,d5,g0,n,p,p9,plusaug30,plusboost63,s8,u,x]
          ·linarith only[U,a4,a6,a7,bad62,c8,d5,e4,f,h,j3,n,p9,plusaug29,plusaug30,plusboost63,q,u]
          ·linarith only[D,J,K,L,P,U,a8,bad62,c8,d5,g0,n,p,p9,plusaug29,plusaug30,plusboost63,s8,u,x]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases plusintz with plusintz|plusintz
        ·rcases plusde with plusde|plusde
         ·linarith only[U,a3,b3,b6,bad62,e4,e5,f,h,n,p,p9,plusaug30,plusde,plusintz,s8,u]
         ·rcases d5 with d5|d5
          ·linarith only[D,J,L,a4,b6,bad62,d5,e4,e5,h,n,p,p9,plusaug30,plusde,plusintz,s8,u,x]
          ·rcases e6 with e6|e6
           ·linarith only[E,K,U,a8,bad62,c8,d5,e5,e6,f,n,p,p9,plusaug30,plusintz,s8,u]
           ·linarith only[E,K,M,a4,bad62,d5,e5,e6,h,p,p9,plusaug30,plusde,s8,u]
        ·linarith only[D,J,K,L,U,bad62,c8,e5,f,h,n,p,plusaug30,plusintz,u,x]
       ·rcases plusde with plusde|plusde
        ·linarith only[E,a4,b3,b6,bad62,e8,f,h,p,p9,plusaug29,plusaug30,plusde,s8,u]
        ·rcases g7 with g7|g7
         ·rcases d5 with d5|d5
          ·linarith only[D,J,L,Q,a4,a7,b6,bad62,d5,e4,g7,h,p9,plusaug29,plusaug30,plusde,s8,u,x]
          ·rcases e6 with e6|e6
           ·linarith only[D,E,G,J,K,L,U,a4,bad62,d5,e6,n,p,p9,plusaug29,plusaug30,plusde,s8,u,x]
           ·linarith only[E,K,M,a4,bad62,d5,e6,h,p,p9,plusaug29,plusaug30,plusde,s8,u]
         ·linarith only[E,K,Q,a4,b3,b6,bad62,c8,e4,g7,h,p,p9,plusaug29,plusaug30,plusde,s8,u]
     ·rcases p9 with p9|p9
      ·rcases plusred with plusred|plusred
       ·linarith only[U,e4,p9,plusred]
       ·rcases h5 with h5|h5<;>linarith only[D,J,K,L,P,U,a8,b4,bad62,c8,e4,e5,f,g0,h5,n,p,p9,plusaug29,plusred,s8]
      ·rcases F with F|F
       ·linarith only[D,E,F,J,L,a3,a4,b3,b4,b6,bad62,c8,e5,f,h,n,p,p9,plusaug29,q,s8,u]
       ·rcases plusde with plusde|plusde
        ·linarith only[D,E,F,a4,b3,b6,bad62,e5,f,h,p,p9,plusaug29,plusde,s8,u]
        ·rcases g7 with g7|g7
         ·rcases d5 with d5|d5
          ·linarith only[D,F,J,L,a4,b6,bad62,d5,e5,g7,h,n,p,p9,plusaug29,plusde,s8,u,x]
          ·rcases plusintz with plusintz|plusintz
           ·rcases h5 with h5|h5
            ·rcases plusaug30 with plusaug30|plusaug30
             ·linarith only[D,F,J,L,a8,b6,bad62,e5,h,h5,n,p,p9,plusaug30,plusde,s8,u,x]
             ·linarith only[D,F,J,L,a8,b6,bad62,h,h5,n,p,p9,plusaug29,plusaug30,plusde,s8,u,x]
            ·rcases e6 with e6|e6
             ·rcases plusaug30 with plusaug30|plusaug30
              ·linarith only[D,F,K,U,a8,bad62,e5,e6,h5,n,p,p9,plusaug30,plusde,plusintz,s8,u]
              ·linarith only[D,F,K,U,a8,bad62,e6,h5,n,p,p9,plusaug29,plusaug30,plusde,plusintz,s8,u]
             ·rcases plusaug30 with plusaug30|plusaug30
              ·linarith only[D,F,K,M,a4,bad62,d5,e5,e6,h,p,p9,plusaug30,plusde,s8,u]
              ·linarith only[D,F,K,M,a4,bad62,d5,e6,h,p,p9,plusaug29,plusaug30,plusde,s8,u]
           ·rcases plusaug30 with plusaug30|plusaug30
            ·linarith only[D,J,K,L,U,bad62,c8,e5,f,h,n,p,plusaug30,plusintz,u,x]
            ·rcases e6 with e6|e6
             ·linarith only[D,E,F,G,J,K,L,U,a4,bad62,c8,e6,n,p,p9,plusaug29,plusaug30,plusintz,u,x]
             ·linarith only[D,F,K,M,a4,b3,bad62,d5,e6,h,p,p9,plusaug29,plusaug30,plusde,plusintz,u]
         ·linarith only[D,E,F,a4,b3,b6,bad62,e5,g7,h,p,p9,plusaug29,plusde,s8,u]
   ·rcases F with F|F
    ·linarith only[B,D,F,J,L,b4,b6,bad62,c8,e0,e5,f,g0,n,p,plusaug29,q,u]
    ·linarith only[B,D,E,F,b4,b6,bad62,c8,e5,e8,f,g0,n,p,plusaug29,q,u]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤2*k-1*l-1*s+1*(a%2)+7*i-1*b-1*R+2*H+2*w:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine tree65ea (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - la;omega
 ·clear * - previous;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nk;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey je nd ne op we;omega
 ·clear * - ex na nb nc nd ne nf;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
