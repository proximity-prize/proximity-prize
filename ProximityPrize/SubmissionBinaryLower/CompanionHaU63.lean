import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63haU {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee restU restX restZ:ℤ}
 (d3:0≤ i)
 (F0:0≤ i-b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (a5:0≤ -a+o-2*R+T+2*g-uu)
 (F:0≤ a-o-yy+R-g+zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (l9:0≤ rB)
 (h9:0≤ 2-rB)
 (t3:0≤ rB-rD)
 (n1:0≤ -rB+rD)
 (b6:0≤ -1-d∨0≤ d)
 (u:0≤ -R+T∨0≤ -4+R-T)
 (b4:0≤ -k-2*z∨0≤ -4+k+2*z)
 (e3:0≤ -4-k-2*z∨0≤ k+2*z)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug111:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug204:0≤ -(zz-restZ+(-2)*(g-yy))+(-4)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug226:0≤ -(uu-restU+(2)*(R-T))+(-4)∨0≤ (uu-restU+(2)*(R-T))-(0))
 (plusaug227:0≤ -(uu-restU+(2)*(R-T))+(0)∨0≤ (uu-restU+(2)*(R-T))-(4))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut6:0≤ (0)-(xr-1*rB+restU)∨0≤ (xr-1*rB+restU)-(4))
 (pluscut7:0≤ (-4)-(R-1*T+uu-1*restU)∨0≤ (R-1*T+uu-1*restU)-(0))
 (pluscut8:0≤ (0)-(-1*R+T-1*xr+2*yr-1*uu+rD)∨0≤ (-1*R+T-1*xr+2*yr-1*uu+rD)-(4))
 (plushirestU:0≤ 2-restU)
 (plushirestX:0≤ 2-restX)
 (plushirestZ:0≤ 2-restZ)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusuu:0≤ 2*fee+restU)
 (plusux:0≤ 2*fee+uu-xr+restX∨0≤ 2*fee+uu-zz+restZ):
 0≤2*k-2*l+a-z+10*i-b+4*fee:=by
 by_contra! bad62
 rcases e3 with e3|e3
 ·linarith only[C,d0,e3,e4,plusaug26]
 ·rcases plusaug227 with plusaug227|plusaug227
  ·rcases pluscut6 with pluscut6|pluscut6
   ·rcases d4 with d4|d4
    ·rcases y with y|y
     ·rcases b4 with b4|b4
      ·rcases plusaug226 with plusaug226|plusaug226
       ·linarith only[C,E,F0,Q,a2,b4,bad62,d3,e4,h,p,plusaug226,plushirestU,plusuu,y]
       ·rcases pluscut8 with pluscut8|pluscut8
        ·rcases b6 with b6|b6
         ·linarith only[B,F0,I,Q,a2,b5,b6,bad62,c0,d4,e3,h,p,plusaug227,plushirestU,plusuu,y]
         ·rcases pluscut7 with pluscut7|pluscut7
          ·rcases plusux with plusux|plusux
           ·rcases plusaug30 with plusaug30|plusaug30
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·linarith only[L,Q,b4,b5,bad62,d0,h,plusaug0,plusaug226,plusaug30,plusuu,x,y]
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·linarith only[L,Q,b4,b5,bad62,d0,h,plusaug2,plusaug226,plusaug30,plusuu,x,y]
              ·rcases plusintD2 with plusintD2|plusintD2
               ·linarith only[B,I,L,a5,b5,bad62,c0,d4,g7,h,plusaug0,plusaug2,plusaug226,plusaug30,plusintD2,plusuu,q]
               ·linarith only[E,L,Q,b4,b5,bad62,d0,g5,h,plusaug227,plusaug30,plushirestU,plusintD2,plusuu,y]
              ·linarith only[plusaug0,plusaug2]
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·linarith only[L,Q,b4,b5,bad62,d0,h,plusaug2,plusaug226,plusaug30,plusuu,x,y]
              ·linarith only[plusaug0,plusaug2]
              ·linarith only[F0,L,Q,b4,b6,bad62,d0,h,plusaug0,plusaug2,plusaug227,plushirestU,plusuu,y]
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[plusaug2,plusaug30,x]
             ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
              ·linarith only[plusaug0,plusaug30,x]
              ·rcases plusintD2 with plusintD2|plusintD2
               ·linarith only[B,F0,I,L,a5,bad62,c0,d4,e3,g7,h,plusaug0,plusaug2,plusaug226,plusaug30,plusintD2,plusuu,q]
               ·linarith only[B,E,F0,L,Q,b4,bad62,c0,g5,h,plusaug227,plusaug30,plushirestU,plushirestX,plusintD2,plusuu,plusux,y]
              ·linarith only[plusaug0,plusaug2]
             ·linarith only[F0,I,L,Q,a2,b4,b6,bad62,h,plusaug2,plusaug227,plusaug30,plushirestU,plusuu,y]
           ·linarith only[F,F0,L,a2,a5,b4,b5,b6,bad62,d0,g7,h,plusaug226,pluscut7,plushirestU,plushirestZ,plusux,q,t,y]
          ·linarith only[B,F0,Q,a2,b4,b5,bad62,c0,d0,d4,g5,g7,h,n1,plusaug227,pluscut6,pluscut7,pluscut8,plusuu,q,y]
        ·linarith only[B,F0,I,L,Q,b4,b5,bad62,c0,h,h9,plusaug226,pluscut6,pluscut8,plushirestU,plusuu,t3,y]
      ·linarith only[B,F0,Q,b0,b4,bad62,c0,d3,d4,h,plusaug227,plushirestU,plusuu,y]
     ·rcases b4 with b4|b4
      ·rcases pluscut8 with pluscut8|pluscut8
       ·rcases b6 with b6|b6
        ·linarith only[B,F,F0,I,a2,b5,b6,bad62,c0,e3,h,h9,p,pluscut6,plusuu,t,y]
        ·linarith only[C,F,F0,a2,a5,b4,b6,bad62,d3,e4,e5,h,n1,pluscut6,pluscut8,plusuu,t,y]
       ·linarith only[B,C,F0,Q,b4,bad62,c0,d3,e4,h,h9,pluscut6,pluscut8,plushirestU,plusuu,t3]
      ·linarith only[B,F,F0,a2,b0,b4,bad62,c0,d3,h,h9,p,pluscut6,plusuu,t,y]
    ·rcases y with y|y
     ·rcases plusaug226 with plusaug226|plusaug226
      ·linarith only[C,E,F0,Q,a2,b0,bad62,d3,e4,h,p,plusaug226,plushirestU,plusuu,y]
      ·rcases pluscut8 with pluscut8|pluscut8
       ·linarith only[E,F0,I,Q,a2,b0,bad62,d3,d4,d5,e5,g7,h,n1,plusaug227,pluscut6,pluscut8,plusuu,q,y]
       ·linarith only[B,F0,I,L,Q,b5,bad62,c0,d3,h,h9,plusaug226,pluscut6,pluscut8,plushirestU,plusuu,t3,y]
     ·rcases b4 with b4|b4
      ·rcases pluscut8 with pluscut8|pluscut8
       ·rcases b6 with b6|b6
        ·linarith only[B,F,F0,I,a2,b5,b6,bad62,c0,e3,h,h9,p,pluscut6,plusuu,t,y]
        ·linarith only[C,F,F0,a2,a5,b4,b6,bad62,d3,e4,e5,h,n1,pluscut6,pluscut8,plusuu,t,y]
       ·linarith only[B,C,F0,Q,b4,bad62,c0,d3,e4,h,h9,pluscut6,pluscut8,plushirestU,plusuu,t3]
      ·linarith only[B,F,F0,a2,b0,b4,bad62,c0,d3,h,h9,p,pluscut6,plusuu,t,y]
   ·rcases c1 with c1|c1
    ·linarith only[c1,l9,pluscut6,plushirestU]
    ·rcases plusaug204 with plusaug204|plusaug204
     ·rcases y with y|y
      ·rcases d4 with d4|d4
       ·linarith only[c1,d4,l9,pluscut6,plushirestU]
       ·linarith only[F,F0,M,N,Q,a2,b0,bad62,d3,d4,h,l9,p,plusaug204,plusaug227,pluscut6,plushirestU,plushirestZ,plusuu,t,y]
      ·linarith only[F,F0,M,N,a2,b0,bad62,c1,d3,h,l9,p,plusaug204,pluscut6,plushirestU,plushirestZ,plusuu,t,y]
     ·rcases y with y|y
      ·rcases pluscut7 with pluscut7|pluscut7
       ·rcases plusux with plusux|plusux
        ·linarith only[C,E,F0,Q,a2,b0,bad62,d3,d5,e4,g7,h,l9,p,pluscut6,pluscut7,plushirestU,plushirestX,plusux,q,y]
        ·linarith only[E,F,F0,M,N,Q,a2,b0,bad62,d3,d5,e5,g7,h,l9,p,plusaug204,pluscut6,pluscut7,plushirestU,plushirestZ,plusux,q,y]
       ·linarith only[E,F0,M,N,Q,a2,b0,bad62,c1,d3,d5,e5,g7,h,l9,plusaug227,pluscut6,pluscut7,plusuu,q,y]
      ·rcases pluscut7 with pluscut7|pluscut7
       ·linarith only[E,F,F0,M,N,Q,a2,b0,bad62,d3,h,l9,p,pluscut6,pluscut7,plushirestU,plusuu,t,y]
       ·linarith only[F,F0,M,N,a2,a5,b0,bad62,c1,d3,d5,e5,g7,h,l9,p,pluscut6,pluscut7,plusuu,q,t,y]
  ·rcases pluscut6 with pluscut6|pluscut6
   ·rcases u with u|u
    ·rcases y with y|y
     ·linarith only[B,F0,I,L,Q,a2,b5,bad62,c0,d3,g5,g7,h,h9,plusaug227,pluscut6,plusuu,q,u,y]
     ·rcases b4 with b4|b4
      ·rcases pluscut8 with pluscut8|pluscut8
       ·rcases b6 with b6|b6
        ·linarith only[B,F,F0,I,a2,b5,b6,bad62,c0,e3,h,h9,p,pluscut6,plusuu,t,y]
        ·linarith only[C,F,F0,a2,a5,b4,b6,bad62,d3,e4,e5,h,n1,pluscut6,pluscut8,plusuu,t,y]
       ·linarith only[B,C,F0,Q,b4,bad62,c0,d3,e4,h,h9,pluscut6,pluscut8,plushirestU,plusuu,t3]
      ·linarith only[B,F,F0,a2,b0,b4,bad62,c0,d3,h,h9,p,pluscut6,plusuu,t,y]
    ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
     ·linarith only[plusaug29,plusboost63]
     ·rcases y with y|y
      ·rcases b4 with b4|b4
       ·linarith only[L,Q,b4,b5,bad62,d0,h,plusaug227,plusaug26,plusboost63,plusuu,y]
       ·rcases d4 with d4|d4
        ·rcases plusaug111 with plusaug111|plusaug111
         ·linarith only[B,I,L,Q,b4,bad62,c0,d4,h,plusaug111,plusaug227,plusboost63,plushirestU,plusuu,y]
         ·linarith only[B,F0,I,L,Q,bad62,c0,d3,d4,h,plusaug111,plushirestU,plusuu,y]
        ·linarith only[B,F0,I,L,Q,b4,bad62,c0,d3,d4,h,h9,pluscut6,plushirestU,plusuu,u,y]
      ·linarith only[B,F,F0,I,L,a2,b5,bad62,c0,d3,h,h9,p,pluscut6,plushirestU,plusuu,t,u,y]
     ·rcases y with y|y
      ·linarith only[F0,I,L,Q,b5,bad62,d3,e5,h,plusaug227,plusboost63,plushirestU,plusuu,y]
      ·linarith only[F,F0,I,L,a2,b5,bad62,d3,e5,h,p,plusboost63,plushirestU,plusuu,t,u,y]
     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
      ·rcases plusux with plusux|plusux
       ·rcases b4 with b4|b4
        ·rcases y with y|y
         ·linarith only[F0,L,Q,b1,b4,b5,bad62,d0,e5,h,plusadv12,plusaug227,plushirestU,plusuu,y]
         ·linarith only[F,F0,L,a2,b1,b4,b5,bad62,d0,e5,h,p,plusadv12,plushirestU,plusuu,t,u,y]
        ·rcases b6 with b6|b6
         ·linarith only[F0,I,a2,b1,b4,b5,b6,bad62,e5,p,plusadv12,plushirestU,plusuu]
         ·rcases y with y|y
          ·rcases plusaug111 with plusaug111|plusaug111
           ·rcases plusaug30 with plusaug30|plusaug30
            ·linarith only[B,I,L,Q,b4,bad62,c0,h,plusaug111,plusaug227,plusaug30,plushirestX,plusuu,plusux,y]
            ·linarith only[B,F0,L,Q,b0,b1,b4,bad62,c0,e5,h,plusadv12,plusaug30,plushirestU,plushirestX,plusuu,plusux,y]
           ·linarith only[B,F0,I,L,Q,bad62,c0,d3,h,plusaug111,plushirestX,plusux,y]
          ·linarith only[B,F,F0,I,L,a2,b0,b6,bad62,c0,d3,h,h9,pluscut6,plushirestU,plusuu,t,u,y]
       ·rcases y with y|y
        ·linarith only[F,F0,L,a2,b0,b1,bad62,d3,e5,h,p,plusadv12,plushirestZ,plusux,t,u,y]
        ·linarith only[B,F,F0,I,L,a2,b5,bad62,c0,d3,h,h9,p,pluscut6,plushirestU,plusuu,t,u,y]
      ·rcases y with y|y
       ·linarith only[F0,I,L,Q,b5,bad62,d3,e5,h,plusadv12,plusaug227,plushirestU,plusuu,y]
       ·linarith only[F,F0,I,L,a2,b5,bad62,d3,e5,h,p,plusadv12,plushirestU,plusuu,t,u,y]
      ·rcases b4 with b4|b4
       ·linarith only[F0,b1,b4,b5,bad62,e4,e5,plusadv12,plushirestU,plusuu]
       ·rcases plusux with plusux|plusux
        ·rcases y with y|y
         ·rcases plusaug111 with plusaug111|plusaug111
          ·rcases plusaug30 with plusaug30|plusaug30
           ·linarith only[B,I,L,Q,b4,bad62,c0,h,plusaug111,plusaug227,plusaug30,plushirestX,plusuu,plusux,y]
           ·linarith only[B,F0,I,L,Q,b0,b4,bad62,c0,h,plusaug30,plushirestX,plusux,y]
          ·linarith only[B,F0,I,L,Q,bad62,c0,d3,h,plusaug111,plushirestX,plusux,y]
         ·linarith only[B,F,F0,I,L,a2,b4,bad62,c0,d3,h,h9,p,pluscut6,plushirestU,plusuu,t,u,y]
        ·rcases y with y|y
         ·rcases d4 with d4|d4<;>linarith only[B,F,F0,I,L,Q,a2,b4,bad62,c0,d3,d4,h,h9,p,pluscut6,plushirestZ,plusuu,plusux,t,u,y]
         ·linarith only[B,F,F0,I,L,a2,b4,bad62,c0,d3,h,h9,p,pluscut6,plushirestU,plusuu,t,u,y]
      ·linarith only[d0,plusadv12,plusboost63,x]
   ·rcases c1 with c1|c1
    ·linarith only[c1,l9,pluscut6,plushirestU]
    ·rcases y with y|y
     ·rcases plusux with plusux|plusux
      ·linarith only[B,F0,I,L,Q,b5,bad62,c0,c1,d3,h,l9,plusaug227,pluscut6,plushirestX,plusux,y]
      ·rcases b4 with b4|b4
       ·linarith only[L,M,N,b4,b5,c1,d0,l9,plusaug227,plusaug26,pluscut6,y]
       ·rcases u with u|u
        ·linarith only[F0,I,Q,a2,b0,bad62,c1,d3,d5,e5,g5,g7,h,plusaug227,plusuu,q,u,y]
        ·rcases d4 with d4|d4
         ·linarith only[c1,d4,l9,pluscut6,plushirestU]
         ·rcases plusaug204 with plusaug204|plusaug204
          ·rcases b6 with b6|b6
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug29,plusboost63]
            ·linarith only[F,I,L,Q,a2,b5,b6,bad62,h,p,plusaug204,plusboost63,plushirestZ,plusux,t,y]
            ·linarith only[F,F0,I,L,a2,a5,b4,bad62,c1,d3,e5,h,p,plusboost63,plushirestZ,plusux,t,u,y]
            ·linarith only[F,F0,I,a2,b5,b6,bad62,c1,e5,h,p,plusaug204,plusboost63,plushirestZ,plusux,t,y]
           ·linarith only[F,F0,I,L,Q,a2,b0,b6,bad62,d3,h,plusaug204,plushirestZ,plusux,t,y]
          ·rcases plusred with plusred|plusred
           ·linarith only[F,F0,I,a5,b0,bad62,c1,d3,d5,e5,g5,g7,h,plushirestZ,plusred,plusux,q,t,u,y]
           ·rcases W with W|W
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[F,F0,L,a2,b0,bad62,d3,e5,h,p,plusadv12,plusaug0,plushirestZ,plusux,t,u,y]
              ·linarith only[F,F0,I,L,a5,b4,bad62,c1,d3,e5,h,plusadv12,plusaug204,plushirestZ,plusux,u,y]
              ·linarith only[F0,W,b0,bad62,c1,d3,d5,e5,g5,h,plusadv12,plusaug0,plusaug204,plusred,plusux,y]
              ·linarith only[C,F0,W,bad62,c1,d3,d5,e5,g5,h,plusadv12,plusaug204,plusred,plusux,x,y]
             ·linarith only[C,F,F0,W,a5,b0,bad62,d3,d4,d5,e5,g5,h,plusaug0,plushirestZ,plusux,t,u]
             ·linarith only[C,F0,W,b0,bad62,c1,d3,d5,e5,h,plusaug0,plusaug204,plusred,plusux,y]
            ·linarith only[F0,I,W,b0,bad62,c1,d3,d5,e5,g5,g7,h,plusaug204,plusred,plusux,q,x,y]
     ·linarith only[F,F0,I,L,a2,a5,bad62,c1,d3,h,p,plusaug227,plusuu,t,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63haU (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha true (k+4*H) o l a g yy R T v fee):
 0≤2*k-2*l+a-(a%2)+10*i-b+4*fee:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂⟩:=det
 refine tree63haU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) (restU:=((uu)%4)) (restX:=((xr)%4)) (restZ:=((zz)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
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
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - previous;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - ;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
