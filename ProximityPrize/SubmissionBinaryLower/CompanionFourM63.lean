import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63fourM {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG restM restX restD:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (b1:0≤ 1+4*T+π₀)
 (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (h6:0≤ -2*l+4*i+3*m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (Q:0≤ -xr∨0≤ -yr)
 (g3:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g)
 (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (L:0≤ 4-R-T+v)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (p6:0≤ rA)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a2:0≤ -4-yr∨0≤ yr)
 (d0:0≤ -k-2*z∨0≤ -4+k+2*z)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (k3:0≤ -4-yy+g-yr∨0≤ yy-g+yr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug127:0≤ -(xr-restX+(-2)*(xr))+(-8)∨0≤ (xr-restX+(-2)*(xr))-(0))
 (plusaug14:0≤ 1+o)
 (plusaug195:0≤ -(g-yy-restG+(-2)*(g-yy))+(-8)∨0≤ (g-yy-restG+(-2)*(g-yy))-(0))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug203:0≤ -(xr+uu-restM+(-2)*(yr))+(-8)∨0≤ (xr+uu-restM+(-2)*(yr))-(0))
 (plusaug204:0≤ -(xr+uu-restM+(-2)*(yr))+(0)∨0≤ (xr+uu-restM+(-2)*(yr))-(8))
 (plusaug223:0≤ -(restM+rA-restD)+(-8)∨0≤ (restM+rA-restD)-(0))
 (plusaug224:0≤ -(restM+rA-restD)+(0)∨0≤ (restM+rA-restD)-(8))
 (plusaug26:0≤ 1-i)
 (plusaug42:0≤ -rA∨0≤ rA-4)
 (plusaug93:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plushirestD:0≤ 4-restD)
 (plushirestG:0≤ 4-restG)
 (plushirestM:0≤ 4-restM)
 (plushirestX:0≤ 4-restX)
 (pluslorestG:0≤ restG)
 (pluslorestM:0≤ restM)
 (pluslorestX:0≤ restX)
 (plusmixB:0≤ 4*fee+restX+yr∨0≤ 4*fee-zz+yr+restG)
 (plusmixD:0≤ 4*fee+restD∨0≤ 4*fee-uu+yr+rA):
 0≤3*k-l+9*i-R+v+4*fee:=by
 by_contra! bad62
 rcases g0 with g0|g0
 ·rcases S with S|S
  ·rcases plusaug204 with plusaug204|plusaug204
   ·rcases plusaug224 with plusaug224|plusaug224
    ·rcases plusmixD with plusmixD|plusmixD
     ·rcases h7 with h7|h7
      ·linarith only[C,L,P,S,a0,b0,b3,b6,b7,bad62,c0,c6,g0,h7,p9,plusaug204,plusaug224,plushirestD,plusmixD,r,w,x]
      ·rcases g3 with g3|g3
       ·rcases plusmixB with plusmixB|plusmixB
        ·rcases plusaug127 with plusaug127|plusaug127
         ·linarith only[C,D,L,P,S,a0,b0,b3,b7,bad62,c0,c6,e0,g0,plusaug127,plusaug204,plusaug224,plushirestD,plushirestX,plusmixD]
         ·rcases g6 with g6|g6
          ·rcases b2 with b2|b2
           ·linarith only[C,D,J,L,P,S,a0,b0,b2,b3,b7,bad62,d6,f7,g0,g6,h,h7,m2,p9,plusaug127,plusmixB]
           ·linarith only[C,D,L,P,S,b0,b2,b7,bad62,g0,h7,p9,plusaug127,plusmixB,w]
          ·linarith only[C,D,J,L,P,S,a0,b0,b3,b7,bad62,c0,d6,f7,g0,g3,g6,h,h7,m2,p9,plusaug204,plusaug224,plushirestD,plusmixD]
        ·rcases plusaug195 with plusaug195|plusaug195
         ·rcases g6 with g6|g6
          ·linarith only[f,g6,plusaug195,plushirestG]
          ·linarith only[C,D,J,L,P,S,a0,b0,b3,b7,bad62,c0,d6,f7,g0,g3,g6,h,h7,m2,p9,plusaug204,plusaug224,plushirestD,plusmixD]
         ·linarith only[C,L,P,S,a0,b0,b3,b6,b7,bad62,c0,f3,g0,h7,k6,p9,plusaug195,plusaug204,plusaug224,plushirestD,plusmixB,r,x]
       ·rcases b2 with b2|b2
        ·linarith only[C,L,S,a0,b0,b2,b3,b6,b7,bad62,g0,g3,h7,p9,plushirestD,plusmixD,r,x]
        ·linarith only[C,L,S,a0,b0,b2,b3,b6,b7,bad62,g0,h7,p9,plushirestD,plusmixD,r,x]
     ·rcases h7 with h7|h7
      ·linarith only[C,L,P,S,a0,b0,b3,b6,b7,bad62,c0,c6,g0,h7,p9,plusaug204,plusaug224,plushirestD,plusmixD,r,w,x]
      ·linarith only[C,L,P,S,a0,b0,b3,b6,b7,bad62,c0,f3,g0,h7,p9,plusaug204,plusaug224,plushirestD,plusmixD,r,x]
    ·rcases plusmixD with plusmixD|plusmixD
     ·rcases a2 with a2|a2
      ·rcases h7 with h7|h7
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[C,L,P,S,a0,a2,b0,b3,b6,b7,bad62,c0,g0,h7,plusaug2,plusaug204,plusaug224,plushirestM,plusmixD,r,x]
        ·linarith only[C,L,P,S,a0,a2,b0,b3,b6,b7,bad62,c0,c6,g0,h7,plusaug2,plusaug204,plusaug224,plushirestM,plusmixD,w,x]
        ·linarith only[L,P,a0,a2,b0,b6,bad62,c0,c6,g0,h7,plusaug2,plusaug204,plusaug224,plushirestM,plusmixD,r,u,w]
       ·linarith only[L,P,a0,a2,b0,b6,bad62,c0,c6,g0,h7,plusaug204,plusaug224,plushirestM,plusmixD,r,u,w,x]
      ·rcases h7 with h7|h7
       ·linarith only[C,L,P,S,a0,a2,b0,b3,b7,bad62,c0,g0,h6,h7,p9,plusaug204,plusaug224,plushirestM,plusmixD]
       ·linarith only[C,L,P,S,a0,b0,b3,b7,bad62,c0,g0,h6,h7,p9,plusaug204,plusaug224,plushirestM,plusmixD]
     ·rcases plusaug203 with plusaug203|plusaug203
      ·rcases h7 with h7|h7
       ·linarith only[C,L,P,S,a0,b0,b3,b6,b7,bad62,c0,c6,f3,g0,h7,plusaug203,plushirestM,plusmixD,r,w,x]
       ·linarith only[C,L,P,S,a0,b0,b3,b6,b7,bad62,c0,f3,g0,h7,p9,plusaug203,plushirestM,plusmixD,r,x]
      ·rcases a2 with a2|a2
       ·rcases b2 with b2|b2
        ·rcases h7 with h7|h7
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[A,C,L,S,a0,a2,b0,b2,b3,b6,b7,bad62,c0,f,g0,h7,plusaug2,plusmixD,r,x]
          ·linarith only[A,C,L,S,a0,a2,b0,b2,b3,b6,b7,bad62,c0,c6,f,g0,h7,plusaug2,plusmixD,w,x]
          ·linarith only[L,P,a0,a2,b0,b6,bad62,c0,c6,g0,h7,plusaug2,plusaug204,plushirestM,plusmixD,r,u,w]
         ·linarith only[L,P,a0,a2,b0,b6,bad62,c0,c6,g0,h7,plusaug204,plushirestM,plusmixD,r,u,w,x]
        ·linarith only[A,L,N,a0,a2,b0,b2,b6,bad62,c6,g0,plusaug203,pluslorestM,plusmixD,r,u,w,x]
       ·rcases h7 with h7|h7<;>linarith only[C,J,L,P,S,a0,a2,a5,b0,b3,b6,b7,bad62,c0,g0,h7,p9,plusmixD,r,score62,x]
   ·rcases plusmixD with plusmixD|plusmixD
    ·rcases b2 with b2|b2
     ·rcases plusmixB with plusmixB|plusmixB
      ·rcases plusaug127 with plusaug127|plusaug127
       ·rcases Q with Q|Q
        ·linarith only[Q,plusaug127,plushirestX]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[A,C,L,N,Q,S,a0,b2,b3,b6,b7,bad62,f,plusaug127,plusaug2,plusaug204,plushirestD,plushirestX,pluslorestM,plusmixD,r,x]
         ·linarith only[A,C,L,N,Q,S,a0,b2,b3,b6,b7,bad62,c6,f,plusaug127,plusaug2,plusaug204,plushirestD,plushirestX,pluslorestM,plusmixD,w,x]
         ·linarith only[A,C,L,Q,S,a0,b0,b2,b3,b6,b7,bad62,c6,f,g0,plusaug127,plusaug2,plushirestD,plushirestX,plusmixD,r,w]
       ·rcases k3 with k3|k3
        ·rcases h7 with h7|h7
         ·linarith only[A,C,L,N,S,a0,b2,b3,b6,b7,bad62,c6,f,h6,h7,plusaug127,plusaug204,pluslorestM,plusmixB,r,w]
         ·linarith only[A,C,L,N,S,a0,b2,b3,b6,b7,bad62,c6,f,h7,k3,plusaug204,plushirestD,pluslorestM,plusmixD,r,w]
        ·linarith only[A,C,L,N,S,a0,b2,b3,b7,bad62,h6,k3,p9,plusaug127,plusaug204,plushirestD,pluslorestM,pluslorestX,plusmixD]
      ·rcases plusaug195 with plusaug195|plusaug195
       ·rcases k3 with k3|k3
        ·rcases h7 with h7|h7
         ·linarith only[A,C,L,N,S,a0,b2,b3,b6,b7,bad62,c6,f,h7,k3,k6,plusaug195,plusaug204,plushirestG,pluslorestM,plusmixB,r,w]
         ·linarith only[A,C,L,N,S,a0,b2,b3,b6,b7,bad62,c6,f,h7,k3,k6,plusaug204,plushirestG,pluslorestM,plusmixB,r,w]
        ·rcases Q with Q|Q
         ·linarith only[A,C,L,N,Q,S,a0,b2,b3,b7,bad62,h6,k3,p9,plusaug204,plushirestD,pluslorestM,plusmixD]
         ·linarith only[Q,k3,plusaug195,plushirestG]
       ·linarith only[A,C,L,N,S,a0,b2,b3,b6,b7,bad62,c6,f,h6,k6,plusaug195,plusaug204,pluslorestM,plusmixB,r,w,x]
     ·linarith only[A,C,L,N,S,a0,b0,b2,b3,b6,b7,bad62,f3,g0,g9,plusaug204,plushirestD,pluslorestM,plusmixD,r,x]
    ·linarith only[A,C,L,S,a0,b0,b3,b6,b7,bad62,c0,c6,g0,h6,plusaug204,pluslorestM,plusmixD,r,u,w,x]
  ·rcases plusaug204 with plusaug204|plusaug204
   ·rcases plusaug224 with plusaug224|plusaug224
    ·rcases plusmixD with plusmixD|plusmixD
     ·linarith only[C,D,I,L,P,S,b0,b7,bad62,c0,g0,j,p9,plusaug204,plusaug224,plushirestD,plusmixD,w]
     ·linarith only[C,D,I,L,P,S,b0,b7,bad62,c0,f3,g0,j,p9,plusaug204,plusaug224,plushirestD,plusmixD,w]
    ·rcases plusmixD with plusmixD|plusmixD
     ·linarith only[C,D,J,L,S,a5,b0,b3,b6,b7,bad62,f7,g0,h6,p9,plusaug224,plushirestM,plusmixD]
     ·linarith only[C,D,J,L,P,S,a5,b0,b3,b6,b7,bad62,c0,f3,g0,p9,plusmixD,r,score62,w,x]
   ·rcases plusmixD with plusmixD|plusmixD
    ·rcases b2 with b2|b2
     ·rcases k3 with k3|k3
      ·linarith only[A,C,L,N,S,a0,b2,b3,b6,b7,bad62,c6,f,k3,p9,plusaug204,plushirestD,pluslorestM,plusmixD,r,w]
      ·rcases plusaug127 with plusaug127|plusaug127
       ·rcases Q with Q|Q
        ·linarith only[Q,plusaug127,plushirestX]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[A,C,L,N,Q,S,a0,b2,b3,b6,b7,bad62,f,plusaug127,plusaug2,plusaug204,plushirestD,plushirestX,pluslorestM,plusmixD,r,x]
         ·linarith only[A,C,L,N,Q,S,a0,b2,b3,b6,b7,bad62,c6,f,plusaug127,plusaug2,plusaug204,plushirestD,plushirestX,pluslorestM,plusmixD,w,x]
         ·linarith only[A,C,L,Q,S,a0,b0,b2,b3,b6,b7,bad62,c6,g0,k3,plusaug127,plusaug2,plushirestD,plushirestX,plusmixD,r,w]
       ·linarith only[A,C,L,N,S,a0,b2,b3,b7,bad62,h6,k3,p9,plusaug127,plusaug204,plushirestD,pluslorestM,pluslorestX,plusmixD]
     ·linarith only[A,C,L,N,S,a0,b0,b2,b3,b7,bad62,f3,g0,j,plusaug204,plushirestD,pluslorestM,plusmixD]
    ·linarith only[C,L,S,a0,b0,b3,b7,bad62,c0,c6,f3,g0,h6,plusaug204,pluslorestM,plusmixD,w]
 ·rcases plusaug223 with plusaug223|plusaug223
  ·linarith only[p6,plusaug223,plushirestD,pluslorestM]
  ·rcases plusaug203 with plusaug203|plusaug203
   ·rcases plusmixB with plusmixB|plusmixB
    ·rcases S with S|S
     ·rcases plusaug127 with plusaug127|plusaug127
      ·rcases plusmixD with plusmixD|plusmixD
       ·linarith only[C,P,S,a0,b1,b3,b4,b7,bad62,c0,c6,e0,g0,plusaug127,plusaug203,plushirestD,plushirestM,plushirestX,plusmixD,u]
       ·linarith only[C,P,S,a0,b1,b4,bad62,c0,c6,e0,f3,g0,plusaug127,plusaug203,plushirestM,plushirestX,plusmixD,u,w]
      ·rcases a2 with a2|a2
       ·linarith only[C,I,L,P,a2,bad62,c0,j,p9,plusaug203,plushirestM,plushirestX,plusmixB,u]
       ·rcases h7 with h7|h7
        ·linarith only[C,P,S,a0,a2,b1,b4,bad62,c0,c6,e0,f3,g0,h7,plusaug127,plusaug203,plushirestM,plusmixB,u]
        ·rcases plusmixD with plusmixD|plusmixD
         ·linarith only[C,I,P,b4,bad62,c0,e0,g0,h7,j,p9,plusaug203,plusaug26,plushirestD,plushirestM,plusmixD,u]
         ·linarith only[C,I,P,S,b1,b4,bad62,c0,e0,g0,h7,j,plusaug127,plusaug203,plusaug26,plushirestM,plusmixB,plusmixD,u]
     ·rcases plusaug127 with plusaug127|plusaug127
      ·rcases Q with Q|Q
       ·linarith only[Q,plusaug127,plushirestX]
       ·linarith only[L,P,Q,S,a0,b1,b3,bad62,c0,c6,f3,plusaug127,plusaug203,plushirestM,plushirestX,plusmixB,u,w]
      ·rcases a2 with a2|a2
       ·linarith only[C,I,L,P,a2,bad62,c0,j,p9,plusaug203,plushirestM,plushirestX,plusmixB,u]
       ·rcases h7 with h7|h7
        ·linarith only[D,L,P,S,a0,a2,b1,b4,bad62,c0,c6,e0,f3,g0,h7,plusaug127,plusaug203,plushirestM,plusmixB,u]
        ·rcases plusmixD with plusmixD|plusmixD
         ·linarith only[C,I,P,b4,bad62,c0,e0,g0,h7,j,p9,plusaug203,plusaug26,plushirestD,plushirestM,plusmixD,u]
         ·linarith only[I,L,P,b4,bad62,c0,e0,g0,h7,j,plusaug127,plusaug203,plusaug26,plushirestM,plusmixB,plusmixD,u]
    ·rcases plusaug195 with plusaug195|plusaug195
     ·rcases g3 with g3|g3
      ·rcases h7 with h7|h7
       ·linarith only[L,P,bad62,c0,f,g3,h7,k6,plusaug14,plusaug195,plusaug203,plushirestG,plushirestM,plusmixB,u]
       ·linarith only[C,I,P,b4,bad62,c0,e0,g0,g3,h7,j,k6,p9,plusaug203,plusaug26,plushirestG,plushirestM,plusmixB,u]
      ·rcases h7 with h7|h7
       ·linarith only[P,b4,bad62,c0,f,g0,h7,k6,plusaug14,plusaug195,plusaug203,plushirestG,plushirestM,plusmixB,u]
       ·linarith only[I,P,b4,bad62,c0,e0,f,g0,g3,h7,j,k6,plusaug14,plusaug195,plusaug203,plusaug26,plushirestG,plushirestM,plusmixB,u]
     ·linarith only[C,I,P,b4,bad62,c0,f3,g0,j,k6,p9,plusaug195,plusaug203,plushirestM,plusmixB,u]
   ·rcases plusmixD with plusmixD|plusmixD
    ·rcases plusmixB with plusmixB|plusmixB
     ·rcases b2 with b2|b2
      ·rcases d0 with d0|d0
       ·rcases k3 with k3|k3
        ·linarith only[A,C,N,a0,b2,b4,b6,bad62,c6,f,g0,k3,p9,plusaug203,plusaug223,plusmixD,r,u,w]
        ·rcases plusaug127 with plusaug127|plusaug127
         ·linarith only[A,C,J,N,a0,b2,b6,bad62,c6,d0,d6,e0,f,f7,g0,h6,plusaug127,plusaug203,plusaug223,plushirestX,plusmixD,score62]
         ·linarith only[A,C,I,J,N,a5,b2,b4,b6,bad62,d0,d6,g0,k3,p9,plusaug127,plusaug203,plusaug223,pluslorestX,plusmixD,score62,u]
       ·rcases Q with Q|Q
        ·linarith only[A,N,Q,b2,b4,b6,bad62,d0,f,g0,plusaug203,plusaug223,plusmixD,r,t,u,w]
        ·rcases k3 with k3|k3
         ·linarith only[A,N,a0,b2,b4,b6,bad62,c6,d0,f,g0,k3,plusaug203,plusaug223,plusmixD,r,t,u,w]
         ·rcases plusaug127 with plusaug127|plusaug127
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[A,Q,a0,b2,b3,b4,b6,bad62,f,g0,plusaug127,plusaug2,plushirestD,plushirestX,plusmixD,r,u,x]
           ·linarith only[A,Q,a0,b2,b4,b6,bad62,c6,f,g0,plusaug127,plusaug2,plushirestD,plushirestX,plusmixD,u,w,x]
           ·linarith only[A,Q,a0,b2,b4,b6,bad62,c6,g0,k3,plusaug127,plusaug2,plushirestD,plushirestX,plusmixD,r,u,w]
          ·linarith only[I,P,Q,b2,b4,bad62,d0,g0,j,k3,plusaug127,plusmixB,t,u,w]
      ·rcases plusaug127 with plusaug127|plusaug127
       ·rcases a7 with a7|a7
        ·rcases plusaug204 with plusaug204|plusaug204
         ·rcases Q with Q|Q
          ·linarith only[Q,plusaug127,plushirestX]
          ·rcases plusaug224 with plusaug224|plusaug224
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[P,Q,a0,a7,b3,b4,b6,bad62,c0,plusaug127,plusaug2,plusaug204,plusaug224,plushirestD,plushirestX,plusmixD,r,u,x]
            ·linarith only[P,Q,a0,a7,b4,b6,bad62,c0,c6,plusaug127,plusaug2,plusaug204,plusaug224,plushirestD,plushirestX,plusmixD,u,w,x]
            ·linarith only[P,Q,a0,a7,b4,b6,bad62,c0,c6,plusaug127,plusaug2,plusaug204,plusaug224,plushirestD,plushirestX,plusmixD,r,u,w]
           ·linarith only[J,L,P,b0,b6,bad62,c0,d6,e0,g0,plusaug127,plusaug204,plusaug224,plushirestM,plushirestX,plusmixD,score62,t,u,w]
         ·rcases plusaug195 with plusaug195|plusaug195
          ·linarith only[A,J,L,N,a0,a7,b0,b2,b3,b6,bad62,f,g9,h,m2,plusaug195,plusaug204,plushirestD,plushirestG,pluslorestM,plusmixD,r,score62,u]
          ·rcases g6 with g6|g6
           ·rcases rowX63 with rowX63|rowX63
            ·rcases a2 with a2|a2
             ·rcases plusaug93 with plusaug93|plusaug93
              ·linarith only[A,J,L,N,a0,a2,a5,b4,bad62,c6,f3,f7,g0,g6,h6,plusaug204,plusaug93,plushirestX,pluslorestM,plusmixB,u,w]
              ·linarith only[L,a2,b2,bad62,d6,plusaug93,plushirestX,plusmixB,u,x]
             ·rcases plusaug42 with plusaug42|plusaug42
              ·linarith only[A,N,rowX63,a0,a7,b2,b4,b6,bad62,c6,plusaug204,plusaug223,plusaug42,plushirestD,plusmixD,r,u,w,x]
              ·linarith only[P,rowX63,a2,b4,bad62,d6,g0,g6,plusaug42,plushirestX,plusmixB,u]
            ·linarith only[A,L,N,rowX63,a0,b2,b3,bad62,d6,g6,g9,h6,plusaug127,plusaug204,plushirestX,pluslorestM,plusmixB,u]
           ·rcases plusaug42 with plusaug42|plusaug42
            ·linarith only[A,C,N,a0,b4,bad62,c6,h6,plusaug204,plusaug223,plusaug42,plushirestD,plusmixD,u,w]
            ·rcases a2 with a2|a2
             ·rcases plusaug93 with plusaug93|plusaug93
              ·linarith only[A,J,L,N,a0,a2,a5,b3,b4,bad62,c6,f3,f7,g0,g6,g9,h6,plusaug195,plusaug204,plusaug93,plushirestX,pluslorestG,pluslorestM,plusmixB,u]
              ·linarith only[L,a2,b2,bad62,d6,plusaug93,plushirestX,plusmixB,u,x]
             ·rcases rowX63 with rowX63|rowX63
              ·linarith only[P,rowX63,a2,b4,bad62,d6,g0,g6,plusaug195,plusaug42,plushirestX,pluslorestG,plusmixB,u]
              ·linarith only[A,L,N,rowX63,a0,a2,b2,b3,bad62,c6,d6,g6,h6,plusaug195,plusaug204,plushirestX,pluslorestG,pluslorestM,plusmixB,u,w]
        ·linarith only[J,L,P,a5,a7,b2,b4,b6,bad62,c6,d6,e0,plushirestD,plushirestX,plusmixB,plusmixD,score62,t,u]
       ·rcases plusaug195 with plusaug195|plusaug195
        ·linarith only[A,L,N,b2,bad62,f,plusaug127,plusaug14,plusaug195,plusaug203,plushirestG,pluslorestM,plusmixB,u]
        ·rcases plusaug42 with plusaug42|plusaug42
         ·linarith only[A,C,N,b2,b4,bad62,h6,p9,plusaug127,plusaug203,plusaug223,plusaug42,plusmixB,plusmixD,u]
         ·rcases d0 with d0|d0
          ·rcases g6 with g6|g6
           ·linarith only[J,N,P,a0,b2,b4,bad62,c6,d0,d6,e0,f7,g0,g6,plusaug203,plusaug42,plushirestX,pluslorestM,plusmixB,score62,u]
           ·linarith only[J,N,P,a0,b2,b4,bad62,c6,d0,d6,e0,f7,g0,g6,plusaug195,plusaug203,plusaug42,plushirestX,pluslorestG,pluslorestM,plusmixB,score62,u]
          ·rcases g6 with g6|g6
           ·linarith only[I,J,L,N,P,a5,b4,bad62,d0,d6,g0,g6,j,plusaug127,plusaug203,plushirestX,pluslorestM,plusmixB,t,u,w]
           ·linarith only[I,J,L,N,P,a5,b4,bad62,d0,d6,g0,g6,j,plusaug127,plusaug195,plusaug203,plushirestX,pluslorestG,pluslorestM,plusmixB,t,u,w]
     ·rcases plusaug195 with plusaug195|plusaug195
      ·rcases a7 with a7|a7
       ·rcases h7 with h7|h7
        ·rcases Q with Q|Q
         ·rcases b2 with b2|b2
          ·linarith only[A,Q,a0,b2,b4,b6,bad62,c6,f,g0,h7,k6,plusaug195,plushirestG,plusmixB,r,u,w]
          ·linarith only[A,L,Q,a0,a7,b0,b2,b6,bad62,c6,f,h7,k6,plusaug195,plushirestG,plusmixB,r,u,w]
         ·rcases b2 with b2|b2
          ·linarith only[A,Q,a0,b2,b4,b6,bad62,c6,f,g0,h7,k6,plusaug195,plushirestG,plusmixB,r,u,w]
          ·linarith only[A,L,Q,a0,a7,b0,b2,b6,bad62,c6,f,h7,k6,plusaug195,plushirestG,plusmixB,r,u,w]
        ·rcases b2 with b2|b2
         ·rcases k3 with k3|k3
          ·linarith only[A,a0,b2,b3,b4,b6,bad62,f,g0,g9,h7,k3,k6,plushirestG,plusmixB,r,u]
          ·rcases Q with Q|Q
           ·linarith only[A,C,I,J,N,Q,a5,b2,b4,b6,bad62,d6,g0,h,k3,m2,p9,plusaug203,plusaug223,plusmixD,score62,u]
           ·linarith only[Q,k3,plusaug195,plushirestG]
         ·rcases Q with Q|Q
          ·linarith only[A,L,N,Q,a0,a7,b0,b2,b6,bad62,c6,f,k6,plusaug195,plusaug203,plushirestG,pluslorestM,plusmixB,r,u,w]
          ·linarith only[A,L,Q,a0,a7,b0,b2,b3,b6,bad62,f,g9,h7,k6,plusaug195,plushirestG,plusmixB,r,u]
       ·linarith only[C,P,a7,b4,bad62,f,h6,k6,p9,plusaug14,plushirestG,plusmixB,u]
      ·linarith only[C,P,b4,bad62,f3,g0,h6,k6,p9,plusaug195,plusmixB,u]
    ·rcases plusaug42 with plusaug42|plusaug42
     ·linarith only[C,P,b4,bad62,c0,f3,h6,p9,plusaug42,plusmixD,u]
     ·rcases S with S|S
      ·rcases b2 with b2|b2
       ·linarith only[A,C,N,S,a0,b1,b2,b4,b6,bad62,c6,f,f3,g0,plusaug203,plusaug42,pluslorestM,plusmixD,r,w,x]
       ·rcases plusaug195 with plusaug195|plusaug195
        ·linarith only[A,C,L,N,S,a0,b0,b1,b2,b6,bad62,c6,e0,f,plusaug195,plusaug203,plushirestG,pluslorestM,plusmixD,r,w]
        ·rcases plusmixB with plusmixB|plusmixB
         ·linarith only[C,J,N,P,S,a0,b1,b2,b4,b6,bad62,c6,d6,e0,g0,plusaug203,plusaug42,plushirestX,pluslorestM,plusmixB,score62,t,u]
         ·linarith only[C,P,b4,bad62,f3,g0,h6,k6,p9,plusaug195,plusmixB,u]
      ·rcases plusmixB with plusmixB|plusmixB
       ·rcases d0 with d0|d0
        ·rcases h7 with h7|h7
         ·rcases plusaug127 with plusaug127|plusaug127
          ·linarith only[a0,c6,d0,e0,f7,g0,plusaug127,plusaug26,plusaug42,plushirestX,u]
          ·rcases b2 with b2|b2
           ·linarith only[b2,b4,bad62,f,g0,h7,plusaug127,plusaug14,plusaug42,plusmixB,u]
           ·rcases plusaug195 with plusaug195|plusaug195
            ·linarith only[L,b2,bad62,f,h7,plusaug127,plusaug14,plusaug195,plushirestG,plusmixB,u]
            ·rcases g6 with g6|g6
             ·linarith only[J,N,P,a0,b4,bad62,c6,d0,d6,e0,f7,g0,g6,h7,plusaug203,plusaug42,plushirestX,pluslorestM,plusmixB,score62,u]
             ·linarith only[J,N,P,a0,b4,bad62,c6,d0,d6,e0,f7,g0,g6,h7,plusaug195,plusaug203,plusaug42,plushirestX,pluslorestG,pluslorestM,plusmixB,score62,u]
         ·linarith only[a0,c6,d0,e0,f7,g0,h7,plusaug26,plusaug42,u]
        ·rcases plusaug195 with plusaug195|plusaug195
         ·rcases a7 with a7|a7
          ·rcases b2 with b2|b2
           ·rcases Q with Q|Q
            ·linarith only[A,N,Q,a0,b2,b4,b6,bad62,c6,f,g0,plusaug195,plusaug203,plusaug42,plushirestG,pluslorestM,plusmixD,r,u,w]
            ·linarith only[A,N,Q,a0,b2,b4,b6,bad62,c6,f,g0,plusaug195,plusaug203,plushirestG,pluslorestM,plusmixD,r,u,w]
           ·rcases Q with Q|Q<;>linarith only[A,L,N,Q,a0,a7,b0,b2,b6,bad62,c6,f,plusaug195,plusaug203,plushirestG,pluslorestM,plusmixD,r,u,w]
          ·linarith only[J,L,P,a5,a7,b6,bad62,c0,c6,d6,e0,h,m2,plusaug195,plushirestG,plushirestX,plusmixB,plusmixD,score62,t,u]
         ·rcases g6 with g6|g6
          ·rcases plusaug127 with plusaug127|plusaug127
           ·rcases rowX63 with rowX63|rowX63
            ·rcases a2 with a2|a2
             ·rcases plusaug93 with plusaug93|plusaug93
              ·linarith only[A,J,L,S,a0,a2,a5,b1,b3,b4,bad62,c6,f3,f7,g0,g6,plusaug127,plusaug93,plushirestX,plusmixB,u,w]
              ·linarith only[J,L,P,a0,a2,a5,b4,bad62,c6,d6,f7,g0,g6,plusaug127,plusaug93,plushirestX,plusmixB,u,w]
             ·linarith only[P,rowX63,a2,b4,bad62,d6,g0,g6,plusaug42,plushirestX,plusmixB,u]
            ·linarith only[L,P,S,rowX63,a0,b1,b3,b4,bad62,c0,c6,d6,e0,g0,g6,h6,plusaug127,plushirestX,plusmixB,plusmixD,w]
           ·linarith only[I,J,L,N,P,a5,b4,bad62,d0,d6,g0,g6,j,plusaug127,plusaug203,plushirestX,pluslorestM,plusmixB,t,u,w]
          ·rcases plusaug127 with plusaug127|plusaug127
           ·rcases rowX63 with rowX63|rowX63
            ·rcases a2 with a2|a2
             ·rcases plusaug93 with plusaug93|plusaug93
              ·linarith only[A,J,L,S,a0,a2,a5,b1,b3,b4,bad62,c6,f3,f7,g0,g6,plusaug127,plusaug195,plusaug93,plushirestX,pluslorestG,plusmixB,u,w]
              ·linarith only[J,L,P,a0,a2,a5,b4,bad62,c6,d6,f7,g0,g6,plusaug127,plusaug195,plusaug93,plushirestX,pluslorestG,plusmixB,u,w]
             ·linarith only[P,rowX63,a2,b4,bad62,d6,g0,g6,plusaug195,plusaug42,plushirestX,pluslorestG,plusmixB,u]
            ·linarith only[J,P,S,rowX63,a0,b1,b3,b4,bad62,c6,d6,e0,f7,g0,g6,h,m2,plusaug127,plusaug195,plusaug42,plushirestX,pluslorestG,plusmixB,w]
           ·linarith only[I,J,L,N,P,a5,b4,bad62,d0,d6,g0,g6,j,plusaug127,plusaug195,plusaug203,plushirestX,pluslorestG,pluslorestM,plusmixB,t,u,w]
       ·rcases plusaug195 with plusaug195|plusaug195
        ·rcases b2 with b2|b2
         ·rcases Q with Q|Q
          ·linarith only[A,N,Q,a0,b2,b4,b6,bad62,c6,f,g0,plusaug195,plusaug203,plusaug42,plushirestG,pluslorestM,plusmixD,r,u,w]
          ·linarith only[A,N,Q,a0,b2,b4,b6,bad62,c6,f,g0,plusaug195,plusaug203,plushirestG,pluslorestM,plusmixD,r,u,w]
         ·rcases Q with Q|Q<;>linarith only[A,L,N,Q,a0,b2,b6,bad62,c6,e0,f,k6,plusaug195,plusaug203,plushirestG,pluslorestM,plusmixB,r,u,w]
        ·linarith only[C,P,b4,bad62,f3,g0,h6,k6,p9,plusaug195,plusmixB,u]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63fourM (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four true (k+4*H) o l a g yy R T v fee):
 0≤3*k-l+9*i-R+v+4*fee:=by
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
 obtain ⟨a₀,a₁,⟨a₂,a₃,a₄,a₅,a₆⟩⟩:=det
 refine tree63fourM (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restG:=((g-yy)%8)) (restM:=((xr+uu)%8)) (restX:=((xr)%8)) (restD:=((xr+uu+R-T)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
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
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pe;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
