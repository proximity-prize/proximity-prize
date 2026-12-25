import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64ea {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (c3:0≤ b)
 (M:0≤ -i+e)
 (n:0≤ H)
 (Q:0≤ 1-i-H)
 (g0:0≤ z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (K:0≤ -2*d+o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (y:0≤ yy)
 (A:0≤ -g∨0≤ -yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (d5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (G:0≤ -2*l+4*i+3*m)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (B:0≤ a-o-yy+R-g+zz)
 (e4:0≤ xr-yr∨0≤ xr)
 (h1:0≤ -uu+zz∨0≤ -yr+zz)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (c4:0≤ 2-rA)
 (c9:0≤ 2-rB)
 (N:0≤ 2*w+rB∨0≤ 2*w+yr-zz+rA)
 (U:0≤ 2-rD)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr+rD∨0≤ 2*w+yr-zz+rE)
 (w2:0≤ rG)
 (d3:0≤ 2-rG)
 (j3:0≤ -4-k-2*z∨0≤ k+2*z)
 (a2:0≤ -H∨0≤ -1+H)
 (u2:0≤ -xr+rD∨0≤ -4+xr-rD)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (s1:0≤ -yy+g+xr-yr-rG∨0≤ -4+yy-g-xr+yr+rG)
 (d7:0≤ -2+yy+g∨0≤ -yy-g)
 (old62:0≤ 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug110:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusaug113:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug38:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug93:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusintD2:0≤ -d∨0≤ d-1):
 0≤2*k-1*l-2*d+1*o+6*i-1*R+2*H+1*v+2*w:=by
 by_contra! bad62
 rcases j3 with j3|j3
 ·linarith only[E,e8,g0,j3,plusaug26]
 ·rcases N with N|N
  ·rcases u with u|u
   ·rcases e4 with e4|e4
    ·rcases c2 with c2|c2
     ·linarith only[K,bad62,c2,old62]
     ·rcases d5 with d5|d5
      ·rcases plusintD2 with plusintD2|plusintD2
       ·linarith only[E,G,N,U,a4,a7,b6,bad62,c2,c9,d5,e4,f,j,j3,plusintD2,q,u]
       ·linarith only[K,N,Q,U,a4,a7,b6,bad62,c2,c3,c8,c9,d5,e4,f,j,j3,plusintD2,u]
      ·rcases plusaug37 with plusaug37|plusaug37
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusintD2 with plusintD2|plusintD2
         ·linarith only[c2,g0,plusaug24,plusaug26,plusintD2,q]
         ·rcases d7 with d7|d7
          ·rcases s1 with s1|s1
           ·rcases a2 with a2|a2
            ·rcases plusaug38 with plusaug38|plusaug38
             ·rcases u2 with u2|u2
              ·linarith only[D,E,K,S,U,a8,bad62,c2,d5,g0,n,p,plusaug26,plusaug38,u,u2]
              ·rcases plusaug113 with plusaug113|plusaug113
               ·rcases A with A|A
                ·rcases plusaug93 with plusaug93|plusaug93
                 ·linarith only[A,G,a3,a4,a7,bad62,c2,c3,c8,f,g0,j,plusaug113,plusaug24,plusaug26,plusaug93,u,u2]
                 ·linarith only[D,E,K,N,S,U,a4,b6,bad62,c3,c8,c9,d5,f,g0,n,p,plusaug26,plusaug93,u,u2]
                ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
                 ·linarith only[A,D,E,K,M,N,S,U,bad62,c2,c3,c8,c9,d5,d7,f,g0,n,p,plusaug0,plusintD2,u]
                 ·linarith only[A,d7,plusaug0]
                 ·linarith only[plusaug0,plusaug24]
               ·linarith only[E,K,N,bad62,c2,c3,c8,c9,d5,f,g0,j,n,p,plusaug113,plusaug26,plusintD2]
             ·linarith only[K,N,Q,U,a2,a4,a7,b6,bad62,c2,c9,d5,d7,f,g0,j,plusaug38,plusintD2,s1,u,w2]
            ·linarith only[E,K,N,Q,U,a2,bad62,c2,c3,c8,c9,d5,f,g0,j,p,plusintD2,u]
           ·rcases A with A|A
            ·rcases plusaug110 with plusaug110|plusaug110
             ·linarith only[A,E,K,N,U,a8,bad62,c2,c9,d5,f,j,j3,n,p,plusaug110,plusaug37,u]
             ·rcases plusaug38 with plusaug38|plusaug38
              ·rcases u2 with u2|u2
               ·linarith only[D,E,K,S,U,a8,bad62,c2,d5,g0,n,p,plusaug26,plusaug38,u,u2]
               ·rcases plusaug113 with plusaug113|plusaug113
                ·rcases plusaug93 with plusaug93|plusaug93
                 ·linarith only[A,G,a3,a4,a7,bad62,c2,c3,c8,f,g0,j,plusaug113,plusaug24,plusaug26,plusaug93,u,u2]
                 ·linarith only[D,E,K,N,S,U,a4,b6,bad62,c3,c8,c9,d5,f,g0,n,p,plusaug26,plusaug93,u,u2]
                ·linarith only[A,G,K,N,a3,bad62,c3,c8,c9,f,g0,j,n,p,plusaug113,plusaug26,plusaug38,plusintD2]
              ·linarith only[E,K,N,a4,b6,bad62,c2,c9,d5,f,j,j3,n,plusaug110,plusaug38,plusintD2]
            ·linarith only[A,d3,d7,e4,s1]
          ·rcases plusaug110 with plusaug110|plusaug110
           ·linarith only[E,K,N,U,a8,bad62,c2,c9,d5,d7,f,j,j3,n,p,plusaug110,plusaug37,u,y]
           ·rcases plusaug38 with plusaug38|plusaug38
            ·rcases u2 with u2|u2
             ·linarith only[D,E,K,S,U,a8,bad62,c2,d5,g0,n,p,plusaug26,plusaug38,u,u2]
             ·rcases plusaug113 with plusaug113|plusaug113
              ·rcases plusaug93 with plusaug93|plusaug93
               ·linarith only[G,a3,a4,a7,bad62,c2,c3,c8,d7,f,g0,j,plusaug113,plusaug24,plusaug26,plusaug93,u,u2,y]
               ·linarith only[D,E,K,N,S,U,a4,b6,bad62,c3,c8,c9,d5,f,g0,n,p,plusaug26,plusaug93,u,u2]
              ·linarith only[E,K,N,bad62,c3,c8,c9,d5,d7,f,g0,j,n,p,plusaug113,plusaug26,plusaug38,plusintD2,y]
            ·linarith only[E,K,N,a4,b6,bad62,c2,c9,d5,f,j,j3,n,plusaug110,plusaug38,plusintD2]
        ·linarith only[E,G,N,U,bad62,c2,c9,d5,f,g0,j,n,p,plusaug24,plusaug26,q,u]
       ·linarith only[K,N,U,a4,a7,b6,bad62,c2,c9,d5,e4,f,j,j3,n,plusaug37,q,u]
    ·rcases c2 with c2|c2
     ·linarith only[K,bad62,c2,old62]
     ·rcases plusaug113 with plusaug113|plusaug113
      ·rcases d5 with d5|d5
       ·rcases plusintD2 with plusintD2|plusintD2
        ·linarith only[E,G,N,a4,a7,b6,bad62,c2,c9,d5,e4,f,j,j3,plusaug113,plusintD2,q]
        ·linarith only[K,N,Q,a4,a7,b6,bad62,c2,c3,c8,c9,d5,e4,f,j,j3,plusaug113,plusintD2]
       ·rcases plusaug110 with plusaug110|plusaug110
        ·rcases plusaug37 with plusaug37|plusaug37
         ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
          ·linarith only[D,E,K,M,S,U,a8,bad62,c2,d5,g0,n,p,plusaug0,plusaug110,plusaug37,u]
          ·linarith only[E,K,N,U,a8,bad62,c2,c9,d5,f,j,j3,n,p,plusaug0,plusaug110,plusaug37,u]
          ·linarith only[E,N,U,a8,bad62,c2,c9,d5,f,j,j3,n,p,plusaug0,plusaug110,plusaug37,q,u]
         ·linarith only[K,N,a4,a7,b6,bad62,c2,c9,d5,e4,f,j,j3,n,plusaug113,plusaug37,q]
        ·rcases plusintD2 with plusintD2|plusintD2
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[c2,g0,plusaug24,plusaug26,plusintD2,q]
          ·linarith only[E,G,N,U,bad62,c2,c9,d5,f,g0,j,n,p,plusaug24,plusaug26,q,u]
         ·rcases plusaug38 with plusaug38|plusaug38
          ·rcases u2 with u2|u2
           ·linarith only[D,E,K,S,U,a8,bad62,c2,d5,g0,n,p,plusaug26,plusaug38,u,u2]
           ·rcases d7 with d7|d7
            ·rcases A with A|A
             ·rcases plusaug93 with plusaug93|plusaug93
              ·linarith only[A,G,N,a3,a4,a7,bad62,c2,c3,c8,c9,f,g0,j,n,plusaug113,plusaug26,plusaug93,u,u2]
              ·linarith only[D,E,K,N,S,U,a4,b6,bad62,c3,c8,c9,d5,f,g0,n,p,plusaug26,plusaug93,u,u2]
             ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
              ·linarith only[A,D,E,K,M,N,S,U,bad62,c2,c3,c8,c9,d5,d7,f,g0,n,p,plusaug0,plusintD2,u]
              ·linarith only[A,d7,plusaug0]
              ·linarith only[A,D,E,N,S,U,bad62,c2,c3,c8,c9,d5,d7,f,g0,n,p,plusaug0,plusaug26,plusintD2,u]
            ·rcases plusaug93 with plusaug93|plusaug93
             ·linarith only[G,N,a3,a4,a7,bad62,c2,c3,c8,c9,d7,f,g0,j,n,plusaug113,plusaug26,plusaug93,u,u2,y]
             ·linarith only[D,E,K,N,S,U,a4,b6,bad62,c3,c8,c9,d5,f,g0,n,p,plusaug26,plusaug93,u,u2]
          ·linarith only[E,K,N,Q,a4,a7,b6,bad62,c2,c9,d5,f,g0,j,plusaug110,plusaug113,plusaug38,plusintD2]
      ·rcases d5 with d5|d5
       ·rcases plusintD2 with plusintD2|plusintD2
        ·linarith only[E,G,N,a4,bad62,c2,c9,d5,e4,f,j,j3,n,plusintD2,q]
        ·rcases A with A|A
         ·linarith only[A,E,G,K,N,bad62,c3,c8,c9,e8,f,j,j3,n,p,plusaug113,plusaug26,plusintD2]
         ·rcases s1 with s1|s1
          ·linarith only[K,N,Q,a4,a7,bad62,c2,c3,c8,c9,d5,e4,f,j,j3,plusintD2,s1,w2,y]
          ·linarith only[A,E,K,N,a8,bad62,c2,c3,c8,c9,d3,e4,e8,f,j,j3,n,p,plusaug26,s1]
       ·linarith only[E,G,K,N,bad62,c2,c9,d5,f,g0,j,n,p,plusaug113,plusaug26,q]
   ·rcases c2 with c2|c2
    ·linarith only[K,bad62,c2,old62]
    ·rcases e4 with e4|e4
     ·rcases plusintD2 with plusintD2|plusintD2
      ·rcases plusaug24 with plusaug24|plusaug24
       ·linarith only[c2,g0,plusaug24,plusaug26,plusintD2,q]
       ·rcases plusaug37 with plusaug37|plusaug37
        ·linarith only[B,E,G,bad62,f,j,j3,n,p,plusaug24,plusaug37,plusintD2,q,u,x,y]
        ·linarith only[B,E,G,a4,b6,bad62,c2,e4,f,j,j3,plusaug24,plusaug37,q,u,x,y]
      ·rcases d5 with d5|d5
       ·rcases a2 with a2|a2
        ·linarith only[B,D,K,N,S,a2,a4,a7,b6,bad62,c9,d5,e4,plusintD2,u,x,y]
        ·linarith only[B,D,E,G,K,N,S,a2,bad62,c9,e8,f,j,j3,p,q,u,x,y]
       ·rcases plusaug37 with plusaug37|plusaug37
        ·linarith only[B,E,K,b6,bad62,d5,f,j,j3,n,p,plusaug37,plusintD2,q,u,x,y]
        ·linarith only[B,E,K,a4,b6,bad62,d5,e4,f,j,j3,plusaug37,plusintD2,q,u,x,y]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusintD2 with plusintD2|plusintD2
       ·linarith only[c2,g0,plusaug24,plusaug26,plusintD2,q]
       ·rcases s1 with s1|s1
        ·rcases d5 with d5|d5
         ·linarith only[B,K,N,Q,a4,a7,bad62,c3,c8,c9,d5,e4,f,j,j3,plusintD2,s1,u,w2,x,y]
         ·linarith only[B,E,K,N,a4,b6,bad62,c9,d5,e4,f,j,j3,n,p,plusintD2,q,u,x,y]
        ·rcases plusaug113 with plusaug113|plusaug113
         ·linarith only[B,E,G,K,a4,b6,bad62,d3,e4,f,j,j3,n,p,plusaug113,plusintD2,q,s1,u,x]
         ·rcases A with A|A
          ·linarith only[A,B,E,G,K,N,a8,bad62,c3,c8,c9,d3,e8,f,j,j3,n,p,plusaug113,plusaug26,s1,u,x]
          ·linarith only[A,B,E,K,N,a8,bad62,c3,c8,c9,d3,e4,e8,f,j,j3,n,p,plusaug26,s1,u,x]
      ·linarith only[B,E,G,N,a4,bad62,c2,c9,e4,f,j,j3,n,p,plusaug24,q,u,x,y]
  ·rcases c2 with c2|c2
   ·linarith only[K,bad62,c2,old62]
   ·rcases e4 with e4|e4
    ·rcases h1 with h1|h1
     ·rcases d5 with d5|d5
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases plusintD2 with plusintD2|plusintD2
        ·linarith only[B,N,bad62,c2,c4,d5,f,j,j3,n,p,plusaug24,plusintD2,q,y]
        ·rcases a2 with a2|a2
         ·linarith only[B,K,N,a2,a4,a7,b6,bad62,c4,d5,e4,f,j,j3,plusintD2,q,y]
         ·linarith only[B,D,E,G,K,L,N,S,a2,b6,bad62,c4,e8,f,h1,j,j3,p,q,y]
       ·linarith only[B,E,G,N,a4,b6,bad62,c2,c4,d5,e4,f,j,j3,plusaug24,q,y]
      ·rcases plusaug37 with plusaug37|plusaug37
       ·rcases plusintD2 with plusintD2|plusintD2
        ·linarith only[B,E,G,N,bad62,c2,c4,f,j,j3,n,p,plusaug37,plusintD2,q,y]
        ·linarith only[B,E,K,N,b6,bad62,c4,d5,f,j,j3,n,p,plusaug37,plusintD2,q,y]
       ·linarith only[B,E,K,N,a4,b6,bad62,c2,c4,d5,e4,f,j,j3,plusaug37,q,y]
     ·rcases d5 with d5|d5
      ·rcases a2 with a2|a2
       ·rcases plusintD2 with plusintD2|plusintD2
        ·rcases plusaug24 with plusaug24|plusaug24
         ·linarith only[B,D,N,S,bad62,c2,c4,d5,h1,j3,n,p,plusaug24,plusintD2,q,y]
         ·linarith only[B,N,a2,a4,a7,b6,bad62,c2,c4,d5,e4,f,j,j3,plusaug24,q,y]
        ·linarith only[B,D,K,N,S,a2,a4,a7,b6,bad62,c4,d5,e4,h1,plusintD2,y]
       ·linarith only[B,D,E,G,K,N,S,a2,bad62,c4,e8,f,h1,j,j3,p,q,y]
      ·rcases plusaug37 with plusaug37|plusaug37
       ·rcases plusintD2 with plusintD2|plusintD2
        ·linarith only[B,E,G,N,bad62,c2,c4,f,j,j3,n,p,plusaug37,plusintD2,q,y]
        ·linarith only[B,E,K,N,b6,bad62,c4,d5,f,j,j3,n,p,plusaug37,plusintD2,q,y]
       ·linarith only[B,E,K,N,a4,b6,bad62,c2,c4,d5,e4,f,j,j3,plusaug37,q,y]
    ·rcases h1 with h1|h1
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusintD2 with plusintD2|plusintD2
       ·linarith only[c2,g0,plusaug24,plusaug26,plusintD2,q]
       ·rcases d5 with d5|d5
        ·linarith only[B,D,K,L,N,a4,b6,bad62,c2,c4,d5,e4,f,h1,j,j3,n,p,plusintD2,y]
        ·linarith only[B,D,E,K,L,N,a4,b6,bad62,c4,d5,e4,f,h1,j,j3,n,p,plusintD2,q,y]
      ·linarith only[B,D,E,G,L,N,a3,a4,bad62,c2,c4,e4,f,h1,j,j3,n,p,plusaug24,q,y]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusintD2 with plusintD2|plusintD2
       ·linarith only[c2,g0,plusaug24,plusaug26,plusintD2,q]
       ·rcases s1 with s1|s1
        ·rcases d5 with d5|d5
         ·linarith only[B,K,N,Q,a4,a7,bad62,c3,c4,c8,d5,e4,f,h1,j,j3,plusintD2,s1,w2,y]
         ·linarith only[B,E,K,N,a4,b6,bad62,c4,d5,e4,f,h1,j,j3,n,p,plusintD2,q,y]
        ·rcases plusaug113 with plusaug113|plusaug113
         ·linarith only[B,E,G,K,N,a4,b6,bad62,c4,d3,e4,f,j,j3,n,p,plusaug113,plusintD2,q,s1]
         ·rcases A with A|A
          ·linarith only[A,B,E,G,K,N,a8,bad62,c3,c4,c8,d3,e8,f,h1,j,j3,n,p,plusaug113,plusaug26,s1]
          ·linarith only[A,B,E,K,N,a8,bad62,c3,c4,c8,d3,e4,e8,f,h1,j,j3,n,p,plusaug26,s1]
      ·linarith only[B,E,G,N,a4,bad62,c2,c4,e4,f,h1,j,j3,n,p,plusaug24,q,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤2*k-1*l-2*d+1*o+6*i-1*R+2*H+1*v+2*w:=by
 have old62:=row_f r pr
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
 refine tree64ea (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r11;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
