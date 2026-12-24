import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
theorem tree63nq {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (h9:0≤ y)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (c7:0≤ -1-d∨0≤ d)
 (a2:0≤ -R+T∨0≤ -2+R-T)
 (p9:0≤ -R∨0≤ -1+R)
 (k0:0≤ -2-k∨0≤ k)
 (r1:0≤ -k-2*o+2*R-2*rA∨0≤ -4+k+2*o-2*R+2*rA)
 (j6:0≤ -2-k+xr-rB∨0≤ k-xr+rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug102:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R):
 0≤5*k-2*l-4*s+a+o-z+18*i-4*b+2*P+2*w:=by
 by_contra! bad62
 rcases a8 with a8|a8
 ·rcases b0 with b0|b0
  ·rcases C with C|C
   ·rcases plusaug24 with plusaug24|plusaug24
    ·rcases c7 with c7|c7
     ·linarith only[A,I,M,b2,bad62,c1,c3,c7,d9,e7,h,old62,plusaug24]
     ·rcases r1 with r1|r1
      ·rcases k0 with k0|k0
       ·linarith only[bad62,c1,c3,c6,c7,d9,e2,h,h3,k0,old62,p,plusaug24,r1]
       ·linarith only[C,a9,b0,b3,bad62,c3,c6,c7,d9,h,k0,n,old62,p,plusaug24,r1,score62,t,x]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases c with c|c|c
        ·linarith only[L,M,Xh,a9,b0,bad62,c,d2,d9,p,plusaug24,plusaug31,q,r1,t]
        ·linarith only[L,M,a1,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
        ·rcases v with v|v
         ·linarith only[C,L,M,W,a5,a8,a9,b0,b3,b8,bad62,c,d9,h,h3,n,plusaug24,plusaug31,v]
         ·linarith only[A,C,E,G,I,L,U,a5,a8,a9,b0,b3,b8,bad62,c,h,h3,n,plusaug24,plusaug31,v]
       ·rcases c with c|c|c
        ·linarith only[C,L,M,b0,b3,bad62,c,c1,c8,d2,d9,h3,n,plusaug24,plusaug31,r,r1,t]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·linarith only[C,F,M,a1,a8,b0,b3,bad62,c,c7,c8,d2,d3,d4,h,h3,n,old62,plusaug24,plusaug31,plusaug70,r,r1]
         ·linarith only[C,M,a1,b3,bad62,c,c8,d2,d9,n,p,plusaug24,plusaug31,plusaug70,q,r,r1,score62,t]
        ·linarith only[C,M,a5,b0,b3,bad62,c,c8,d2,d9,n,plusaug24,plusaug31,q,r,r1,t,x]
    ·rcases r1 with r1|r1
     ·rcases d8 with d8|d8
      ·rcases u with u|u|u
       ·linarith only[F,plusaug24,u]
       ·rcases c7 with c7|c7
        ·linarith only[a9,c7,e2,e7,u]
        ·rcases a2 with a2|a2
         ·rcases c with c|c|c
          ·linarith only[C,a2,a9,b3,bad62,c,c6,c7,d9,e2,h,n,p,plusaug23,plusaug24,r1,t,x]
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[A,bad62,c1,c3,c6,c7,d9,e2,h,h3,old62,plusaug24,plusone62,r1,u]
           ·linarith only[A,C,a1,a7,b0,b3,bad62,c,c3,c6,c8,d8,h3,n,plusaug20,plusaug23,plusone62,r,r1,u]
           ·linarith only[C,a1,a2,a7,a9,b3,bad62,c,c1,c3,c6,c7,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,x]
           ·linarith only[C,a1,a2,a9,b0,b3,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,r1,t,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[C,M,a1,a2,a7,a9,b3,bad62,c,c3,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,x]
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[A,bad62,c1,c3,c6,c7,d9,e2,h,h3,old62,plusaug24,plusone62,r1,u]
           ·linarith only[A,C,a2,a5,a7,b0,b3,bad62,c,c3,c6,c8,d8,h3,n,plusaug20,plusaug23,plusone62,r,r1,u]
           ·linarith only[C,a2,a5,a7,a9,b3,bad62,c,c1,c3,c6,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,u,x]
           ·linarith only[C,a2,a5,a9,b0,b3,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,r1,t,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[C,a2,a5,a7,a9,b3,bad62,c,c3,c6,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,u,x]
         ·rcases v with v|v
          ·rcases c with c|c|c
           ·linarith only[W,Xh,a2,a8,b2,b8,bad62,c,d9,h,n,p,plusaug23,plusaug24,q,r,u,v,x]
           ·linarith only[C,W,Xh,a1,a2,a8,a9,b2,b3,b8,bad62,c,d9,h,n,plusaug20,plusaug23,q,t,u,v]
           ·linarith only[C,W,Xh,a2,a5,a8,a9,b3,b8,bad62,c,c3,d9,h,n,old62,plusaug20,plusaug23,q,score62,u,v]
          ·rcases p9 with p9|p9
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[a2,a8,a9,b8,bad62,c3,c6,c7,d9,h,h3,old62,p9,plusaug24,plusboost63,r1,u]
            ·linarith only[A,E,G,U,a2,a7,a8,b8,bad62,c3,c8,d8,h3,n,old62,p9,plusaug20,plusaug23,plusboost63,q,score62,u,v]
            ·rcases c with c|c|c
             ·linarith only[A,E,G,U,a2,a8,b8,bad62,c,h3,n,p,p9,plusaug23,plusboost63,q,t,u,v,x]
             ·linarith only[A,E,G,U,a1,a2,a8,b8,bad62,c,h3,n,p,p9,plusaug23,plusboost63,q,t,u,v,x]
             ·linarith only[A,E,G,U,a2,a5,a8,a9,b8,bad62,c,h3,n,p9,plusaug20,plusaug23,plusboost63,q,t,u,v,x]
           ·linarith only[E,G,U,a7,a9,bad62,c3,c7,d8,d9,e2,old62,p9,plusaug23,plusaug24,v]
       ·rcases c with c|c|c
        ·linarith only[A,C,I,M,a7,a8,b3,b8,bad62,c,c3,d8,d9,h,n,p,plusaug23,plusaug24,plusaug8,u,x]
        ·linarith only[A,C,I,a1,a7,a8,b0,b3,b8,bad62,c,c3,c6,d8,d9,h,n,plusaug23,plusaug24,plusaug8,r1,u]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[A,C,I,M,a5,a7,a8,b3,b8,bad62,c,c1,c3,c6,d8,d9,h,n,old62,plusaug24,plusboost63,r1,u,x]
         ·linarith only[A,C,I,M,a5,a7,a8,b3,b8,bad62,c,c3,d8,d9,n,p,plusaug23,plusaug24,plusaug8,plusboost63,u,x]
         ·linarith only[A,C,I,M,a5,a7,a8,b3,b8,bad62,c,c3,d8,d9,h3,n,p,plusaug23,plusaug24,plusboost63,u,x]
      ·rcases u with u|u|u
       ·linarith only[F,plusaug24,u]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases c with c|c|c
         ·linarith only[A,bad62,c,c1,c6,d9,e2,h,p,plusaug23,plusaug70,r1,t,u,x]
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[A,a1,bad62,c,c1,c3,c6,d9,e2,h,old62,plusaug24,plusone62,r1,t,u,x]
          ·linarith only[A,C,F,a1,a7,a8,b0,b3,bad62,c,c3,c6,c8,d3,d8,h,h3,n,plusaug23,plusaug24,plusone62,r,r1,u]
          ·linarith only[C,Xh,a1,a8,a9,b3,b8,bad62,c,c1,c6,d9,h,n,plusaug20,plusaug23,plusaug70,plusone62,q,r1,u]
          ·linarith only[C,a1,a8,a9,b0,b3,b8,bad62,c,c6,d9,h3,n,plusaug23,plusaug24,plusone62,r1,t,u]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[plusaug70,plusone62]
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[A,a5,bad62,c,c1,c3,c6,d9,h,old62,plusaug70,plusone62,r,r1,t,u,x]
          ·rcases k0 with k0|k0
           ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
           ·linarith only[C,Xh,a5,a7,a8,a9,b3,b8,bad62,c,c3,c6,d8,h,h3,k0,n,plusaug23,plusaug24,plusaug70,q,r1,u]
          ·linarith only[C,Xh,a5,a8,a9,b3,b8,bad62,c,c1,c6,d9,h,n,plusaug20,plusaug23,plusaug70,plusone62,q,r1,u]
          ·rcases k0 with k0|k0
           ·linarith only[k0,plusone62]
           ·linarith only[C,Xh,a5,a7,a8,a9,b3,b8,bad62,c,c3,c6,d8,h,h3,k0,n,plusaug23,plusaug24,plusaug70,q,r1,u]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[plusaug70,plusone62]
        ·rcases c with c|c|c
         ·linarith only[C,a7,a8,a9,b2,b3,b8,bad62,c,c3,c6,d8,d9,n,plusaug23,plusaug24,plusaug70,q,r1,t,u,x]
         ·linarith only[C,a1,a7,a8,a9,b2,b3,b8,bad62,c,c3,c6,d8,d9,n,plusaug23,plusaug24,plusaug70,q,r1,t,u,x]
         ·linarith only[C,a5,a7,a8,a9,b2,b3,b8,bad62,c,c3,c6,d8,d9,h,n,plusaug23,plusaug24,plusaug70,q,r1,u,x]
       ·rcases c with c|c|c
        ·linarith only[A,C,I,M,b2,b3,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,r,u,x]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·linarith only[A,C,I,a1,b0,b3,bad62,c,c1,c6,d9,e2,h,n,plusaug20,plusaug23,plusaug70,r,r1,u]
         ·linarith only[C,M,a1,a7,a8,b2,b3,b8,bad62,c,c3,d8,d9,h,n,p,plusaug23,plusaug24,plusaug70,plusaug8,u,x]
        ·rcases a2 with a2|a2
         ·linarith only[A,C,I,M,a2,a5,b0,b3,bad62,c,c1,c6,d9,e2,h,n,plusaug23,r1,u]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[A,I,M,a2,a7,a8,b8,bad62,c3,c6,d8,d9,e7,h,old62,plusaug24,plusboost63,r1]
          ·linarith only[M,a2,a5,a7,a8,b2,b8,bad62,c,c3,d8,d9,p,plusaug23,plusaug24,plusboost63,t,x]
          ·linarith only[A,C,I,M,a2,a5,a7,a8,b3,b8,bad62,c,c3,c6,d8,d9,n,p,plusaug23,plusaug24,plusboost63,r1,u,x]
     ·rcases u with u|u|u
      ·linarith only[F,plusaug24,u]
      ·rcases c with c|c|c
       ·linarith only[C,M,a8,b0,b3,b8,bad62,c,c1,c8,d2,d9,h,h3,n,plusaug23,plusaug24,r,r1]
       ·rcases a2 with a2|a2
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases k0 with k0|k0
          ·rcases d8 with d8|d8
           ·linarith only[A,C,F,a7,a8,b3,c3,c8,d2,d3,d8,h,k0,plusaug20,r,r1,u]
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[C,F,M,a1,a8,b0,b3,bad62,c,c3,c8,d2,d3,h,h3,k0,n,old62,plusaug20,plusone62,r,r1,x]
            ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
            ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
            ·linarith only[k0,plusone62]
            ·linarith only[e2,h,plusaug20,plusone62]
            ·linarith only[plusaug70,plusone62]
          ·linarith only[A,C,F,M,a1,a2,a8,a9,b0,b3,bad62,c,c8,d3,h,h3,k0,n,plusaug23,plusaug24,u]
         ·linarith only[C,M,a1,a2,b3,bad62,c,c8,d2,d9,e2,e7,h,n,plusaug23,plusaug24,plusaug70,q,r1]
        ·linarith only[A,M,Xh,a1,a2,a8,a9,b8,bad62,c,d2,h,h3,plusaug23,q,r1,t,u]
       ·rcases v with v|v
        ·rcases a2 with a2|a2
         ·rcases plusaug70 with plusaug70|plusaug70
          ·rcases c0 with c0|c0
           ·rcases k0 with k0|k0
            ·rcases d8 with d8|d8
             ·linarith only[A,C,F,a7,a8,b3,c3,c8,d2,d3,d8,h,k0,plusaug20,r,r1,u]
             ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
              ·linarith only[plusaug23,plusone62]
              ·linarith only[C,F,M,a8,b0,b3,bad62,c,c0,c3,c8,d2,d3,h,h3,k0,n,old62,plusaug20,plusone62,q,r,r1]
              ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
              ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
              ·linarith only[k0,plusone62]
              ·linarith only[e2,h,plusaug20,plusone62]
              ·linarith only[plusaug70,plusone62]
            ·linarith only[A,C,F,M,a2,a5,a8,a9,b0,b3,bad62,c,c8,d3,h,h3,k0,n,plusaug23,plusaug24,u]
           ·rcases j6 with j6|j6
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·linarith only[plusaug23,plusone62]
             ·linarith only[C,F,a2,a7,b0,b3,bad62,c,c0,c1,c3,d2,h,h3,j6,n,old62,plusaug24,plusone62,q,r,r1,u,v]
             ·linarith only[A,C,F,a2,a7,a8,b0,b3,bad62,c,c0,c3,c8,d3,e5,h,h3,j6,n,p,plusaug23,plusaug24,plusone62,u,v]
             ·linarith only[C,F,M,a2,a9,b3,bad62,c,c0,c1,c8,d2,d9,h,n,plusaug23,plusaug70,plusone62,q,r1]
             ·linarith only[C,F,a2,a7,a8,a9,b0,b3,bad62,c,c0,c1,c3,d3,h,h3,j6,n,p,plusaug23,plusaug24,plusone62,v]
             ·linarith only[e2,h,plusaug20,plusone62]
             ·linarith only[plusaug70,plusone62]
            ·rcases d8 with d8|d8
             ·rcases k0 with k0|k0
              ·linarith only[A,C,W,a7,b3,c3,c8,d2,d8,j6,k0,plusaug20,r,r1,u]
              ·linarith only[A,C,F,W,a2,a8,b0,b1,b3,bad62,c,c0,c8,d3,h3,j,j6,k0,n,p,plusaug23,plusaug24,r,u,v]
             ·linarith only[A,C,W,a2,a5,b0,b1,b3,bad62,c,c8,d8,h3,j,j6,n,plusaug23,plusaug24,r,u,v]
          ·linarith only[C,M,a2,a5,b3,bad62,c,c8,d2,d9,e2,e7,h,n,plusaug23,plusaug24,plusaug70,q,r1]
         ·linarith only[C,W,Xh,a2,a5,a8,a9,b3,b8,bad62,c,d2,d9,h,h3,n,plusaug20,plusaug23,q,r1,u,v]
        ·rcases a2 with a2|a2
         ·rcases plusaug70 with plusaug70|plusaug70
          ·rcases c0 with c0|c0
           ·rcases k0 with k0|k0
            ·rcases d8 with d8|d8
             ·linarith only[A,C,F,a7,a8,b3,c3,c8,d2,d3,d8,h,k0,plusaug20,r,r1,u]
             ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
              ·linarith only[plusaug23,plusone62]
              ·linarith only[C,F,M,a8,b0,b3,bad62,c,c0,c3,c8,d2,d3,h,h3,k0,n,old62,plusaug20,plusone62,q,r,r1]
              ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
              ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
              ·linarith only[k0,plusone62]
              ·linarith only[e2,h,plusaug20,plusone62]
              ·linarith only[plusaug70,plusone62]
            ·linarith only[A,C,E,F,G,U,a2,a5,a8,a9,b0,b3,bad62,c,d3,h,h3,k0,n,plusaug23,plusaug24,u,v]
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[E,F,G,M,U,a2,a8,b0,bad62,c,c0,c1,c3,c8,d2,d3,h,h3,n,old62,plusaug24,plusone62,r1,t,v]
            ·rcases d8 with d8|d8
             ·rcases k0 with k0|k0
              ·linarith only[A,C,F,a7,a8,b3,c3,c8,d2,d3,d8,h,k0,plusaug20,r,r1,u]
              ·linarith only[A,C,E,F,G,U,a2,a8,a9,b0,b3,bad62,c,c0,c8,d3,h,h3,k0,n,p,plusaug23,plusaug24,u,v]
             ·rcases k0 with k0|k0
              ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
              ·linarith only[A,C,E,F,G,U,a2,a8,a9,b0,b3,bad62,c,c0,c8,d3,h,h3,k0,n,p,plusaug23,plusaug24,u,v]
            ·linarith only[C,E,F,G,M,U,a2,a9,b3,bad62,c,c0,c1,d2,d9,h,n,plusaug23,plusaug70,plusone62,q,r1,v]
            ·rcases k0 with k0|k0
             ·linarith only[k0,plusone62]
             ·linarith only[A,C,E,F,G,U,a2,a8,a9,b0,b3,bad62,c,c0,c8,d3,h,h3,k0,n,p,plusaug23,plusaug24,u,v]
            ·linarith only[e2,h,plusaug20,plusone62]
            ·linarith only[plusaug70,plusone62]
          ·linarith only[C,E,G,U,a2,a5,b3,bad62,c,c8,d2,d9,e2,e7,h,n,plusaug23,plusaug24,plusaug70,q,r1,v]
         ·linarith only[E,G,U,Xh,a2,a5,a8,a9,b8,bad62,c,c3,d2,h,h3,n,old62,plusaug20,plusaug23,q,r1,score62,u,v]
      ·rcases c with c|c|c
       ·linarith only[C,M,a8,b0,b3,b8,bad62,c,c1,d2,d9,h,h3,n,plusaug23,plusaug24,r,r1,u]
       ·linarith only[A,C,I,M,a1,a8,b0,b3,b8,bad62,c,c1,d2,h,h3,n,plusaug23,plusaug24,r,r1,u]
       ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
        ·linarith only[plusaug23,plusboost63]
        ·linarith only[A,C,I,M,a5,a8,b0,b3,b8,bad62,c,c3,d2,e7,h,h3,n,old62,plusaug24,plusboost63,r,r1,u]
        ·linarith only[A,C,F,I,M,a5,a8,b0,b3,b8,bad62,c,d2,d3,h3,n,plusaug23,plusaug24,plusboost63,r,r1,u]
        ·linarith only[A,C,I,M,a5,a8,b0,b3,b8,bad62,c,c3,d2,h3,n,old62,plusaug23,plusaug24,plusboost63,r,r1,score62,u]
   ·rcases plusaug24 with plusaug24|plusaug24
    ·rcases c0 with c0|c0
     ·rcases c with c|c|c
      ·rcases r1 with r1|r1
       ·rcases u with u|u|u
        ·linarith only[A,F,I,Xh,b2,bad62,c,c1,c6,d4,d9,e2,h,old62,plusaug24,r1,u,x]
        ·linarith only[A,C,E,G,L,Xh,b2,bad62,c,c6,d9,e2,h,n,p,plusaug24,r1,u,x]
        ·linarith only[A,C,E,G,I,L,b0,b2,bad62,c,c6,d9,e2,h,n,plusaug24,r1,u]
       ·linarith only[C,E,G,L,M,b0,bad62,c,c8,d2,d9,e2,h,n,plusaug24,r1,t]
      ·rcases r1 with r1|r1
       ·rcases c7 with c7|c7
        ·linarith only[A,I,M,a1,bad62,c,c1,c7,d9,e2,e7,h,plusaug24,t,x]
        ·linarith only[a1,a9,b0,bad62,c,c6,c7,d9,e2,h,p,plusaug24,r1,t]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[L,M,a1,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases k0 with k0|k0
          ·linarith only[C,E,F,G,M,a1,a8,b0,bad62,c,c3,c8,d2,d3,e2,e7,h,h3,k0,n,old62,plusaug24,r1]
          ·linarith only[A,I,M,Xh,a1,a8,b0,bad62,c,c8,d3,d4,h,h3,k0,old62,plusaug24,plusaug31,plusaug70,t]
         ·linarith only[C,E,G,L,M,Xh,a1,bad62,c,d2,d9,e2,h,n,plusaug24,plusaug70,q,r1]
      ·rcases c7 with c7|c7
       ·linarith only[A,C,E,G,I,M,a9,bad62,c,c0,c7,d9,e7,h,n,plusaug24,r,t,x]
       ·rcases r1 with r1|r1
        ·linarith only[C,E,G,a5,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r,r1,t,x]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[A,C,E,G,I,L,M,a5,a8,a9,b0,b8,bad62,c,c1,h,h3,n,plusaug24,plusaug31]
         ·linarith only[C,E,G,M,a5,b0,bad62,c,c8,d2,d9,h,n,plusaug24,plusaug31,r,r1,t]
     ·rcases c with c|c|c
      ·rcases r1 with r1|r1
       ·rcases u with u|u|u
        ·linarith only[A,F,I,Xh,b2,bad62,c,c1,c6,d4,d9,e2,h,old62,plusaug24,r1,u,x]
        ·linarith only[A,C,E,G,L,Xh,b2,bad62,c,c6,d9,e2,h,n,p,plusaug24,r1,u,x]
        ·linarith only[A,C,E,G,I,L,b0,b2,bad62,c,c6,d9,e2,h,n,plusaug24,r1,u]
       ·linarith only[C,E,G,L,M,b0,bad62,c,c8,d2,d9,e2,h,n,plusaug24,r1,t]
      ·rcases r1 with r1|r1
       ·rcases c7 with c7|c7
        ·linarith only[A,I,M,a1,bad62,c,c1,c7,d9,e2,e7,h,plusaug24,t,x]
        ·linarith only[a1,a9,b0,bad62,c,c6,c7,d9,e2,h,p,plusaug24,r1,t]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[L,M,a1,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases k0 with k0|k0
          ·linarith only[C,E,F,G,M,a1,a8,b0,bad62,c,c3,c8,d2,d3,e2,e7,h,h3,k0,n,old62,plusaug24,r1]
          ·linarith only[A,I,M,Xh,a1,a8,b0,bad62,c,c8,d3,d4,h,h3,k0,old62,plusaug24,plusaug31,plusaug70,t]
         ·linarith only[C,E,G,L,M,Xh,a1,bad62,c,d2,d9,e2,h,n,plusaug24,plusaug70,q,r1]
      ·rcases r1 with r1|r1
       ·rcases c7 with c7|c7
        ·linarith only[A,F,I,M,a8,b2,b8,bad62,c,c0,c3,c7,d9,e7,h,old62,plusaug24,r,t,x]
        ·linarith only[C,E,G,a5,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r,r1,t,x]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[A,C,E,F,G,I,L,M,a8,a9,b0,b8,bad62,c,c0,h,h3,n,p,plusaug24,plusaug31]
        ·linarith only[C,E,G,M,a5,b0,bad62,c,c8,d2,d9,h,n,plusaug24,plusaug31,r,r1,t]
    ·rcases c0 with c0|c0
     ·rcases u with u|u|u
      ·linarith only[F,plusaug24,u]
      ·rcases c with c|c|c
       ·rcases r1 with r1|r1
        ·linarith only[C,E,G,a9,bad62,c,c6,d9,e2,h,n,p,plusaug23,plusaug24,r1,t,u,x]
        ·linarith only[C,E,F,G,M,a8,b0,bad62,c,c8,d2,d3,e2,h,h3,n,plusaug23,plusaug24,r1,t]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases r1 with r1|r1
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[A,a1,bad62,c,c1,c3,c6,d9,e2,h,old62,plusaug24,plusone62,r1,t,u,x]
          ·rcases j6 with j6|j6
           ·linarith only[A,F,a1,a7,a8,b0,bad62,c,c3,c6,c8,d3,e5,h,h3,j6,plusaug20,plusaug23,plusone62,r1,t,u]
           ·linarith only[A,C,E,G,W,a1,b0,b1,bad62,c,c6,c8,e2,h,h3,j,j6,n,plusaug23,plusaug24,plusone62,r1,u]
          ·linarith only[C,E,G,a1,a9,bad62,c,c1,c6,d9,h,n,plusaug20,plusaug23,plusaug70,plusone62,q,r1,u,x]
          ·linarith only[C,E,G,a1,a9,b0,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,r1,t,u]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[plusaug70,plusone62]
         ·rcases d8 with d8|d8
          ·rcases k0 with k0|k0
           ·linarith only[A,F,a7,a8,c3,c4,c8,d2,d3,d8,h,k0,plusaug20,r1,t,u]
           ·linarith only[A,C,E,F,G,M,a1,a8,a9,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[C,E,F,G,M,a1,a8,b0,bad62,c,c1,c3,c8,d2,d3,e7,h,h3,n,old62,plusaug24,plusone62,r1]
           ·rcases k0 with k0|k0
            ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
            ·linarith only[A,C,E,F,G,M,a1,a8,a9,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
           ·linarith only[C,E,G,M,a1,a9,bad62,c,c1,d2,d9,h,n,plusaug23,plusaug70,plusone62,q,r1,u,x]
           ·rcases k0 with k0|k0
            ·linarith only[k0,plusone62]
            ·linarith only[A,C,E,F,G,M,a1,a8,a9,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[plusaug70,plusone62]
        ·linarith only[C,E,G,M,a1,a9,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,u,x]
       ·rcases a2 with a2|a2
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases r1 with r1|r1
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[A,a9,bad62,c,c0,c1,c3,c6,d9,e2,h,old62,plusaug24,plusaug70,plusone62,r,r1,t,u,x]
           ·linarith only[A,C,E,G,a5,b0,bad62,c,c6,c8,e2,h,h3,n,plusaug20,plusaug23,plusone62,r,r1,u]
           ·linarith only[C,E,G,a2,a9,bad62,c,c0,c1,c6,d9,h,n,plusaug20,plusaug23,plusaug70,plusone62,q,r1,u]
           ·linarith only[A,C,E,G,a2,a9,b0,bad62,c,c0,c6,h3,n,p,plusaug23,plusaug24,plusone62,r1,t,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[plusaug70,plusone62]
          ·rcases k0 with k0|k0
           ·rcases d8 with d8|d8
            ·linarith only[A,F,a7,a8,c3,c4,c8,d2,d3,d8,h,k0,plusaug20,r1,t,u]
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·linarith only[plusaug23,plusone62]
             ·linarith only[C,E,F,G,M,a8,b0,bad62,c,c0,c3,c8,d2,d3,h,h3,k0,n,old62,plusaug24,plusone62,r,r1]
             ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
             ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
             ·linarith only[k0,plusone62]
             ·linarith only[e2,h,plusaug20,plusone62]
             ·linarith only[plusaug70,plusone62]
           ·linarith only[A,C,E,F,G,M,a2,a5,a8,a9,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
         ·linarith only[C,E,G,M,a2,a5,a9,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,u,x]
        ·linarith only[C,E,G,M,a2,a5,a8,a9,b8,bad62,c,d9,h3,n,plusaug23,plusaug24,q,r,u,x]
      ·rcases c with c|c|c
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·linarith only[F,plusaug24,plusaug41]
        ·linarith only[A,C,E,G,I,M,b0,bad62,c,c0,d9,e2,h,n,p,plusaug23,plusaug24,plusaug41,u]
        ·linarith only[M,Xh,bad62,c,d9,e2,h,plusaug23,plusaug41,x]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases c7 with c7|c7
         ·linarith only[A,I,M,Xh,a1,bad62,c,c1,c7,d9,e7,h,plusaug20,plusaug23,plusaug70,x]
         ·rcases r1 with r1|r1
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·linarith only[F,plusaug24,plusaug41]
           ·rcases d8 with d8|d8
            ·linarith only[A,C,E,G,I,a1,a7,b0,bad62,c,c0,c3,c6,d8,h,h3,n,p,plusaug23,plusaug24,plusaug41,r1,t,u]
            ·linarith only[A,F,I,a1,a7,a8,b0,bad62,c,c0,c3,c6,d3,d8,h,h3,p,plusaug23,plusaug24,plusaug41,r1,t,u]
           ·linarith only[Xh,a1,b0,bad62,c,c1,c6,c7,d9,e2,h,h3,plusaug20,plusaug23,plusaug41,r1,u]
          ·rcases k0 with k0|k0
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[C,E,F,G,M,a1,a8,b0,bad62,c,d2,d3,h,h3,k0,n,plusaug24,plusone62,r1,t,u]
            ·rcases d8 with d8|d8
             ·linarith only[A,F,I,a7,a8,c3,c4,d2,d3,d8,h,k0,plusaug20,r1,t,u]
             ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
            ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
            ·linarith only[k0,plusone62]
            ·linarith only[e2,h,plusaug20,plusone62]
            ·linarith only[plusaug70,plusone62]
           ·linarith only[A,C,E,F,G,I,M,a1,a8,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
        ·linarith only[C,E,G,M,a1,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,plusaug8,x]
       ·rcases k0 with k0|k0
        ·rcases d8 with d8|d8
         ·linarith only[a7,c3,c4,d8,h,k0,plusaug20,plusaug8,t,u]
         ·rcases plusaug70 with plusaug70|plusaug70
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[A,I,M,b0,bad62,c,c0,c3,d9,h,h3,k0,old62,p,plusaug70,plusone62,r,t,u]
           ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
           ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
           ·linarith only[k0,plusone62]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[plusaug70,plusone62]
          ·linarith only[a7,b2,c3,d8,k0,plusaug24,plusaug70]
        ·linarith only[A,C,E,G,I,M,a8,b0,b8,bad62,c,c0,h,h3,k0,n,p,plusaug23,plusaug24,u]
     ·rcases u with u|u|u
      ·linarith only[F,plusaug24,u]
      ·rcases c with c|c|c
       ·rcases r1 with r1|r1
        ·linarith only[C,E,G,a9,bad62,c,c6,d9,e2,h,n,p,plusaug23,plusaug24,r1,t,u,x]
        ·linarith only[C,E,F,G,M,a8,b0,bad62,c,c8,d2,d3,e2,h,h3,n,plusaug23,plusaug24,r1,t]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases r1 with r1|r1
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[A,a1,bad62,c,c1,c3,c6,d9,e2,h,old62,plusaug24,plusone62,r1,t,u,x]
          ·rcases j6 with j6|j6
           ·linarith only[A,F,a1,a7,a8,b0,bad62,c,c3,c6,c8,d3,e5,h,h3,j6,plusaug20,plusaug23,plusone62,r1,t,u]
           ·linarith only[A,C,E,G,W,a1,b0,b1,bad62,c,c6,c8,e2,h,h3,j,j6,n,plusaug23,plusaug24,plusone62,r1,u]
          ·linarith only[C,E,G,a1,a9,bad62,c,c1,c6,d9,h,n,plusaug20,plusaug23,plusaug70,plusone62,q,r1,u,x]
          ·linarith only[C,E,G,a1,a9,b0,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,r1,t,u]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[plusaug70,plusone62]
         ·rcases d8 with d8|d8
          ·rcases k0 with k0|k0
           ·linarith only[A,F,a7,a8,c3,c4,c8,d2,d3,d8,h,k0,plusaug20,r1,t,u]
           ·linarith only[A,C,E,F,G,M,a1,a8,a9,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[C,E,F,G,M,a1,a8,b0,bad62,c,c1,c3,c8,d2,d3,e7,h,h3,n,old62,plusaug24,plusone62,r1]
           ·rcases k0 with k0|k0
            ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
            ·linarith only[A,C,E,F,G,M,a1,a8,a9,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
           ·linarith only[C,E,G,M,a1,a9,bad62,c,c1,d2,d9,h,n,plusaug23,plusaug70,plusone62,q,r1,u,x]
           ·rcases k0 with k0|k0
            ·linarith only[k0,plusone62]
            ·linarith only[A,C,E,F,G,M,a1,a8,a9,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[plusaug70,plusone62]
        ·linarith only[C,E,G,M,a1,a9,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,u,x]
       ·rcases a2 with a2|a2
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases r1 with r1|r1
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[A,F,bad62,c,c0,c1,c3,c6,d9,e2,h,old62,plusaug24,plusaug70,plusone62,r,r1,t,u,x]
           ·linarith only[A,C,E,G,a5,b0,bad62,c,c6,c8,e2,h,h3,n,plusaug20,plusaug23,plusone62,r,r1,u]
           ·linarith only[C,E,F,G,a2,a9,bad62,c,c0,c1,c6,d9,h,n,plusaug20,plusaug23,plusaug70,plusone62,q,r1,u]
           ·linarith only[C,E,F,G,a2,a9,b0,bad62,c,c0,c6,h3,n,p,plusaug23,plusaug24,plusaug70,plusone62,r1,t,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[plusaug70,plusone62]
          ·rcases k0 with k0|k0
           ·rcases d8 with d8|d8
            ·linarith only[A,F,a7,a8,c3,c4,c8,d2,d3,d8,h,k0,plusaug20,r1,t,u]
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·linarith only[plusaug23,plusone62]
             ·linarith only[C,E,F,G,M,a8,b0,bad62,c,c0,c3,c8,d2,d3,h,h3,k0,n,old62,plusaug24,plusone62,q,r,r1]
             ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
             ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
             ·linarith only[k0,plusone62]
             ·linarith only[e2,h,plusaug20,plusone62]
             ·linarith only[plusaug70,plusone62]
           ·linarith only[A,C,E,F,G,M,a2,a8,a9,b0,bad62,c,c0,d3,h,h3,k0,n,p,plusaug23,plusaug24,u]
         ·linarith only[C,E,G,M,a2,a5,a9,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,u,x]
        ·linarith only[C,E,G,M,a2,a5,a8,a9,b8,bad62,c,d9,h3,n,plusaug23,plusaug24,q,r,u,x]
      ·rcases c with c|c|c
       ·rcases plusaug70 with plusaug70|plusaug70
        ·linarith only[A,I,M,b0,bad62,c,c1,d9,e2,h,plusaug23,plusaug24,plusaug70,t,u]
        ·linarith only[C,E,G,M,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,plusaug8,x]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases c7 with c7|c7
         ·linarith only[A,I,M,Xh,a1,bad62,c,c1,c7,d9,e7,h,plusaug20,plusaug23,plusaug70,x]
         ·rcases r1 with r1|r1
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[a1,b0,bad62,c,c6,c7,d9,e2,h,p,plusone62,r1,t,u]
           ·rcases d8 with d8|d8
            ·linarith only[A,I,a1,a7,b0,bad62,c,c3,c4,c6,d8,h,h3,plusaug23,plusaug24,plusone62,r1,t,u]
            ·linarith only[A,F,I,a1,a7,a8,b0,bad62,c,c3,c6,d3,d8,h,h3,plusaug23,plusaug24,plusone62,r1,t,u]
           ·linarith only[C,E,G,a1,b0,bad62,c,c1,c6,c7,d9,h,n,p,plusaug20,plusaug23,plusaug70,plusone62,r1,u]
           ·linarith only[C,E,G,a1,b0,bad62,c,c1,c6,c7,h,h3,n,p,plusaug23,plusaug24,plusone62,r1,t,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[plusaug70,plusone62]
          ·rcases k0 with k0|k0
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[C,E,F,G,M,a1,a8,b0,bad62,c,d2,d3,h,h3,k0,n,plusaug24,plusone62,r1,t,u]
            ·rcases d8 with d8|d8
             ·linarith only[A,F,I,a7,a8,c3,c4,d2,d3,d8,h,k0,plusaug20,r1,t,u]
             ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
            ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
            ·linarith only[k0,plusone62]
            ·linarith only[e2,h,plusaug20,plusone62]
            ·linarith only[plusaug70,plusone62]
           ·linarith only[A,C,E,F,G,I,M,a1,a8,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
        ·linarith only[C,E,G,M,a1,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,plusaug8,x]
       ·rcases a2 with a2|a2
        ·rcases c7 with c7|c7
         ·linarith only[A,F,I,M,Xh,a2,bad62,c,c0,c1,c7,d9,e2,h,plusaug20,plusaug23,plusaug8,x]
         ·rcases plusaug70 with plusaug70|plusaug70
          ·rcases r1 with r1|r1
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[a5,b0,bad62,c,c3,c6,c7,d9,e2,h,old62,p,plusaug70,plusone62,r,r1,t,u]
            ·rcases d8 with d8|d8
             ·linarith only[A,I,a2,a5,a7,b0,bad62,c,c3,c4,c6,d8,h,h3,plusaug23,plusaug24,plusone62,r1,t,u]
             ·linarith only[A,F,I,a2,a5,a7,b0,bad62,c,c0,c3,c6,d8,h,h3,p,plusaug23,plusone62,r,r1,t,u]
            ·linarith only[C,E,F,G,a2,b0,bad62,c,c0,c1,c6,c7,d9,h,n,p,plusaug20,plusaug23,plusaug70,plusone62,r1,u]
            ·linarith only[C,E,F,G,a2,b0,bad62,c,c0,c6,c7,h,h3,n,p,plusaug23,plusaug24,plusone62,r1,t,u]
            ·linarith only[e2,h,plusaug20,plusone62]
            ·linarith only[plusaug70,plusone62]
           ·rcases k0 with k0|k0
            ·rcases d8 with d8|d8
             ·linarith only[A,F,I,a7,a8,c3,c4,d2,d3,d8,h,k0,plusaug20,r1,t,u]
             ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
              ·linarith only[plusaug23,plusone62]
              ·linarith only[C,E,F,G,M,b0,bad62,c,c0,d2,h,h3,k0,n,p,plusone62,r,r1,t,u]
              ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
              ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
              ·linarith only[k0,plusone62]
              ·linarith only[e2,h,plusaug20,plusone62]
              ·linarith only[plusaug70,plusone62]
            ·linarith only[A,C,E,F,G,I,M,a2,b0,bad62,c,c0,c1,h,h3,k0,n,p,plusaug23,plusaug24,t,u]
          ·linarith only[C,E,G,M,a2,a5,b0,bad62,c,c7,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,u]
        ·linarith only[A,C,E,G,I,M,a2,a5,a8,b8,bad62,c,d9,h,h3,n,p,plusaug23,plusaug24,r,x]
  ·rcases C with C|C
   ·rcases r1 with r1|r1
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases c7 with c7|c7
      ·linarith only[A,I,M,b2,bad62,c1,c3,c7,d9,e7,h,old62,plusaug24]
      ·rcases k0 with k0|k0
       ·linarith only[bad62,c1,c3,c6,c7,d9,e2,h,h3,k0,old62,p,plusaug24,r1]
       ·linarith only[A,C,a9,b0,b3,bad62,c3,c6,c7,d9,h,k0,n,old62,p,plusaug24,r1,score62,t,x]
     ·rcases d8 with d8|d8
      ·rcases u with u|u|u
       ·linarith only[F,plusaug24,u]
       ·rcases a2 with a2|a2
        ·rcases c with c|c|c
         ·linarith only[C,a2,a9,b3,bad62,c,c6,d9,e2,h,n,p,plusaug23,plusaug24,r1,t,u,x]
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[A,a1,bad62,c,c1,c3,c6,d9,e2,h,old62,plusaug24,plusone62,r1,t,u,x]
          ·linarith only[A,C,F,Xh,a1,a7,a8,b3,bad62,c,c3,c6,c8,d3,d8,h,h3,n,plusaug20,plusaug23,plusone62,q,r,r1,u]
          ·linarith only[C,a1,a2,a7,a9,b3,bad62,c,c1,c3,c6,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,u,x]
          ·linarith only[A,C,Xh,a1,a2,a9,b0,b3,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,q,r1,u]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[C,M,a1,a2,a7,a9,b3,bad62,c,c3,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,x]
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[a5,a9,bad62,c,c3,c6,d9,e2,h,old62,plusaug24,plusone62,r,r1,t,u,x]
          ·linarith only[A,C,Xh,a2,a5,a7,b3,bad62,c,c3,c6,c8,d8,h3,n,plusaug20,plusaug23,plusone62,q,r,r1,u]
          ·linarith only[C,a2,a5,a7,a9,b3,bad62,c,c1,c3,c6,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,u,x]
          ·linarith only[A,C,Xh,a2,a5,a9,b0,b3,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,q,r1,u]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[C,a2,a5,a7,a9,b3,bad62,c,c3,c6,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,u,x]
        ·rcases c7 with c7|c7
         ·linarith only[a9,c7,e2,e7,u]
         ·rcases v with v|v
          ·rcases c with c|c|c
           ·linarith only[W,Xh,a2,a8,b2,b8,bad62,c,d9,h,n,p,plusaug23,plusaug24,q,r,u,v,x]
           ·linarith only[C,W,Xh,a1,a2,a8,a9,b2,b3,b8,bad62,c,d9,h,n,plusaug20,plusaug23,q,t,u,v]
           ·linarith only[C,W,Xh,a2,a5,a8,a9,b3,b8,bad62,c,c3,d9,h,n,old62,plusaug20,plusaug23,q,score62,u,v]
          ·rcases p9 with p9|p9
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[a2,a8,a9,b8,bad62,c3,c6,c7,d9,h,h3,old62,p9,plusaug24,plusboost63,r1,u]
            ·linarith only[A,E,G,U,a2,a7,a8,b8,bad62,c3,c8,d8,h3,n,old62,p9,plusaug20,plusaug23,plusboost63,q,score62,u,v]
            ·rcases c with c|c|c
             ·linarith only[A,E,G,U,a2,a8,b8,bad62,c,h3,n,p,p9,plusaug23,plusboost63,q,t,u,v,x]
             ·linarith only[A,E,G,U,a1,a2,a8,b8,bad62,c,h3,n,p,p9,plusaug23,plusboost63,q,t,u,v,x]
             ·linarith only[A,E,G,U,a2,a5,a8,a9,b8,bad62,c,h3,n,p9,plusaug20,plusaug23,plusboost63,q,t,u,v,x]
           ·linarith only[E,G,U,a7,a9,bad62,c3,c7,d8,d9,e2,old62,p9,plusaug23,plusaug24,v]
       ·rcases c with c|c|c
        ·linarith only[A,C,I,M,a7,a8,b3,b8,bad62,c,c3,d8,d9,h,n,p,plusaug23,plusaug24,plusaug8,u,x]
        ·linarith only[A,C,I,a1,a7,a8,b3,b8,bad62,c,c1,c3,c6,d8,d9,h,n,p,plusaug23,plusaug24,plusaug8,r1,u,x]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[A,C,I,M,a5,a7,a8,b3,b8,bad62,c,c1,c3,c6,d8,d9,h,n,old62,plusaug24,plusboost63,r1,u,x]
         ·linarith only[A,C,I,M,a5,a7,a8,b3,b8,bad62,c,c3,d8,d9,n,p,plusaug23,plusaug24,plusaug8,plusboost63,u,x]
         ·linarith only[A,C,I,M,a5,a7,a8,b3,b8,bad62,c,c3,d8,d9,h3,n,p,plusaug23,plusaug24,plusboost63,u,x]
      ·rcases c7 with c7|c7
       ·rcases u with u|u|u
        ·linarith only[F,plusaug24,u]
        ·linarith only[a9,c7,e2,e7,u]
        ·rcases c with c|c|c
         ·linarith only[C,M,b3,bad62,c,c7,d9,e2,h,n,plusaug23,plusaug24,plusaug8,r,u,x]
         ·rcases a2 with a2|a2
          ·linarith only[A,C,I,M,a1,a2,b3,bad62,c,c1,c7,d9,e2,e7,h,n,plusaug23,u,x]
          ·linarith only[A,I,M,Xh,a1,a2,a7,a8,b8,bad62,c,c3,c7,d8,d9,h,plusaug20,plusaug23,plusaug8,x]
         ·rcases a2 with a2|a2
          ·linarith only[A,C,I,M,a2,a5,b3,bad62,c,c1,c7,d9,e2,e7,h,n,plusaug23,u,x]
          ·rcases c0 with c0|c0
           ·linarith only[A,C,I,M,a2,a7,a8,b3,b8,bad62,c,c0,c3,c6,c7,d8,d9,h,n,plusaug23,plusaug24,r1,u,x]
           ·linarith only[A,C,F,I,M,a2,a7,a8,b3,b8,bad62,c,c0,c3,c7,d8,d9,h,n,plusaug23,plusaug24,plusaug8,u,x]
       ·rcases c with c|c|c
        ·rcases a2 with a2|a2
         ·linarith only[C,a2,a9,b3,bad62,c,c6,c7,d9,e2,h,n,p,plusaug23,plusaug24,r1,t,x]
         ·linarith only[C,a2,a7,a8,a9,b2,b3,b8,bad62,c,c3,c6,c7,d8,d9,h,n,p,plusaug23,plusaug24,r1,x]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[bad62,c1,c3,c6,c7,d9,e2,h,h3,old62,p,plusaug24,plusone62,r1]
          ·rcases u with u|u|u
           ·linarith only[F,plusaug24,u]
           ·linarith only[A,C,F,Xh,a1,a7,a8,b3,bad62,c,c3,c6,c8,d3,d8,h,h3,n,plusaug20,plusaug23,plusone62,q,r,r1,u]
           ·linarith only[A,C,F,I,a1,a7,a8,b3,bad62,c,c3,c6,d3,d8,h,h3,n,p,plusaug23,plusone62,q,r,r1,u,x]
          ·linarith only[C,a1,a8,a9,b3,b8,bad62,c,c1,c6,c7,d9,h,n,p,plusaug20,plusaug23,plusaug70,plusone62,r1,x]
          ·linarith only[A,C,a1,a8,a9,b0,b3,b8,bad62,c,c6,c7,h,h3,n,p,plusaug23,plusaug24,plusone62,r1]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[plusaug70,plusone62]
         ·linarith only[C,a1,a7,a8,a9,b2,b3,b8,bad62,c,c3,c6,c7,d8,d9,h,n,p,plusaug23,plusaug24,plusaug70,r1,x]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[bad62,c1,c3,c6,c7,d9,e2,h,h3,old62,p,plusaug24,plusone62,r1]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[A,F,I,a8,bad62,c3,c6,c7,d3,e2,h,h3,old62,plusaug24,plusboost63,plusone62,r1]
           ·linarith only[A,F,I,a5,a7,a8,b8,bad62,c,c3,c6,d3,d8,h3,plusaug23,plusaug24,plusboost63,plusone62,q,r1,t,x]
           ·linarith only[A,I,a5,a7,a8,b8,bad62,c,c3,c6,d8,e2,h3,plusaug23,plusaug24,plusboost63,plusone62,q,r1,t,x]
          ·linarith only[C,a5,a8,a9,b0,b3,b8,bad62,c,c1,c6,c7,d9,h,h9,n,p,plusaug20,plusaug23,plusaug70,plusone62,r1]
          ·rcases a2 with a2|a2
           ·linarith only[A,C,F,I,a2,a5,a8,a9,b0,b3,bad62,c,c1,c6,c7,d3,h3,n,p,plusaug23,plusaug24,plusone62,r1]
           ·linarith only[A,C,I,a2,a5,a7,a8,a9,b0,b3,b8,bad62,c,c3,c6,d8,h,h3,n,plusaug20,plusaug23,plusaug70,r1]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[plusaug70,plusone62]
         ·linarith only[C,a5,a7,a8,a9,b2,b3,b8,bad62,c,c3,c6,c7,d8,d9,h,n,p,plusaug23,plusaug24,plusaug70,r1,x]
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases j6 with j6|j6
      ·rcases plusaug70 with plusaug70|plusaug70
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases c with c|c|c
         ·linarith only[A,M,Xh,b0,bad62,c,d9,h,p,plusaug24,plusaug31,plusaug70,t]
         ·linarith only[A,C,L,M,a1,a7,a8,a9,b0,b3,b8,bad62,c,d3,d4,e5,h,h3,j6,n,plusaug24,plusaug31,t]
         ·linarith only[A,C,L,M,a5,a7,a8,a9,b0,b3,b8,bad62,c,c3,e5,h,h3,j6,n,plusaug24,plusaug31]
        ·rcases c with c|c|c
         ·linarith only[F,M,a7,a8,bad62,c,d2,d3,d4,e5,h,h3,j6,plusaug24,plusaug31,plusaug70,q,r1,t,x]
         ·linarith only[C,F,M,a1,a7,a8,b3,bad62,c,c3,c8,d2,d3,e5,h,h3,j6,n,plusaug24,plusaug31,plusaug70,q,r,r1,x]
         ·linarith only[C,F,M,a5,a7,a8,b3,bad62,c,c1,c3,c8,d2,d3,e5,h3,j6,n,plusaug24,plusaug31,plusaug70,q,r,r1,x]
       ·linarith only[C,M,a7,b2,b3,bad62,c3,c8,d2,d9,e2,e5,h,j6,n,p,plusaug24,plusaug70,q,r,r1,score62]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases c with c|c|c
        ·linarith only[M,Xh,bad62,c,d9,p,plusaug24,plusaug31,x]
        ·linarith only[A,L,M,a1,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
        ·rcases v with v|v
         ·linarith only[A,C,L,M,W,a5,a8,a9,b0,b3,b8,bad62,c,d9,h,h3,n,plusaug24,plusaug31,v]
         ·linarith only[A,C,E,G,I,L,U,a5,a8,a9,b0,b3,b8,bad62,c,h,h3,n,plusaug24,plusaug31,v]
       ·rcases a2 with a2|a2
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases k0 with k0|k0
          ·linarith only[M,W,b1,bad62,e2,e7,h,h3,j,j6,k0,old62,plusaug24,plusaug70]
          ·rcases c with c|c|c
           ·linarith only[A,C,F,I,M,a8,b0,b3,bad62,c,c8,d3,h3,k0,n,plusaug24,plusaug31,plusaug70,r,t]
           ·linarith only[A,C,I,M,a1,a8,b3,bad62,c,c8,d3,d4,h3,k0,n,old62,plusaug24,plusaug31,plusaug70,q,score62,t,x]
           ·linarith only[A,F,I,M,a2,a5,a8,bad62,c,d3,h3,k0,plusaug24,plusaug31,plusaug70,q,r,t,x]
         ·linarith only[C,M,a2,a9,b3,bad62,c3,c8,d2,d9,e2,n,old62,p,plusaug24,plusaug70,q,r1,score62]
        ·linarith only[C,M,a2,a8,b3,b8,bad62,c3,c8,d2,d9,h3,n,old62,plusaug24,plusaug31,q,r,r1,score62,t]
     ·rcases c with c|c|c
      ·linarith only[C,M,b3,bad62,c,c1,c8,d2,h,h3,n,plusaug23,plusaug24,q,r,r1,t,x]
      ·rcases a2 with a2|a2
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases k0 with k0|k0
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[C,F,M,a1,a8,b3,bad62,c,c3,c8,d2,d3,h,h3,k0,n,old62,plusaug20,plusone62,q,r,r1,x]
          ·rcases d8 with d8|d8
           ·linarith only[A,C,F,I,a7,a8,b3,c3,c8,d2,d3,d8,h,k0,plusaug20,r,r1]
           ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
          ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
          ·linarith only[k0,plusone62]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[plusaug70,plusone62]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[A,C,F,M,a1,a2,a8,a9,b0,b3,bad62,c,c3,d3,e7,h,h3,k0,n,old62,plusaug24,plusboost63]
          ·linarith only[F,M,a1,a8,bad62,c,d3,h3,k0,p,plusaug23,plusaug24,plusboost63,t,x]
          ·linarith only[A,C,F,M,a1,a2,a8,a9,b0,b3,bad62,c,d3,h3,k0,n,plusaug23,plusaug24,plusboost63,t]
        ·linarith only[C,M,a1,a2,b3,bad62,c,c8,d2,d9,e2,e7,h,n,plusaug23,plusaug24,plusaug70,q,r1]
       ·linarith only[A,C,I,M,Xh,a1,a2,a8,a9,b3,b8,bad62,c,d2,h,h3,n,plusaug23,q,r1,t]
      ·rcases c0 with c0|c0
       ·rcases k0 with k0|k0
        ·rcases d8 with d8|d8
         ·linarith only[A,C,F,I,a7,a8,b3,c3,c8,d2,d3,d8,h,k0,plusaug20,r,r1]
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[C,F,M,a8,b3,bad62,c,c0,c3,c8,d2,d3,h,h3,k0,n,old62,plusaug20,plusone62,q,r,r1,x]
          ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
          ·linarith only[C,M,a8,b3,b8,bad62,c,c0,c1,c8,d2,d9,h,k0,n,plusaug23,plusone62,q,r,r1]
          ·linarith only[k0,plusone62]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[a7,b2,c3,d8,k0,plusaug24,plusone62]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[A,C,M,a8,a9,b0,b3,b8,bad62,c,c0,c3,h,h3,k0,n,old62,plusaug24,plusboost63]
         ·linarith only[M,a5,a8,b8,bad62,c,h3,k0,p,plusaug23,plusaug24,plusboost63,t,x]
         ·rcases j6 with j6|j6
          ·linarith only[a7,c1,c3,e5,j6,plusboost63]
          ·rcases a2 with a2|a2
           ·linarith only[A,M,W,a2,a5,b0,b1,bad62,c,h3,j,j6,k0,plusaug23,plusaug24,plusboost63,t]
           ·rcases v with v|v
            ·linarith only[C,W,a2,a5,a8,b3,b8,bad62,c,d9,h3,n,p,plusaug23,plusaug24,plusboost63,v,x]
            ·linarith only[A,C,E,G,I,U,a2,a5,a8,a9,b3,b8,bad62,c,d2,h3,n,plusaug23,plusaug24,plusboost63,q,r1,t,v,x]
       ·rcases k0 with k0|k0
        ·rcases d8 with d8|d8
         ·linarith only[A,C,F,I,a7,a8,b3,c3,c8,d2,d3,d8,h,k0,plusaug20,r,r1]
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[C,F,M,a8,b3,bad62,c,c0,c3,c8,d2,d3,h,h3,k0,n,old62,plusaug20,plusone62,q,r,r1,x]
          ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
          ·linarith only[C,F,M,a8,b3,b8,bad62,c,c0,c1,c8,d2,d9,h,k0,n,plusaug23,plusone62,q,r,r1]
          ·linarith only[k0,plusone62]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[a7,b2,c3,d8,k0,plusaug24,plusone62]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[A,C,F,M,a8,a9,b0,b3,b8,bad62,c,c0,c3,d9,h,h3,k0,n,old62,plusaug24,plusboost63]
         ·linarith only[M,a5,a8,b8,bad62,c,h3,k0,p,plusaug23,plusaug24,plusboost63,t,x]
         ·rcases a2 with a2|a2
          ·linarith only[A,F,M,a2,b0,bad62,c,c0,h3,k0,p,plusaug23,plusaug24,plusboost63,t]
          ·rcases v with v|v
           ·linarith only[C,W,a2,a5,a8,b3,b8,bad62,c,d9,h3,n,p,plusaug23,plusaug24,plusboost63,v,x]
           ·linarith only[A,C,E,G,I,U,a2,a5,a8,a9,b3,b8,bad62,c,d2,h3,n,plusaug23,plusaug24,plusboost63,q,r1,t,v,x]
   ·rcases plusaug24 with plusaug24|plusaug24
    ·rcases c0 with c0|c0
     ·rcases c with c|c|c
      ·rcases r1 with r1|r1
       ·rcases c7 with c7|c7
        ·linarith only[A,I,M,Xh,b2,bad62,c,c7,d9,e2,h,plusaug24,t,x]
        ·linarith only[C,E,G,L,Xh,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r1,x]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·linarith only[A,F,I,M,Xh,a8,b0,bad62,c,d3,h,h3,plusaug24,plusaug70,q,t,x]
        ·linarith only[C,E,G,L,M,Xh,bad62,c,d2,d9,e2,h,n,plusaug24,plusaug70,q,r1]
      ·rcases r1 with r1|r1
       ·rcases c7 with c7|c7
        ·linarith only[A,I,M,a1,bad62,c,c1,c7,d9,e2,e7,h,plusaug24,t,x]
        ·linarith only[Xh,a1,a8,bad62,c,c6,c7,d3,d4,d9,e2,h,h3,old62,p,plusaug24,r1,t,x]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[A,L,M,a1,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
         ·rcases k0 with k0|k0
          ·linarith only[C,E,F,G,M,a1,a8,bad62,c,c3,d2,d3,e2,h,h3,k0,n,old62,plusaug24,q,r1,x]
          ·linarith only[A,I,M,Xh,a1,a8,bad62,c,d3,d4,h3,k0,old62,plusaug24,plusaug31,plusaug70,q,t,x]
        ·linarith only[C,E,G,L,M,Xh,a1,bad62,c,d2,d9,e2,h,n,plusaug24,plusaug70,q,r1]
      ·rcases r1 with r1|r1
       ·rcases u with u|u|u
        ·linarith only[A,F,I,Xh,a9,b2,bad62,c,c0,c1,c6,d4,d9,e2,h,old62,plusaug24,r1,score62,u,x]
        ·linarith only[C,E,G,a5,a9,bad62,c,c6,d9,e2,h,n,p,plusaug24,r,r1,t,u,x]
        ·linarith only[A,C,E,G,I,M,bad62,c,c0,c6,d9,e2,h,n,p,plusaug24,r,r1,t,u,x]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[A,C,E,G,I,L,M,a5,a8,b0,b8,bad62,c,c1,h,h3,n,plusaug24,plusaug31]
         ·linarith only[F,M,a5,a8,bad62,c,c0,c8,d2,d3,h,h3,plusaug24,plusaug31,plusaug70,q,r,r1,t,x]
        ·linarith only[C,E,G,M,a5,bad62,c,d2,d9,e2,h,n,p,plusaug24,plusaug70,q,r1,score62]
     ·rcases c with c|c|c
      ·rcases r1 with r1|r1
       ·rcases c7 with c7|c7
        ·linarith only[A,I,M,Xh,b2,bad62,c,c7,d9,e2,h,plusaug24,t,x]
        ·linarith only[C,E,G,L,Xh,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r1,x]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·linarith only[A,F,I,M,Xh,a8,b0,bad62,c,d3,h,h3,plusaug24,plusaug70,q,t,x]
        ·linarith only[C,E,G,L,M,Xh,bad62,c,d2,d9,e2,h,n,plusaug24,plusaug70,q,r1]
      ·rcases r1 with r1|r1
       ·rcases c7 with c7|c7
        ·linarith only[A,I,M,a1,bad62,c,c1,c7,d9,e2,e7,h,plusaug24,t,x]
        ·linarith only[Xh,a1,a8,bad62,c,c6,c7,d3,d4,d9,e2,h,h3,old62,p,plusaug24,r1,t,x]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[A,L,M,a1,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
         ·rcases k0 with k0|k0
          ·linarith only[C,E,F,G,M,a1,a8,bad62,c,c3,d2,d3,e2,h,h3,k0,n,old62,plusaug24,q,r1,x]
          ·linarith only[A,I,M,Xh,a1,a8,bad62,c,d3,d4,h3,k0,old62,plusaug24,plusaug31,plusaug70,q,t,x]
        ·linarith only[C,E,G,L,M,Xh,a1,bad62,c,d2,d9,e2,h,n,plusaug24,plusaug70,q,r1]
      ·rcases r1 with r1|r1
       ·rcases c7 with c7|c7
        ·linarith only[A,F,I,M,a8,b2,b8,bad62,c,c0,c3,c7,d9,e7,h,old62,plusaug24,r,t,x]
        ·linarith only[C,E,G,a5,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r,r1,t,x]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[A,C,E,F,G,I,L,M,a8,b0,b8,bad62,c,c0,h,h3,n,p,plusaug24,plusaug31]
         ·linarith only[F,M,a5,a8,bad62,c,c0,d2,d3,h,h3,plusaug24,plusaug31,plusaug70,q,r,r1,t,x]
        ·linarith only[C,E,G,M,a5,bad62,c,d2,d9,e2,h,n,p,plusaug24,plusaug70,q,r1,score62]
    ·rcases c0 with c0|c0
     ·rcases u with u|u|u
      ·linarith only[F,plusaug24,u]
      ·rcases c with c|c|c
       ·rcases r1 with r1|r1
        ·linarith only[C,E,G,a9,bad62,c,c6,d9,e2,h,n,p,plusaug23,plusaug24,r1,t,u,x]
        ·linarith only[C,E,F,G,M,Xh,a8,bad62,c,d2,d3,e2,h,h3,n,plusaug23,plusaug24,q,r1,t]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases r1 with r1|r1
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[A,a1,bad62,c,c1,c3,c6,d9,e2,h,old62,plusaug24,plusone62,r1,t,u,x]
          ·rcases j6 with j6|j6
           ·linarith only[A,C,E,F,G,Xh,a1,a7,a8,bad62,c,c3,c6,d3,e5,h,h3,j6,n,plusaug20,plusaug23,plusone62,q,r1,u]
           ·linarith only[A,C,E,G,W,a1,b1,bad62,c,c6,e2,h,h3,j,j6,n,plusaug23,plusaug24,plusone62,q,r1,u,x]
          ·linarith only[C,E,G,a1,a9,b0,bad62,c,c1,c6,d9,h,h9,n,plusaug20,plusaug23,plusaug70,plusone62,r1,u]
          ·linarith only[A,C,E,G,Xh,a1,a9,b0,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,q,r1,u]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[plusaug70,plusone62]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[C,E,F,G,M,a1,a8,bad62,c,c1,c3,d2,d3,e7,h,h3,n,old62,plusaug24,plusboost63,r1,x]
          ·rcases j6 with j6|j6
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[C,E,F,G,M,a1,a7,a8,bad62,c,c3,d2,d3,e5,h,h3,j6,n,plusaug24,plusboost63,plusone62,q,r1,x]
            ·linarith only[F,a7,a8,c3,d3,e5,h,j6,plusboost63,plusone62]
            ·linarith only[c1,plusaug20,plusaug70,plusboost63,plusone62]
            ·linarith only[a7,c1,c3,e5,j6,plusaug24,plusboost63,plusone62]
            ·linarith only[e2,h,plusaug20,plusone62]
            ·linarith only[plusaug70,plusone62]
           ·rcases d8 with d8|d8
            ·rcases k0 with k0|k0
             ·linarith only[A,C,E,G,W,a7,c3,c8,d8,j6,k0,plusaug24,u]
             ·linarith only[A,F,M,a1,a8,bad62,c,c1,d3,h3,k0,plusaug23,plusaug24,plusboost63,q,t,u,x]
            ·linarith only[A,F,M,W,a1,a8,b1,bad62,c,d3,d8,h3,j,j6,plusaug23,plusaug24,plusboost63,q,t,u,x]
          ·linarith only[A,C,E,F,G,M,a1,a8,bad62,c,d2,d3,h3,n,plusaug23,plusaug24,plusboost63,q,r1,t,u,x]
        ·linarith only[C,E,G,M,a1,a9,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,u,x]
       ·rcases a2 with a2|a2
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases r1 with r1|r1
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[A,a9,bad62,c,c0,c1,c3,c6,d9,e2,h,old62,plusaug24,plusaug70,plusone62,r,r1,t,u,x]
           ·linarith only[A,C,E,G,Xh,a5,bad62,c,c6,e2,h,h3,n,plusaug20,plusaug23,plusone62,q,r,r1,t,u]
           ·linarith only[C,E,G,a2,a9,bad62,c,c0,c1,c6,d9,h,n,plusaug20,plusaug23,plusaug70,plusone62,q,r1,u]
           ·linarith only[A,C,E,G,a2,a9,b0,bad62,c,c0,c1,c6,h3,n,p,plusaug23,plusaug24,plusone62,q,r1,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[plusaug70,plusone62]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[A,C,E,F,G,M,a2,a8,a9,bad62,c,c0,c1,c3,d2,d3,h,h3,n,old62,plusaug24,plusboost63,r1,u,x]
           ·rcases d8 with d8|d8
            ·rcases k0 with k0|k0
             ·linarith only[A,F,a7,a8,c3,c4,c8,d2,d3,d8,h,k0,plusboost63,r1,t,u]
             ·linarith only[A,F,M,a2,a5,a8,bad62,c,c1,d3,h3,k0,plusaug23,plusaug24,plusboost63,q,t,u,x]
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·linarith only[plusaug23,plusone62]
             ·linarith only[C,E,F,G,M,a8,bad62,c,c0,c3,c8,d2,d3,h,h3,n,old62,plusaug24,plusboost63,plusone62,q,r,r1,x]
             ·linarith only[A,F,M,a2,a5,a7,a8,bad62,c,c3,d3,d8,h3,plusaug23,plusaug24,plusboost63,plusone62,q,t,u,x]
             ·linarith only[c1,plusaug20,plusaug70,plusboost63,plusone62]
             ·linarith only[A,F,M,a2,a5,a8,bad62,c,d2,d3,h3,plusaug23,plusaug24,plusboost63,plusone62,q,r1,t,u,x]
             ·linarith only[e2,h,plusaug20,plusone62]
             ·linarith only[plusaug70,plusone62]
           ·linarith only[A,C,E,F,G,M,a2,a5,a8,bad62,c,d2,d3,h3,n,plusaug23,plusaug24,plusboost63,q,r1,t,u,x]
         ·linarith only[C,E,G,M,a2,a5,a9,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,u,x]
        ·linarith only[C,E,G,M,a2,a5,a8,a9,b8,bad62,c,d9,h3,n,plusaug23,plusaug24,q,r,u,x]
      ·rcases c with c|c|c
       ·rcases c7 with c7|c7
        ·linarith only[M,Xh,bad62,c,c7,d9,e2,h,plusaug23,plusaug8,x]
        ·rcases r1 with r1|r1
         ·linarith only[C,E,G,bad62,c,c6,c7,d9,e2,h,n,p,plusaug23,plusaug24,r1,t,x]
         ·linarith only[M,b0,bad62,c,d2,e2,h,h3,plusaug23,plusaug24,r1,t,u]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases r1 with r1|r1
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[F,plusaug24,plusaug41]
          ·rcases d8 with d8|d8
           ·linarith only[A,C,E,G,I,a1,a7,b0,bad62,c,c0,c3,c6,d8,h,h3,n,p,plusaug23,plusaug24,plusaug41,r1,t,u]
           ·linarith only[A,F,I,a1,a7,a8,bad62,c,c0,c3,c6,d3,d8,h,h3,p,plusaug23,plusaug24,plusaug41,q,r1,t,u]
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[A,I,a1,bad62,c,c1,c6,d9,e2,h,plusaug41,plusone62,r1,t,x]
           ·linarith only[A,F,I,Xh,a1,a8,bad62,c,c6,d3,e2,h,h3,plusaug20,plusaug23,plusaug41,plusone62,r1,x]
           ·linarith only[A,I,Xh,a1,bad62,c,c1,c6,d9,h,plusaug20,plusaug23,plusaug41,plusaug70,plusone62,r1,x]
           ·linarith only[A,I,Xh,a1,bad62,c,c1,c6,d9,h,plusaug23,plusaug24,plusaug41,plusaug70,plusone62,r1,x]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[plusaug70,plusone62]
         ·rcases j6 with j6|j6
          ·rcases c7 with c7|c7
           ·linarith only[A,I,M,Xh,a1,b0,bad62,c,c1,c7,d2,d9,e7,h,plusaug20,plusaug23,r1]
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[F,plusaug24,plusaug41]
            ·linarith only[A,F,I,a7,a8,c0,c3,d3,e5,h,j6,p,plusaug24,plusaug41,u]
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·linarith only[plusaug23,plusone62]
             ·linarith only[C,E,F,G,M,a1,a7,a8,b0,bad62,c,c3,c7,d3,e2,e5,h,h3,j6,n,plusaug24,plusaug41,plusone62,u]
             ·rcases k0 with k0|k0
              ·linarith only[F,a7,a8,c3,d3,e5,h,j6,k0,plusaug20,plusone62]
              ·linarith only[C,E,F,G,M,a1,a7,a8,b0,bad62,c,c3,c7,d3,e5,h,h3,j6,k0,n,plusaug23,plusaug24,plusaug41,u]
             ·linarith only[C,E,G,M,a1,b0,bad62,c,c1,c7,d2,d9,h,n,plusaug23,plusaug41,plusaug70,plusone62,r1,u]
             ·rcases k0 with k0|k0
              ·linarith only[k0,plusone62]
              ·linarith only[C,E,F,G,M,a1,a7,a8,b0,bad62,c,c3,c7,d3,e5,h,h3,j6,k0,n,plusaug23,plusaug24,plusaug41,u]
             ·linarith only[e2,h,plusaug20,plusone62]
             ·linarith only[plusaug70,plusone62]
          ·rcases d8 with d8|d8
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[C,E,G,M,W,a1,b1,bad62,c,d2,d8,e7,h3,j,j6,n,old62,plusaug24,plusboost63,r1,u,x]
            ·linarith only[A,I,M,W,a1,a7,bad62,c,c3,c4,d2,d8,h3,j6,plusaug23,plusaug24,plusboost63,q,r1,t,u,x]
            ·linarith only[A,I,M,W,a1,b0,b1,bad62,c,c4,d8,h3,j,j6,plusaug23,plusaug24,plusboost63,q,t,u,x]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[C,E,G,M,W,a1,b1,bad62,c,d2,d8,e7,h3,j,j6,n,old62,plusaug24,plusboost63,r1,x]
            ·linarith only[F,M,W,a1,a7,a8,bad62,c,c3,d2,d3,d8,h3,j6,plusaug23,plusaug24,plusboost63,q,r1,t,x]
            ·linarith only[A,F,I,M,W,a1,a8,b1,bad62,c,d2,d3,h3,j,j6,plusaug23,plusaug24,plusboost63,q,r1,t,x]
        ·linarith only[C,E,G,M,a1,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,plusaug8,x]
       ·rcases a2 with a2|a2
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases r1 with r1|r1
          ·rcases d8 with d8|d8
           ·rcases k0 with k0|k0
            ·linarith only[A,I,a7,c1,c3,c4,d8,h,k0,plusaug20,plusaug70,t,u]
            ·linarith only[A,C,E,G,I,Xh,a2,b0,bad62,c,c0,c1,c6,d9,k0,n,p,plusaug23,plusaug24,r1,t,u]
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[F,plusaug24,plusaug41]
            ·linarith only[A,I,a2,a7,bad62,c,c0,c3,c6,d8,h,h3,p,plusaug23,plusaug24,plusaug41,q,r,r1,t,u]
            ·linarith only[A,I,Xh,a2,a7,bad62,c,c0,c3,c6,d8,d9,plusaug20,plusaug23,plusaug41,plusaug70,r,r1,u,x]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[A,F,M,a2,a8,b0,bad62,c,c0,c1,c3,d2,d3,h,h3,old62,plusaug24,plusboost63,r1,t,u]
           ·rcases d8 with d8|d8
            ·linarith only[A,F,I,M,a2,a7,a8,bad62,c,c0,c3,c4,d2,d3,d8,h3,plusaug23,plusaug24,plusboost63,q,r1,t,u]
            ·linarith only[C,E,F,G,M,a2,a7,a8,bad62,c,c0,c3,d2,d3,d8,h3,n,plusaug23,plusaug24,plusboost63,q,r1,t,u]
           ·linarith only[A,F,I,M,a2,a8,bad62,c,c0,d3,e2,h3,plusaug23,plusaug24,plusboost63,q,t,u]
         ·linarith only[A,C,E,G,I,M,a2,a5,bad62,c,c0,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,u,x]
        ·linarith only[A,C,E,G,I,M,a2,a5,a8,b8,bad62,c,d9,h,h3,n,p,plusaug23,plusaug24,r,x]
     ·rcases u with u|u|u
      ·linarith only[F,plusaug24,u]
      ·rcases c with c|c|c
       ·rcases r1 with r1|r1
        ·linarith only[C,E,G,a9,bad62,c,c6,d9,e2,h,n,p,plusaug23,plusaug24,r1,t,u,x]
        ·linarith only[C,E,F,G,M,Xh,a8,bad62,c,d2,d3,e2,h,h3,n,plusaug23,plusaug24,q,r1,t]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases r1 with r1|r1
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[A,a1,bad62,c,c1,c3,c6,d9,e2,h,old62,plusaug24,plusone62,r1,t,u,x]
          ·rcases j6 with j6|j6
           ·linarith only[A,C,E,F,G,Xh,a1,a7,a8,bad62,c,c3,c6,d3,e5,h,h3,j6,n,plusaug20,plusaug23,plusone62,q,r1,u]
           ·linarith only[A,C,E,G,W,a1,b1,bad62,c,c6,e2,h,h3,j,j6,n,plusaug23,plusaug24,plusone62,q,r1,u,x]
          ·linarith only[C,E,G,a1,a9,b0,bad62,c,c1,c6,d9,h,h9,n,plusaug20,plusaug23,plusaug70,plusone62,r1,u]
          ·linarith only[A,C,E,G,Xh,a1,a9,b0,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,q,r1,u]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[plusaug70,plusone62]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[C,E,F,G,M,a1,a8,bad62,c,c1,c3,d2,d3,e7,h,h3,n,old62,plusaug24,plusboost63,r1,x]
          ·rcases j6 with j6|j6
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[C,E,F,G,M,a1,a7,a8,bad62,c,c3,d2,d3,e5,h,h3,j6,n,plusaug24,plusboost63,plusone62,q,r1,x]
            ·linarith only[F,a7,a8,c3,d3,e5,h,j6,plusboost63,plusone62]
            ·linarith only[c1,plusaug20,plusaug70,plusboost63,plusone62]
            ·linarith only[a7,c1,c3,e5,j6,plusaug24,plusboost63,plusone62]
            ·linarith only[e2,h,plusaug20,plusone62]
            ·linarith only[plusaug70,plusone62]
           ·rcases d8 with d8|d8
            ·rcases k0 with k0|k0
             ·linarith only[A,C,E,G,W,a7,c3,c8,d8,j6,k0,plusaug24,u]
             ·linarith only[A,F,M,a1,a8,bad62,c,c1,d3,h3,k0,plusaug23,plusaug24,plusboost63,q,t,u,x]
            ·linarith only[A,F,M,W,a1,a8,b1,bad62,c,d3,d8,h3,j,j6,plusaug23,plusaug24,plusboost63,q,t,u,x]
          ·linarith only[A,C,E,F,G,M,a1,a8,bad62,c,d2,d3,h3,n,plusaug23,plusaug24,plusboost63,q,r1,t,u,x]
        ·linarith only[C,E,G,M,a1,a9,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,u,x]
       ·rcases a2 with a2|a2
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases r1 with r1|r1
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[A,F,bad62,c,c0,c1,c3,c6,d9,e2,h,old62,plusaug24,plusaug70,plusone62,r,r1,t,u,x]
           ·linarith only[A,C,E,G,Xh,a5,bad62,c,c6,e2,h,h3,n,plusaug20,plusaug23,plusone62,q,r,r1,t,u]
           ·linarith only[C,E,F,G,a2,a9,bad62,c,c0,c1,c6,d9,h,n,plusaug20,plusaug23,plusaug70,plusone62,q,r1,u]
           ·linarith only[A,C,E,F,G,a2,a9,bad62,c,c0,c1,c6,h3,n,plusaug23,plusaug24,plusone62,q,r1,t,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[plusaug70,plusone62]
          ·rcases k0 with k0|k0
           ·rcases d8 with d8|d8
            ·linarith only[A,F,a7,a8,c3,c4,c8,d2,d3,d8,h,k0,plusaug20,r1,t,u]
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·linarith only[plusaug23,plusone62]
             ·linarith only[C,E,F,G,M,a7,a8,bad62,c,c0,c3,d2,d3,d8,h,h3,k0,n,old62,plusone62,q,r,r1,x]
             ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
             ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
             ·linarith only[k0,plusone62]
             ·linarith only[e2,h,plusaug20,plusone62]
             ·linarith only[plusaug70,plusone62]
           ·linarith only[A,C,E,F,G,M,a2,a8,b0,bad62,c,c0,d3,h,h3,k0,n,p,plusaug23,plusaug24,u]
         ·linarith only[C,E,G,M,a2,a5,a9,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,u,x]
        ·linarith only[C,E,G,M,a2,a5,a8,a9,b8,bad62,c,d9,h3,n,plusaug23,plusaug24,q,r,u,x]
      ·rcases c with c|c|c
       ·rcases c7 with c7|c7
        ·linarith only[M,Xh,bad62,c,c7,d9,e2,h,plusaug23,plusaug8,x]
        ·rcases r1 with r1|r1
         ·linarith only[C,E,G,bad62,c,c6,c7,d9,e2,h,n,p,plusaug23,plusaug24,r1,t,x]
         ·linarith only[M,b0,bad62,c,d2,e2,h,h3,plusaug23,plusaug24,r1,t,u]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases r1 with r1|r1
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[A,I,a1,bad62,c,c1,c3,c6,d9,e2,h,old62,plusaug24,plusone62,r1,t,x]
          ·rcases j6 with j6|j6
           ·linarith only[A,F,I,a1,a7,a8,b0,bad62,c,c3,c6,d3,e5,h,h3,j6,plusaug20,plusaug23,plusone62,r1,t]
           ·rcases d8 with d8|d8
            ·linarith only[A,C,E,G,I,W,a1,bad62,c,c6,d8,h3,j6,n,p,plusaug23,plusaug24,r1,u,x]
            ·linarith only[A,C,E,G,I,W,a1,b1,bad62,c,c6,d8,h3,j,j6,n,p,plusaug23,plusaug24,r1,x]
          ·linarith only[A,C,E,G,I,a1,bad62,c,c1,c6,d9,h,n,p,plusaug20,plusaug23,plusaug70,plusone62,r1,x]
          ·rcases k0 with k0|k0
           ·linarith only[k0,plusone62]
           ·linarith only[A,C,E,G,I,a1,b0,bad62,c,c1,c6,d9,h,k0,n,plusaug23,plusaug24,r1]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[plusaug70,plusone62]
         ·rcases j6 with j6|j6
          ·rcases c7 with c7|c7
           ·linarith only[A,I,M,Xh,a1,b0,bad62,c,c1,c7,d2,d9,e7,h,plusaug20,plusaug23,r1]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[C,E,F,G,M,a1,a8,b0,bad62,c,c1,c3,c7,d2,d3,h,h3,n,old62,plusaug24,plusboost63,r1,u]
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·linarith only[plusaug23,plusone62]
             ·linarith only[C,E,F,G,M,a1,a7,a8,b0,bad62,c,c3,d2,d3,e5,h,h3,j6,n,plusaug24,plusboost63,plusone62,r1,u]
             ·linarith only[F,a7,a8,c3,d3,e5,h,j6,plusboost63,plusone62]
             ·linarith only[c1,plusaug20,plusaug70,plusboost63,plusone62]
             ·linarith only[a7,c1,c3,e5,j6,plusaug24,plusboost63,plusone62]
             ·linarith only[e2,h,plusaug20,plusone62]
             ·linarith only[plusaug70,plusone62]
            ·linarith only[a7,c1,c3,e5,j6,plusboost63]
          ·rcases d8 with d8|d8
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[C,E,G,M,W,a1,b1,bad62,c,d2,d8,e7,h3,j,j6,n,old62,plusaug24,plusboost63,r1,u,x]
            ·linarith only[A,I,M,W,a1,a7,bad62,c,c3,c4,d2,d8,h3,j6,plusaug23,plusaug24,plusboost63,q,r1,t,u,x]
            ·linarith only[A,I,M,W,a1,b0,b1,bad62,c,c4,d8,h3,j,j6,plusaug23,plusaug24,plusboost63,q,t,u,x]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[C,E,G,M,W,a1,b1,bad62,c,d2,d8,e7,h3,j,j6,n,old62,plusaug24,plusboost63,r1,x]
            ·linarith only[F,M,W,a1,a7,a8,bad62,c,c3,d2,d3,d8,h3,j6,plusaug23,plusaug24,plusboost63,q,r1,t,x]
            ·linarith only[A,F,I,M,W,a1,a8,b1,bad62,c,d2,d3,h3,j,j6,plusaug23,plusaug24,plusboost63,q,r1,t,x]
        ·linarith only[C,E,G,M,a1,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,plusaug8,x]
       ·rcases a2 with a2|a2
        ·rcases c7 with c7|c7
         ·linarith only[A,F,I,M,Xh,a2,bad62,c,c0,c1,c7,d9,e2,h,plusaug20,plusaug23,plusaug8,x]
         ·rcases plusaug70 with plusaug70|plusaug70
          ·rcases r1 with r1|r1
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[bad62,c1,c3,c6,c7,d9,e2,h,h3,old62,p,plusaug24,plusone62,r1]
            ·rcases j6 with j6|j6
             ·linarith only[A,F,I,a2,a7,a8,b0,bad62,c,c0,c3,c6,d3,e5,h,h3,j6,p,plusaug23,plusone62,r1,t]
             ·rcases d8 with d8|d8
              ·linarith only[A,C,E,G,I,W,a2,a5,bad62,c,c6,d8,h3,j6,n,p,plusaug23,plusaug24,r1,u,x]
              ·linarith only[A,C,E,G,I,W,a2,a5,b1,bad62,c,c6,d8,h3,j,j6,n,plusaug23,plusaug24,plusone62,q,r1,x]
            ·linarith only[C,E,F,G,a2,b0,bad62,c,c0,c1,c6,c7,d9,h,n,p,plusaug20,plusaug23,plusaug70,plusone62,r1,u]
            ·linarith only[A,C,E,F,G,a2,b0,bad62,c,c0,c6,c7,h,h3,n,p,plusaug23,plusaug24,plusone62,r1,t]
            ·linarith only[e2,h,plusaug20,plusone62]
            ·linarith only[plusaug70,plusone62]
           ·rcases k0 with k0|k0
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·linarith only[plusaug23,plusone62]
             ·linarith only[C,E,F,G,M,a8,b0,bad62,c,c0,c3,d2,d3,h,h3,k0,n,old62,plusaug24,plusone62,r,r1,u]
             ·rcases d8 with d8|d8
              ·linarith only[A,F,I,a7,a8,c3,c4,d2,d3,d8,h,k0,plusaug20,r1,t,u]
              ·linarith only[F,a7,a8,c3,d3,d8,h,k0,plusaug20,plusone62]
             ·linarith only[c1,h,k0,plusaug20,plusaug70,plusone62]
             ·linarith only[k0,plusone62]
             ·linarith only[e2,h,plusaug20,plusone62]
             ·linarith only[plusaug70,plusone62]
            ·linarith only[A,C,E,F,G,I,M,a2,a8,b0,bad62,c,c0,d3,h,h3,k0,n,p,plusaug23,plusaug24]
          ·linarith only[C,E,G,M,a2,a5,bad62,c,c7,d9,e2,h,n,p,plusaug23,plusaug24,plusaug70,x]
        ·linarith only[A,C,E,G,I,M,a2,a5,a8,b8,bad62,c,d9,h,h3,n,p,plusaug23,plusaug24,r,x]
 ·rcases b0 with b0|b0
  ·rcases C with C|C
   ·rcases r1 with r1|r1
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases c7 with c7|c7
      ·linarith only[A,I,M,b2,bad62,c1,c3,c7,d9,e7,h,old62,plusaug24]
      ·linarith only[C,a8,a9,b3,bad62,c3,c6,c7,d3,d4,d9,e2,h,n,old62,p,plusaug24,r1,score62,t,x]
     ·rcases d8 with d8|d8
      ·rcases u with u|u|u
       ·linarith only[F,plusaug24,u]
       ·rcases c7 with c7|c7
        ·linarith only[a9,c7,e2,e7,u]
        ·rcases a2 with a2|a2
         ·rcases c with c|c|c
          ·linarith only[C,F,a2,a7,a8,a9,b3,bad62,c,c3,c6,d3,d8,d9,h,n,p,plusaug23,plusaug24,r1,u,x]
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[F,a8,a9,bad62,c3,c6,c7,d3,d9,e2,h,old62,plusaug24,plusone62,r1,u]
           ·linarith only[A,C,F,Xh,a1,a2,a7,a8,b3,bad62,c,c3,c6,c8,d3,d8,h,h3,n,plusaug23,plusone62,q,r1,u,x]
           ·linarith only[C,a1,a2,a7,a9,b3,bad62,c,c1,c3,c6,c7,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,x]
           ·linarith only[C,a1,a2,a9,b0,b3,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,r1,t,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[C,M,a1,a2,a7,a9,b3,bad62,c,c3,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,x]
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[F,a8,bad62,c3,c6,c7,d3,d9,h,old62,p,plusaug24,plusone62,r1]
           ·linarith only[A,C,F,a2,a5,a8,b3,bad62,c,c6,c8,d3,h,h3,n,plusaug23,plusaug24,plusone62,q,r1,u,x]
           ·linarith only[C,a2,a5,a7,a9,b3,bad62,c,c1,c3,c6,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,u,x]
           ·linarith only[C,a2,a5,a9,b0,b3,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,r1,t,u]
           ·linarith only[e2,h,plusaug20,plusone62]
           ·linarith only[C,a2,a5,a7,a9,b3,bad62,c,c3,c6,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,u,x]
         ·rcases v with v|v
          ·rcases p9 with p9|p9
           ·rcases k0 with k0|k0
            ·linarith only[a2,k0,p9,plusaug20,r]
            ·rcases c with c|c|c
             ·linarith only[W,Xh,a9,b2,bad62,c,c6,d9,k0,n,p,plusaug23,plusaug24,q,r1,t,u,v]
             ·linarith only[F,Xh,a1,a2,a8,a9,b8,bad62,c,c6,d9,k0,p,plusaug23,plusaug24,q,r1,t,u]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[F,a2,a8,a9,b8,bad62,c3,c6,c7,d9,k0,old62,plusaug24,plusboost63,r,r1,u]
              ·linarith only[F,W,a2,a5,a8,b2,b8,bad62,c,d9,k0,n,p9,plusaug23,plusboost63,q,t,u,v,x]
              ·linarith only[F,W,a2,a5,a8,a9,b2,b8,bad62,c,c6,d9,n,plusaug23,plusaug24,plusboost63,q,r1,t,u,v,x]
           ·linarith only[W,a2,a7,b2,bad62,c3,d8,d9,n,old62,p,p9,plusaug23,q,score62,u,v]
          ·rcases p9 with p9|p9
           ·rcases k0 with k0|k0
            ·linarith only[a2,k0,p9,plusaug20,r]
            ·rcases c with c|c|c
             ·linarith only[E,G,U,Xh,a9,bad62,c,c6,d9,k0,n,plusaug23,plusaug24,q,r1,t,u,v,x]
             ·linarith only[F,Xh,a1,a2,a8,a9,b8,bad62,c,c6,d9,k0,p,plusaug23,plusaug24,q,r1,t,u]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[F,a2,a8,a9,b8,bad62,c3,c6,c7,d9,k0,old62,plusaug24,plusboost63,r,r1,u]
              ·linarith only[E,F,G,U,a2,a5,a8,a9,b8,bad62,c,d9,k0,n,p,p9,plusaug23,plusboost63,t,u,v,x]
              ·linarith only[E,F,G,U,a2,a5,a8,a9,b8,bad62,c,c6,d9,n,plusaug23,plusaug24,plusboost63,q,r1,t,u,v,x]
           ·linarith only[E,F,G,U,a2,a7,a8,a9,b8,bad62,c3,c7,d8,d9,old62,p9,plusaug23,plusaug24,v]
       ·rcases a2 with a2|a2
        ·rcases c with c|c|c
         ·linarith only[A,C,I,M,a2,a7,b0,b2,b3,bad62,c,c1,c3,d8,d9,h,n,plusaug23,plusaug24,u]
         ·linarith only[A,C,I,M,a1,a2,a7,b0,b3,bad62,c,c1,c3,c6,d8,d9,h,n,plusaug23,plusaug24,r1,u]
         ·linarith only[A,C,I,a2,a5,a7,b0,b3,bad62,c,c1,c3,c6,d8,d9,h,n,plusaug23,plusaug24,plusaug8,r1,u]
        ·rcases c with c|c|c
         ·linarith only[C,M,a7,b3,bad62,c,c3,d8,d9,n,p,plusaug23,plusaug24,plusaug8,r,u,x]
         ·linarith only[C,a1,a2,b3,bad62,c,c6,d9,n,p,plusaug23,plusaug8,r,r1,u,x]
         ·rcases k0 with k0|k0
          ·linarith only[C,a7,b3,c3,d8,k0,plusaug20,plusaug8,r,u]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[A,I,a2,b2,bad62,c3,c6,d9,e7,old62,plusaug24,plusboost63,r,r1]
           ·linarith only[F,M,a5,a8,b8,bad62,c,d9,k0,p,plusaug23,plusaug24,plusboost63,t,x]
           ·rcases v with v|v
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[A,C,I,W,a2,a5,a8,b0,b3,b8,bad62,c,c2,h3,n,p,plusadv12,plusaug23,plusaug24,plusboost63,u,v,x]
             ·linarith only[C,F,W,a2,a5,a8,b2,b3,b8,bad62,c,d9,k0,n,p,plusadv12,plusaug23,plusaug24,v,x]
             ·rcases c7 with c7|c7
              ·linarith only[A,C,I,W,Xh,a5,a8,b0,b3,b8,bad62,c,c2,c6,c7,d9,e7,n,plusadv12,plusaug20,plusaug23,r1,score62,v]
              ·linarith only[C,F,W,a5,a8,b0,b3,b8,bad62,c,c3,c6,c7,d9,n,old62,p,plusadv12,plusaug23,plusaug24,plusboost63,r1,u,v]
             ·linarith only[F,a0,plusadv12,plusboost63]
            ·rcases c7 with c7|c7
             ·linarith only[E,F,G,U,Xh,a5,a8,b8,bad62,c,c6,c7,d9,n,plusaug20,plusaug23,plusaug8,plusboost63,r1,v,x]
             ·linarith only[C,E,F,G,U,a5,a8,b0,b3,b8,bad62,c,c3,c6,c7,d9,n,old62,p,plusaug23,plusaug24,plusboost63,r1,u,v]
      ·rcases u with u|u|u
       ·linarith only[F,plusaug24,u]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases c with c|c|c
          ·linarith only[Xh,a9,b0,bad62,c,c6,d9,p,plusaug23,plusaug31,plusaug70,q,r1,t,u]
          ·linarith only[a1,a9,b0,bad62,c,c6,d9,h,plusaug23,plusaug31,r1,t,u]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[F,Xh,a5,a8,a9,b0,b8,bad62,c,c1,c3,c6,d9,h3,old62,plusaug24,plusaug31,plusboost63,r1,t,u]
           ·linarith only[F,a5,a8,a9,b8,bad62,c,c6,d9,p,plusaug20,plusaug23,plusaug31,plusaug70,plusboost63,r1,t,u,x]
           ·linarith only[F,a5,a8,a9,b8,bad62,c,c6,d9,plusaug20,plusaug23,plusaug31,plusaug70,plusboost63,q,r1,t,u,x]
         ·linarith only[F,a8,d3,plusaug20,plusaug31,plusaug70]
        ·rcases c with c|c|c
         ·linarith only[Xh,a7,a9,b2,bad62,c,c3,c6,d8,d9,h,plusaug23,plusaug24,plusaug70,q,r1,t,u]
         ·linarith only[Xh,a1,a7,a9,b2,bad62,c,c3,c6,d8,d9,h,plusaug23,plusaug24,plusaug70,q,r1,t,u]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[M,a7,b2,bad62,c3,d8,d9,e7,old62,plusaug24,plusaug70,plusboost63]
          ·linarith only[F,a5,a7,a8,a9,b2,b8,bad62,c,c3,c6,d8,d9,p,plusaug23,plusaug24,plusaug70,plusboost63,r1,t,u,x]
          ·linarith only[F,a5,a7,a8,a9,b2,b8,bad62,c,c3,c6,d8,d9,plusaug23,plusaug24,plusboost63,q,r1,t,u,x]
       ·rcases c with c|c|c
        ·linarith only[A,C,I,M,b2,b3,bad62,c,d9,e2,h,n,p,plusaug23,plusaug24,r,u,x]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·linarith only[A,C,F,I,a1,a8,b0,b3,bad62,c,c1,c6,d3,d9,h,n,plusaug20,plusaug23,plusaug70,r,r1,u]
         ·linarith only[C,M,a1,a7,b2,b3,bad62,c,c3,d8,d9,n,p,plusaug23,plusaug24,plusaug70,plusaug8,r,u,x]
        ·rcases a2 with a2|a2
         ·linarith only[A,C,F,I,M,a2,a5,a8,b0,b3,bad62,c,c1,d3,d9,e2,h,n,plusaug23,plusaug24,u]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[a2,bad62,c3,c6,d9,e7,old62,plusaug24,plusaug8,plusboost63,r,r1]
          ·linarith only[F,M,a2,a5,a7,a8,b2,b8,bad62,c,c3,d8,d9,p,plusaug23,plusaug24,plusboost63,t,x]
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·linarith only[A,C,I,a2,a5,a7,a8,b0,b3,b8,bad62,c,c2,c3,c6,d8,h3,n,plusadv12,plusaug23,plusaug24,plusboost63,r1,u]
           ·linarith only[F,M,a2,a5,a7,a8,b2,b8,bad62,c,c3,d8,d9,p,plusadv12,plusaug23,plusaug24,t,x]
           ·rcases c7 with c7|c7
            ·linarith only[A,I,a5,a7,a8,b8,bad62,c,c2,c3,c6,c7,d8,d9,e7,old62,plusadv12,plusaug23,plusaug24,r1,t,x]
            ·linarith only[C,F,a5,a7,a8,b0,b3,b8,bad62,c,c3,c6,c7,d8,d9,n,old62,p,plusadv12,plusaug23,plusaug24,plusboost63,r1,u]
           ·linarith only[F,a0,plusadv12,plusboost63]
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases j6 with j6|j6
      ·rcases c7 with c7|c7
       ·linarith only[A,I,M,b2,bad62,c1,c3,c7,d9,e7,h,old62,plusaug24]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases a2 with a2|a2
          ·rcases c with c|c|c
           ·linarith only[C,M,Xh,a2,a9,b0,b3,bad62,c,d9,n,p,plusaug24,plusaug31,plusaug70,t]
           ·linarith only[L,M,a1,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
           ·linarith only[L,M,a2,a5,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
          ·rcases c with c|c|c
           ·linarith only[M,a2,a9,b0,bad62,c,d9,h,plusaug24,plusaug31,plusaug70,r,t]
           ·linarith only[M,a1,a2,a9,b0,bad62,c,d9,h,plusaug24,plusaug31,r,t]
           ·rcases c0 with c0|c0
            ·rcases v with v|v
             ·linarith only[a7,a9,b0,bad62,c,c0,c1,c3,d9,h,j6,n,p,plusaug24,r,t,v]
             ·linarith only[E,G,U,a2,a7,a9,b0,bad62,c,c0,c3,c7,d9,e5,h,h3,j6,n,p,plusaug24,r,score62,t,v]
            ·rcases v with v|v
             ·linarith only[C,a7,b0,b2,b3,bad62,c,c0,c1,c3,d4,d9,h,j6,n,old62,p,plusaug24,r,score62,v]
             ·linarith only[E,G,U,a2,a7,a9,b0,bad62,c,c0,c3,c7,d4,d9,e5,h,j6,n,old62,p,plusaug24,plusaug70,r,t,v]
         ·linarith only[F,a8,d3,plusaug20,plusaug31,plusaug70]
        ·linarith only[C,M,a7,b2,b3,bad62,c3,c8,d2,d9,e2,e5,h,j6,n,p,plusaug24,plusaug70,q,r,r1,score62]
      ·rcases c7 with c7|c7
       ·linarith only[A,I,M,W,b1,b2,bad62,c7,d9,e7,j6,old62,plusaug24]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases c with c|c|c
         ·linarith only[L,M,Xh,a9,b0,bad62,c,d2,d9,p,plusaug24,plusaug31,q,r1,t]
         ·linarith only[L,M,a1,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
         ·rcases a2 with a2|a2
          ·linarith only[L,M,a2,a5,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
          ·rcases c0 with c0|c0
           ·rcases v with v|v
            ·rcases plusaug70 with plusaug70|plusaug70
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[C,M,W,a2,a8,b0,b3,b8,bad62,c,c0,d4,h3,n,old62,plusadv12,plusaug24,plusaug41,r,score62,v]
               ·linarith only[F,a2,a8,b8,plusadv12,plusaug41,plusaug70]
               ·linarith only[L,W,a8,a9,b0,b8,bad62,c,c0,d9,h3,n,p,plusadv12,plusaug24,plusaug41,t,v]
               ·linarith only[F,M,Xh,a9,b0,bad62,c,c0,c1,d4,d9,h,old62,plusadv12,plusaug24,plusaug41,score62]
              ·linarith only[W,a2,a8,a9,b0,b8,bad62,c,c0,c3,d4,h3,n,old62,p,plusaug24,plusaug41,plusaug70,r,score62,v]
              ·linarith only[F,W,Xh,a8,a9,b0,b1,b8,bad62,c,c0,d9,h3,j,j6,n,old62,plusaug24,plusaug41,r,v]
             ·linarith only[C,W,b0,b2,b3,bad62,c,c0,c3,d9,n,old62,p,plusaug24,plusaug31,plusaug70,r,score62,v]
            ·linarith only[E,G,U,W,a2,a8,a9,b0,b1,b8,bad62,c,c0,c3,c7,d4,d9,h3,j6,n,old62,p,plusaug24,r,score62,v]
           ·rcases v with v|v
            ·rcases plusaug70 with plusaug70|plusaug70
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[C,F,M,W,a2,a8,b0,b3,b8,bad62,d4,h3,n,old62,plusadv12,plusaug24,plusaug41,r,score62,v]
               ·linarith only[F,a2,a8,b8,plusadv12,plusaug41,plusaug70]
               ·linarith only[L,W,a8,b0,b8,bad62,c,c0,d9,h3,n,p,plusadv12,plusaug24,plusaug41,t,v]
               ·linarith only[F,M,Xh,a9,b0,bad62,c,c0,c1,d4,d9,h,old62,plusadv12,plusaug24,plusaug41,score62]
              ·linarith only[F,M,a2,a8,b8,bad62,c0,c3,d4,h3,old62,p,plusaug24,plusaug41,plusaug70,r]
              ·linarith only[C,F,M,W,Xh,a8,b0,b1,b3,b8,bad62,c,c0,d4,d9,j6,n,old62,plusaug24,plusaug41,r,v]
             ·linarith only[C,M,W,a8,b0,b2,b3,b8,bad62,c,c0,c3,d4,d9,n,old62,p,plusaug24,plusaug31,plusaug70,score62,v]
            ·linarith only[E,G,U,W,a2,a8,a9,b0,b1,b8,bad62,c,c0,c3,c7,d4,d9,h3,j6,n,old62,p,plusaug24,r,score62,v]
        ·rcases c with c|c|c
         ·linarith only[C,F,L,M,a8,b0,b3,bad62,c,c8,d2,d3,d9,n,plusaug24,plusaug31,r,r1,t]
         ·linarith only[C,F,L,M,a1,a8,b0,b3,bad62,c,c8,d2,d3,d9,n,plusaug24,plusaug31,r,r1,t]
         ·linarith only[C,F,M,a5,a8,b0,b3,b8,bad62,c,c8,d2,d9,n,plusaug24,plusaug31,q,r,r1,score62,t]
     ·rcases u with u|u|u
      ·linarith only[F,plusaug24,u]
      ·rcases c with c|c|c
       ·linarith only[C,M,b0,b3,bad62,c,c1,c8,d2,d9,h,h3,n,plusaug23,plusaug24,r,r1,t]
       ·rcases a2 with a2|a2
        ·rcases k0 with k0|k0
         ·linarith only[C,F,M,a1,a2,a8,b3,bad62,c,c8,d2,d3,d9,e7,h,k0,n,plusaug20,plusaug23,q,r1]
         ·linarith only[A,C,F,M,a1,a2,a8,b0,b3,bad62,c,c1,c8,d3,h,h3,k0,n,plusaug23,plusaug24,u]
        ·linarith only[M,Xh,a1,a2,a9,b0,bad62,c,d9,h,plusaug20,plusaug23,q,r,t,u]
       ·rcases d8 with d8|d8
        ·rcases k0 with k0|k0
         ·linarith only[C,F,a7,a8,b3,c3,c8,d2,d3,d8,h,k0,plusaug20,r,r1]
         ·rcases c0 with c0|c0
          ·rcases a2 with a2|a2
           ·linarith only[A,C,F,M,a2,a5,a8,b0,b3,bad62,c,c1,c8,d3,h,h3,k0,n,plusaug23,plusaug24,u]
           ·rcases v with v|v
            ·rcases plusaug70 with plusaug70|plusaug70
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·rcases j6 with j6|j6
               ·linarith only[a7,b0,bad62,c,c0,c1,c3,d9,h,h3,j6,n,old62,plusaug24,plusboost63,r,v]
               ·linarith only[M,W,b1,bad62,d9,e7,h3,j6,old62,plusaug24,plusboost63]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·linarith only[F,plusaug24,plusaug41]
               ·linarith only[F,W,a2,a8,a9,b0,b8,bad62,c,c0,h3,n,p,plusaug23,plusaug24,plusaug41,plusboost63,q,t,u,v]
               ·linarith only[F,W,a8,a9,b0,b8,bad62,c,c0,d9,n,plusaug23,plusaug24,plusaug41,plusboost63,t,v]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[W,b2,bad62,c,c0,c3,d9,k0,n,old62,plusaug24,plusaug70,plusboost63,q,r,u,v,x]
              ·linarith only[F,W,a2,a8,b8,bad62,c,c0,d2,d9,k0,n,plusaug23,plusaug24,plusboost63,q,r1,t,v]
              ·linarith only[F,W,a8,a9,b8,bad62,c,c0,d2,d9,n,plusaug23,plusaug24,plusaug70,plusboost63,q,r1,t,u,v]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[E,F,G,U,a2,a8,a9,b0,b8,bad62,c,c0,c3,d9,h3,n,old62,plusaug24,plusboost63,r,u,v]
             ·linarith only[E,F,G,U,Xh,a2,a5,a8,b8,bad62,c,d2,d9,k0,n,plusaug23,plusaug24,plusboost63,q,r1,t,v]
             ·linarith only[E,F,G,U,Xh,a2,a5,a8,a9,b8,bad62,c,c0,d9,h3,n,plusaug23,plusaug24,plusboost63,q,t,u,v]
          ·rcases a2 with a2|a2
           ·linarith only[A,C,F,M,a2,a8,b0,b3,bad62,c,c0,c1,c8,d3,h,h3,k0,n,p,plusaug23,plusaug24,u]
           ·rcases v with v|v
            ·rcases plusaug70 with plusaug70|plusaug70
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·rcases j6 with j6|j6
               ·linarith only[C,F,a7,b0,b3,bad62,c,c0,c1,c3,d9,h,h3,j6,n,old62,plusaug24,plusboost63,q,r,u,v]
               ·linarith only[M,W,b1,bad62,d9,e7,h3,j6,old62,plusaug24,plusboost63]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·rcases j6 with j6|j6
               ·linarith only[a7,c1,c3,e5,j6,plusboost63]
               ·linarith only[F,W,a8,a9,b1,b8,bad62,c,c0,d9,j,j6,n,plusaug23,plusaug24,plusboost63,q,t,u,v]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[M,bad62,c3,d9,e7,k0,old62,plusaug24,plusaug70,plusboost63]
              ·linarith only[C,F,W,a2,a5,a8,b2,b3,b8,bad62,c,d2,d9,e7,k0,n,plusaug23,plusaug24,plusboost63,q,r1,v]
              ·linarith only[F,W,a8,a9,b2,b8,bad62,c,c0,d2,d9,n,plusaug23,plusaug24,plusaug70,plusboost63,q,r1,t,u,v]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[E,F,G,U,a2,a8,a9,b0,b8,bad62,c,c0,c3,d9,h3,n,old62,plusaug24,plusboost63,r,u,v]
             ·linarith only[E,F,G,U,Xh,a2,a5,a8,b8,bad62,c,d2,d9,k0,n,plusaug23,plusaug24,plusboost63,q,r1,t,v]
             ·linarith only[E,F,G,U,Xh,a2,a5,a8,a9,b8,bad62,c,c0,d9,h3,n,plusaug23,plusaug24,plusboost63,q,t,u,v]
        ·rcases c0 with c0|c0
         ·rcases k0 with k0|k0
          ·linarith only[C,F,M,a7,a8,b3,bad62,c,c0,c3,c8,d2,d3,d8,d9,h,k0,n,plusaug20,plusaug23,q,r,r1]
          ·rcases v with v|v
           ·rcases plusaug70 with plusaug70|plusaug70
            ·rcases a2 with a2|a2
             ·linarith only[A,C,F,M,a2,a5,a8,b0,b3,bad62,c,c1,c8,d3,h,h3,k0,n,plusaug23,plusaug24,u]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·rcases j6 with j6|j6
               ·linarith only[a7,b0,bad62,c,c0,c1,c3,d9,h,h3,j6,n,old62,plusaug24,plusboost63,r,v]
               ·linarith only[M,W,b1,bad62,d9,e7,h3,j6,old62,plusaug24,plusboost63]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·linarith only[F,plusaug24,plusaug41]
               ·linarith only[F,W,a2,a8,a9,b0,b8,bad62,c,c0,h3,n,p,plusaug23,plusaug24,plusaug41,plusboost63,q,t,u,v]
               ·linarith only[F,W,a8,a9,b0,b8,bad62,c,c0,d9,n,plusaug23,plusaug24,plusaug41,plusboost63,t,v]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[W,b2,bad62,c,c0,c3,d9,k0,n,old62,plusaug24,plusaug70,plusboost63,q,r,u,v,x]
             ·linarith only[F,W,a8,b8,bad62,c,c0,d2,d9,k0,n,plusaug23,plusaug24,plusaug70,plusboost63,q,r1,t,v]
             ·linarith only[F,W,a8,a9,b8,bad62,c,c0,d2,d9,n,plusaug23,plusaug24,plusaug70,plusboost63,q,r1,t,u,v]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[E,F,G,U,a8,a9,b0,b8,bad62,c,c0,c1,c3,h3,k0,n,old62,plusaug24,plusboost63,r,u,v]
            ·linarith only[F,M,a5,a8,a9,b0,b8,bad62,c,d2,d9,k0,plusaug23,plusaug24,plusboost63,q,r1,t,x]
            ·linarith only[E,F,G,U,a5,a8,a9,b0,b8,bad62,c,c0,h3,k0,n,plusaug23,plusaug24,plusboost63,q,t,u,v]
         ·rcases a2 with a2|a2
          ·rcases k0 with k0|k0
           ·linarith only[C,F,M,a2,a7,a8,b3,bad62,c,c0,c3,c8,d2,d3,d8,d9,h,k0,n,plusaug20,plusaug23,q,r1]
           ·linarith only[A,C,F,M,a2,a8,b0,b3,bad62,c,c0,c1,c8,d3,h,h3,k0,n,p,plusaug23,plusaug24,u]
          ·rcases k0 with k0|k0
           ·linarith only[a2,a7,b2,c3,d8,k0,plusaug20,r]
           ·rcases v with v|v
            ·rcases plusaug70 with plusaug70|plusaug70
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·rcases j6 with j6|j6
               ·linarith only[C,F,a7,b0,b3,bad62,c,c0,c1,c3,d9,h,h3,j6,n,old62,plusaug24,plusboost63,q,r,u,v]
               ·linarith only[M,W,b1,bad62,d9,e7,h3,j6,old62,plusaug24,plusboost63]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·rcases j6 with j6|j6
               ·linarith only[a7,c1,c3,e5,j6,plusboost63]
               ·linarith only[F,W,a8,a9,b1,b8,bad62,c,c0,d9,j,j6,n,plusaug23,plusaug24,plusboost63,q,t,u,v]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[M,bad62,c3,d9,e7,k0,old62,plusaug24,plusaug70,plusboost63]
              ·linarith only[C,F,W,Xh,a2,a5,a7,a8,b2,b3,b8,bad62,c,c3,d2,d8,d9,n,plusaug23,plusaug24,plusboost63,q,r1,u,v]
              ·linarith only[F,W,a8,a9,b2,b8,bad62,c,c0,d2,d9,n,plusaug23,plusaug24,plusaug70,plusboost63,q,r1,t,u,v]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[E,F,G,U,a2,a8,a9,b0,b8,bad62,c,c0,c3,d9,h3,n,old62,plusaug24,plusboost63,r,u,v]
             ·linarith only[E,F,G,U,Xh,a2,a5,a8,b8,bad62,c,d2,d9,k0,n,plusaug23,plusaug24,plusboost63,q,r1,t,v]
             ·linarith only[E,F,G,U,Xh,a2,a5,a8,a9,b8,bad62,c,c0,d9,h3,n,plusaug23,plusaug24,plusboost63,q,t,u,v]
      ·rcases c with c|c|c
       ·linarith only[C,M,b0,b3,bad62,c,c1,d2,d9,h,h3,n,plusaug23,plusaug24,r,r1,t,u]
       ·linarith only[A,C,I,M,a1,b0,b3,bad62,c,c1,d2,d9,h,h3,n,plusaug23,plusaug24,r,r1,u]
       ·rcases k0 with k0|k0
        ·linarith only[C,F,M,a5,a8,b0,b3,bad62,c,d2,d3,d9,h,k0,n,plusaug20,plusaug23,r,r1,u]
        ·rcases c0 with c0|c0
         ·rcases v with v|v
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·rcases j6 with j6|j6
            ·linarith only[a7,b0,bad62,c,c0,c1,c3,d9,h,h3,j6,n,old62,plusaug24,plusboost63,r,v]
            ·linarith only[M,W,b1,bad62,d9,e7,h3,j6,old62,plusaug24,plusboost63]
           ·linarith only[A,C,F,I,M,a5,a8,b0,b3,b8,bad62,c,c0,d2,h3,k0,n,p,plusaug23,plusaug24,plusboost63,r1,u]
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[F,plusaug24,plusaug41]
            ·linarith only[A,C,F,I,W,a8,b0,b3,b8,bad62,c,c0,c3,d2,h3,n,old62,p,plusaug23,plusaug24,plusaug41,plusboost63,r1,u,v]
            ·linarith only[F,W,a8,a9,b0,b8,bad62,c,c0,d9,n,plusaug23,plusaug24,plusaug41,plusboost63,t,v]
          ·rcases plusaug70 with plusaug70|plusaug70
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[A,E,G,I,U,b0,bad62,c,c0,c1,c3,d2,d9,h,h3,n,old62,plusaug24,plusboost63,r,r1,u,v]
            ·linarith only[A,C,F,I,M,a5,a8,b0,b3,b8,bad62,c,c0,d2,h3,k0,n,p,plusaug23,plusaug24,plusboost63,r1,u]
            ·linarith only[A,E,F,G,I,U,a8,a9,b0,b8,bad62,c,c0,h3,n,p,plusaug23,plusaug70,plusboost63,t,u,v]
           ·linarith only[E,G,U,b0,bad62,c,c0,d2,d9,h3,n,p,plusaug23,plusaug24,plusaug70,q,r,r1,score62,u,v]
         ·rcases v with v|v
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[A,C,I,M,a8,b0,b3,b8,bad62,c,c0,c2,c3,h3,k0,n,old62,plusadv12,plusaug24,plusboost63,r,u]
            ·linarith only[C,F,M,a5,a8,b0,b3,b8,bad62,c,d2,d9,k0,n,plusadv12,plusaug24,plusboost63,r1,t,u]
            ·linarith only[W,a8,b0,b8,bad62,c,c0,c2,d9,h3,n,p,plusadv12,plusaug24,plusboost63,t,v]
            ·linarith only[F,M,bad62,c1,c3,d9,e7,h,old62,plusadv12,plusaug24,plusboost63]
           ·linarith only[C,F,M,a5,a8,b0,b3,b8,bad62,c,c0,d2,d9,h3,k0,n,p,plusaug23,plusaug24,plusboost63,r1,u]
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[F,plusaug24,plusaug41]
            ·linarith only[C,F,W,a8,b0,b3,b8,bad62,c,c0,c3,d2,d9,n,old62,p,plusaug23,plusaug24,plusaug41,plusboost63,q,r1,u,v]
            ·linarith only[C,F,M,W,Xh,a8,b0,b2,b3,b8,bad62,c,c0,d9,n,plusaug20,plusaug23,plusaug41,plusboost63,v]
          ·rcases plusaug70 with plusaug70|plusaug70
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[A,E,F,G,I,U,b0,bad62,c,c0,c1,c3,d2,d9,h,h3,n,old62,plusaug24,plusboost63,r,r1,u,v]
            ·linarith only[C,F,M,a8,b0,b3,b8,bad62,c,c0,d2,h3,k0,n,p,plusaug23,plusaug24,plusaug70,plusboost63,r1,u]
            ·linarith only[A,E,F,G,I,U,a8,b0,b8,bad62,c,c0,d9,n,p,plusaug23,plusaug70,plusboost63,t,u,v]
           ·linarith only[E,G,U,a5,bad62,c,d2,d9,n,p,plusaug23,plusaug24,plusaug70,q,r,r1,score62,v]
   ·rcases d8 with d8|d8
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases c7 with c7|c7
      ·linarith only[A,I,M,b2,bad62,c1,c3,c7,d9,e7,h,old62,plusaug24]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases c with c|c|c
        ·linarith only[C,E,G,L,M,Xh,a9,b0,bad62,c,c7,d9,n,p,plusaug24,plusaug31,t]
        ·linarith only[L,M,a1,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
        ·rcases a2 with a2|a2
         ·linarith only[L,M,a2,a5,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
         ·linarith only[A,C,E,F,G,I,M,a2,a5,a8,a9,b0,b8,bad62,c,c1,c7,d9,n,p,plusaug24,r,score62]
       ·rcases k0 with k0|k0
        ·linarith only[C,E,F,G,M,a7,a8,bad62,c3,c7,c8,d3,d8,d9,h,k0,old62,plusaug24,plusaug31]
        ·rcases r1 with r1|r1
         ·rcases c with c|c|c
          ·linarith only[C,E,G,L,Xh,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r1,x]
          ·linarith only[Xh,a1,a8,a9,b0,bad62,c,c6,c7,d3,d4,d9,e2,h,k0,old62,p,plusaug24,r1]
          ·linarith only[C,E,G,a5,a8,b8,bad62,c,c6,c7,d4,d9,k0,n,old62,p,plusaug24,plusaug31,r1,score62,t,x]
         ·rcases c with c|c|c
          ·linarith only[C,E,G,L,M,Xh,a7,a8,b0,bad62,c,c8,d2,d3,d4,d8,d9,n,plusaug24,plusaug31,q,r1]
          ·linarith only[C,E,G,M,a1,a7,a8,b0,bad62,c,c8,d2,d3,d4,d8,d9,n,plusaug24,plusaug31,r1,t]
          ·linarith only[C,E,G,M,a5,a7,a8,b0,b8,bad62,c,c8,d2,d3,d4,d8,d9,n,plusaug24,plusaug31,r1]
     ·rcases u with u|u|u
      ·linarith only[F,plusaug24,u]
      ·rcases c with c|c|c
       ·linarith only[C,E,F,G,M,a7,a8,a9,bad62,c,c3,d3,d8,d9,h,n,plusaug23,plusaug24,q,u,x]
       ·rcases k0 with k0|k0
        ·linarith only[C,E,F,G,a7,a8,a9,c3,d3,d8,h,k0,plusaug24,u]
        ·linarith only[A,C,E,F,G,M,a1,a8,b0,bad62,c,c1,c8,d3,h,h3,k0,n,plusaug23,plusaug24,u]
       ·rcases k0 with k0|k0
        ·linarith only[C,E,F,G,a7,a8,a9,c3,d3,d8,h,k0,plusaug24,u]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[C,E,F,G,M,a5,a8,a9,b0,b8,bad62,c,c1,h3,k0,n,plusaug24,plusboost63,r,u]
         ·linarith only[F,M,a5,a8,b8,bad62,c,d9,k0,p,plusaug23,plusaug24,plusboost63,t,x]
         ·linarith only[C,E,F,G,M,a5,a8,a9,b0,b8,bad62,c,c1,h3,k0,n,plusaug23,plusaug24,plusboost63,u]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,M,a7,b0,b2,bad62,c,c1,c3,d8,d9,h,n,plusaug23,plusaug24,u]
       ·rcases k0 with k0|k0
        ·linarith only[a7,c3,c4,d8,h,k0,plusaug20,plusaug8,t,u]
        ·linarith only[A,C,E,F,G,I,M,a1,a8,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
       ·rcases k0 with k0|k0
        ·linarith only[a7,c3,c4,d8,h,k0,plusaug20,plusaug8,t,u]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[A,C,E,G,I,M,a5,b0,bad62,c,c1,c3,d9,e7,h,k0,n,old62,plusaug24,plusboost63,r,u]
         ·linarith only[F,M,a5,a8,b8,bad62,c,d9,k0,p,plusaug23,plusaug24,plusboost63,t,x]
         ·linarith only[A,C,E,F,G,I,M,a5,a8,b0,b2,b8,bad62,c,c1,d9,k0,n,plusaug23,plusaug24,plusboost63,u]
    ·rcases r1 with r1|r1
     ·rcases j6 with j6|j6
      ·rcases c0 with c0|c0
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases c with c|c|c
          ·linarith only[A,F,I,M,a8,bad62,c,c1,c6,d3,d9,h,p,plusaug24,plusaug70,r1,t,x]
          ·linarith only[A,F,I,a1,a8,a9,b0,bad62,c,c1,c3,c6,d3,d9,h,old62,plusaug24,plusaug70,r1,t,x]
          ·linarith only[A,F,I,a8,a9,b0,bad62,c,c0,c1,c3,c6,d3,d9,h,old62,plusaug24,plusaug70,r,r1,t,x]
         ·linarith only[L,a7,a8,b2,c3,d3,d4,e5,h,j6,plusaug70]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[A,F,I,M,a8,bad62,c1,c3,c6,d3,d9,e7,h,old62,plusaug24,plusboost63,r1]
         ·rcases plusaug70 with plusaug70|plusaug70
          ·linarith only[F,a8,d3,plusaug20,plusaug70,plusboost63]
          ·linarith only[a7,b2,c3,d8,e5,j6,plusaug24,plusaug70]
         ·linarith only[a7,c1,c3,e5,j6,plusboost63]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases c with c|c|c
          ·linarith only[A,F,I,M,a8,bad62,c,c1,c6,d3,d9,h,p,plusaug24,plusaug70,r1,t,x]
          ·linarith only[A,F,I,a1,a8,a9,b0,bad62,c,c1,c3,c6,d3,d9,h,old62,plusaug24,plusaug70,r1,t,x]
          ·linarith only[A,F,I,a8,a9,b0,bad62,c,c0,c1,c3,c6,d3,d9,h,old62,plusaug24,plusaug70,r,r1,t,x]
         ·linarith only[L,a7,a8,b2,c3,d3,d4,e5,h,j6,plusaug70]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[A,F,I,M,a8,bad62,c1,c3,c6,d3,d9,e7,h,old62,plusaug24,plusboost63,r1]
         ·rcases plusaug70 with plusaug70|plusaug70
          ·linarith only[F,a8,d3,plusaug20,plusaug70,plusboost63]
          ·linarith only[a7,b2,c3,d8,e5,j6,plusaug24,plusaug70]
         ·linarith only[a7,c1,c3,e5,j6,plusboost63]
      ·rcases c0 with c0|c0
       ·rcases p9 with p9|p9
        ·rcases c7 with c7|c7
         ·rcases k0 with k0|k0
          ·linarith only[W,d8,j6,k0]
          ·rcases c with c|c|c
           ·linarith only[A,I,Xh,b2,bad62,c,c6,c7,d9,e2,h,k0,p9,plusaug23,r1,x]
           ·linarith only[A,I,Xh,a1,b2,bad62,c,c1,c6,c7,d9,e2,h,k0,plusaug23,r1,x]
           ·linarith only[A,C,E,F,G,I,a8,a9,b2,b8,bad62,c,c0,c6,c7,d9,e7,k0,n,plusaug23,r,r1,x]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases c with c|c|c
           ·linarith only[Xh,bad62,c,c6,c7,d9,e2,h,p,p9,plusaug24,r1,t,x]
           ·linarith only[a1,a8,bad62,c,c6,c7,d3,d4,d9,e2,h,old62,p,plusaug24,r1,t,x]
           ·linarith only[C,E,G,a5,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r,r1,t,x]
          ·rcases k0 with k0|k0
           ·linarith only[W,d8,j6,k0]
           ·rcases c with c|c|c
            ·linarith only[C,E,G,a9,b0,bad62,c,c6,c7,d9,k0,n,p,plusaug23,plusaug24,r1,t,x]
            ·linarith only[A,C,E,G,I,W,a1,a9,b0,b1,bad62,c,c6,c7,h3,j,j6,k0,n,p,plusaug23,plusaug24,r1,t]
            ·linarith only[C,E,F,G,a5,a8,a9,b0,b8,bad62,c,c6,c7,d9,k0,n,p,plusaug23,plusaug24,r,r1]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases c with c|c|c
          ·linarith only[A,C,E,G,I,L,M,b2,bad62,c,d9,e2,h,n,p,p9,plusaug24,x]
          ·linarith only[A,C,E,G,I,L,M,a1,b2,bad62,c,d9,e2,h,n,p,p9,plusaug24,x]
          ·linarith only[A,C,E,G,I,M,a5,a7,b2,bad62,c,c3,d8,d9,e2,h,n,p,p9,plusaug24,score62,x]
         ·linarith only[A,I,a7,b2,bad62,c3,c6,d8,d9,e7,old62,p9,plusaug23,plusaug24,r1]
       ·rcases p9 with p9|p9
        ·rcases c7 with c7|c7
         ·rcases k0 with k0|k0
          ·linarith only[W,d8,j6,k0]
          ·rcases c with c|c|c
           ·linarith only[A,I,Xh,b2,bad62,c,c6,c7,d9,e2,h,k0,p9,plusaug23,r1,x]
           ·linarith only[A,I,Xh,a1,b2,bad62,c,c1,c6,c7,d9,e2,h,k0,plusaug23,r1,x]
           ·linarith only[A,C,E,F,G,I,a8,b2,b8,bad62,c,c0,c6,c7,d9,e7,k0,n,plusaug23,r,r1,x]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases c with c|c|c
           ·linarith only[Xh,bad62,c,c6,c7,d9,e2,h,p,p9,plusaug24,r1,t,x]
           ·linarith only[a1,a8,bad62,c,c6,c7,d3,d4,d9,e2,h,old62,p,plusaug24,r1,t,x]
           ·linarith only[C,E,G,a5,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r,r1,t,x]
          ·rcases k0 with k0|k0
           ·linarith only[W,d8,j6,k0]
           ·rcases c with c|c|c
            ·linarith only[C,E,G,a9,b0,bad62,c,c6,c7,d9,k0,n,p,plusaug23,plusaug24,r1,t,x]
            ·linarith only[A,C,E,G,I,W,a1,a9,b0,b1,bad62,c,c6,c7,h3,j,j6,k0,n,p,plusaug23,plusaug24,r1,t]
            ·linarith only[C,E,F,G,a5,a8,a9,b0,b8,bad62,c,c6,c7,d9,k0,n,p,plusaug23,plusaug24,r,r1]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases c with c|c|c
          ·linarith only[A,C,E,G,I,L,M,b2,bad62,c,d9,e2,h,n,p,p9,plusaug24,x]
          ·linarith only[A,C,E,G,I,L,M,a1,b2,bad62,c,d9,e2,h,n,p,p9,plusaug24,x]
          ·linarith only[A,C,E,G,I,M,a5,a7,b2,bad62,c,c3,d8,d9,e2,h,n,p,p9,plusaug24,score62,x]
         ·linarith only[A,I,a7,b2,bad62,c3,c6,d8,d9,e7,old62,p9,plusaug23,plusaug24,r1]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases c0 with c0|c0
       ·rcases k0 with k0|k0
        ·linarith only[F,M,a8,bad62,c3,d3,d9,e7,h,k0,old62,plusaug24]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases c with c|c|c
          ·linarith only[C,E,G,L,M,Xh,a9,b0,bad62,c,d2,d9,n,p,plusaug24,plusaug31,r1,t]
          ·linarith only[L,M,a1,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
          ·linarith only[A,C,E,F,G,I,L,M,a8,a9,b0,b8,bad62,c,c0,h3,n,p,plusaug24,plusaug31,r]
         ·rcases c with c|c|c
          ·linarith only[C,E,G,L,M,a8,b0,bad62,c,c8,d2,d3,d4,d9,h,j,n,plusaug24,plusaug31,r1]
          ·rcases plusaug70 with plusaug70|plusaug70
           ·linarith only[F,M,a1,a8,a9,b0,bad62,c,d3,d9,k0,plusaug24,plusaug31,plusaug70,t]
           ·linarith only[C,E,G,L,M,Xh,a1,bad62,c,d2,d9,e2,h,n,plusaug24,plusaug70,q,r1]
          ·linarith only[C,E,F,G,L,M,a5,a8,b0,bad62,c,c8,d2,d3,d9,n,plusaug24,plusaug31,r,r1,t]
       ·rcases k0 with k0|k0
        ·linarith only[F,M,a8,bad62,c3,d3,d9,e7,h,k0,old62,plusaug24]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases c with c|c|c
          ·linarith only[C,E,G,L,M,Xh,a9,b0,bad62,c,d2,d9,n,p,plusaug24,plusaug31,r1,t]
          ·linarith only[L,M,a1,a9,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
          ·linarith only[A,C,E,F,G,I,L,M,a8,a9,b0,b8,bad62,c,c0,d9,n,p,plusaug24,plusaug31,r]
         ·rcases c with c|c|c
          ·linarith only[C,E,G,L,M,a8,b0,bad62,c,c8,d2,d3,d4,d9,h,j,n,plusaug24,plusaug31,r1]
          ·rcases plusaug70 with plusaug70|plusaug70
           ·linarith only[F,M,a1,a8,a9,b0,bad62,c,d3,d9,k0,plusaug24,plusaug31,plusaug70,t]
           ·linarith only[C,E,G,L,M,Xh,a1,bad62,c,d2,d9,e2,h,n,plusaug24,plusaug70,q,r1]
          ·linarith only[C,E,F,G,L,M,a5,a8,b0,bad62,c,c8,d2,d3,d9,n,plusaug24,plusaug31,r,r1,t]
      ·rcases p9 with p9|p9
       ·rcases a2 with a2|a2
        ·rcases c0 with c0|c0
         ·rcases u with u|u|u
          ·linarith only[F,plusaug24,u]
          ·rcases c with c|c|c
           ·linarith only[C,E,F,G,M,a8,b0,bad62,c,c1,c8,d2,d3,h,h3,n,plusaug23,plusaug24,r1]
           ·rcases k0 with k0|k0
            ·linarith only[C,E,F,G,M,a1,a8,bad62,c,d2,d3,d9,e7,h,k0,n,plusaug20,plusaug23,q,r1]
            ·linarith only[A,C,E,F,G,M,a1,a8,b0,bad62,c,c1,c8,d3,h,h3,k0,n,plusaug23,plusaug24,u]
           ·rcases k0 with k0|k0
            ·linarith only[C,E,F,G,M,a2,a7,a8,bad62,c,c0,c3,c8,d2,d3,d8,d9,h,k0,n,plusaug20,plusaug23,q,r1]
            ·linarith only[A,C,E,F,G,M,a2,a5,a8,b0,bad62,c,c1,c8,d3,h,h3,k0,n,plusaug23,plusaug24,u]
          ·rcases c with c|c|c
           ·linarith only[C,E,F,G,M,a8,b0,bad62,c,c1,d2,d3,h,h3,n,plusaug23,plusaug24,r1,u]
           ·rcases k0 with k0|k0
            ·linarith only[C,E,F,G,M,a1,a8,b0,bad62,c,d2,d3,d9,h,k0,n,plusaug20,plusaug23,r1,u]
            ·linarith only[A,C,E,F,G,I,M,a1,a8,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
           ·rcases k0 with k0|k0
            ·linarith only[C,E,F,G,M,a2,a7,a8,b0,bad62,c,c0,c3,d2,d3,d8,h,h3,k0,n,p,plusaug20,plusaug23,r1,u]
            ·linarith only[A,I,M,a2,b0,bad62,c,c0,h,h3,k0,p,plusaug23,plusaug24,t,u]
         ·rcases u with u|u|u
          ·linarith only[F,plusaug24,u]
          ·rcases c with c|c|c
           ·linarith only[C,E,F,G,M,a8,b0,bad62,c,c1,c8,d2,d3,h,h3,n,plusaug23,plusaug24,r1]
           ·rcases k0 with k0|k0
            ·linarith only[C,E,F,G,M,a1,a8,bad62,c,d2,d3,d9,e7,h,k0,n,plusaug20,plusaug23,q,r1]
            ·linarith only[A,C,E,F,G,M,a1,a8,b0,bad62,c,c1,c8,d3,h,h3,k0,n,plusaug23,plusaug24,u]
           ·rcases k0 with k0|k0
            ·linarith only[C,E,F,G,M,a2,a7,a8,bad62,c,c0,c3,d2,d3,d8,d9,h,k0,n,plusaug20,plusaug23,q,r1]
            ·linarith only[A,C,E,F,G,M,a2,a8,b0,bad62,c,c0,c1,c8,d3,h,h3,k0,n,p,plusaug23,plusaug24,u]
          ·rcases c with c|c|c
           ·linarith only[C,E,F,G,M,a8,b0,bad62,c,c1,d2,d3,h,h3,n,plusaug23,plusaug24,r1,u]
           ·rcases k0 with k0|k0
            ·linarith only[C,E,F,G,M,a1,a8,b0,bad62,c,d2,d3,d9,h,k0,n,plusaug20,plusaug23,r1,u]
            ·linarith only[A,C,E,F,G,I,M,a1,a8,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug23,plusaug24,u]
           ·rcases k0 with k0|k0
            ·linarith only[C,E,F,G,M,a2,a7,a8,b0,bad62,c,c0,c3,d2,d3,d8,d9,h,k0,n,p,plusaug20,plusaug23,r1,u]
            ·linarith only[A,C,E,F,G,I,M,a2,b0,bad62,c,c0,c1,h,h3,k0,n,p,plusaug23,plusaug24,t,u]
        ·rcases c with c|c|c
         ·linarith only[C,E,F,G,M,a2,a8,a9,b0,b8,bad62,c,d2,d9,n,plusaug23,plusaug24,q,r,r1,x]
         ·linarith only[A,C,E,F,G,I,M,a1,a2,a8,a9,b0,b8,bad62,c,c1,d2,d9,n,plusaug23,plusaug24,r,r1]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[A,C,E,G,I,M,a2,a5,a9,b0,bad62,c,c1,c3,d9,e7,n,old62,plusaug24,plusboost63,r]
          ·linarith only[C,E,F,G,M,a2,a5,a7,a8,b2,b8,bad62,c,c3,d2,d8,d9,e7,n,p9,plusaug23,plusboost63,q,r1]
          ·linarith only[A,C,E,F,G,I,M,a2,a5,a8,a9,b0,b8,bad62,c,c1,d2,d9,n,plusaug23,plusaug24,plusboost63,r1]
       ·linarith only[M,a7,b2,bad62,c3,d8,d9,e7,old62,p9,plusaug23,plusaug24]
  ·rcases C with C|C
   ·rcases r1 with r1|r1
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases c7 with c7|c7
      ·linarith only[A,I,M,b2,bad62,c1,c3,c7,d9,e7,h,old62,plusaug24]
      ·linarith only[C,a8,a9,b3,bad62,c3,c6,c7,d3,d4,d9,e2,h,n,old62,p,plusaug24,r1,score62,t,x]
     ·rcases d8 with d8|d8
      ·rcases u with u|u|u
       ·linarith only[F,plusaug24,u]
       ·rcases a2 with a2|a2
        ·rcases c with c|c|c
         ·linarith only[C,F,a2,a7,a8,a9,b3,bad62,c,c3,c6,d3,d8,d9,h,n,p,plusaug23,plusaug24,r1,u,x]
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[F,a1,a8,a9,bad62,c,c3,c6,d3,d9,e2,h,old62,plusaug24,plusone62,r1,t,u,x]
          ·linarith only[A,C,F,Xh,a1,a2,a7,a8,b3,bad62,c,c3,c6,c8,d3,d8,h,h3,n,plusaug23,plusone62,q,r1,u,x]
          ·linarith only[C,a1,a2,a7,a9,b3,bad62,c,c1,c3,c6,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,u,x]
          ·linarith only[A,C,Xh,a1,a2,a9,b0,b3,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,q,r1,u]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[C,M,a1,a2,a7,a9,b3,bad62,c,c3,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,x]
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[F,a2,a5,a8,a9,bad62,c,c3,c6,d3,d9,e2,h,old62,plusaug24,plusone62,r1,t,u,x]
          ·linarith only[A,C,F,a2,a5,a8,b3,bad62,c,c6,c8,d3,h,h3,n,plusaug23,plusaug24,plusone62,q,r1,u,x]
          ·linarith only[C,a2,a5,a7,a9,b3,bad62,c,c1,c3,c6,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,u,x]
          ·linarith only[A,C,Xh,a2,a5,a9,b0,b3,bad62,c,c1,c6,h3,n,plusaug23,plusaug24,plusone62,q,r1,u]
          ·linarith only[e2,h,plusaug20,plusone62]
          ·linarith only[C,a2,a5,a7,a9,b3,bad62,c,c3,c6,d8,d9,e2,n,p,plusaug23,plusaug24,plusone62,r1,u,x]
        ·rcases k0 with k0|k0
         ·rcases v with v|v
          ·linarith only[W,Xh,a2,a7,b2,bad62,c3,d8,d9,k0,old62,plusaug20,plusaug23,r,score62,v,x]
          ·linarith only[E,F,G,U,Xh,a2,a7,a8,a9,b8,bad62,c3,c4,d8,d9,k0,old62,plusaug20,plusaug23,r,score62,u,v]
         ·rcases c with c|c|c
          ·linarith only[M,Xh,a9,bad62,c,d9,h,k0,plusaug23,plusaug24,q,t,u]
          ·linarith only[F,Xh,a1,a2,a8,a9,b8,bad62,c,c6,d9,k0,p,plusaug23,plusaug24,q,r1,t,u]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[F,Xh,a2,a8,a9,b8,bad62,c3,c6,d9,k0,old62,plusaug24,plusboost63,r1,score62,u,x]
           ·linarith only[F,M,a5,a8,b8,bad62,c,d9,k0,p,plusaug23,plusaug24,plusboost63,t,x]
           ·rcases v with v|v
            ·linarith only[F,W,a2,a5,a8,a9,b2,b8,bad62,c,c6,d9,n,plusaug23,plusaug24,plusboost63,q,r1,t,u,v,x]
            ·linarith only[E,F,G,U,a2,a5,a8,a9,b8,bad62,c,c6,d9,n,plusaug23,plusaug24,plusboost63,q,r1,t,u,v,x]
       ·rcases a2 with a2|a2
        ·rcases c with c|c|c
         ·linarith only[A,C,I,M,a2,a7,b3,bad62,c,c1,c3,c6,d8,d9,h,n,p,plusaug23,plusaug24,r1,u,x]
         ·linarith only[A,C,I,a1,a2,a7,b0,b3,bad62,c,c1,c3,c6,d8,d9,h,n,plusaug23,plusaug24,r1,u]
         ·linarith only[A,C,I,a2,a5,a7,b0,b3,bad62,c,c1,c3,c6,d8,d9,h,n,plusaug23,plusaug24,r1,u]
        ·rcases c with c|c|c
         ·linarith only[C,M,a7,b3,bad62,c,c3,d8,d9,n,p,plusaug23,plusaug24,plusaug8,r,u,x]
         ·linarith only[C,a1,a2,b3,bad62,c,c6,d9,n,p,plusaug23,plusaug8,r,r1,u,x]
         ·rcases k0 with k0|k0
          ·linarith only[C,a7,b3,c3,d8,k0,plusaug20,plusaug8,r,u]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[a2,bad62,c3,c6,d9,e7,old62,plusaug24,plusaug8,plusboost63,r,r1]
           ·linarith only[F,M,a5,a8,b8,bad62,c,d9,k0,p,plusaug23,plusaug24,plusboost63,t,x]
           ·rcases v with v|v
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[A,C,I,W,a2,a5,a8,b3,b8,bad62,c,c2,c6,h3,n,p,plusadv12,plusaug23,plusaug24,plusboost63,r1,u,v,x]
             ·linarith only[C,F,W,a2,a5,a8,b2,b3,b8,bad62,c,d9,k0,n,p,plusadv12,plusaug23,plusaug24,v,x]
             ·rcases c7 with c7|c7
              ·linarith only[A,C,I,W,Xh,a5,a8,b3,b8,bad62,c,c2,c6,c7,d9,e7,n,plusadv12,plusaug20,plusaug23,r1,score62,v,x]
              ·rcases plusaug70 with plusaug70|plusaug70
               ·linarith only[F,a5,a8,b0,b8,bad62,c,c6,c7,d9,h3,p,plusaug20,plusaug23,plusaug70,plusboost63,r1,score62,t,u]
               ·linarith only[C,W,a5,a8,b3,b8,bad62,c,c2,c3,c6,c7,d9,n,old62,p,plusadv12,plusaug23,plusaug24,plusaug70,plusboost63,r1,v,x]
             ·linarith only[F,a0,plusadv12,plusboost63]
            ·rcases c7 with c7|c7
             ·linarith only[E,F,G,U,Xh,a5,a8,b8,bad62,c,c6,c7,d9,n,plusaug20,plusaug23,plusaug8,plusboost63,r1,v,x]
             ·linarith only[C,E,F,G,U,a5,a8,b0,b3,b8,bad62,c,c3,c6,c7,d9,h3,n,old62,p,plusaug23,plusaug24,plusboost63,r1,u,v]
      ·rcases c7 with c7|c7
       ·rcases u with u|u|u
        ·linarith only[F,plusaug24,u]
        ·linarith only[a9,c7,e2,e7,u]
        ·rcases c with c|c|c
         ·linarith only[C,M,b3,bad62,c,c7,d9,e2,h,n,plusaug23,plusaug24,plusaug8,r,u,x]
         ·rcases a2 with a2|a2
          ·linarith only[A,C,I,M,a1,a2,b3,bad62,c,c1,c7,d9,e2,e7,h,n,plusaug23,u,x]
          ·linarith only[M,Xh,a1,a2,bad62,c,c6,c7,d9,plusaug20,plusaug23,plusaug8,r,r1,x]
         ·rcases a2 with a2|a2
          ·linarith only[A,C,I,M,a2,a5,b3,bad62,c,c1,c7,d9,e2,e7,h,n,plusaug23,u,x]
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·linarith only[A,C,I,a2,a5,a7,a8,b3,b8,bad62,c,c2,c3,c6,c7,d8,d9,e7,n,plusadv12,plusaug23,plusaug24,r1,u,x]
           ·linarith only[F,M,a2,a5,a7,a8,b2,b8,bad62,c,c3,c7,d8,d9,plusadv12,plusaug23,plusaug24,plusaug8,t,x]
           ·linarith only[A,I,a5,a7,a8,b8,bad62,c,c2,c3,c6,c7,d8,d9,e7,old62,plusadv12,plusaug23,plusaug24,r1,t,x]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[a2,bad62,c3,c6,d9,e7,old62,plusaug24,plusaug8,plusboost63,r,r1]
            ·linarith only[F,a0,a2,a7,a8,b2,b8,c3,d8,plusadv12,plusaug24,plusboost63]
            ·linarith only[F,a0,plusadv12,plusboost63]
       ·rcases c with c|c|c
        ·rcases a2 with a2|a2
         ·linarith only[C,F,a2,a8,a9,b3,bad62,c,c6,c7,d3,d9,e2,h,n,p,plusaug23,plusaug24,r1,x]
         ·linarith only[a2,a7,b2,bad62,c,c3,c6,c7,d8,d9,h,p,plusaug23,plusaug24,r,r1,t,x]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases k0 with k0|k0
          ·linarith only[F,a8,d3,h,k0,plusaug20,plusaug70]
          ·linarith only[A,Xh,a1,b0,bad62,c,c1,c6,c7,d9,h3,k0,p,plusaug23,plusaug24,r1]
         ·linarith only[a1,a7,b2,bad62,c,c3,c6,c7,d8,d9,h,p,plusaug23,plusaug24,plusaug70,r1,t,x]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[F,a8,bad62,c3,c6,c7,d3,d9,h,old62,p,plusaug24,plusboost63,r1]
          ·linarith only[F,a8,d3,plusaug20,plusaug70,plusboost63]
          ·linarith only[A,F,Xh,a5,a8,b0,b8,bad62,c,c6,c7,d9,p,plusaug20,plusaug23,plusaug70,plusboost63,r1,t]
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[a5,a7,a8,b2,b8,bad62,c,c2,c3,c6,c7,d8,d9,p,plusadv12,plusaug23,plusaug24,plusaug70,r1,t,x]
          ·linarith only[F,a5,a7,a8,b2,b8,bad62,c,c3,c6,c7,d8,d9,p,plusadv12,plusaug23,plusaug24,plusaug70,r1,t,x]
          ·linarith only[a5,a7,a8,b8,bad62,c,c2,c3,c6,c7,d8,d9,old62,p,plusadv12,plusaug23,plusaug24,plusaug70,r1,t,x]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[M,bad62,c3,c6,c7,d9,e2,h,old62,plusaug24,plusaug70,plusboost63,r1]
           ·linarith only[F,a0,a7,b2,c3,d8,plusadv12,plusaug24,plusaug70,plusboost63]
           ·linarith only[F,a0,plusadv12,plusboost63]
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases j6 with j6|j6
      ·rcases plusaug70 with plusaug70|plusaug70
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases a2 with a2|a2
         ·rcases c with c|c|c
          ·linarith only[A,C,M,Xh,a2,a9,b0,b3,bad62,c,d9,n,p,plusaug24,plusaug31,plusaug70,t]
          ·linarith only[A,C,M,a1,a2,a7,a8,a9,b0,b3,bad62,c,c1,d3,d4,e5,h,h3,j6,n,plusaug24,plusaug31,t]
          ·linarith only[A,C,M,a2,a5,a7,a8,a9,b0,b3,bad62,c,c1,d3,d4,e5,h,h3,j6,n,plusaug24,plusaug31,t]
         ·rcases c with c|c|c
          ·linarith only[A,M,a2,b0,bad62,c,d9,h,plusaug24,plusaug31,plusaug70,r,t]
          ·linarith only[A,M,a1,a2,b0,bad62,c,d9,h,plusaug24,plusaug31,r,t]
          ·rcases c0 with c0|c0
           ·rcases c7 with c7|c7
            ·linarith only[A,F,I,M,Xh,a8,a9,b0,b8,bad62,c,c0,c1,c3,c7,d9,e7,old62,plusaug24,r]
            ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
             ·linarith only[F,a7,c1,d4,e5,h,j6,plusaug41]
             ·linarith only[A,M,a2,a7,a9,b0,bad62,c,c0,c3,e5,h,h3,j6,p,plusaug24,plusaug41,r,score62,t]
             ·linarith only[A,M,Xh,a7,a9,b0,bad62,c,c0,c3,c7,e5,h,h3,h9,j6,plusaug24,plusaug41,r,t]
           ·rcases c7 with c7|c7
            ·linarith only[A,I,M,b2,bad62,c1,c3,c7,d9,e7,h,old62,plusaug24]
            ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
             ·linarith only[F,a7,c1,d4,e5,h,j6,plusaug41]
             ·linarith only[F,a2,a7,a8,b8,c0,c3,d4,e5,j6,p,plusaug41,plusaug70,r]
             ·linarith only[F,M,Xh,a7,b0,bad62,c,c0,c3,c7,d9,e5,h,h9,j6,plusaug24,plusaug41,r,t]
        ·linarith only[F,a8,d3,plusaug20,plusaug31,plusaug70]
       ·linarith only[C,M,a7,b2,b3,bad62,c3,c8,d2,d9,e2,e5,h,j6,n,p,plusaug24,plusaug70,q,r,r1,score62]
      ·rcases c7 with c7|c7
       ·linarith only[A,I,M,W,b1,b2,bad62,c7,d9,e7,j6,old62,plusaug24]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases c with c|c|c
         ·linarith only[M,Xh,bad62,c,d9,p,plusaug24,plusaug31,x]
         ·linarith only[A,L,M,a1,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
         ·rcases a2 with a2|a2
          ·linarith only[A,L,M,a2,a5,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
          ·rcases v with v|v
           ·rcases c0 with c0|c0
            ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[A,C,F,M,W,a2,a8,b0,b3,b8,bad62,d4,h3,n,old62,plusadv12,plusaug24,plusaug41,r,score62,v,x]
              ·linarith only[C,F,W,a2,a8,b2,b3,b8,bad62,c,c0,d2,d9,n,p,plusadv12,plusaug24,plusaug31,q,r1,score62,t,v]
              ·linarith only[A,L,W,a8,b0,b8,bad62,c,c0,d9,h3,n,p,plusadv12,plusaug24,plusaug41,t,v]
              ·linarith only[F,M,Xh,a9,b0,bad62,c,c0,c1,c7,d4,d9,h,h9,old62,plusadv12,plusaug24,plusaug41,score62]
             ·linarith only[A,W,a2,a8,a9,b0,b8,bad62,c,c0,c3,d4,d9,h3,n,old62,p,plusaug24,plusaug41,r,score62,v]
             ·linarith only[A,M,W,Xh,a9,b0,b1,bad62,c,c0,c7,h3,h9,j6,n,old62,plusaug24,plusaug41,r,t,v]
            ·rcases plusaug70 with plusaug70|plusaug70
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[A,C,F,M,W,a2,a8,b0,b3,b8,bad62,d4,h3,n,old62,plusadv12,plusaug24,plusaug41,plusaug70,r,score62,v]
               ·linarith only[F,a2,a8,b8,plusadv12,plusaug41,plusaug70]
               ·linarith only[A,C,L,W,a8,b0,b3,b8,bad62,c,c0,d9,h3,n,p,plusadv12,plusaug24,plusaug41,v]
               ·linarith only[F,M,Xh,b0,bad62,c,c0,c1,c7,d4,d9,h,h9,old62,plusadv12,plusaug24,plusaug41,score62]
              ·linarith only[F,M,a2,a8,b8,bad62,c0,c3,d4,h3,old62,p,plusaug24,plusaug41,plusaug70,r]
              ·linarith only[C,F,M,W,Xh,a8,b0,b3,b8,bad62,c,c0,c7,d9,h3,h9,n,plusaug24,plusaug41,r,score62,v]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[C,M,W,a5,a8,b3,b8,bad62,c,c2,c3,d2,d9,n,old62,p,plusadv12,plusaug24,plusaug31,plusaug70,q,r1,score62,v]
              ·linarith only[C,F,M,W,a2,a5,a8,b2,b3,b8,bad62,c,d2,d9,n,plusadv12,plusaug24,plusaug31,q,r1,score62,v,x]
              ·linarith only[C,M,W,a8,b3,b8,bad62,c,c0,c2,c3,d2,d9,n,old62,p,plusadv12,plusaug24,plusaug70,q,r1,score62,v,x]
              ·linarith only[C,M,W,b0,b2,b3,bad62,c3,c7,d4,d9,h,h9,n,old62,plusadv12,plusaug24,plusaug31,plusaug70,score62,v]
           ·rcases c0 with c0|c0
            ·linarith only[A,E,G,U,W,a2,a8,a9,b0,b1,b8,bad62,c,c0,c3,c7,d4,d9,h3,j6,n,old62,p,plusaug24,r,score62,v]
            ·linarith only[A,E,G,U,W,a2,a8,b0,b1,b8,bad62,c,c0,c3,c7,d4,d9,h3,j6,n,old62,p,plusaug24,r,score62,v]
        ·rcases c with c|c|c
         ·linarith only[C,F,L,M,Xh,a8,b3,bad62,c,c8,d2,d3,d9,n,plusaug24,plusaug31,q,r,r1,t]
         ·linarith only[C,F,M,a1,a8,b3,b8,bad62,c,c8,d2,d3,d9,n,plusaug24,plusaug31,q,r,r1,score62,t]
         ·linarith only[C,F,M,Xh,a5,a8,b3,b8,bad62,c,c8,d2,d3,d9,n,plusaug24,plusaug31,q,r,r1,score62]
     ·rcases c with c|c|c
      ·linarith only[C,F,M,Xh,a8,b3,bad62,c,c1,c8,d2,d3,h,h3,n,plusaug23,plusaug24,q,r,r1,t]
      ·rcases plusaug70 with plusaug70|plusaug70
       ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
        ·linarith only[plusaug23,plusboost63]
        ·linarith only[C,M,a1,b3,bad62,c,c1,c3,c8,d2,e7,h,h3,n,old62,plusaug24,plusboost63,r,r1,t,x]
        ·linarith only[F,a8,d3,plusaug20,plusaug70,plusboost63]
        ·linarith only[A,F,M,a1,a8,b0,bad62,c,c1,d3,h3,p,plusaug23,plusaug24,plusboost63,t,x]
       ·linarith only[C,M,Xh,a1,b3,bad62,c,c8,d2,d9,h,n,plusaug23,plusaug24,plusaug70,q,r,r1,t]
      ·rcases d8 with d8|d8
       ·rcases k0 with k0|k0
        ·linarith only[C,F,a7,a8,b3,c3,c8,d2,d3,d8,h,k0,plusaug20,r,r1]
        ·rcases v with v|v
         ·rcases c0 with c0|c0
          ·rcases a2 with a2|a2
           ·rcases j6 with j6|j6
            ·linarith only[A,C,F,a2,a5,a7,a8,b0,b3,bad62,c,c1,c3,d3,h,h3,j6,k0,n,plusaug23,plusaug24,v]
            ·linarith only[A,C,F,W,a2,a5,a8,b0,b1,b3,bad62,c,d3,h,h3,j,j6,k0,n,plusaug23,plusaug24,v]
           ·rcases plusaug70 with plusaug70|plusaug70
            ·rcases u with u|u|u
             ·linarith only[F,plusaug24,u]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[M,W,a2,a9,b0,bad62,c,c0,c3,d9,h,h3,h9,n,old62,plusaug24,plusboost63,r,t,u,v]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·linarith only[F,W,a2,a8,a9,b0,b8,bad62,c,c0,d9,h3,h9,n,p,plusaug23,plusaug24,plusboost63,q,t,u,v]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·rcases j6 with j6|j6
               ·linarith only[A,C,M,a7,b0,b3,bad62,c,c0,c1,c3,d9,h,h3,j6,n,old62,plusaug24,plusboost63,r,v]
               ·linarith only[M,W,b1,bad62,d9,e7,h3,j6,old62,plusaug24,plusboost63]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·linarith only[F,plusaug24,plusaug41]
               ·linarith only[A,C,F,I,W,a8,b0,b3,b8,bad62,c,c0,c3,h3,n,old62,p,plusaug23,plusaug24,plusaug41,plusaug70,plusboost63,u,v]
               ·linarith only[A,F,M,W,Xh,a8,a9,b0,b8,bad62,c,c0,d9,h3,n,plusaug20,plusaug23,plusaug41,plusboost63,v]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[M,bad62,c3,d9,e7,k0,old62,plusaug24,plusaug70,plusboost63]
             ·linarith only[F,W,a2,a8,b8,bad62,c,c0,d2,d9,k0,n,plusaug23,plusaug24,plusboost63,q,r1,t,v]
             ·linarith only[C,F,W,a8,b2,b3,b8,bad62,c,c0,c3,d2,d9,n,old62,p,plusaug23,plusaug24,plusaug70,plusboost63,q,r1,v,x]
          ·rcases a2 with a2|a2
           ·linarith only[A,C,F,M,a2,a8,a9,b0,b3,bad62,c,c0,d3,h,h3,k0,n,p,plusaug23,plusaug24]
           ·rcases plusaug70 with plusaug70|plusaug70
            ·rcases u with u|u|u
             ·linarith only[F,plusaug24,u]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[F,M,W,a2,a9,b0,bad62,c,c0,c3,d9,h,h3,h9,n,old62,plusaug24,plusboost63,r,t,u,v]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·linarith only[F,W,a2,a8,a9,b0,b8,bad62,c,c0,d9,h9,n,p,plusaug23,plusaug24,plusaug70,plusboost63,t,u,v]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[M,a2,a8,b8,bad62,c2,c3,e7,h3,old62,plusadv12,plusaug24,plusboost63,r]
               ·linarith only[F,a2,a8,b8,plusadv12,plusaug20,plusaug70]
               ·linarith only[A,M,a8,b0,b8,bad62,c,c0,c2,c3,d9,h3,old62,plusadv12,plusaug24,plusboost63,t]
               ·linarith only[F,M,bad62,c1,c3,d9,e7,h,old62,plusadv12,plusaug24,plusboost63]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·linarith only[F,plusaug24,plusaug41]
               ·linarith only[A,C,F,W,a2,a8,b0,b3,b8,bad62,c,c0,h3,n,p,plusaug23,plusaug24,plusaug41,plusaug70,plusboost63,v]
               ·rcases c7 with c7|c7
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[A,C,I,W,a2,a8,b3,b8,bad62,c,c0,c2,c7,d2,e7,h3,n,plusadv12,plusaug23,plusaug70,r1,v,x]
                 ·linarith only[F,a2,a8,b8,plusadv12,plusaug20,plusaug70]
                 ·linarith only[A,C,I,W,a8,b0,b3,b8,bad62,c,c0,c2,c7,d9,e7,n,plusadv12,plusaug23,v]
                 ·linarith only[F,a0,plusadv12,plusboost63]
                ·linarith only[C,F,W,a8,b0,b3,b8,bad62,c,c0,c7,d9,n,plusaug23,plusaug24,plusaug41,plusboost63,u,v]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[M,bad62,c3,d9,e7,k0,old62,plusaug24,plusaug70,plusboost63]
             ·linarith only[C,F,W,a2,a5,a8,b2,b3,b8,bad62,c,d2,d9,e7,k0,n,plusaug23,plusaug24,plusboost63,q,r1,v]
             ·rcases u with u|u|u
              ·linarith only[F,plusaug24,u]
              ·linarith only[F,W,a8,a9,b2,b8,bad62,c,c0,d2,d9,n,plusaug23,plusaug24,plusaug70,plusboost63,q,r1,t,u,v]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[C,W,a2,a5,a8,b3,b8,bad62,c,c0,d2,d9,n,plusadv12,plusaug23,plusaug24,plusaug70,plusboost63,q,r1,v,x]
               ·linarith only[C,F,M,a2,a5,a7,a8,b3,b8,bad62,c,c3,d2,d8,d9,e7,n,plusadv12,plusaug23,plusaug24,q,r1,u]
               ·rcases c7 with c7|c7
                ·linarith only[A,C,I,W,a8,b0,b3,b8,bad62,c,c0,c2,c7,d9,e7,n,plusadv12,plusaug23,v]
                ·rcases plusaug102 with plusaug102|plusaug102
                 ·linarith only[C,W,a5,a8,b3,b8,bad62,c,c2,d9,n,p,plusadv12,plusaug102,plusaug23,plusaug24,plusaug70,plusboost63,v,x]
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·linarith only[F,plusaug24,plusaug41]
                  ·rcases p9 with p9|p9
                   ·linarith only[C,F,W,a8,b0,b3,b8,bad62,c,c0,c7,h3,n,p,p9,plusaug102,plusaug23,plusaug24,plusaug41,plusboost63,u,v]
                   ·linarith only[C,M,W,a5,a7,a8,b3,b8,bad62,c,c2,c3,d8,d9,n,old62,p9,plusadv12,plusaug23,plusaug24,score62,v,x]
                  ·linarith only[C,F,W,a8,b0,b3,b8,bad62,c,c0,c7,d9,n,plusaug23,plusaug24,plusaug41,plusboost63,u,v]
               ·linarith only[F,a0,plusadv12,plusboost63]
         ·rcases plusaug70 with plusaug70|plusaug70
          ·rcases a2 with a2|a2
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[A,C,M,a2,a5,a9,b0,b3,bad62,c,c1,c3,e7,h,h3,k0,n,old62,plusaug24,plusboost63]
            ·linarith only[F,M,a2,a5,a8,bad62,c,d2,d3,d9,k0,plusaug23,plusaug24,plusboost63,q,r1,t,x]
            ·linarith only[A,C,F,M,a2,a5,a8,a9,b0,b3,bad62,c,c1,d3,h3,k0,n,plusaug23,plusaug24,plusboost63]
           ·rcases c0 with c0|c0
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[A,E,F,G,I,U,a2,a8,a9,b0,b8,bad62,c,c0,c1,c3,d9,h3,n,old62,plusaug24,plusboost63,r,v]
             ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
             ·rcases u with u|u|u
              ·linarith only[F,plusaug24,u]
              ·linarith only[E,F,G,U,Xh,a2,a5,a8,a9,b8,bad62,c,c0,h3,n,plusaug23,plusaug24,plusaug70,plusboost63,q,t,u,v]
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·linarith only[F,plusaug24,plusaug41]
               ·linarith only[A,C,E,F,G,I,U,a8,b0,b3,b8,bad62,c,c0,c3,h3,n,old62,p,plusaug23,plusaug24,plusaug41,plusaug70,plusboost63,u,v]
               ·linarith only[A,C,E,F,G,I,U,Xh,a5,a8,b0,b3,b8,bad62,c,c0,h3,n,plusaug23,plusaug24,plusaug41,plusboost63,u,v,x]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[A,E,F,G,I,U,a2,a8,b0,b8,bad62,c,c0,c1,c3,d9,h3,n,old62,plusaug24,plusboost63,r,v]
             ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
             ·rcases j6 with j6|j6
              ·linarith only[a7,c1,c3,e5,j6,plusboost63]
              ·rcases u with u|u|u
               ·linarith only[F,plusaug24,u]
               ·linarith only[E,F,G,U,a2,a8,a9,b8,bad62,c,c0,h3,n,plusaug23,plusaug24,plusaug70,plusboost63,q,t,u,v]
               ·rcases c7 with c7|c7
                ·linarith only[A,E,F,G,I,U,W,Xh,a8,b1,b2,b8,bad62,c,c0,c7,d2,d9,j,j6,n,plusaug23,plusaug24,plusboost63,r1,v,x]
                ·linarith only[A,C,E,F,G,U,a8,b0,b3,b8,bad62,c,c0,c7,h3,n,p,plusaug23,plusaug24,plusaug70,plusboost63,u,v]
          ·linarith only[E,G,U,a5,bad62,c,d2,d9,n,p,plusaug23,plusaug24,plusaug70,q,r,r1,score62,v]
       ·rcases c0 with c0|c0
        ·rcases k0 with k0|k0
         ·linarith only[C,F,M,a7,a8,b3,bad62,c,c0,c3,c8,d2,d3,d8,d9,h,k0,n,plusaug20,plusaug23,q,r,r1]
         ·rcases v with v|v
          ·rcases a2 with a2|a2
           ·rcases j6 with j6|j6
            ·linarith only[A,C,F,a2,a5,a7,a8,b0,b3,bad62,c,c1,c3,d3,h,h3,j6,k0,n,plusaug23,plusaug24,v]
            ·linarith only[A,C,F,W,a2,a5,a8,b0,b1,b3,bad62,c,d3,h,h3,j,j6,k0,n,plusaug23,plusaug24,v]
           ·rcases plusaug70 with plusaug70|plusaug70
            ·rcases u with u|u|u
             ·linarith only[F,plusaug24,u]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[M,W,a2,a9,b0,bad62,c,c0,c3,d9,h,h3,h9,n,old62,plusaug24,plusboost63,r,t,u,v]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·linarith only[F,W,a2,a8,a9,b0,b8,bad62,c,c0,d9,h3,h9,n,p,plusaug23,plusaug24,plusboost63,q,t,u,v]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·rcases j6 with j6|j6
               ·linarith only[A,C,M,a7,b0,b3,bad62,c,c0,c1,c3,d9,h,h3,j6,n,old62,plusaug24,plusboost63,r,v]
               ·linarith only[M,W,b1,bad62,d9,e7,h3,j6,old62,plusaug24,plusboost63]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·linarith only[F,plusaug24,plusaug41]
               ·linarith only[A,C,F,I,W,a8,b0,b3,b8,bad62,c,c0,c3,h3,n,old62,p,plusaug23,plusaug24,plusaug41,plusaug70,plusboost63,u,v]
               ·linarith only[A,F,M,W,Xh,a8,a9,b0,b8,bad62,c,c0,d9,h3,n,plusaug20,plusaug23,plusaug41,plusboost63,v]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[M,bad62,c3,d9,e7,k0,old62,plusaug24,plusaug70,plusboost63]
             ·linarith only[F,W,a2,a8,b8,bad62,c,c0,d2,d9,k0,n,plusaug23,plusaug24,plusboost63,q,r1,t,v]
             ·linarith only[C,F,W,a8,b2,b3,b8,bad62,c,c0,c3,d2,d9,n,old62,p,plusaug23,plusaug24,plusaug70,plusboost63,q,r1,v,x]
          ·rcases plusaug70 with plusaug70|plusaug70
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[A,E,G,I,U,a9,b0,bad62,c,c0,c1,c3,d2,h,h3,k0,n,old62,plusaug24,plusboost63,r,r1,v]
            ·linarith only[F,M,a5,a8,a9,b8,bad62,c,c0,d2,d3,h3,k0,plusaug23,plusaug24,plusboost63,q,r1,t,x]
            ·rcases j6 with j6|j6
             ·linarith only[a7,c1,c3,e5,j6,plusboost63]
             ·rcases a2 with a2|a2
              ·linarith only[A,C,F,M,W,a2,a5,a8,a9,b0,b1,b3,bad62,c,d3,h3,j,j6,k0,n,plusaug23,plusaug24,plusboost63]
              ·rcases u with u|u|u
               ·linarith only[F,plusaug24,u]
               ·linarith only[E,F,G,U,Xh,a2,a5,a8,a9,b8,bad62,c,c0,h3,n,plusaug23,plusaug24,plusaug70,plusboost63,q,t,u,v]
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[F,plusaug24,plusaug41]
                ·linarith only[A,C,E,F,G,I,U,a8,b0,b3,b8,bad62,c,c0,c3,h3,n,old62,p,plusaug23,plusaug24,plusaug41,plusaug70,plusboost63,u,v]
                ·linarith only[A,C,E,F,G,I,U,Xh,a5,a8,b0,b3,b8,bad62,c,c0,h3,n,plusaug23,plusaug24,plusaug41,plusboost63,u,v,x]
           ·linarith only[E,G,U,a5,bad62,c,d2,d9,n,p,plusaug23,plusaug24,plusaug70,q,r,r1,score62,v]
        ·rcases a2 with a2|a2
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[A,C,F,M,a2,a8,a9,b0,b3,bad62,c,c0,d3,h,h3,n,p,plusaug23,plusaug24,plusaug31]
          ·linarith only[C,F,M,a2,a7,a8,b3,bad62,c,c0,c3,c8,d2,d3,d8,d9,h,n,plusaug23,plusaug24,plusaug31,q,r1]
         ·rcases k0 with k0|k0
          ·linarith only[a2,a7,b2,c3,d8,k0,plusaug20,r]
          ·rcases v with v|v
           ·rcases plusaug70 with plusaug70|plusaug70
            ·rcases j6 with j6|j6
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[A,C,F,M,a7,b0,b3,bad62,c,c0,c1,c3,d9,h,h3,j6,n,old62,plusaug24,plusboost63,r,v]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·linarith only[a7,c1,c3,e5,j6,plusboost63]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[M,W,b1,bad62,d9,e7,h3,j6,old62,plusaug24,plusboost63]
              ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·linarith only[F,plusaug24,plusaug41]
               ·linarith only[A,C,F,W,a2,a8,b0,b3,b8,bad62,c,c0,h3,n,p,plusaug23,plusaug24,plusaug41,plusaug70,plusboost63,v]
               ·rcases c7 with c7|c7
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[A,C,I,W,a2,a8,b3,b8,bad62,c,c0,c2,c7,d2,e7,h3,n,plusadv12,plusaug23,plusaug70,r1,v,x]
                 ·linarith only[F,a2,a8,b8,plusadv12,plusaug20,plusaug70]
                 ·linarith only[A,C,I,W,a8,b0,b3,b8,bad62,c,c0,c2,c7,d9,e7,n,plusadv12,plusaug23,v]
                 ·linarith only[F,a0,plusadv12,plusboost63]
                ·linarith only[C,F,W,a8,b0,b3,b8,bad62,c,c0,c7,d9,h9,n,plusaug23,plusaug24,plusaug41,plusboost63,v]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[M,bad62,c3,d9,e7,k0,old62,plusaug24,plusaug70,plusboost63]
             ·linarith only[C,F,W,a2,a5,a7,a8,b2,b3,b8,bad62,c,c3,d2,d8,d9,e7,n,plusaug23,plusaug24,plusboost63,q,r1,v]
             ·rcases u with u|u|u
              ·linarith only[F,plusaug24,u]
              ·linarith only[F,W,a8,a9,b2,b8,bad62,c,c0,d2,d9,n,plusaug23,plusaug24,plusaug70,plusboost63,q,r1,t,u,v]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[C,W,a2,a7,a8,b3,b8,bad62,c,c0,c2,c3,d2,d8,d9,n,plusadv12,plusaug23,plusaug24,plusaug70,q,r1,v]
               ·linarith only[C,F,M,a2,a5,a8,b3,b8,bad62,c,d2,d9,e7,k0,n,plusadv12,plusaug23,plusaug24,q,r1,u]
               ·rcases c7 with c7|c7
                ·linarith only[A,C,I,W,a8,b0,b3,b8,bad62,c,c0,c2,c7,d9,e7,n,plusadv12,plusaug23,v]
                ·rcases plusaug102 with plusaug102|plusaug102
                 ·linarith only[C,W,a5,a8,b3,b8,bad62,c,c2,d9,n,p,plusadv12,plusaug102,plusaug23,plusaug24,plusaug70,plusboost63,v,x]
                 ·rcases p9 with p9|p9
                  ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                   ·linarith only[F,plusaug24,plusaug41]
                   ·linarith only[C,F,W,a8,b0,b3,b8,bad62,c,c0,c7,h3,n,p,p9,plusaug102,plusaug23,plusaug24,plusaug41,plusboost63,u,v]
                   ·linarith only[C,F,W,a8,b0,b3,b8,bad62,c,c0,c7,d9,n,plusaug23,plusaug24,plusaug41,plusboost63,u,v]
                  ·linarith only[C,M,W,a5,a7,a8,b3,b8,bad62,c,c2,c3,d8,d9,n,old62,p9,plusadv12,plusaug23,plusaug24,score62,v,x]
               ·linarith only[F,a0,plusadv12,plusboost63]
           ·rcases plusaug70 with plusaug70|plusaug70
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[A,E,F,G,I,U,a2,a8,b0,b8,bad62,c,c0,c1,c3,d9,h3,n,old62,plusaug24,plusboost63,r,v]
             ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
             ·rcases j6 with j6|j6
              ·linarith only[a7,c1,c3,e5,j6,plusboost63]
              ·rcases u with u|u|u
               ·linarith only[F,plusaug24,u]
               ·linarith only[E,F,G,U,a2,a8,a9,b8,bad62,c,c0,h3,n,plusaug23,plusaug24,plusaug70,plusboost63,q,t,u,v]
               ·rcases c7 with c7|c7
                ·linarith only[A,E,F,G,I,U,W,Xh,a8,b1,b8,bad62,c,c0,c7,d2,d9,j,j6,n,plusaug23,plusaug24,plusaug8,plusboost63,r1,v,x]
                ·linarith only[A,C,E,F,G,U,a8,b0,b3,b8,bad62,c,c0,c7,h3,n,p,plusaug23,plusaug24,plusaug70,plusboost63,u,v]
            ·linarith only[E,G,U,a5,bad62,c,d2,d9,n,p,plusaug23,plusaug24,plusaug70,q,r,r1,score62,v]
   ·rcases d8 with d8|d8
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases c7 with c7|c7
      ·linarith only[A,I,M,b2,bad62,c1,c3,c7,d9,e7,h,old62,plusaug24]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases c with c|c|c
        ·linarith only[M,Xh,bad62,c,d9,p,plusaug24,plusaug31,x]
        ·linarith only[A,L,M,a1,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
        ·rcases a2 with a2|a2
         ·linarith only[A,L,M,a2,a5,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
         ·linarith only[A,C,E,F,G,M,a2,a5,a8,b0,b8,bad62,c,c1,c7,d9,h3,n,p,plusaug24,r,score62]
       ·rcases k0 with k0|k0
        ·linarith only[C,E,F,G,M,a7,a8,bad62,c3,c7,c8,d3,d8,d9,h,k0,old62,plusaug24,plusaug31]
        ·rcases r1 with r1|r1
         ·rcases c with c|c|c
          ·linarith only[C,E,G,L,Xh,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r1,x]
          ·linarith only[Xh,a1,a8,bad62,c,c6,c7,d3,d4,d9,e2,h,k0,old62,p,plusaug24,r1,x]
          ·linarith only[C,E,G,a5,a8,b8,bad62,c,c6,c7,d4,d9,k0,n,old62,p,plusaug24,plusaug31,r1,score62,t,x]
         ·rcases c with c|c|c
          ·linarith only[C,E,G,L,M,Xh,a7,a8,bad62,c,c8,d2,d3,d4,d8,d9,n,plusaug24,plusaug31,q,r1,t]
          ·linarith only[C,E,F,G,M,Xh,a1,a7,a8,bad62,c,c8,d2,d3,d4,d8,d9,n,plusaug24,plusaug31,q,r1,t]
          ·linarith only[C,E,F,G,M,Xh,a5,a7,a8,b8,bad62,c,c8,d2,d3,d4,d8,d9,n,plusaug24,plusaug31,q,r1,score62]
     ·rcases u with u|u|u
      ·linarith only[F,plusaug24,u]
      ·rcases c7 with c7|c7
       ·linarith only[a9,c7,e2,e7,u]
       ·rcases c with c|c|c
        ·linarith only[C,E,F,G,M,a7,a8,a9,bad62,c,c3,d3,d8,d9,h,n,plusaug23,plusaug24,q,u,x]
        ·rcases k0 with k0|k0
         ·linarith only[C,E,F,G,a7,a8,a9,c3,d3,d8,h,k0,plusaug24,u]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[A,C,E,F,G,M,a1,a8,b0,bad62,c,c1,d3,h,h3,k0,n,plusaug24,plusboost63,u]
          ·linarith only[A,F,M,a1,a8,bad62,c,c1,d3,d9,k0,plusaug23,plusaug24,plusboost63,q,t,u,x]
          ·linarith only[A,C,E,F,G,M,a1,a8,b0,bad62,c,c1,d3,h3,k0,n,plusaug23,plusaug24,plusboost63,u]
        ·rcases k0 with k0|k0
         ·linarith only[C,E,F,G,a7,a8,a9,c3,d3,d8,h,k0,plusaug24,u]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[C,E,F,G,M,a5,a8,a9,b0,b8,bad62,c,c1,c3,c7,h3,h9,k0,n,old62,plusaug24,plusboost63,r,u]
          ·linarith only[F,M,a5,a8,b8,bad62,c,d9,k0,p,plusaug23,plusaug24,plusboost63,t,x]
          ·linarith only[A,C,E,F,G,M,a5,a8,a9,b0,b8,bad62,c,c1,h3,k0,n,plusaug23,plusaug24,plusboost63,u]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,M,a7,bad62,c,c1,c3,d8,h,h3,n,p,plusaug23,plusaug24,u,x]
       ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
        ·linarith only[plusaug23,plusboost63]
        ·linarith only[A,I,M,a1,a7,bad62,c,c1,c3,c4,d8,d9,h,h3,old62,plusaug24,plusboost63,t,u,x]
        ·linarith only[A,I,M,a1,a7,bad62,c,c1,c3,c4,d8,d9,p,plusaug23,plusaug24,plusaug8,plusboost63,t,u,x]
        ·linarith only[A,F,M,a1,a8,b0,bad62,c,c1,d3,h3,p,plusaug23,plusaug24,plusboost63,t,x]
       ·rcases k0 with k0|k0
        ·linarith only[a7,c3,c4,d8,h,k0,plusaug20,plusaug8,t,u]
        ·rcases r1 with r1|r1
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[A,I,bad62,c1,c3,c6,d9,e7,h,k0,old62,plusaug24,plusboost63,r1]
          ·linarith only[F,M,a5,a8,b8,bad62,c,d9,k0,p,plusaug23,plusaug24,plusboost63,t,x]
          ·linarith only[A,C,E,F,G,I,a5,a8,b8,bad62,c,c1,c6,d9,k0,n,p,plusaug23,plusaug24,plusaug8,plusboost63,r1,x]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·rcases c0 with c0|c0
           ·linarith only[A,C,E,F,G,I,M,a8,b0,b8,bad62,c,c0,c1,d2,h3,k0,n,p,plusaug24,plusboost63,r,r1,u]
           ·linarith only[A,C,E,F,G,M,b0,bad62,c,c0,c1,c3,d2,h,h3,k0,n,old62,plusaug24,plusboost63,r,r1]
          ·linarith only[F,M,a5,a8,b0,b8,bad62,c,d2,h3,k0,plusaug23,plusaug24,plusboost63,r1,t,u]
          ·rcases c0 with c0|c0
           ·linarith only[A,C,E,F,G,I,M,a8,b0,b8,bad62,c,c0,c1,d2,h3,k0,n,p,plusaug23,plusaug24,plusboost63,r1,u]
           ·linarith only[A,C,E,F,G,I,M,a8,b0,b8,bad62,c,c0,c1,d2,h3,k0,n,p,plusaug23,plusaug24,plusboost63,r1]
    ·rcases r1 with r1|r1
     ·rcases j6 with j6|j6
      ·rcases c0 with c0|c0
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases c with c|c|c
          ·linarith only[A,F,I,M,a8,bad62,c,c1,c6,d3,d9,h,p,plusaug24,plusaug70,r1,t,x]
          ·linarith only[A,F,I,a1,a8,bad62,c,c1,c3,c6,d3,d9,h,h3,old62,plusaug24,plusaug70,r1,t,x]
          ·linarith only[A,I,a9,bad62,c,c0,c1,c3,c6,d9,h,h3,old62,plusaug24,plusaug70,r,r1,t,x]
         ·linarith only[L,a7,a8,b2,c3,d3,d4,e5,h,j6,plusaug70]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[A,F,I,M,a8,bad62,c1,c3,c6,d3,d9,e7,h,old62,plusaug24,plusboost63,r1]
         ·rcases plusaug70 with plusaug70|plusaug70
          ·linarith only[F,a8,d3,plusaug20,plusaug70,plusboost63]
          ·linarith only[a7,b2,c3,d8,e5,j6,plusaug24,plusaug70]
         ·linarith only[a7,c1,c3,e5,j6,plusboost63]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases c with c|c|c
          ·linarith only[A,F,I,M,a8,bad62,c,c1,c6,d3,d9,h,p,plusaug24,plusaug70,r1,t,x]
          ·linarith only[A,F,I,a1,a8,bad62,c,c1,c3,c6,d3,d9,h,h3,old62,plusaug24,plusaug70,r1,t,x]
          ·linarith only[A,F,I,bad62,c,c0,c1,c3,c6,d9,h,h3,old62,plusaug24,plusaug70,r,r1,t,x]
         ·linarith only[L,a7,a8,b2,c3,d3,d4,e5,h,j6,plusaug70]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[A,F,I,M,a8,bad62,c1,c3,c6,d3,d9,e7,h,old62,plusaug24,plusboost63,r1]
         ·rcases plusaug70 with plusaug70|plusaug70
          ·linarith only[F,a8,d3,plusaug20,plusaug70,plusboost63]
          ·linarith only[a7,b2,c3,d8,e5,j6,plusaug24,plusaug70]
         ·linarith only[a7,c1,c3,e5,j6,plusboost63]
      ·rcases c0 with c0|c0
       ·rcases p9 with p9|p9
        ·rcases c7 with c7|c7
         ·rcases k0 with k0|k0
          ·linarith only[W,d8,j6,k0]
          ·rcases c with c|c|c
           ·linarith only[A,I,Xh,b2,bad62,c,c6,c7,d9,e2,h,k0,p9,plusaug23,r1,x]
           ·linarith only[A,I,Xh,a1,b2,bad62,c,c1,c6,c7,d9,e2,h,k0,plusaug23,r1,x]
           ·linarith only[A,C,E,F,G,I,a8,a9,b2,b8,bad62,c,c0,c6,c7,d9,e7,k0,n,plusaug23,r,r1,x]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases c with c|c|c
           ·linarith only[Xh,bad62,c,c6,c7,d9,e2,h,p,p9,plusaug24,r1,t,x]
           ·linarith only[a1,a8,bad62,c,c6,c7,d3,d4,d9,e2,h,old62,p,plusaug24,r1,t,x]
           ·linarith only[C,E,G,a5,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r,r1,t,x]
          ·rcases k0 with k0|k0
           ·linarith only[W,d8,j6,k0]
           ·rcases c with c|c|c
            ·linarith only[C,E,G,Xh,bad62,c,c6,c7,d9,k0,n,p,plusaug23,plusaug24,r1,x]
            ·linarith only[A,C,E,G,I,W,a1,b0,b1,bad62,c,c6,c7,h3,j,j6,k0,n,p,plusaug23,plusaug24,r1,t]
            ·linarith only[A,C,E,F,G,a5,a8,a9,b0,b8,bad62,c,c0,c6,c7,h3,k0,n,p,plusaug23,plusaug24,r,r1,x]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases c with c|c|c
          ·linarith only[A,C,E,G,I,L,M,b2,bad62,c,d9,e2,h,n,p,p9,plusaug24,x]
          ·linarith only[A,C,E,G,I,L,M,a1,b2,bad62,c,d9,e2,h,n,p,p9,plusaug24,x]
          ·linarith only[A,C,E,G,I,M,a5,a7,b2,bad62,c,c3,d8,d9,e2,h,n,p,p9,plusaug24,score62,x]
         ·linarith only[A,I,a7,b2,bad62,c3,c6,d8,d9,e7,old62,p9,plusaug23,plusaug24,r1]
       ·rcases p9 with p9|p9
        ·rcases c7 with c7|c7
         ·rcases k0 with k0|k0
          ·linarith only[W,d8,j6,k0]
          ·rcases c with c|c|c
           ·linarith only[A,I,Xh,b2,bad62,c,c6,c7,d9,e2,h,k0,p9,plusaug23,r1,x]
           ·linarith only[A,I,Xh,a1,b2,bad62,c,c1,c6,c7,d9,e2,h,k0,plusaug23,r1,x]
           ·linarith only[A,C,E,F,G,I,a8,b2,b8,bad62,c,c0,c6,c7,d9,e7,k0,n,plusaug23,r,r1,x]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases c with c|c|c
           ·linarith only[Xh,bad62,c,c6,c7,d9,e2,h,p,p9,plusaug24,r1,t,x]
           ·linarith only[a1,a8,bad62,c,c6,c7,d3,d4,d9,e2,h,old62,p,plusaug24,r1,t,x]
           ·linarith only[C,E,G,a5,bad62,c,c6,c7,d9,e2,h,n,p,plusaug24,r,r1,t,x]
          ·rcases k0 with k0|k0
           ·linarith only[W,d8,j6,k0]
           ·rcases c with c|c|c
            ·linarith only[C,E,G,Xh,bad62,c,c6,c7,d9,k0,n,p,plusaug23,plusaug24,r1,x]
            ·linarith only[A,C,E,G,I,W,a1,b0,b1,bad62,c,c6,c7,h3,j,j6,k0,n,p,plusaug23,plusaug24,r1,t]
            ·linarith only[C,E,F,G,a8,b8,bad62,c,c0,c6,c7,h3,k0,n,p,plusaug23,plusaug24,r,r1,x]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases c with c|c|c
          ·linarith only[A,C,E,G,I,L,M,b2,bad62,c,d9,e2,h,n,p,p9,plusaug24,x]
          ·linarith only[A,C,E,G,I,L,M,a1,b2,bad62,c,d9,e2,h,n,p,p9,plusaug24,x]
          ·linarith only[A,C,E,G,I,M,a5,a7,b2,bad62,c,c3,d8,d9,e2,h,n,p,p9,plusaug24,score62,x]
         ·linarith only[A,I,a7,b2,bad62,c3,c6,d8,d9,e7,old62,p9,plusaug23,plusaug24,r1]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases c0 with c0|c0
       ·rcases k0 with k0|k0
        ·linarith only[F,M,a8,bad62,c3,d3,d9,e7,h,k0,old62,plusaug24]
        ·rcases j6 with j6|j6
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases plusaug70 with plusaug70|plusaug70
           ·rcases c7 with c7|c7
            ·linarith only[A,I,M,b2,bad62,c1,c3,c7,d9,e7,h,old62,plusaug24]
            ·rcases c with c|c|c
             ·linarith only[A,M,Xh,b0,bad62,c,d9,h,p,plusaug24,plusaug31,plusaug70,t]
             ·linarith only[A,L,M,a1,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
             ·rcases a2 with a2|a2
              ·linarith only[A,L,M,a2,a5,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
              ·linarith only[A,C,E,G,I,M,a2,a7,a8,a9,b0,b8,bad62,c,c0,c3,c7,d4,d9,e5,h3,j6,n,p,plusaug24,r]
           ·linarith only[L,a7,b2,c3,e5,j6,plusaug31,plusaug70]
          ·linarith only[a7,a8,b2,c1,c3,d3,d4,e5,j6,k0,plusaug31]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases c7 with c7|c7
           ·linarith only[A,I,M,W,b1,b2,bad62,c7,d9,e7,j6,old62,plusaug24]
           ·rcases c with c|c|c
            ·linarith only[M,Xh,bad62,c,d9,p,plusaug24,plusaug31,x]
            ·linarith only[A,L,M,a1,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
            ·rcases a2 with a2|a2
             ·linarith only[A,L,M,a2,a5,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
             ·linarith only[A,C,E,G,M,a2,a5,a8,a9,b0,b8,bad62,c,c0,c7,d4,d9,h3,n,old62,p,plusaug24,r,score62]
          ·rcases c with c|c|c
           ·linarith only[C,E,F,G,L,M,Xh,a8,bad62,c,d2,d3,d9,h,n,plusaug24,plusaug31,q,r1]
           ·rcases plusaug70 with plusaug70|plusaug70
            ·linarith only[F,M,a1,a8,bad62,c,d2,d3,d9,k0,plusaug24,plusaug31,plusaug70,q,r1,t,x]
            ·linarith only[C,E,G,L,M,Xh,a1,bad62,c,d2,d9,e2,h,n,plusaug24,plusaug70,q,r1]
           ·linarith only[C,E,F,G,M,a5,a8,b8,bad62,c,d2,d3,d9,n,plusaug24,plusaug31,q,r,r1,score62,t]
       ·rcases k0 with k0|k0
        ·linarith only[F,M,a8,bad62,c3,d3,d9,e7,h,k0,old62,plusaug24]
        ·rcases j6 with j6|j6
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases c with c|c|c
           ·linarith only[M,Xh,bad62,c,d9,p,plusaug24,plusaug31,x]
           ·linarith only[A,L,M,a1,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
           ·linarith only[A,C,E,F,G,I,M,a7,b0,bad62,c,c0,c1,c3,d4,d9,e5,j6,n,p,plusaug24,plusaug31,r]
          ·linarith only[a7,a8,b2,c1,c3,d3,d4,e5,j6,k0,plusaug31]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases c7 with c7|c7
           ·linarith only[A,I,M,W,b1,b2,bad62,c7,d9,e7,j6,old62,plusaug24]
           ·rcases c with c|c|c
            ·linarith only[M,Xh,bad62,c,d9,p,plusaug24,plusaug31,x]
            ·linarith only[A,L,M,a1,b0,bad62,c,c1,h,h3,plusaug24,plusaug31,t]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[A,C,E,F,G,I,L,M,a8,b0,b8,bad62,c,c0,h3,n,p,plusadv12,plusaug24,plusaug31,r]
             ·linarith only[F,L,M,a5,a8,b8,bad62,c,d9,p,plusadv12,plusaug24,plusaug31,t,x]
             ·linarith only[A,C,E,G,I,L,M,a8,b0,b8,bad62,c,c0,d9,h3,n,p,plusadv12,plusaug24,plusaug31,r]
             ·linarith only[A,C,E,G,M,b0,bad62,c,c0,c1,c7,d4,d9,h,n,old62,p,plusadv12,plusaug24,plusaug31,r]
          ·rcases c with c|c|c
           ·linarith only[C,E,F,G,L,M,Xh,a8,bad62,c,d2,d3,d9,h,n,plusaug24,plusaug31,q,r1]
           ·rcases plusaug70 with plusaug70|plusaug70
            ·linarith only[F,M,a1,a8,bad62,c,d2,d3,d9,k0,plusaug24,plusaug31,plusaug70,q,r1,t,x]
            ·linarith only[C,E,G,L,M,Xh,a1,bad62,c,d2,d9,e2,h,n,plusaug24,plusaug70,q,r1]
           ·linarith only[C,E,F,G,M,a5,a8,b8,bad62,c,d2,d3,d9,n,plusaug24,plusaug31,q,r,r1,score62,t]
      ·rcases a2 with a2|a2
       ·rcases c0 with c0|c0
        ·rcases u with u|u|u
         ·linarith only[F,plusaug24,u]
         ·rcases c with c|c|c
          ·linarith only[A,C,E,F,G,M,a8,bad62,c,c1,d2,d3,h,h3,n,plusaug23,plusaug24,q,r1,u,x]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[A,C,E,F,G,M,a1,a8,b0,bad62,c,c1,d3,h,h3,n,plusaug24,plusaug31,plusboost63,u]
            ·linarith only[A,F,M,a1,a8,bad62,c,c1,d3,d9,plusaug23,plusaug24,plusaug31,plusboost63,q,t,u,x]
            ·linarith only[A,C,E,F,G,M,a1,a8,b0,bad62,c,c1,d3,h3,n,plusaug23,plusaug24,plusaug31,plusboost63,u]
           ·linarith only[C,E,F,G,M,a1,a8,bad62,c,d2,d3,d9,e7,h,n,plusaug23,plusaug24,plusaug31,q,r1]
          ·rcases k0 with k0|k0
           ·linarith only[C,E,F,G,M,a2,a7,a8,bad62,c,c0,c3,c8,d2,d3,d8,d9,h,k0,n,plusaug20,plusaug23,q,r1]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[A,C,E,F,G,M,a2,a8,b0,bad62,c,c0,c1,c3,c8,d3,h,h3,k0,n,old62,plusaug24,plusboost63,u]
            ·linarith only[F,M,a2,a5,a8,a9,bad62,c,c0,d2,d3,h3,k0,plusaug23,plusaug24,plusboost63,q,r1,t,x]
            ·linarith only[A,C,E,F,G,M,a2,a5,a8,b0,bad62,c,c1,d3,h3,k0,n,plusaug23,plusaug24,plusboost63,u]
         ·rcases c with c|c|c
          ·linarith only[C,E,F,G,M,a8,b0,bad62,c,d2,d3,h,h3,n,plusaug23,plusaug24,r1,t,u]
          ·rcases k0 with k0|k0
           ·linarith only[C,E,F,G,M,a1,a7,a8,b0,bad62,c,c3,d2,d3,d8,d9,h,k0,n,plusaug20,plusaug23,r1,u]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[A,M,a1,b0,bad62,c,c1,h,h3,k0,plusaug24,plusboost63,t]
            ·linarith only[F,M,a1,a8,b0,bad62,c,d2,d3,h3,k0,plusaug23,plusaug24,plusboost63,r1,t,u]
            ·linarith only[A,M,a1,b0,bad62,c,c1,h3,k0,plusaug23,plusaug24,plusboost63,t]
          ·rcases k0 with k0|k0
           ·linarith only[C,E,F,G,M,a2,a7,a8,bad62,c,c0,c3,d2,d3,d8,h,h3,k0,n,plusaug20,plusaug23,q,r1,u]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[A,I,M,a2,b0,bad62,c,c0,c1,c3,h,h3,k0,old62,p,plusaug24,plusboost63,t,u]
            ·linarith only[F,M,a2,a5,a8,bad62,c,c0,d2,d3,h3,k0,plusaug23,plusaug24,plusboost63,q,r1,t,u,x]
            ·linarith only[A,F,I,M,a2,a5,a8,b0,bad62,c,c0,d3,h3,k0,p,plusaug23,plusaug24,plusboost63,t,u]
        ·rcases u with u|u|u
         ·linarith only[F,plusaug24,u]
         ·rcases c with c|c|c
          ·linarith only[A,C,E,F,G,M,a8,bad62,c,c1,d2,d3,h,h3,n,plusaug23,plusaug24,q,r1,u,x]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[A,C,E,F,G,M,a1,a8,b0,bad62,c,c1,d3,h,h3,n,plusaug24,plusaug31,plusboost63,u]
            ·linarith only[A,F,M,a1,a8,bad62,c,c1,d3,d9,plusaug23,plusaug24,plusaug31,plusboost63,q,t,u,x]
            ·linarith only[A,C,E,F,G,M,a1,a8,b0,bad62,c,c1,d3,h3,n,plusaug23,plusaug24,plusaug31,plusboost63,u]
           ·linarith only[C,E,F,G,M,a1,a8,bad62,c,d2,d3,d9,e7,h,n,plusaug23,plusaug24,plusaug31,q,r1]
          ·rcases k0 with k0|k0
           ·linarith only[C,E,F,G,M,a2,a7,a8,bad62,c,c0,c3,d2,d3,d8,d9,h,k0,n,plusaug20,plusaug23,q,r1]
           ·linarith only[A,C,E,F,G,M,a2,a8,b0,bad62,c,c0,c1,d3,h,h3,k0,n,p,plusaug23,plusaug24,u]
         ·rcases c with c|c|c
          ·linarith only[C,E,F,G,M,a8,b0,bad62,c,d2,d3,h,h3,n,plusaug23,plusaug24,r1,t,u]
          ·rcases k0 with k0|k0
           ·linarith only[C,E,F,G,M,a1,a7,a8,b0,bad62,c,c3,d2,d3,d8,d9,h,k0,n,plusaug20,plusaug23,r1,u]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[A,M,a1,b0,bad62,c,c1,h,h3,k0,plusaug24,plusboost63,t]
            ·linarith only[F,M,a1,a8,b0,bad62,c,d2,d3,h3,k0,plusaug23,plusaug24,plusboost63,r1,t,u]
            ·linarith only[A,M,a1,b0,bad62,c,c1,h3,k0,plusaug23,plusaug24,plusboost63,t]
          ·rcases k0 with k0|k0
           ·linarith only[C,E,F,G,M,a2,a7,a8,bad62,c,c0,c3,d2,d3,d8,d9,h,k0,n,plusaug20,plusaug23,q,r1]
           ·linarith only[A,C,E,F,G,I,M,a2,a8,b0,bad62,c,c0,c1,d3,h,h3,k0,n,p,plusaug23,plusaug24]
       ·rcases c with c|c|c
        ·linarith only[A,C,E,F,G,M,a2,a8,b0,b8,bad62,c,d2,d9,n,plusaug23,plusaug24,q,r,r1,x]
        ·linarith only[A,C,E,F,G,I,M,a1,a2,a8,b0,b8,bad62,c,c1,d2,d9,n,plusaug23,plusaug24,r,r1]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases u with u|u|u
          ·linarith only[F,plusaug24,u]
          ·linarith only[C,E,F,G,M,a2,a5,a8,a9,b0,b8,bad62,c,h3,h9,n,plusaug23,plusaug24,plusaug70,r,u]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·rcases c0 with c0|c0
            ·linarith only[A,C,E,F,G,I,M,a2,a8,b0,b8,bad62,c,c0,c3,d9,h3,n,old62,p,plusaug24,plusboost63,r,u]
            ·linarith only[A,C,E,F,G,I,M,a2,a8,b0,b8,bad62,c,c0,c3,d9,n,old62,p,plusaug24,plusboost63,r]
           ·linarith only[F,a2,a8,b8,plusaug20,plusaug70,plusboost63]
           ·linarith only[A,C,E,F,G,I,M,a2,a5,a8,b0,b8,bad62,c,c1,d2,d9,n,plusaug23,plusaug24,plusboost63,r1]
         ·linarith only[C,E,G,M,a5,bad62,c,d2,d9,n,p,plusaug23,plusaug24,plusaug70,r,r1,x]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
