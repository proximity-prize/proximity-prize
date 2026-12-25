import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65nq {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0≤ i)
 (V:0≤ b)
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
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (b7:0≤ uu-zz∨0≤ -yr+uu)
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
 (B7:0≤ -yr∨0≤ -1+yr)
 (d6:0≤ -i∨0≤ -1+i)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (j9:0≤ 2*d-o∨0≤ -1-2*d+o)
 (B5:0≤ -a+z+2*H∨0≤ -2+a-z-2*H)
 (j6:0≤ -2-k+xr-rB∨0≤ k-xr+rB)
 (w2:0≤ -1+g-g₁∨0≤ -g+g₁)
 (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (A2:0≤ -2-2*k-2*R-2*T-2*g₁∨0≤ 2*k+2*R+2*T+2*g₁)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤7*k-3*l-6*s+1*a+3*d-1*z+25*i-1*b+3*P-2*R+2*w:=by
 by_contra! bad62
 rcases v with v|v
 ·rcases b0 with b0|b0
  ·rcases u5 with u5|u5
   ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
    ·rcases c with c|c|c
     ·linarith only[F,M,V,Xh,a9,b0,bad62,c,c1,e2,h,h3,plusaug42,t,u5]
     ·linarith only[A,F,I,M,V,Xh,a1,b0,bad62,c,c1,c8,d4,e7,h,h3,old62,plusaug42,u5]
     ·rcases c0 with c0|c0
      ·linarith only[F,M,V,Xh,a9,b0,bad62,c,c0,c1,e7,h3,plusaug42,score62,t,u5]
      ·linarith only[F,M,V,W,Xh,a9,b0,bad62,c,c0,e7,h3,n,plusaug42,r,t,u5,v]
    ·rcases c with c|c|c
     ·linarith only[M,V,Xh,a9,b0,bad62,c,c1,e2,h,h3,t,u5,x]
     ·rcases c7 with c7|c7
      ·linarith only[A,I,M,Xh,a1,bad62,c,c1,c7,d9,e7,h,plusaug20,t,u5,x]
      ·rcases j6 with j6|j6
       ·linarith only[Xh,a1,a7,b0,bad62,c,c1,c3,c7,c8,e2,e7,h,h3,j6,n,t,u5,v,x]
       ·linarith only[M,W,Xh,a1,b0,b1,bad62,c,c7,c8,e2,e7,h,h3,j,j6,old62,u5,x]
     ·rcases Q9 with Q9|Q9
      ·rcases c0 with c0|c0
       ·linarith only[M,Q9,W,Xh,a0,a9,bad62,c,c0,c1,c3,e7,h,old62,plusaug20,r,u5]
       ·linarith only[F,M,Q9,W,Xh,a0,bad62,c,c0,c1,c3,e7,h,old62,plusaug20,r,u5]
      ·rcases b7 with b7|b7
       ·linarith only[A,E,G,I,Q9,Xh,b0,b4,b7,bad62,c,d9,e5,e7,h,n,plusaug42,r,t,v,x]
       ·rcases K with K|K
        ·linarith only[K,M,Q9,Xh,b0,bad62,c,d9,n,plusaug20,plusaug23,plusaug42,r,u5,v,x]
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·linarith only[K,Q9,Xh,b0,b4,b7,bad62,c,d9,e7,n,plusaug20,plusaug42,pluspolar62,r,u5,v,x]
         ·rcases j9 with j9|j9
          ·linarith only[a9,b0,bad62,c1,c3,h3,j9,old62,plusaug23,u5]
          ·rcases j6 with j6|j6
           ·rcases B7 with B7|B7
            ·rcases c0 with c0|c0
             ·linarith only[Q9,Xh,a7,a9,b0,b4,b7,bad62,c,c0,c3,d9,j6,n,pluspolar62,r,t,v]
             ·linarith only[B7,F,V,Xh,a7,b4,b7,bad62,c,c0,c3,c4,d9,e5,j6,j9,old62,pluspolar62,r,u5,v]
            ·rcases c0 with c0|c0
             ·linarith only[B7,M,Q9,Xh,b0,b4,b7,bad62,c,c0,c1,d9,h,n,pluspolar62,v]
             ·linarith only[B7,F,M,Q9,Xh,b0,b2,b4,b7,bad62,c,c0,d9,h,n,plusaug20,pluspolar62,u5,v]
           ·rcases c0 with c0|c0
            ·linarith only[K,Q9,V,Xh,b0,b1,b4,b7,bad62,c,c0,c4,d9,e7,h3,j,j6,pluspolar62,u5,v]
            ·linarith only[F,K,Q9,V,Xh,b0,b1,b4,b7,bad62,c,c0,c4,d9,e7,h3,j,j6,pluspolar62,u5,v]
    ·linarith only[a9,b0,bad62,c1,c3,h3,old62,plusaug23,plusaug42,u5]
   ·rcases B7 with B7|B7
    ·rcases C with C|C
     ·rcases c with c|c|c
      ·rcases Q9 with Q9|Q9
       ·linarith only[C,M,Q9,V,W,a0,b2,b3,bad62,c,e2,h,n,r,score62,t,v]
       ·linarith only[C,Q9,V,b3,bad62,c,d9,e2,h,n,r,score62,t,u5,v,x]
      ·rcases Q9 with Q9|Q9
       ·linarith only[C,M,Q9,V,W,a0,a1,a9,b3,bad62,c,c1,e2,h,n,score62,t,u5]
       ·linarith only[C,Q9,V,a1,b3,bad62,c,d9,e2,h,n,r,score62,t,u5,v,x]
      ·rcases Q9 with Q9|Q9
       ·rcases x1 with x1|x1
        ·rcases d6 with d6|d6
         ·linarith only[C,M,Q9,V,W,a0,a5,b2,b3,bad62,c,c8,d2,d6,n,r,score62,v,x1]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[F,d6,plusaug42]
          ·rcases c0 with c0|c0
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[C,Q9,W,a0,b2,b3,bad62,c,c0,d2,n,plusaug20,plusaug23,plusaug42,pluspolar62,q,r,t,u5,v,x1]
            ·linarith only[C,Q9,W,Xh,a0,b2,b3,bad62,c,c0,d2,n,plusaug20,plusaug23,plusaug42,pluspolar62,q,r,t,v,x1]
           ·rcases K with K|K
            ·linarith only[C,K,M,Q9,W,b2,b3,bad62,c,n,plusaug20,plusaug23,plusaug42,r,u5,v,x]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·linarith only[K,M,Q9,W,a0,b2,bad62,c,h,n,plusaug20,plusaug42,plusboost63,pluspolar62,r,u5,v]
              ·linarith only[F,K,Q9,W,a0,b2,bad62,c,c0,c3,d2,h,n,old62,plusaug42,plusboost63,pluspolar62,q,r,u5,v,x1]
             ·linarith only[K,Q9,W,Xh,b2,bad62,c,c3,d9,h,n,old62,plusaug42,plusboost63,r,u5,v,x]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·linarith only[K,M,Q9,W,a0,b2,bad62,c,n,plusaug20,plusaug23,plusaug42,plusboost63,pluspolar62,r,u5,v]
              ·linarith only[F,K,Q9,W,a0,b2,bad62,c,c0,c8,d2,n,plusaug20,plusaug42,plusboost63,pluspolar62,q,r,score62,v,x1]
          ·linarith only[C,M,Q9,W,b2,b3,bad62,c3,d6,d9,n,old62,plusaug42,score62,u5,v]
        ·rcases d6 with d6|d6
         ·linarith only[C,M,Q9,V,W,a0,a9,b2,b3,bad62,d6,h,n,score62,t,v]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[F,d6,plusaug42]
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·linarith only[F,d6,plusaug41]
           ·linarith only[plusaug41,plusaug42]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases K with K|K
             ·linarith only[K,Q9,W,Xh,a0,b2,bad62,c,c6,plusaug20,plusaug41,plusaug42,plusaug8,r,x,x1]
             ·linarith only[K,Q9,W,a0,b2,bad62,c,c6,h,plusaug20,plusaug23,plusaug42,plusaug8,pluspolar62,r,x1]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·rcases K with K|K
              ·linarith only[K,Q9,W,Xh,b2,bad62,c,c6,d9,plusaug41,plusaug42,plusaug8,plusboost63,r,x,x1]
              ·rcases c0 with c0|c0
               ·linarith only[K,Q9,W,b2,bad62,c,c0,d6,h,n,plusaug41,plusboost63,pluspolar62,r,u5,v]
               ·linarith only[F,K,Q9,W,a0,b2,bad62,c,c0,h,n,plusaug20,plusaug41,plusboost63,pluspolar62,r,u5,v]
             ·linarith only[Q9,W,Xh,a0,b2,bad62,c,c6,plusaug20,plusaug41,plusaug42,plusaug8,plusboost63,r,t,x,x1]
             ·rcases c0 with c0|c0
              ·linarith only[Q9,W,a0,b2,bad62,c,c0,n,plusaug20,plusaug23,plusaug41,plusboost63,pluspolar62,r,t,v]
              ·rcases K with K|K
               ·linarith only[K,Q9,W,a0,b2,bad62,c,c6,plusaug20,plusaug23,plusaug42,plusaug8,plusboost63,r,t,x1]
               ·linarith only[F,K,Q9,W,a0,b2,bad62,c,c0,n,plusaug20,plusaug41,plusboost63,pluspolar62,r,score62,u5,v]
          ·linarith only[C,M,Q9,W,b2,b3,bad62,c3,d6,d9,n,old62,plusaug42,score62,u5,v]
       ·rcases b7 with b7|b7
        ·linarith only[A,B7,C,E,G,I,Q9,V,Xh,a5,b0,b4,b7,bad62,c,d9,n,r,score62,u5,v,x]
        ·rcases K with K|K
         ·linarith only[K,Q9,a5,b0,bad62,c,d9,e7,n,r,score62,v,x]
         ·rcases A2 with A2|A2
          ·rcases c0 with c0|c0
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[A2,F,K,Q9,V,a5,bad62,c0,d4,d9,h3,n,old62,plusaug42,pluspolar62,r,score62,u5,v]
             ·linarith only[A2,K,Q9,W,b0,bad62,c,c0,d9,h,n,plusaug20,plusaug23,plusaug42,pluspolar62,r,v,x]
             ·linarith only[A2,K,Q9,a5,b0,bad62,c,c3,d9,n,old62,plusaug42,pluspolar62,r,score62,v,x]
            ·linarith only[A2,K,Q9,b0,b2,bad62,c,c0,d9,n,p,pluspolar62,r,score62,u5,v]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[A2,B7,F,K,Q9,V,a5,b0,bad62,c0,d9,h3,plusaug42,pluspolar62,r,score62,u5,v]
             ·linarith only[A2,K,Q9,b0,bad62,c,d9,e7,n,plusaug20,plusaug23,plusaug42,pluspolar62,r,v,x]
             ·linarith only[A2,K,Q9,a5,b0,bad62,c,c3,d9,n,old62,plusaug42,pluspolar62,r,score62,v,x]
            ·rcases d6 with d6|d6
             ·linarith only[A2,B7,K,Q9,V,bad62,c0,d4,d6,d9,h3,n,old62,r,score62,u5,v]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[F,K,Q9,b0,b2,bad62,c,c0,d6,d9,e7,n,plusboost63,pluspolar62,r,u5,v]
              ·linarith only[K,Q9,a5,b4,b7,bad62,c,d6,d9,e5,n,plusboost63,pluspolar62,r,score62,u5,v,x]
              ·linarith only[F,K,Q9,b0,b2,b4,b7,bad62,c,c0,c4,d6,d9,e7,plusboost63,pluspolar62,score62,u5,v]
          ·rcases x1 with x1|x1
           ·rcases d6 with d6|d6
            ·linarith only[C,Q9,V,W,a5,b0,b2,b3,bad62,c,d2,d6,d9,e7,n,q,score62,v,x,x1]
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[F,d6,plusaug42]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·linarith only[A2,K,W,b0,b2,bad62,c,d9,e7,h,n,plusaug20,plusaug42,pluspolar62,r,score62,v,x]
              ·rcases c0 with c0|c0
               ·linarith only[A2,K,Q9,b0,b2,bad62,c,c0,d6,d9,e7,n,pluspolar62,r,score62,v]
               ·linarith only[A2,F,K,Q9,b0,b2,bad62,c,c0,d6,d9,e7,n,pluspolar62,r,score62,v]
             ·linarith only[A2,C,W,b0,b2,b3,bad62,c,c3,d2,d6,d9,n,old62,plusaug42,q,score62,v,x,x1]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases d6 with d6|d6
             ·linarith only[C,K,Q9,V,W,a5,b0,b2,b3,bad62,c,d6,d9,e7,n,pluspolar62,score62,v,x]
             ·rcases D with D|D
              ·linarith only[A2,D,K,Q9,Xh,a5,b4,b7,bad62,c,d6,d9,e7,n,pluspolar62,q,r,v,x]
              ·linarith only[A2,D,K,W,b0,b2,bad62,c,c2,c6,d6,d9,h,n,pluspolar62,q,r,score62,v,x,x1]
            ·rcases c0 with c0|c0
             ·linarith only[A2,K,Q9,V,Xh,b0,b2,b4,b7,bad62,c,c0,d9,n,pluspolar62,r,score62,v]
             ·rcases d6 with d6|d6
              ·linarith only[F,K,Q9,V,Xh,b0,b2,b4,b7,bad62,c,c0,d6,d9,e7,n,pluspolar62,score62,v]
              ·linarith only[A2,F,K,Q9,b0,b2,bad62,c,c0,d6,d9,e7,n,pluspolar62,r,score62,v]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases c with c|c|c
       ·rcases Q9 with Q9|Q9
        ·linarith only[A,C,E,G,I,L,M,Q9,W,Xh,a0,b2,bad62,c,e2,h,n,p,t]
        ·linarith only[L,Q9,V,Xh,b0,bad62,c,d9,e2,h,n,p,v,x]
       ·rcases Q9 with Q9|Q9
        ·linarith only[L,M,Q9,W,Xh,a0,a1,bad62,c,c1,e2,h,p,t,u5]
        ·linarith only[B7,L,Q9,V,Xh,a1,b0,bad62,c,d9,e2,h,h3,n,t,u5,v]
       ·rcases x1 with x1|x1
        ·linarith only[C,E,G,M,Xh,a5,bad62,c,d2,d9,e2,h,n,q,r,score62,x,x1]
        ·rcases Q9 with Q9|Q9
         ·linarith only[A,B7,C,E,G,I,Q9,W,a0,a5,b2,bad62,c,c6,h,n,pluspolar62,r,score62,t,u5,x1]
         ·linarith only[A,B7,C,E,G,I,Q9,V,a5,bad62,c,c6,d9,n,r,score62,u5,v,x,x1]
      ·rcases c with c|c|c
       ·rcases Q9 with Q9|Q9
        ·linarith only[L,Q9,W,Xh,a0,b2,bad62,c,e2,h,n,p,pluspolar62,t,v]
        ·linarith only[L,Q9,V,Xh,b0,bad62,c,d9,e2,h,n,p,v,x]
       ·rcases Q9 with Q9|Q9
        ·linarith only[L,M,Q9,W,Xh,a0,a1,bad62,c,c1,e2,h,p,t,u5]
        ·linarith only[L,Q9,V,Xh,a1,b0,bad62,c,d9,e2,h,h3,n,pluspolar62,t,u5,v]
       ·rcases x1 with x1|x1
        ·linarith only[C,E,G,M,Xh,a5,bad62,c,d2,d9,e2,h,n,q,r,score62,x,x1]
        ·rcases Q9 with Q9|Q9
         ·linarith only[A,C,E,G,I,Q9,W,a0,a5,b2,bad62,c,c1,c6,h,n,r,score62,u5,x1]
         ·linarith only[A,B7,C,E,G,I,Q9,V,a5,bad62,c,c6,d9,n,r,score62,u5,v,x,x1]
    ·rcases c with c|c|c
     ·linarith only[B7,L,M,V,Xh,b0,b2,bad62,c,c1,d9,e2,h,n,t]
     ·linarith only[B7,M,V,Xh,a1,b0,bad62,c,c1,d9,e2,h,h3,n,t]
     ·rcases c0 with c0|c0
      ·linarith only[B7,M,b0,b2,bad62,c,c0,c1,d9,h,n,p,r,score62,t,u5]
      ·rcases K with K|K
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[B7,F,K,M,V,Xh,a5,b0,b2,bad62,c,d9,n,plusaug42,r,score62]
        ·linarith only[B7,K,M,Xh,b0,b2,bad62,c,d9,e7,h,n,plusaug20,plusaug42,r,t,u5]
        ·linarith only[B7,K,M,a5,b0,b2,bad62,c,c1,c3,d9,h,n,old62,plusaug42,r,score62,t]
       ·linarith only[B7,F,K,M,b0,b2,bad62,c,c0,c3,d9,h,n,old62,plusaug20,r,score62,u5]
  ·rcases B7 with B7|B7
   ·rcases C with C|C
    ·rcases c with c|c|c
     ·rcases Q9 with Q9|Q9
      ·linarith only[C,M,Q9,V,W,a0,b2,b3,bad62,c,e2,h,n,r,score62,t,v]
      ·linarith only[B7,C,Q9,V,b3,bad62,c,d9,e2,h,h3,n,r,score62,t,v,x]
     ·rcases c7 with c7|c7
      ·linarith only[A,I,M,Xh,a1,bad62,c,c1,c7,d9,e2,e7,h,t,x]
      ·rcases x1 with x1|x1
       ·linarith only[B7,C,M,V,Xh,a1,b3,bad62,c,c8,d2,d9,e2,h,h3,n,q,r,x,x1]
       ·rcases d6 with d6|d6
        ·linarith only[A,C,M,V,Xh,a1,a9,b0,b3,bad62,c,c6,c7,d6,d9,n,p,score62,t,x1]
        ·linarith only[B7,C,Xh,a1,b3,bad62,c,c1,c3,c6,c7,c8,d6,d9,h,h3,old62,r,t,x,x1]
     ·rcases K with K|K
      ·rcases d6 with d6|d6
       ·linarith only[C,K,M,V,W,a5,b2,b3,bad62,c,d6,d9,n,score62,v,x]
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[F,d6,plusaug42]
        ·linarith only[C,K,M,W,b2,b3,bad62,c,d9,n,plusaug23,plusaug42,r,v,x]
        ·linarith only[bad62,c3,d6,d9,old62,plusaug23,plusaug42]
      ·rcases Q9 with Q9|Q9
       ·rcases d6 with d6|d6
        ·linarith only[C,M,Q9,V,W,a0,a9,b2,b3,bad62,d6,h,n,score62,t,v]
        ·rcases j9 with j9|j9
         ·linarith only[C,M,Q9,W,Xh,a9,b2,b3,bad62,c3,d6,d9,j9,n,old62,score62,t,v]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[F,d6,plusaug42]
          ·rcases u5 with u5|u5
           ·linarith only[B7,C,M,Q9,W,Xh,a9,b3,bad62,c1,c3,c4,e7,h,old62,plusaug20,score62,u5]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[K,M,Q9,W,Xh,a0,b2,bad62,c,h,j9,n,plusaug20,plusaug23,plusaug42,pluspolar62,r,v]
            ·rcases c0 with c0|c0
             ·linarith only[K,Q9,W,Xh,a0,b2,bad62,c,c0,d6,h,j9,n,pluspolar62,r,u5,v]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[F,K,M,Q9,W,a0,b2,bad62,c,c0,h,j9,plusaug20,plusboost63,pluspolar62,r,u5]
              ·linarith only[K,Q9,W,Xh,b2,bad62,c,d9,h,j9,n,plusaug42,plusboost63,pluspolar62,r,u5,v,x]
              ·linarith only[F,K,Q9,W,a0,b2,bad62,c,c0,j9,n,plusaug20,plusboost63,pluspolar62,r,score62,u5,v]
          ·linarith only[j9,plusaug42]
       ·rcases x1 with x1|x1
        ·rcases d6 with d6|d6
         ·linarith only[C,M,V,W,b2,b3,bad62,d2,d6,d9,e7,n,q,score62,v,x,x1]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[F,d6,plusaug42]
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·rcases D with D|D
            ·linarith only[D,K,Q9,W,Xh,b0,bad62,c,d2,d9,e7,h9,n,plusaug42,pluspolar62,q,r,v,x,x1]
            ·linarith only[D,K,Q9,W,bad62,c,c2,d2,d6,d9,e7,h,n,plusaug23,plusaug42,pluspolar62,q,r,v,x,x1]
           ·rcases D with D|D
            ·linarith only[D,K,Q9,Xh,b0,bad62,c,d2,d6,d9,e7,h,h3,h9,n,plusaug42,pluspolar62,r,v,x,x1]
            ·linarith only[D,K,Q9,bad62,c,c2,d2,d6,d9,e7,h,n,plusaug23,plusaug42,pluspolar62,q,r,v,x1]
          ·linarith only[C,M,W,b2,b3,bad62,c3,d2,d6,d9,n,old62,plusaug42,q,score62,v,x,x1]
        ·rcases u5 with u5|u5
         ·rcases c0 with c0|c0
          ·rcases d6 with d6|d6
           ·linarith only[A,M,V,Xh,a9,b0,bad62,c,c0,c1,d6,e7,h3,score62,t,u5]
           ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
            ·linarith only[F,d6,plusaug42]
            ·rcases j6 with j6|j6
             ·linarith only[B7,V,Xh,a7,a9,bad62,c,c0,c1,c3,c4,d6,d9,e5,j6,old62,r,v]
             ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
              ·linarith only[F,d6,plusaug40]
              ·linarith only[Q9,W,Xh,a9,b0,bad62,c,d9,e7,h3,h9,n,plusaug20,plusaug40,plusaug42,r,t,u5,v,x]
              ·rcases c7 with c7|c7
               ·rcases pluspolar62 with pluspolar62|pluspolar62
                ·linarith only[A,B7,I,K,M,Xh,bad62,c,c4,c7,e7,h,h3,plusaug20,plusaug42,pluspolar62,r,u5,x]
                ·rcases w2 with w2|w2
                 ·linarith only[A,I,b0,c0,c7,e7,plusaug20,pluspolar62,u5,w2]
                 ·rcases b7 with b7|b7
                  ·linarith only[A,B7,C,E,G,I,K,Q9,Xh,b1,b4,b7,bad62,c,c7,d6,d9,e7,h,j,j6,n,v,w2,x]
                  ·linarith only[A,K,M,Q9,W,Xh,b0,b1,b4,b7,bad62,c,d6,d9,e7,j,j6,plusaug40,pluspolar62,r,v,w2]
               ·linarith only[K,Q9,b0,bad62,c,c0,c3,c7,d6,e7,h3,n,old62,plusaug40,r,score62,t,u5,v]
            ·linarith only[bad62,c3,d6,d9,old62,plusaug23,plusaug42]
          ·rcases j9 with j9|j9
           ·linarith only[A,B7,F,Q9,b0,bad62,c,c0,c1,c3,d9,h3,j9,old62,score62,t,u5,v]
           ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
            ·linarith only[A,F,M,V,Xh,b0,bad62,c,c0,c1,e7,h3,plusaug42,score62,t,u5]
            ·rcases d6 with d6|d6
             ·linarith only[A,F,M,V,Xh,b0,bad62,c,c0,c1,d6,e7,h3,score62,t,u5]
             ·rcases j6 with j6|j6
              ·linarith only[B7,F,V,Xh,a7,a9,bad62,c,c0,c1,c3,c4,d9,e5,j6,j9,old62,r,u5,v]
              ·rcases c7 with c7|c7
               ·rcases D with D|D
                ·linarith only[D,M,Q9,Xh,a9,bad62,c,c7,d9,e7,n,plusaug42,r,score62,t,v,x]
                ·rcases pluspolar62 with pluspolar62|pluspolar62
                 ·linarith only[A,B7,I,K,M,Xh,bad62,c,c4,c7,e7,h,h3,plusaug20,plusaug42,pluspolar62,r,u5,x]
                 ·rcases w2 with w2|w2
                  ·linarith only[A,D,I,b0,c2,c7,e7,plusaug20,pluspolar62,u5,w2]
                  ·rcases b7 with b7|b7
                   ·linarith only[A,B7,C,E,G,I,Q9,Xh,b1,b4,b7,bad62,c,c7,d6,d9,e7,h,j,j6,n,pluspolar62,v,w2,x]
                   ·linarith only[A,K,Q9,Xh,b0,b1,b2,b4,b7,bad62,c,c7,d6,d9,e7,j,j6,n,pluspolar62,r,v,w2]
               ·linarith only[F,K,Q9,W,Xh,b0,bad62,c,c0,c3,c7,h3,h9,j9,n,old62,plusaug20,r,score62,u5,v]
            ·linarith only[j9,plusaug42]
         ·rcases b7 with b7|b7
          ·linarith only[A,B7,C,E,G,I,K,Q9,V,a5,b4,b7,bad62,c,c6,d9,h,n,score62,u5,v,x,x1]
          ·rcases A2 with A2|A2
           ·rcases c0 with c0|c0
            ·rcases d6 with d6|d6
             ·linarith only[A2,Q9,V,W,a9,bad62,c0,d6,h,h3,n,p,r,score62,t,u5,v]
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[F,d6,plusaug42]
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·linarith only[K,W,bad62,c,c0,c3,d6,d9,h,n,old62,plusaug23,plusaug42,pluspolar62,r,v,x]
               ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                ·linarith only[plusaug23,plusboost63]
                ·linarith only[A2,K,M,b2,bad62,c,c0,c3,d6,d9,h,old62,plusboost63,pluspolar62,r,u5]
                ·linarith only[K,Q9,b2,bad62,c,d6,d9,n,plusaug42,plusboost63,pluspolar62,r,score62,u5,v,x]
                ·linarith only[A2,K,W,b2,b4,b7,bad62,c,c0,c3,c4,d6,d9,old62,plusaug23,plusboost63,pluspolar62,u5,v]
              ·linarith only[bad62,c3,d6,d9,old62,plusaug23,plusaug42]
            ·rcases d6 with d6|d6
             ·linarith only[A2,B7,K,Q9,V,bad62,c0,d4,d6,d9,h3,n,old62,r,score62,u5,v]
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[F,d6,plusaug42]
              ·rcases D with D|D
               ·linarith only[A2,D,K,Q9,V,Xh,b0,b4,b7,bad62,c,c3,c4,d9,h3,h9,old62,plusaug20,plusaug42,q,r,v]
               ·rcases pluspolar62 with pluspolar62|pluspolar62
                ·linarith only[D,K,M,W,bad62,c,c2,c3,c6,d6,d9,h,h3,n,old62,plusaug23,plusaug42,pluspolar62,r,v,x,x1]
                ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                 ·linarith only[F,d6,plusaug40]
                 ·linarith only[K,Q9,Xh,b0,b2,b4,b7,bad62,c,c6,d6,d9,e5,e7,h9,plusaug40,plusaug42,pluspolar62,r,u5,v,x1]
                 ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                  ·linarith only[plusaug23,plusboost63]
                  ·linarith only[A2,D,K,W,b0,b2,bad62,c,c2,c3,d6,d9,h,n,old62,plusaug40,plusboost63,pluspolar62,r,u5,v]
                  ·linarith only[K,Q9,b2,bad62,c,d6,d9,n,plusaug42,plusboost63,pluspolar62,r,score62,u5,v,x]
                  ·linarith only[A2,D,K,W,b0,b2,b4,b7,bad62,c,c2,c3,c4,d6,d9,old62,plusaug23,plusaug40,plusboost63,pluspolar62,u5,v]
              ·linarith only[bad62,c3,d6,d9,old62,plusaug23,plusaug42]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases D with D|D
             ·linarith only[A2,D,K,Q9,V,Xh,a5,b4,b7,bad62,c,c6,d9,n,pluspolar62,q,score62,v,x,x1]
             ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
              ·linarith only[D,F,K,M,V,W,bad62,c,c6,d4,d9,h,h3,n,old62,plusaug40,pluspolar62,r,score62,v,x,x1]
              ·linarith only[A2,K,Q9,V,Xh,a5,b4,b7,bad62,c,c6,d9,n,plusaug40,pluspolar62,q,score62,v,x,x1]
              ·rcases c7 with c7|c7
               ·linarith only[A,D,I,K,M,Q9,W,bad62,c,c2,c7,d9,e7,h,n,pluspolar62,r,score62,v,x]
               ·rcases d6 with d6|d6
                ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                 ·linarith only[D,K,V,W,b0,bad62,c,c6,c7,d4,d6,d9,h,n,old62,plusaug40,plusaug41,pluspolar62,r,score62,v,x,x1]
                 ·linarith only[C,D,K,M,V,W,b3,bad62,c,c2,c6,c7,d6,d9,n,p,plusaug41,pluspolar62,score62,v,x,x1]
                 ·linarith only[D,K,V,W,b0,bad62,c,c2,c6,c7,d6,d9,h,n,plusaug40,plusaug41,pluspolar62,r,score62,v,x,x1]
                ·linarith only[A2,D,K,W,b0,bad62,c,c2,c3,c6,d6,d9,h,n,old62,plusaug23,plusaug40,pluspolar62,q,r,v,x,x1]
            ·rcases w2 with w2|w2
             ·rcases D with D|D
              ·linarith only[D,a5,w2]
              ·rcases j9 with j9|j9
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[A,D,F,K,W,b0,b2,bad62,c,d4,d9,h,h9,j9,n,old62,plusaug41,r,score62,v]
                ·linarith only[A,A2,D,I,K,V,bad62,c,c2,c6,d9,p,plusaug41,pluspolar62,score62,u5,w2,x,x1]
                ·linarith only[j9,plusaug41]
               ·rcases c7 with c7|c7
                ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                 ·linarith only[plusaug23,plusboost63]
                 ·linarith only[A,A2,D,I,K,M,b0,b2,bad62,c,c2,c7,d9,e7,h,plusboost63,pluspolar62,r]
                 ·linarith only[A,D,I,K,bad62,c,c2,c6,c7,d9,e7,plusboost63,r,score62,w2,x,x1]
                 ·linarith only[A,D,K,W,Xh,b0,b2,b4,b7,bad62,c,c2,c4,c7,d9,e7,plusboost63,pluspolar62,score62,u5,v]
                ·rcases d6 with d6|d6
                 ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                  ·linarith only[D,K,V,W,b0,bad62,c,c7,d6,d9,h,h9,j9,n,plusaug40,pluspolar62,r,score62,v,w2]
                  ·linarith only[a5,plusaug40,w2]
                  ·linarith only[D,K,Q9,V,W,b0,bad62,c,c2,c7,d6,d9,h,j9,n,plusaug40,pluspolar62,r,score62,v]
                 ·linarith only[A2,D,K,M,b0,b2,bad62,c,c2,c7,d6,d9,h,h9,j9,plusaug23,pluspolar62,r]
             ·linarith only[K,L,Q9,V,Xh,b0,b2,b4,b7,bad62,c,d9,h9,n,pluspolar62,r,score62,u5,v,w2]
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·rcases c with c|c|c
      ·rcases x1 with x1|x1
       ·linarith only[C,E,G,L,M,Xh,bad62,c,d2,d9,e2,h,n,p,q,x,x1]
       ·rcases Q9 with Q9|Q9
        ·linarith only[A,I,L,Q9,W,Xh,a0,b2,bad62,c,c6,e2,h,p,t,x1]
        ·linarith only[A,B7,C,E,G,I,L,Q9,V,Xh,bad62,c,c6,d9,e2,h,n,p,v,x,x1]
      ·rcases c7 with c7|c7
       ·linarith only[A,I,M,Xh,a1,bad62,c,c1,c7,d9,e2,e7,h,t,x]
       ·rcases x1 with x1|x1
        ·linarith only[B7,C,E,G,M,V,Xh,a1,bad62,c,c8,d2,e2,e7,h,h3,n,q,t,x1]
        ·rcases u5 with u5|u5
         ·rcases j9 with j9|j9
          ·linarith only[A,B7,I,Xh,a1,a9,b0,bad62,c,c1,c3,c4,c6,e2,h3,j9,old62,u5,x,x1]
          ·linarith only[A,B7,I,V,Xh,a1,bad62,c,c3,c4,c6,c7,c8,h3,j9,old62,x1]
         ·linarith only[A,I,L,Xh,a1,bad62,c,c1,c6,c7,d9,e2,h,p,t,u5,x1]
      ·rcases x1 with x1|x1
       ·linarith only[C,E,G,M,Xh,a5,bad62,c,d2,d9,e2,h,n,q,r,score62,x,x1]
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[A,B7,C,E,F,G,I,V,a5,b2,bad62,c,c6,d9,n,plusaug42,pluspolar62,score62,t,x,x1]
        ·linarith only[A,B7,C,E,G,I,M,Xh,b0,bad62,c,d9,h,n,p,plusaug42,pluspolar62,r,t,x]
        ·rcases w2 with w2|w2
         ·linarith only[A,B7,C,E,G,I,V,a5,bad62,c,c6,d9,h3,n,r,score62,w2,x,x1]
         ·linarith only[A,C,E,G,b0,bad62,c,c6,d9,n,plusaug42,pluspolar62,q,r,score62,t,w2,x,x1]
     ·rcases c with c|c|c
      ·rcases Q9 with Q9|Q9
       ·linarith only[L,Q9,W,Xh,a0,b2,bad62,c,e2,h,n,p,pluspolar62,t,v]
       ·rcases x1 with x1|x1
        ·linarith only[C,E,G,L,Q9,V,W,Xh,bad62,c,d2,d9,e2,h,n,pluspolar62,q,v,x,x1]
        ·linarith only[A,I,L,Q9,V,Xh,bad62,c,c6,d9,e2,h,n,p,pluspolar62,v,x,x1]
      ·rcases c7 with c7|c7
       ·linarith only[A,I,M,Xh,a1,bad62,c,c1,c7,d9,e2,e7,h,t,x]
       ·rcases Q9 with Q9|Q9
        ·linarith only[A,I,M,Q9,W,Xh,a0,a1,bad62,c,c1,c3,c8,e2,h,old62,pluspolar62,t]
        ·rcases x1 with x1|x1
         ·linarith only[Q9,V,Xh,a1,bad62,c,c8,d2,d9,e2,h,h3,n,pluspolar62,q,v,x,x1]
         ·rcases u5 with u5|u5
          ·rcases d6 with d6|d6
           ·linarith only[A,I,Q9,V,Xh,a1,b0,bad62,c,c3,c6,c8,d6,h,h3,n,old62,pluspolar62,u5,v,x1]
           ·linarith only[B7,C,E,G,Xh,a1,bad62,c,c1,c3,c6,c7,c8,d6,d9,h,h3,old62,pluspolar62,x,x1]
          ·linarith only[A,I,L,Q9,Xh,a1,bad62,c,c6,c7,d9,e2,h,n,p,pluspolar62,t,u5,v,x1]
      ·rcases x1 with x1|x1
       ·linarith only[C,E,G,M,Xh,a5,bad62,c,d2,d9,e2,h,n,q,r,score62,x,x1]
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[A,C,E,F,G,I,M,V,Xh,a5,b2,bad62,c,c6,d4,d9,n,old62,plusaug42,score62,x,x1]
        ·linarith only[A,B7,C,E,G,I,M,Xh,a9,b0,bad62,c,c1,d9,h,n,p,plusaug42,r,x]
        ·rcases w2 with w2|w2
         ·linarith only[A,B7,C,E,G,I,V,a5,bad62,c,c6,d9,h3,n,r,score62,w2,x,x1]
         ·rcases u5 with u5|u5
          ·linarith only[A,C,E,G,M,Xh,a9,b0,bad62,c,c1,c3,c6,d9,h3,n,old62,plusaug42,score62,t,u5,w2,x1]
          ·linarith only[A,C,E,G,I,V,a9,b2,bad62,c,c6,d9,n,pluspolar62,r,score62,t,u5,w2,x1]
   ·rcases c with c|c|c
    ·rcases C with C|C
     ·linarith only[B7,C,M,V,b2,b3,bad62,c,c1,d9,e2,h,n,r,score62,x]
     ·rcases x1 with x1|x1
      ·linarith only[C,E,G,L,M,Xh,bad62,c,d2,d9,e2,h,n,p,q,x,x1]
      ·rcases c7 with c7|c7
       ·linarith only[A,I,V,Xh,b2,bad62,c,c6,c7,d9,e2,h,t,x,x1]
       ·linarith only[L,V,Xh,bad62,c,c6,c7,d9,e2,h,p,x,x1]
    ·rcases x1 with x1|x1
     ·rcases C with C|C
      ·linarith only[B7,C,M,Xh,a1,b0,b3,bad62,c,c8,d2,d9,e2,e7,h,h9,n,q,r,x1]
      ·rcases u5 with u5|u5
       ·rcases B5 with B5|B5
        ·linarith only[B5,C,E,G,M,Xh,a1,b0,bad62,c,c1,c3,d2,e2,e7,h,h3,h9,n,u5,x1]
        ·linarith only[B5,L,M,Xh,a1,b0,bad62,c,c1,c3,d2,e2,e7,h,h3,h9,old62,x1]
       ·linarith only[C,E,G,L,M,Xh,a1,bad62,c,c1,d2,e2,h,h3,n,q,u5,x1]
     ·rcases c7 with c7|c7
      ·linarith only[A,I,Xh,a1,bad62,c,c1,c6,c7,d9,e2,e7,h,t,x,x1]
      ·rcases u5 with u5|u5
       ·rcases Q9 with Q9|Q9
        ·linarith only[A,I,L,Q9,V,W,Xh,a1,bad62,c,c1,c3,c6,e2,h,old62,t,x1]
        ·rcases j9 with j9|j9
         ·linarith only[A,I,Xh,a1,b0,bad62,c,c1,c3,c6,e2,h,h3,j9,old62,u5,x,x1]
         ·rcases B5 with B5|B5
          ·linarith only[A,B5,I,V,Xh,a1,b0,bad62,c,c1,c3,c6,c7,e2,h,h3,j9,x1]
          ·linarith only[A,B5,I,L,Q9,Xh,a1,b0,bad62,c,c1,c6,e2,e5,e7,h,h3,old62,x1]
       ·linarith only[A,I,L,Xh,a1,bad62,c,c1,c6,c7,d9,e2,h,p,t,u5,x1]
    ·rcases w2 with w2|w2
     ·rcases x1 with x1|x1
      ·rcases C with C|C
       ·rcases d6 with d6|d6
        ·linarith only[B7,C,M,V,b2,b3,bad62,d2,d6,d9,e7,n,q,score62,x,x1]
        ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
         ·linarith only[F,d6,plusaug40]
         ·linarith only[a5,plusaug40,w2]
         ·rcases D with D|D
          ·linarith only[D,a5,w2]
          ·rcases j9 with j9|j9
           ·linarith only[B7,C,M,b2,b3,bad62,c3,d2,d6,d9,j9,n,old62,q,score62,x,x1]
           ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
            ·linarith only[F,d6,plusaug42]
            ·rcases K with K|K
             ·linarith only[B7,C,K,M,b2,b3,bad62,c,d9,n,plusaug23,plusaug42,r,x]
             ·linarith only[B7,D,K,M,b0,b2,bad62,c,c2,d2,d9,e7,h,n,plusaug20,plusaug23,plusaug40,plusaug42,r,x,x1]
            ·linarith only[j9,plusaug42]
       ·linarith only[C,E,G,M,Xh,a5,bad62,c,d2,d9,e2,h,n,q,r,score62,x,x1]
      ·rcases D with D|D
       ·linarith only[D,a5,w2]
       ·rcases c0 with c0|c0
        ·rcases K with K|K
         ·linarith only[A,B7,I,K,V,bad62,c,c0,c6,d9,h3,n,p,r,score62,w2,x,x1]
         ·linarith only[A,B7,I,K,M,b0,b2,bad62,c,c0,c3,d9,h,n,old62,plusaug23,r,score62,w2]
        ·rcases A2 with A2|A2
         ·rcases d6 with d6|d6
          ·linarith only[A,A2,M,V,Xh,b0,bad62,c0,c1,d4,d6,h,h3,old62,r,score62,t]
          ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
           ·linarith only[F,d6,plusaug42]
           ·rcases j9 with j9|j9
            ·linarith only[bad62,c3,d6,d9,j9,old62,plusaug23]
            ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
             ·linarith only[F,d6,plusaug40]
             ·linarith only[plusaug40,plusaug42,w2]
             ·rcases K with K|K
              ·linarith only[K,bad62,c,c6,d9,plusaug42,plusaug8,r,score62,x,x1]
              ·linarith only[A,B7,D,K,M,Xh,b0,b2,bad62,c,c2,d9,h,j9,n,plusaug20,plusaug40,r,w2]
           ·linarith only[bad62,c3,d6,d9,old62,plusaug23,plusaug42]
         ·rcases K with K|K
          ·rcases c7 with c7|c7
           ·linarith only[A,D,I,K,bad62,c,c2,c6,c7,d9,e7,r,score62,t,x,x1]
           ·linarith only[K,a5,bad62,c,c6,c7,d9,p,r,score62,x,x1]
          ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
           ·linarith only[A,B7,D,F,K,M,b0,b2,bad62,c,d4,d9,h,h9,n,old62,plusaug40,r,score62,w2]
           ·linarith only[a5,plusaug40,w2]
           ·linarith only[A,A2,B7,D,K,M,V,b0,b2,bad62,c,c2,d9,h,n,plusaug40,r,score62,w2]
     ·linarith only[B7,M,Xh,a9,b0,b2,bad62,c,c1,d9,e7,h,h9,n,plusaug20,r,score62,w2]
 ·rcases b0 with b0|b0
  ·rcases C with C|C
   ·rcases c with c|c|c
    ·rcases d6 with d6|d6
     ·rcases c7 with c7|c7
      ·linarith only[A,I,b2,c7,d6,e7]
      ·linarith only[C,E,G,U,V,a9,b3,bad62,c,c7,d6,d9,e2,h,n,p,score62,v,x]
     ·linarith only[E,G,U,Xh,bad62,c,c3,d6,d9,e2,h,n,old62,plusaug8,t,v,x]
    ·rcases c7 with c7|c7
     ·linarith only[A,I,M,Xh,a1,bad62,c,c1,c7,d9,e2,e7,h,t,x]
     ·rcases x1 with x1|x1
      ·linarith only[C,M,Xh,a1,b0,b3,bad62,c,c8,d2,d9,e2,h,n,q,r,x,x1]
      ·linarith only[C,V,a1,a9,b0,b3,bad62,c,c1,c3,c6,c7,e2,h,h3,n,old62,p,score62,t,x1]
    ·rcases x1 with x1|x1
     ·rcases j9 with j9|j9
      ·rcases d6 with d6|d6
       ·rcases c7 with c7|c7
        ·linarith only[A,I,b2,c7,d6,j9]
        ·linarith only[C,E,G,U,V,a5,a9,b3,bad62,c,c7,d6,d9,e2,n,p,score62,t,v,x]
       ·linarith only[bad62,c3,d6,d9,j9,old62,plusaug23]
      ·rcases d6 with d6|d6
       ·linarith only[A,E,G,I,U,V,Xh,a5,b2,bad62,c,d6,d9,j9,n,r,score62,v,x]
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[F,d6,plusaug42]
        ·rcases K with K|K
         ·linarith only[E,G,K,U,Xh,bad62,c,d9,h,j9,n,plusaug42,plusaug8,r,t,v,x]
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[E,G,K,U,Xh,bad62,c,d9,h,j9,n,plusaug42,plusaug8,pluspolar62,r,score62,v,x]
          ·linarith only[E,G,K,U,Xh,b2,bad62,c,c8,d2,d9,e7,h,n,plusaug20,plusaug42,pluspolar62,q,r,v,x,x1]
        ·linarith only[j9,plusaug42]
     ·rcases A2 with A2|A2
      ·rcases c0 with c0|c0
       ·rcases d6 with d6|d6
        ·linarith only[A,A2,E,G,I,M,U,V,Xh,a5,a9,b0,bad62,c0,d6,h,h3,n,r,score62,t,v]
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·linarith only[F,d6,plusaug42]
         ·rcases D with D|D
          ·linarith only[D,E,G,U,V,Xh,a9,bad62,c,d9,e7,n,plusaug20,plusaug42,q,r,t,v,x]
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·rcases K with K|K
            ·linarith only[K,bad62,c,c6,d9,plusaug42,plusaug8,r,score62,x,x1]
            ·linarith only[E,G,K,U,bad62,c,c6,d9,h,n,plusaug42,plusaug8,pluspolar62,r,score62,v,x,x1]
           ·linarith only[D,E,G,U,Xh,b0,b2,bad62,c,c2,c3,d9,h,n,old62,plusaug42,plusaug8,pluspolar62,r,t,v,x]
         ·linarith only[bad62,c3,d6,d9,old62,plusaug23,plusaug42]
       ·rcases d6 with d6|d6
        ·linarith only[A2,M,V,Xh,a9,b0,bad62,c0,d4,d6,d9,h,h3,old62,r,score62,t]
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·linarith only[F,d6,plusaug42]
         ·rcases D with D|D
          ·linarith only[D,E,G,U,V,Xh,a9,bad62,c,d9,e7,n,plusaug20,plusaug42,q,r,t,v,x]
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·rcases K with K|K
            ·linarith only[K,bad62,c,c6,d9,plusaug42,plusaug8,r,score62,x,x1]
            ·linarith only[E,G,K,U,bad62,c,c6,d9,h,n,plusaug42,plusaug8,pluspolar62,r,score62,v,x,x1]
           ·linarith only[D,E,G,U,Xh,b0,b2,bad62,c,c2,c3,d9,h,n,old62,plusaug42,plusaug8,pluspolar62,r,t,v,x]
         ·linarith only[bad62,c3,d6,d9,old62,plusaug23,plusaug42]
      ·rcases c7 with c7|c7
       ·rcases D with D|D
        ·linarith only[D,a9,c7,e2,e7]
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·linarith only[A,C,D,E,G,I,U,Xh,b3,bad62,c,c2,c7,d9,e7,n,pluspolar62,r,score62,t,v,x]
         ·linarith only[A,A2,C,D,E,G,I,U,b0,b2,b3,bad62,c,c2,c7,d9,e7,n,pluspolar62,r,score62,t,v,x]
       ·rcases d6 with d6|d6
        ·linarith only[C,E,G,U,V,a5,a9,b3,bad62,c,c6,c7,d6,d9,n,p,score62,t,v,x,x1]
        ·rcases K with K|K
         ·linarith only[K,a5,bad62,c,c3,c6,c7,d6,d9,old62,r,score62,x,x1]
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·rcases D with D|D
           ·linarith only[D,K,a5,bad62,c,c3,c6,c7,d6,d9,old62,pluspolar62,r,score62,x,x1]
           ·linarith only[D,E,G,K,U,bad62,c,c2,c3,c6,c7,d6,d9,h,h3,n,old62,pluspolar62,r,score62,v,x,x1]
          ·linarith only[A2,E,G,K,U,a5,b0,b2,bad62,c,c6,c7,d6,d9,e7,h,n,pluspolar62,r,score62,v,x1]
   ·rcases u5 with u5|u5
    ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
     ·rcases c with c|c|c
      ·linarith only[F,M,V,Xh,a9,b0,bad62,c,c1,e2,h,h3,plusaug42,t,u5]
      ·linarith only[A,F,I,M,V,Xh,a1,b0,bad62,c,c1,c8,d4,e7,h,h3,old62,plusaug42,u5]
      ·linarith only[A,C,E,F,G,I,M,V,Xh,a5,a9,b0,bad62,c,c1,e7,h3,n,plusaug42,score62,t,u5]
     ·rcases c with c|c|c
      ·linarith only[M,V,Xh,a9,b0,bad62,c,c1,e2,h,h3,t,u5,x]
      ·rcases B7 with B7|B7
       ·rcases c7 with c7|c7
        ·linarith only[A,I,M,Xh,a1,bad62,c,c1,c7,d9,e7,h,plusaug20,t,u5,x]
        ·linarith only[B7,E,G,M,U,Xh,a1,b0,bad62,c,c3,c4,c7,c8,e7,h,h3,old62,t,u5,v]
       ·linarith only[B7,M,Xh,a1,b0,bad62,c,c1,e2,e7,h,h3,n,plusaug20,t,u5]
      ·linarith only[A,C,E,G,I,U,Xh,a9,b0,bad62,c,c1,c3,d9,h,n,old62,plusaug42,plusaug8,r,u5,v,x]
     ·linarith only[a9,b0,bad62,c1,c3,h3,old62,plusaug23,plusaug42,u5]
    ·rcases B7 with B7|B7
     ·rcases c with c|c|c
      ·rcases x1 with x1|x1
       ·linarith only[C,E,G,L,U,Xh,bad62,c,d2,d9,e2,h,n,p,q,v,x,x1]
       ·rcases c7 with c7|c7
        ·linarith only[A,I,V,Xh,b2,bad62,c,c6,c7,d9,e2,h,t,x,x1]
        ·linarith only[L,V,Xh,bad62,c,c6,c7,d9,e2,h,p,x,x1]
      ·rcases j9 with j9|j9
       ·rcases x1 with x1|x1
        ·linarith only[B7,E,G,L,M,U,Xh,a1,bad62,c,c8,d2,e2,h,h3,j9,n,q,t,v,x1]
        ·rcases c7 with c7|c7
         ·linarith only[c7,j9,plusaug8]
         ·linarith only[A,I,L,Xh,a1,bad62,c,c1,c6,c7,d9,e2,h,p,t,u5,x1]
       ·linarith only[M,V,Xh,a1,bad62,c,c1,d9,e2,h,h3,j9,t,u5]
      ·rcases x1 with x1|x1
       ·linarith only[C,E,G,U,Xh,a5,bad62,c,d2,d9,e2,h,n,q,r,score62,v,x,x1]
       ·rcases c7 with c7|c7
        ·linarith only[A,C,E,G,I,a5,b2,bad62,c,c6,c7,d9,e7,n,r,score62,u5,x1]
        ·linarith only[C,E,G,V,a5,bad62,c,c6,c7,d9,n,p,r,score62,u5,x1]
     ·rcases c with c|c|c
      ·linarith only[B7,L,M,V,Xh,b0,b2,bad62,c,c1,d9,e2,h,n,t]
      ·linarith only[B7,M,V,Xh,a1,b0,bad62,c,c1,d9,e2,h,h3,n,t]
      ·rcases D with D|D
       ·linarith only[B7,D,E,G,M,U,V,Xh,a5,b2,bad62,c,c1,d9,h,n,q,r,score62,u5,v]
       ·linarith only[B7,C,D,E,G,U,Xh,a5,b0,bad62,c,c1,c2,d9,e2,h,n,r,score62,t,v]
  ·rcases C with C|C
   ·rcases c with c|c|c
    ·rcases d6 with d6|d6
     ·rcases c7 with c7|c7
      ·linarith only[A,I,b2,c7,d6,e7]
      ·linarith only[C,E,G,U,V,a9,b3,bad62,c,c7,d6,d9,e2,h,n,p,score62,v,x]
     ·linarith only[E,G,U,Xh,bad62,c,c3,d6,d9,e2,h,n,old62,plusaug8,t,v,x]
    ·rcases c7 with c7|c7
     ·linarith only[A,I,M,Xh,a1,bad62,c,c1,c7,d9,e2,e7,h,t,x]
     ·rcases d6 with d6|d6
      ·linarith only[C,E,G,M,U,V,a1,a9,b3,bad62,c,c7,d6,d9,e2,n,p,score62,t,v,x]
      ·linarith only[C,E,G,M,U,a1,b3,bad62,c,c1,c3,c7,c8,d6,d9,h,h3,n,old62,r,score62,v,x]
    ·rcases x1 with x1|x1
     ·rcases j6 with j6|j6
      ·linarith only[C,E,G,U,Xh,a5,a7,b0,b2,b3,bad62,c,c1,c3,c8,d2,d9,e5,h9,j6,n,plusaug20,q,r,v,x,x1]
      ·rcases Q9 with Q9|Q9
       ·rcases d6 with d6|d6
        ·linarith only[A,E,G,I,Q9,U,V,W,a0,a5,b2,bad62,c,d6,e2,h,n,score62,t,v]
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·linarith only[F,d6,plusaug42]
         ·linarith only[E,G,Q9,U,V,W,Xh,b2,bad62,c,c3,n,old62,plusaug20,plusaug42,plusaug8,r,score62,v]
         ·linarith only[bad62,c3,d6,d9,old62,plusaug23,plusaug42]
       ·rcases j9 with j9|j9
        ·rcases d6 with d6|d6
         ·rcases c7 with c7|c7
          ·linarith only[A,I,b2,c7,d6,j9]
          ·linarith only[C,E,G,U,V,a5,a9,b3,bad62,c,c7,d6,d9,e2,n,p,score62,t,v,x]
         ·linarith only[bad62,c3,d6,d9,j9,old62,plusaug23]
        ·rcases d6 with d6|d6
         ·linarith only[A,E,G,I,U,V,Xh,a5,b2,bad62,c,d6,d9,j9,n,r,score62,v,x]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[F,d6,plusaug42]
          ·rcases D with D|D
           ·linarith only[D,E,G,U,V,Xh,a9,bad62,c,d9,e7,n,plusaug20,plusaug42,q,r,t,v,x]
           ·rcases K with K|K
            ·linarith only[A,E,G,I,K,Q9,U,Xh,bad62,c,d9,e5,h,j9,n,plusaug42,r,t,v,x]
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·linarith only[A,D,E,G,I,K,U,Xh,bad62,c,c2,d9,h,j9,n,plusaug42,pluspolar62,r,v,x]
             ·linarith only[E,G,K,Q9,U,Xh,b0,b1,b2,bad62,c,d2,d9,h,h9,j,j6,j9,n,plusaug20,plusaug42,pluspolar62,r,v,x,x1]
          ·linarith only[j9,plusaug42]
     ·rcases c0 with c0|c0
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases D with D|D
        ·linarith only[D,a5,bad62,c,c6,d9,e7,pluspolar62,q,r,score62,t,x,x1]
        ·rcases w2 with w2|w2
         ·rcases c7 with c7|c7
          ·linarith only[A,C,D,E,G,I,U,Xh,b3,bad62,c,c2,c7,d9,e7,n,pluspolar62,r,score62,t,v,x]
          ·rcases K with K|K
           ·linarith only[K,a5,bad62,c,c6,c7,d9,p,r,score62,x,x1]
           ·rcases d6 with d6|d6
            ·linarith only[C,E,G,K,U,V,a5,b3,bad62,c,c6,c7,d6,d9,n,p,pluspolar62,score62,v,x,x1]
            ·linarith only[D,E,G,K,U,bad62,c,c2,c3,c7,d6,d9,h,h3,n,old62,pluspolar62,r,score62,v,w2,x]
         ·linarith only[E,G,U,Xh,bad62,c,c6,d9,e7,n,pluspolar62,q,r,score62,t,v,w2,x,x1]
       ·rcases c7 with c7|c7
        ·linarith only[A,C,E,G,I,U,Xh,b0,b3,bad62,c,c0,c7,d9,n,plusaug8,pluspolar62,r,score62,t,v,x]
        ·rcases d6 with d6|d6
         ·linarith only[A,C,E,G,U,V,a9,b0,b3,bad62,c,c0,c6,c7,d6,d9,n,p,pluspolar62,score62,t,v,x,x1]
         ·linarith only[C,E,G,U,Xh,b0,b3,bad62,c,c0,c3,c7,d6,d9,h3,h9,n,old62,pluspolar62,r,score62,t,v,x]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases w2 with w2|w2
        ·rcases d6 with d6|d6
         ·linarith only[A,C,E,G,I,U,V,a5,b2,b3,bad62,c,d6,d9,n,pluspolar62,score62,t,v,w2,x]
         ·rcases D with D|D
          ·linarith only[D,a5,w2]
          ·rcases K with K|K
           ·linarith only[A,D,I,K,bad62,c,c2,c3,c6,d6,d9,h3,old62,r,score62,t,x,x1]
           ·linarith only[A,D,E,G,I,K,U,bad62,c,c2,c3,d6,d9,h,h3,n,old62,pluspolar62,r,score62,v,w2,x]
        ·linarith only[E,G,U,Xh,bad62,c,c6,d9,e7,n,pluspolar62,q,r,score62,t,v,w2,x,x1]
       ·rcases A2 with A2|A2
        ·rcases d6 with d6|d6
         ·linarith only[A,A2,M,V,Xh,b0,bad62,c0,c1,d4,d6,h,h3,old62,r,score62,t]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[F,d6,plusaug42]
          ·rcases D with D|D
           ·linarith only[D,E,G,U,Xh,a9,b0,bad62,c,c6,d9,h,h9,n,plusaug42,pluspolar62,r,t,v,x,x1]
           ·rcases K with K|K
            ·linarith only[K,bad62,c,c6,d9,plusaug42,plusaug8,r,score62,x,x1]
            ·linarith only[A,D,E,G,I,K,U,Xh,b0,bad62,c,c2,c3,d6,d9,n,old62,plusaug42,pluspolar62,r,score62,t,v,x]
          ·linarith only[bad62,c3,d6,d9,old62,plusaug23,plusaug42]
        ·rcases u5 with u5|u5
         ·linarith only[A,A2,M,V,Xh,b0,bad62,c,c1,d9,e7,h3,t,u5]
         ·rcases w2 with w2|w2
          ·rcases D with D|D
           ·linarith only[D,a5,w2]
           ·rcases c7 with c7|c7
            ·linarith only[A,C,D,E,G,I,U,Xh,b0,b3,bad62,c,c2,c7,d9,e7,n,pluspolar62,r,score62,t,v,x]
            ·rcases K with K|K
             ·linarith only[K,a5,bad62,c,c6,c7,d9,p,r,score62,x,x1]
             ·linarith only[A2,C,D,E,G,K,U,V,b2,b3,bad62,c,c2,c7,d9,h,n,p,pluspolar62,score62,v,w2,x]
          ·linarith only[A2,C,E,G,U,V,Xh,b2,b3,bad62,c,c6,d9,n,pluspolar62,q,r,score62,t,u5,v,w2,x1]
   ·rcases c with c|c|c
    ·rcases x1 with x1|x1
     ·linarith only[C,E,G,L,U,Xh,bad62,c,d2,d9,e2,h,n,p,q,v,x,x1]
     ·rcases c7 with c7|c7
      ·linarith only[A,I,V,Xh,b2,bad62,c,c6,c7,d9,e2,h,t,x,x1]
      ·linarith only[L,V,Xh,bad62,c,c6,c7,d9,e2,h,p,x,x1]
    ·rcases c7 with c7|c7
     ·linarith only[A,I,M,Xh,a1,bad62,c,c1,c7,d9,e2,e7,h,t,x]
     ·rcases x1 with x1|x1
      ·rcases B5 with B5|B5
       ·rcases u5 with u5|u5
        ·linarith only[B5,C,E,G,U,Xh,a1,b0,bad62,c,c1,c3,d2,e2,e7,h,h3,h9,n,u5,v,x1]
        ·linarith only[C,E,G,L,U,Xh,a1,bad62,c,c1,d2,e2,h,h3,n,q,u5,v,x1]
       ·linarith only[B5,L,M,Xh,a1,b0,bad62,c,c1,c3,d2,e2,e7,h,h3,h9,old62,x1]
      ·rcases u5 with u5|u5
       ·rcases d6 with d6|d6
        ·rcases j9 with j9|j9
         ·linarith only[A,I,Xh,a1,b0,bad62,c,c1,c3,c6,d6,e2,h,h3,j9,old62,u5,x1]
         ·rcases B5 with B5|B5
          ·linarith only[A,B5,I,V,Xh,a1,b0,bad62,c,c1,c3,c6,d6,e2,h,h3,j9,x1]
          ·linarith only[A,B5,I,L,Xh,a1,b0,bad62,c,c1,c3,c6,e2,e7,h,h3,old62,x1]
        ·linarith only[Xh,a1,bad62,c,c1,c3,c6,c7,d6,e2,h,h3,old62,t,x,x1]
       ·linarith only[A,I,L,Xh,a1,bad62,c,c1,c6,c7,d9,e2,h,p,t,u5,x1]
    ·rcases x1 with x1|x1
     ·linarith only[C,E,G,U,Xh,a5,bad62,c,d2,d9,e2,h,n,q,r,score62,v,x,x1]
     ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
      ·linarith only[A,C,E,F,G,I,M,V,Xh,a5,b2,bad62,c,c6,d4,d9,n,old62,plusaug42,score62,x,x1]
      ·linarith only[A,C,E,G,I,U,Xh,b0,bad62,c,c1,d9,h,n,p,plusaug42,r,score62,v,x]
      ·rcases c7 with c7|c7
       ·linarith only[c7,plusaug42,plusaug8]
       ·rcases u5 with u5|u5
        ·linarith only[A,C,E,G,a5,b0,bad62,c,c1,c3,c6,c7,d9,h3,n,old62,plusaug42,score62,u5,x1]
        ·linarith only[C,E,G,V,a5,bad62,c,c6,c7,d9,n,p,r,score62,u5,x1]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65nq (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
 0≤7*k-3*l-6*s+1*a+3*d-1*(a%2)+25*i-1*b+3*P-2*R+2*w:=by
 have old62:=row_q r pr
 simp only[grade] at old62
 have score62:=row62q r pr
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
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine tree65nq (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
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
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tu;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ex r45;omega
 ·clear * - na r32;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r0 r29;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
