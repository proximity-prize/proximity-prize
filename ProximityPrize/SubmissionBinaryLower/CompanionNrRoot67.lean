import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67NrRoot {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (r:0≤ -a+o+yy-R+g-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (c2:0≤ -d∨0≤ -1+d)
 (n2:0≤ -k-2*o-2*R∨0≤ -4+k+2*o+2*R)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusmn6795:0≤ 0-(g-yy-rA)∨0≤ (g-yy-rA)-(2))
 (plusparK2:0≤ -k∨0≤ k-2)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 2-rem67)
 (plusrr4:0≤ Pay-(0)∨0≤ (-2)-R+T):
 0≤4*k-1*s+1*a-1*d+3*o-1*z+19*i-7*b+4*yy-2*R+4*H+5*T+2*v+2*Pay:=by
 by_contra! bad62
 rcases e9 with e9|e9
 ·rcases A with A|A
  ·rcases e1 with e1|e1
   ·linarith only[A,a9,d4,e1,e2]
   ·rcases c with c|c|c
    ·rcases plusrr4 with plusrr4|plusrr4
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases c2 with c2|c2
       ·rcases n4 with n4|n4
        ·linarith only[M,a0,a4,bad62,c,c2,c9,j,n4,p,plusaug24,plusrr4,r,w]
        ·rcases plusparK2 with plusparK2|plusparK2
         ·linarith only[K,M,a4,b1,b9,bad62,c,e0,e1,j,n4,p,plusaug24,plusparK2,plusrr4,r]
         ·rcases d6 with d6|d6
          ·linarith only[A,L,M,N,a4,a9,bad62,c,c2,d2,d6,e9,j,plusaug24,plusparK2,plusrcap,plusrhi]
          ·linarith only[A,L,M,U,a4,a9,bad62,c,c2,d2,d6,e9,j,p,plusaug24,plusparK2,plusrcap,plusrhi]
       ·linarith only[M,Q,a4,bad62,c,c2,d2,d4,e9,j,p,plusaug24,plusrcap,plusrhi,w]
      ·rcases c2 with c2|c2
       ·rcases plusintO2 with plusintO2|plusintO2
        ·rcases n4 with n4|n4
         ·rcases c1 with c1|c1|c1
          ·linarith only[K,a0,a4,bad62,c,c1,c9,d2,e9,j,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
          ·linarith only[a4,bad62,c,c1,c9,j,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,w]
          ·rcases d6 with d6|d6
           ·linarith only[L,a0,a4,bad62,c,c1,c2,c9,d4,d6,j,n4,plusaug23,plusaug24,plusrr4,r,w]
           ·linarith only[L,U,a0,a4,bad62,c,c1,c2,c9,d6,j,n4,plusaug23,plusaug24,plusrr4,r,w]
         ·rcases d6 with d6|d6
          ·linarith only[A,K,L,N,a4,a9,bad62,c,d6,e0,e1,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r]
          ·linarith only[A,K,L,N,U,a4,a9,bad62,c,d6,e0,e1,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r]
        ·linarith only[Q,a4,bad62,c,c2,d2,d4,e9,j,p,plusaug23,plusaug24,plusintO2,plusrcap,plusrhi]
       ·linarith only[Q,a4,bad62,c,c2,d2,d4,e9,j,p,plusaug23,plusaug24,plusrcap,plusrhi,w]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·linarith only[M,N,Q,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w]
      ·linarith only[N,Q,a4,b1,b8,b9,bad62,c,d2,d4,e1,e9,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w]
    ·rcases plusrr4 with plusrr4|plusrr4
     ·rcases d6 with d6|d6
      ·rcases n2 with n2|n2
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[A,L,M,a1,a4,a9,b1,b9,bad62,c,d2,d6,e1,e9,j,n2,p,plusaug24,plusrr4,w]
        ·rcases n4 with n4|n4
         ·rcases c1 with c1|c1|c1
          ·linarith only[A,L,a0,a1,a4,a9,bad62,c,c1,c9,d2,d6,e9,j,n4,p,plusaug24,plusrr4,r,w]
          ·linarith only[A,L,a1,a4,a9,bad62,c,c1,c9,d2,d6,e9,j,n4,p,plusaug23,plusaug24,plusrr4,r,w]
          ·linarith only[L,a0,a1,a4,bad62,c,c1,c9,d2,d4,d6,e1,e9,j,n4,plusaug23,plusaug24,plusrr4,r,w]
         ·linarith only[A,K,L,N,a1,a4,a9,bad62,c,d2,d6,e0,e1,e9,n4,p,plusaug23,plusaug24,plusrr4,r,w]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[K,L,M,Q,a0,a1,a4,bad62,c,d2,d6,e9,j,n2,p,plusaug24,plusrr4,r,w]
        ·linarith only[K,Q,a0,a1,a4,bad62,c,d2,d4,e9,j,n2,p,plusaug23,plusaug24,plusrcap,plusrhi,r,w]
      ·rcases n2 with n2|n2
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[A,L,M,U,a1,a4,a9,bad62,c,d2,d6,e1,e9,j,n2,p,plusaug24,plusrr4,w]
        ·rcases n4 with n4|n4
         ·rcases c1 with c1|c1|c1
          ·linarith only[A,L,U,a0,a1,a4,a9,bad62,c,c1,c9,d2,d6,e9,j,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
          ·linarith only[A,L,U,a1,a4,a9,bad62,c,c1,c9,d2,d6,e9,j,n4,p,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
          ·linarith only[A,L,U,a0,a1,a4,a9,bad62,c,c1,c9,d2,d6,e9,j,n2,n4,plusaug23,plusaug24,plusrr4,r,w]
         ·linarith only[A,K,L,N,U,a1,a4,a9,bad62,c,d2,d6,e0,e1,e9,n4,p,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases n4 with n4|n4
         ·linarith only[M,a0,a1,a4,bad62,c,c9,d2,e9,j,n2,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
         ·linarith only[A,K,L,M,U,a1,a4,a9,bad62,c,d2,d6,e0,e1,e9,j,n2,n4,p,plusaug24,plusrcap,plusrhi,r]
        ·linarith only[K,Q,a0,a1,a4,bad62,c,d2,d4,e9,j,n2,p,plusaug23,plusaug24,plusrcap,plusrhi,r,w]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·linarith only[M,N,Q,a1,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w]
      ·linarith only[N,Q,a1,a4,b1,b8,b9,bad62,c,d2,d4,e1,e9,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w]
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases plusrr4 with plusrr4|plusrr4
      ·rcases d6 with d6|d6
       ·rcases g5 with g5|g5
        ·linarith only[A,L,a9,b1,b9,d6,e1,g5,p,w]
        ·rcases c2 with c2|c2
         ·rcases n4 with n4|n4
          ·linarith only[L,M,Q,a0,a4,b0,bad62,c,c2,c9,d6,g5,j,n4,p,plusaug24,plusrr4,r]
          ·rcases plusparK2 with plusparK2|plusparK2
           ·linarith only[K,M,a4,b0,bad62,c,e0,e1,g5,j,n4,p,plusaug24,plusparK2,plusrr4,r]
           ·linarith only[A,L,M,N,Q,a4,a9,b0,bad62,c,c2,d2,d6,e9,plusaug24,plusparK2,plusrcap,plusrhi]
         ·linarith only[M,a4,b0,bad62,c,c2,d2,e9,j,p,plusaug24,plusrcap,plusrhi,w]
       ·rcases c2 with c2|c2
        ·rcases n2 with n2|n2
         ·linarith only[A,L,M,U,a4,a9,b0,bad62,c,d2,d4,d6,e9,j,n2,p,plusaug24,plusrr4,w]
         ·rcases n4 with n4|n4
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·linarith only[A,L,M,U,a0,a4,b0,bad62,c,c2,c9,d6,j,n2,n4,p,plusaug24,pluspolar62,plusrcap,plusrhi,plusrr4,r]
           ·linarith only[A,L,M,U,a0,a4,b0,bad62,c,c2,d2,d6,e2,e9,j,n2,plusaug24,pluspolar62,plusrcap,plusrhi]
          ·rcases plusparK2 with plusparK2|plusparK2
           ·linarith only[K,M,a4,b0,b1,b9,bad62,c,e0,e1,j,n4,p,plusaug24,plusparK2,plusrr4,r]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[A,K,L,M,U,a4,b0,bad62,c,c2,d2,d6,e0,e9,j,n4,plusaug24,plusparK2,pluspolar62,plusrcap,plusrhi,plusrr4,r]
            ·linarith only[A,L,M,U,a0,a4,b0,bad62,c,c2,d2,d6,e2,e9,j,n2,plusaug24,pluspolar62,plusrcap,plusrhi]
        ·linarith only[M,a4,b0,bad62,c,c2,d2,e9,j,p,plusaug24,plusrcap,plusrhi,w]
      ·linarith only[M,N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w]
     ·rcases plusrr4 with plusrr4|plusrr4
      ·rcases d6 with d6|d6
       ·rcases c1 with c1|c1|c1
        ·linarith only[A,K,L,Q,a0,a4,a9,b0,bad62,c,c1,d6,j,p,plusaug24,plusrr4,r,w]
        ·rcases n4 with n4|n4
         ·rcases c2 with c2|c2
          ·linarith only[A,L,a4,a9,b0,bad62,c,c1,c2,c9,d6,j,n4,p,plusaug23,plusaug24,plusrr4,r]
          ·linarith only[a4,b0,bad62,c,c2,d2,e9,j,p,plusaug23,plusaug24,plusrcap,plusrhi,w]
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[A,K,L,N,a4,b0,bad62,c,d2,d6,e0,e1,e9,n4,p,plusaug23,plusaug24,pluspolar62,plusrcap,plusrhi,plusrr4,r]
          ·linarith only[A,L,N,a4,a9,b0,bad62,c,d2,d4,d6,e0,e1,e9,n4,p,plusaug23,plusaug24,pluspolar62,plusrr4]
        ·linarith only[K,L,a0,a4,b0,bad62,c,c1,d4,d6,e1,j,plusaug23,plusaug24,plusrr4,r,w]
       ·rcases c1 with c1|c1|c1
        ·linarith only[A,K,L,U,a0,a4,a9,b0,bad62,c,c1,d2,d6,e9,j,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
        ·rcases n4 with n4|n4
         ·rcases c2 with c2|c2
          ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
           ·linarith only[U,plusaug24,plusaug42]
           ·linarith only[A,L,U,a4,a9,bad62,c,c1,c2,c9,d2,d6,e9,j,n4,p,plusaug23,plusaug24,plusaug42,plusrcap,plusrhi,plusrr4,r]
           ·linarith only[A,L,U,a4,a9,b0,bad62,c,c1,c2,c9,d6,j,n4,p,plusaug23,plusaug24,plusaug42,plusrr4,r]
          ·linarith only[a4,b0,bad62,c,c2,d2,e9,j,p,plusaug23,plusaug24,plusrcap,plusrhi,w]
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[A,K,L,N,U,a4,b0,bad62,c,d2,d6,e0,e1,e9,n4,p,plusaug23,plusaug24,pluspolar62,plusrcap,plusrhi,plusrr4,r]
          ·linarith only[A,L,U,a4,a9,b0,bad62,c,c1,d2,d6,e0,e9,j,n4,p,plusaug23,plusaug24,pluspolar62,plusrcap,plusrhi,plusrr4]
        ·linarith only[A,K,L,U,a0,a4,a9,b0,bad62,c,c1,d2,d6,e9,j,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
      ·linarith only[N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e1,e9,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w]
  ·rcases g5 with g5|g5
   ·rcases d6 with d6|d6
    ·linarith only[L,Q,b1,b9,d6,g5,plusaug8]
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases n2 with n2|n2
      ·rcases e1 with e1|e1
       ·rcases c with c|c|c
        ·linarith only[a0,a4,b1,b9,bad62,c,d2,e1,e2,e9,g5,j,p,plusaug24,plusrcap,plusrhi]
        ·linarith only[Q,a0,a1,a4,b1,b8,b9,bad62,c,d2,e1,e2,e9,g5,j,p,plusaug24,plusrcap,plusrhi]
        ·linarith only[A,L,a0,a4,b1,b9,bad62,c,d0,d2,d6,e1,e2,e9,g5,j,p,plusaug24,plusrcap,plusrhi]
       ·rcases c with c|c|c
        ·linarith only[Q,a4,b1,b8,b9,bad62,c,d2,e1,e9,g5,j,n2,p,plusaug24,plusrcap,plusrhi,w]
        ·linarith only[N,Q,a1,a4,b1,b8,b9,bad62,c,d2,e1,e9,g5,n2,p,plusaug24,plusrcap,plusrhi,w]
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·linarith only[Q,U,b1,b8,b9,e1,g5,n2,p,plusaug41,w]
         ·linarith only[A,L,N,a4,b1,b8,b9,bad62,c,d0,d2,d6,e9,g5,n2,p,plusaug24,plusaug41,plusrcap,plusrhi,w]
         ·linarith only[A,N,Q,a4,b1,b8,b9,bad62,c,d0,d2,e1,e9,g5,n2,p,plusaug24,plusaug41,plusrcap,plusrhi]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases c with c|c|c
        ·linarith only[L,M,U,a0,a4,b1,b9,bad62,c,d6,g5,j,n,p,plusaug24,pluspolar62,plusrcap,plusrhi,q,w]
        ·linarith only[L,M,U,a0,a1,a4,b1,b9,bad62,c,d6,g5,j,n,n2,p,plusaug24,pluspolar62,plusrcap,plusrhi,q,w]
        ·rcases plusmn6795 with plusmn6795|plusmn6795
         ·linarith only[A,L,M,U,a0,a4,b1,b9,bad62,c,d6,d7,g5,j,p,plusaug24,plusmn6795,pluspolar62,plusrcap,plusrhi,q,w]
         ·linarith only[A,L,M,a0,a4,b1,b9,bad62,c,d0,d2,d6,g5,j,n,p,plusaug24,plusmn6795,plusrcap,plusrhi,w]
       ·rcases c with c|c|c
        ·linarith only[L,M,U,a0,a4,b1,b9,bad62,c,d6,g5,j,n,n2,p,plusaug24,pluspolar62,plusrcap,plusrhi,q,w]
        ·linarith only[L,M,U,a0,a1,a4,bad62,c,d2,d6,e9,g5,j,n,n2,p,plusaug24,pluspolar62,plusrcap,plusrhi,q,w]
        ·rcases plusintO2 with plusintO2|plusintO2
         ·rcases plusmn6795 with plusmn6795|plusmn6795
          ·linarith only[A,L,M,U,a0,a4,bad62,c,d6,d7,g5,j,n2,p,plusaug24,plusintO2,plusmn6795,pluspolar62,plusrcap,plusrhi,q,w]
          ·linarith only[A,L,M,a0,a4,b1,b9,bad62,c,d0,d2,d6,g5,j,n,p,plusaug24,plusmn6795,plusrcap,plusrhi,w]
         ·linarith only[A,L,M,N,a4,bad62,c,d0,d2,d6,e9,g5,j,p,plusaug24,plusintO2,plusrcap,plusrhi,w]
     ·rcases c1 with c1|c1|c1
      ·rcases c with c|c|c
       ·linarith only[a4,bad62,c,c1,d2,e9,g5,j,p,plusaug24,plusaug8,plusrcap,plusrhi,w]
       ·linarith only[Q,a0,a1,a4,b1,b8,b9,bad62,c,c1,d2,e9,g5,j,p,plusaug24,plusrcap,plusrhi,w]
       ·linarith only[A,L,a4,b1,b9,bad62,c,c1,d0,d2,d6,e9,g5,j,p,plusaug24,plusaug8,plusrcap,plusrhi,w]
      ·rcases e1 with e1|e1
       ·linarith only[b1,b9,c1,e1,e2,plusaug20]
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·linarith only[U,plusaug24,plusaug41]
        ·rcases c with c|c|c
         ·linarith only[A,L,N,a4,b1,b9,bad62,c,d0,d2,d6,e9,g5,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,w]
         ·linarith only[A,L,N,a1,a4,b1,b8,b9,bad62,c,d0,d2,d6,e9,g5,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,w]
         ·linarith only[A,L,N,a4,b1,b9,bad62,c,d0,d2,d6,e9,g5,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,w]
        ·rcases c with c|c|c
         ·linarith only[a4,bad62,c,d2,e1,e9,g5,j,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi]
         ·linarith only[N,Q,a1,a4,b8,bad62,c,d2,e1,e9,g5,j,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi]
         ·linarith only[A,L,N,a4,bad62,c,d0,d2,d6,e1,e9,g5,j,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi]
      ·rcases c with c|c|c
       ·linarith only[L,U,a0,a4,a9,b1,b9,bad62,c,c1,d6,g5,j,n,plusaug23,plusaug24,plusrcap,plusrhi,q,w]
       ·linarith only[L,U,a1,a4,a9,b1,b8,b9,bad62,c,c1,d6,g5,j,n,plusaug23,plusaug24,plusaug8,plusrcap,plusrhi,q,w]
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·linarith only[U,plusaug24,plusaug41]
        ·linarith only[A,L,N,a4,a9,b1,b9,bad62,c,c1,d0,d6,g5,n,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,q,w]
        ·linarith only[A,L,U,a4,a9,b1,b9,bad62,c,c1,d6,g5,j,n,plusaug23,plusaug24,plusaug41,plusaug8,plusrcap,plusrhi,q]
   ·rcases c with c|c|c
    ·rcases plusrr4 with plusrr4|plusrr4
     ·rcases e1 with e1|e1
      ·linarith only[K,Q,a0,a4,b1,b9,bad62,c,d4,e1,e2,g5,j,plusaug23,plusrr4,r]
      ·rcases n2 with n2|n2
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[M,Q,a4,bad62,c,d2,d4,e9,g5,j,n2,p,plusaug24,plusrr4,w]
        ·rcases plusintO2 with plusintO2|plusintO2
         ·rcases n4 with n4|n4
          ·rcases c1 with c1|c1|c1
           ·linarith only[K,a0,a4,bad62,c,c1,d2,e9,g5,j,n2,p,plusaug24,plusrr4,r,w]
           ·linarith only[a4,bad62,c,c1,c9,j,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,w]
           ·linarith only[a4,bad62,c,c1,d2,d4,e9,g5,j,n2,plusaug23,plusaug24,plusintO2,plusrr4,w]
          ·linarith only[K,N,a4,bad62,c,e0,e1,g5,n4,plusaug23,plusaug24,plusintO2,plusrr4,r]
         ·linarith only[a4,bad62,c,d2,e9,j,n2,p,plusaug23,plusaug24,plusintO2,plusrr4,w]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases c2 with c2|c2
         ·rcases plusparK2 with plusparK2|plusparK2
          ·rcases n4 with n4|n4
           ·linarith only[M,a0,a4,bad62,c,c2,c9,j,n4,p,plusaug24,plusrr4,r,w]
           ·linarith only[K,M,a4,bad62,c,e0,e1,g5,j,n4,p,plusaug24,plusparK2,plusrr4,r]
          ·linarith only[M,a4,bad62,c,c2,d2,e9,g5,j,plusaug24,plusparK2,plusrcap,plusrhi]
         ·linarith only[M,Q,a4,bad62,c,c2,d2,d4,e9,j,p,plusaug24,plusrcap,plusrhi,w]
        ·linarith only[K,Q,a0,a4,bad62,c,d2,d4,e9,j,n2,p,plusaug23,plusaug24,plusrcap,plusrhi,r,w]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·linarith only[M,N,Q,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w]
      ·linarith only[N,Q,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w]
    ·rcases plusrr4 with plusrr4|plusrr4
     ·rcases e1 with e1|e1
      ·linarith only[K,Q,a0,a1,a4,b1,b9,bad62,c,d2,d4,e1,e2,e9,g5,j,plusaug23,plusrr4,r]
      ·rcases n2 with n2|n2
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[M,Q,a1,a4,bad62,c,d2,d4,e9,g5,j,n2,p,plusaug24,plusrr4,w]
        ·rcases plusintO2 with plusintO2|plusintO2
         ·rcases n4 with n4|n4
          ·rcases c1 with c1|c1|c1
           ·linarith only[K,a0,a1,a4,bad62,c,c1,d2,e9,g5,j,n2,p,plusaug24,plusrr4,r,w]
           ·linarith only[a1,a4,bad62,c,c1,c9,d2,e9,g5,j,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,w]
           ·linarith only[a1,a4,bad62,c,c1,d2,d4,e9,g5,j,n2,plusaug23,plusaug24,plusintO2,plusrr4,w]
          ·linarith only[K,N,a1,a4,bad62,c,d2,e0,e1,e9,g5,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r]
         ·linarith only[a1,a4,bad62,c,d2,e9,g5,j,n2,p,plusaug23,plusaug24,plusintO2,plusrr4,w]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases n4 with n4|n4
         ·linarith only[M,a0,a1,a4,bad62,c,c9,d2,e9,g5,j,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
         ·linarith only[K,M,a1,a4,bad62,c,d2,e0,e1,e9,g5,j,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r]
        ·linarith only[K,Q,a0,a1,a4,bad62,c,d2,d4,e9,j,n2,p,plusaug23,plusaug24,plusrcap,plusrhi,r,w]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·linarith only[M,N,Q,a1,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w]
      ·linarith only[N,Q,a1,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w]
    ·rcases d6 with d6|d6
     ·rcases n4 with n4|n4
      ·rcases n2 with n2|n2
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusrr4 with plusrr4|plusrr4
         ·linarith only[M,Q,a4,b0,bad62,c,d2,d4,e9,g5,j,n2,p,plusaug24,plusrr4,w]
         ·linarith only[M,Q,a4,b0,b8,bad62,c,c9,d2,d4,e9,j,n2,n4,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
        ·rcases plusrr4 with plusrr4|plusrr4
         ·rcases c1 with c1|c1|c1
          ·linarith only[A,K,a0,a4,bad62,c,c1,d0,d2,d4,e9,g5,j,n2,p,plusaug24,plusrr4,r,w]
          ·rcases plusintO2 with plusintO2|plusintO2
           ·linarith only[a4,b0,bad62,c,c1,c9,g5,j,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,w]
           ·linarith only[L,N,Q,a4,b0,bad62,c,d2,d6,e9,j,n2,p,plusaug23,plusaug24,plusintO2,plusrr4,w]
          ·linarith only[A,L,a0,a4,bad62,c,c1,c9,d0,d2,d4,d6,e9,j,n2,n4,plusaug23,plusaug24,plusrr4,r,w]
         ·linarith only[N,Q,a4,b0,b8,bad62,c,c9,d2,d4,e9,j,n4,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
       ·rcases plusrr4 with plusrr4|plusrr4
        ·rcases c2 with c2|c2
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[L,M,Q,a0,a4,b0,bad62,c,c2,c9,d6,g5,j,n4,p,plusaug24,plusrr4,r]
          ·rcases c1 with c1|c1|c1
           ·linarith only[A,K,L,Q,a0,a4,bad62,c,c1,c2,d0,d2,d6,e9,j,n2,p,plusaug24,plusrcap,plusrhi,r]
           ·linarith only[a4,b0,bad62,c,c1,c2,c9,e2,j,n2,n4,p,plusaug23,plusaug24,plusrcap,plusrhi,r]
           ·linarith only[L,a0,a4,b0,bad62,c,c1,c2,c9,d2,d4,d6,e9,j,n2,n4,plusaug23,plusaug24,plusrcap,plusrhi,r]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[M,a4,b0,bad62,c,c2,d2,e9,j,p,plusaug24,plusrcap,plusrhi,w]
          ·linarith only[a4,b0,bad62,c,c2,d2,e9,j,p,plusaug23,plusaug24,plusrcap,plusrhi,w]
        ·linarith only[M,N,Q,a4,b0,b8,bad62,c,d2,d4,e9,j,n2,plusaug23,plusrcap,plusrhi,plusrr4,w]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases plusrr4 with plusrr4|plusrr4
        ·rcases e1 with e1|e1
         ·linarith only[A,K,Q,a0,a4,b1,b9,bad62,c,d0,d4,e1,e2,g5,j,plusaug24,plusrr4,r]
         ·rcases plusparK2 with plusparK2|plusparK2
          ·linarith only[K,M,a4,b0,bad62,c,e0,e1,g5,j,n4,p,plusaug24,plusparK2,plusrr4,r]
          ·linarith only[K,L,M,Q,a4,b0,bad62,c,d2,d6,e9,g5,j,plusaug24,plusparK2,plusrcap,plusrhi,plusrr4,r,w]
        ·linarith only[M,N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w]
       ·rcases plusrr4 with plusrr4|plusrr4
        ·rcases e1 with e1|e1
         ·linarith only[A,K,Q,a4,bad62,c,d0,d4,e0,e1,e2,g5,j,n4,plusaug23,plusaug24,plusrr4,r]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[U,plusaug24,plusaug42]
          ·linarith only[K,L,N,Q,a4,bad62,c,d6,e0,e1,g5,n4,p,plusaug23,plusaug24,plusaug42,plusrr4,r]
          ·linarith only[K,L,N,Q,a4,b0,bad62,c,d2,d6,e0,e9,g5,n4,plusaug23,plusaug24,plusaug42,plusrcap,plusrhi,plusrr4,r]
        ·linarith only[N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e0,e9,n4,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusrr4 with plusrr4|plusrr4
       ·rcases c2 with c2|c2
        ·rcases n4 with n4|n4
         ·linarith only[A,L,M,a0,a4,bad62,c,c2,c9,d0,d2,d6,e9,g5,j,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r]
         ·rcases e1 with e1|e1
          ·linarith only[A,K,Q,a0,a4,b1,b9,bad62,c,d0,d4,e1,e2,g5,j,plusaug24,plusrr4,r]
          ·rcases plusintO2 with plusintO2|plusintO2
           ·linarith only[K,M,a4,b0,bad62,c,e0,e1,g5,j,n4,plusaug24,plusintO2,plusrr4,r]
           ·rcases plusparK2 with plusparK2|plusparK2
            ·linarith only[K,M,a4,b0,bad62,c,e0,e1,j,n4,p,plusaug24,plusintO2,plusparK2,plusrr4,r]
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[A,L,M,N,a4,bad62,c,c2,d2,d6,e9,g5,j,p,plusaug24,plusaug42,plusparK2,plusrcap,plusrhi]
             ·linarith only[M,a4,bad62,c,c2,d2,e9,g5,j,p,plusaug24,plusaug42,plusparK2,plusrcap,plusrhi]
             ·linarith only[c2,plusaug42,plusintO2]
        ·linarith only[M,a4,b0,bad62,c,c2,d2,e9,j,p,plusaug24,plusrcap,plusrhi,w]
       ·linarith only[M,N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w]
      ·rcases c2 with c2|c2
       ·rcases plusrr4 with plusrr4|plusrr4
        ·rcases e1 with e1|e1
         ·linarith only[A,K,Q,a0,a4,bad62,c,d0,d4,e1,e2,g5,j,plusaug23,plusaug24,plusrr4,r]
         ·rcases c1 with c1|c1|c1
          ·linarith only[A,K,L,a0,a4,bad62,c,c1,d0,d2,d6,e9,g5,j,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
          ·rcases n4 with n4|n4
           ·linarith only[A,L,a4,bad62,c,c1,c2,c9,d0,d2,d6,e9,g5,j,n4,p,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r]
           ·rcases plusintO2 with plusintO2|plusintO2
            ·linarith only[K,a4,b0,bad62,c,e0,e1,g5,j,n4,plusaug23,plusaug24,plusintO2,plusrr4,r]
            ·linarith only[A,L,N,a4,bad62,c,d0,d2,d6,e0,e9,g5,n4,p,plusaug23,plusaug24,plusintO2,plusrcap,plusrhi]
          ·linarith only[A,K,L,U,a4,bad62,c,c1,d2,d6,e1,e9,j,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r,w]
        ·linarith only[N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w]
       ·linarith only[a4,b0,bad62,c,c2,d2,e9,j,p,plusaug23,plusaug24,plusrcap,plusrhi,w]
 ·linarith only[b3,d7,e9,n]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67NrRoot (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4≤Pay)
 (common67:d+2*min g g₁≤P)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤4*k-1*s+1*a-1*d+3*o-1*(a%2)+19*i-7*b+4*yy-2*R+4*H+5*T+2*v+2*Pay:=by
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
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 refine tree67NrRoot (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ez;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - na nb;omega
 ·clear * - r32;omega
 ·clear * - r20 r8;omega
 ·clear * - rootLoc;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
