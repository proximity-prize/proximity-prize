import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 200000000 in
private theorem tree64nr {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (W:0≤ 1-i-H)
 (d9:0≤ -H+e)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (f3:0≤ y)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (h1:0≤ rB)
 (e0:0≤ 1-rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug55:0≤ -(yr)+(-1)∨0≤ (yr)-(0))
 (plusaug8:0≤ 1+o)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscut10:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤17*k-3*l-19*s+4*a+7*d+1*o-4*z+60*i-8*b+8*yy+1*P-1*R+4*v:=by
 by_contra! bad62
 rcases e9 with e9|e9
 ·rcases j6 with j6|j6
  ·rcases d6 with d6|d6
   ·rcases A with A|A
    ·rcases C with C|C
     ·rcases c with c|c|c
      ·linarith only[A,B,C,F,J,M,Q,a3,a9,b0,b8,bad62,c,d2,d4,e2,e9,h1,j,j6,score62]
      ·linarith only[A,B,C,F,J,M,Q,a1,a3,a9,b0,b8,bad62,c,d2,d4,e2,e9,h1,j,j6,score62]
      ·rcases plusintD with plusintD|plusintD
       ·linarith only[A,a9,d4,e2,plusintD]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[B,C,F,J,L,M,N,Q,a9,b0,b8,bad62,c,d2,d6,e2,e9,h1,j6,plusaug31,plusintD,score62]
        ·linarith only[B,C,F,J,L,a0,b0,b3,b8,bad62,c,d2,d6,e2,e9,h1,j,j6,p,plusaug31,plusintD,score62]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases r9 with r9|r9
       ·rcases plusaug89 with plusaug89|plusaug89
        ·linarith only[A,B,C,F,M,Q,a0,a9,bad62,c8,d2,d4,e2,e9,h1,j,j6,n,plusaug24,plusaug89,r9]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[A,F,M,Q,a1,a9,b0,b8,bad62,c,d2,e9,h1,j,j6,plusaug24,plusaug89,r9]
         ·linarith only[A,B,C,F,L,M,Q,a9,b0,bad62,c,c8,d2,d6,e2,e9,h1,j,j6,n,plusaug24,plusaug89,r9]
       ·rcases plusaug89 with plusaug89|plusaug89
        ·rcases plusintD with plusintD|plusintD
         ·linarith only[A,a9,d4,e2,plusintD]
         ·linarith only[B,C,M,Q,a3,b0,bad62,c8,d2,d4,e9,j,n,plusaug24,plusaug89,plusintD,r9,w]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[A,B,C,F,M,Q,a1,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j,j6,n,plusaug24,plusaug89]
         ·linarith only[A,B,C,L,M,Q,a9,b0,b8,bad62,c,c8,d2,d6,e2,e9,h1,j,j6,n,plusaug24,plusaug89,r9]
      ·rcases c with c|c|c
       ·linarith only[A,B,C,F,a0,a3,a9,b0,bad62,c,c8,d2,e2,e9,h1,j,j6,n,plusaug23,plusaug24,score61]
       ·linarith only[A,B,C,F,Q,a0,a1,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j,j6,n,plusaug23,plusaug24]
       ·linarith only[A,B,C,L,Q,rowX63,a0,a9,b0,b8,bad62,c,c8,d6,e2,h1,j,j6,n,plusaug24,score62]
    ·rcases plusintD with plusintD|plusintD
     ·rcases c with c|c|c
      ·linarith only[A,a0,a3,b1,b9,bad62,c,d0,d2,d4,e2,e9,h1,j,j6,plusaug23,plusintD,score61]
      ·linarith only[A,a0,a1,a3,b1,b8,b9,bad62,c,d0,d2,d4,e2,e9,h1,j,j6,plusaug23,plusintD,score61]
      ·linarith only[A,L,rowX63,a0,a3,b1,b8,b9,bad62,c,d0,d4,d6,e2,h1,j,j6,plusintD,score62]
     ·rcases c with c|c|c
      ·rcases plusaug24 with plusaug24|plusaug24
       ·linarith only[F,K,M,Q,a0,a3,bad62,c,d2,d4,e9,j,plusaug24,plusintD,r,score61]
       ·linarith only[A,F,K,Q,a0,a3,b0,bad62,c,d0,d2,e9,h1,j,j6,plusaug23,plusaug24,r,score61]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·linarith only[F,M,Q,a1,a3,b0,b8,bad62,c,d2,d4,e9,h1,j,j6,plusaug24,plusintD,score61]
       ·linarith only[A,F,Q,a0,a1,a3,b0,b8,bad62,c,d0,d2,e9,h1,j,j6,plusaug23,plusaug24,score61]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases plusaug89 with plusaug89|plusaug89
        ·linarith only[F,M,Q,a3,b0,bad62,c,d2,e2,e9,j,p,plusaug24,plusaug89,plusintD,score62]
        ·rcases C with C|C
         ·linarith only[B,C,F,J,L,M,Q,a9,b0,b3,bad62,c,d2,d6,e9,h1,j,j6,plusaug24,plusaug89,plusintD,score62]
         ·linarith only[B,C,F,L,M,Q,b0,b8,bad62,c,c8,d2,d6,e9,h1,j,j6,n,plusaug24,plusaug89,plusintD,score62]
       ·linarith only[A,F,L,Q,a0,a3,b0,bad62,c,d0,d2,d6,e2,e9,h1,j,j6,plusaug23,plusaug24,score62]
   ·rcases A with A|A
    ·rcases n3 with n3|n3
     ·rcases C with C|C
      ·rcases c with c|c|c
       ·linarith only[A,B,C,F,J,M,Q,a3,a9,b0,b8,bad62,c,d2,d4,e2,e9,h1,j,j6,score62]
       ·linarith only[A,B,C,F,J,M,Q,a1,a3,a9,b0,b8,bad62,c,d2,d4,e2,e9,h1,j,j6,score62]
       ·rcases plusintD with plusintD|plusintD
        ·linarith only[A,a9,d4,e2,plusintD]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·rcases I with I|I|I
           ·rcases r7 with r7|r7
            ·linarith only[A,B,C,I,J,K,L,U,a0,b0,bad62,c,d2,d6,e2,e9,j,p,plusaug31,pluspolar62,r,r7,x]
            ·linarith only[A,B,C,I,J,L,M,U,b0,bad62,c,d2,d6,e2,e9,j,p,pluspolar62,r7,score62,x]
           ·linarith only[F,I,L,M,N,U,a3,b0,b8,bad62,c,d2,d6,e2,e9,j,plusaug31,plusintD,score62]
           ·linarith only[A,B,C,F,I,J,L,M,N,U,b0,b8,bad62,c,d2,d6,e2,e9,j,plusaug23,pluspolar62,score62]
          ·rcases b4 with b4|b4
           ·linarith only[A,F,L,M,U,a3,a9,b4,bad62,c,d2,d6,e9,h1,j,j6,p,pluspolar62,score62,w,x]
           ·rcases plusaug24 with plusaug24|plusaug24
            ·rcases r7 with r7|r7
             ·rcases c2 with c2|c2
              ·linarith only[A,F,L,U,a0,a3,a9,b4,bad62,c,c2,d2,d6,e9,h1,j,j6,plusaug24,plusaug31,pluspolar62,r7]
              ·linarith only[A,B,C,J,L,U,a0,b4,bad62,c,c2,d2,d6,e9,j,p,plusaug24,plusaug31,pluspolar62,r7,w,x]
             ·linarith only[A,B,C,F,J,L,M,U,a0,a3,b4,bad62,c,d2,d6,e9,j,p,plusaug24,pluspolar62,r7,x]
            ·linarith only[A,B,C,J,L,U,a0,b4,bad62,c,d2,d6,e9,h1,j,j6,p,plusaug23,plusaug24,plusaug31,pluspolar62,w,x]
         ·linarith only[B,C,F,J,L,a0,b0,b3,b7,b8,bad62,c,d2,d6,d9,e2,e9,h1,j,j6,n3,p,plusaug31,plusintD,score62]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases plusaug89 with plusaug89|plusaug89
        ·rcases plusintD with plusintD|plusintD
         ·linarith only[A,a9,d4,e2,plusintD]
         ·linarith only[B,C,F,M,Q,a3,bad62,c8,d2,d4,e9,j,n,plusaug24,plusaug89,plusintD,score61]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[A,B,C,F,M,Q,a1,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j,j6,n,plusaug24,plusaug89]
         ·rcases plusintD with plusintD|plusintD
          ·linarith only[A,a9,d4,e2,plusintD]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[A,B,C,L,M,N,b0,b7,b8,bad62,c,c8,d2,d6,d9,e2,e9,j,n,n3,p,plusaug24,plusaug31,pluspolar62,x]
            ·rcases b4 with b4|b4
             ·linarith only[A,B,C,L,M,U,a9,b4,bad62,c,c8,d6,h1,j,j6,n,p,plusaug31,pluspolar62,score62,w,x]
             ·linarith only[A,B,C,L,M,U,rowX63,b4,bad62,c,c8,d6,h1,j,j6,n,p,plusaug31,pluspolar62,score62,x]
           ·linarith only[B,C,L,U,rowX63,a0,b0,b8,bad62,c,c8,d2,d6,e9,h1,j,j6,n,plusaug24,plusaug31,plusaug89,plusintD,score62]
       ·rcases c with c|c|c
        ·linarith only[A,B,C,F,a0,a3,a9,b0,bad62,c,c8,d2,e2,e9,h1,j,j6,n,plusaug23,plusaug24,score61]
        ·linarith only[A,B,C,F,Q,a0,a1,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j,j6,n,plusaug23,plusaug24]
        ·rcases b4 with b4|b4
         ·linarith only[A,B,C,L,N,U,W,a9,b0,b4,b7,bad62,c,c8,d2,d6,e9,h1,j6,n,n3,p,plusaug23,plusaug24,score62,x]
         ·linarith only[A,B,C,L,U,W,a0,a9,b0,b4,b7,bad62,c,c8,d6,h1,j,j6,n,n3,p,plusaug24,score62,x]
     ·rcases C with C|C
      ·rcases c with c|c|c
       ·linarith only[A,B,C,F,J,M,Q,a3,a9,b0,b8,bad62,c,d2,d4,e2,e9,h1,j,j6,score62]
       ·linarith only[A,B,C,F,J,M,Q,a1,a3,a9,b0,b8,bad62,c,d2,d4,e2,e9,h1,j,j6,score62]
       ·rcases plusintD with plusintD|plusintD
        ·linarith only[A,a9,d4,e2,plusintD]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·rcases I with I|I|I
           ·linarith only[A,B,C,I,J,L,M,U,a0,b0,b7,bad62,c,d2,d6,d9,e2,e9,j,n3,p,plusaug31,pluspolar62,x]
           ·linarith only[F,I,L,M,N,U,a3,b0,b8,bad62,c,d2,d6,e2,e9,j,plusaug31,plusintD,score62]
           ·linarith only[A,B,C,F,I,J,L,M,N,U,b0,b8,bad62,c,d2,d6,e2,e9,j,plusaug23,pluspolar62,score62]
          ·rcases b4 with b4|b4
           ·linarith only[A,F,L,M,U,a3,a9,b4,bad62,c,d2,d6,e9,h1,j,j6,p,pluspolar62,score62,w,x]
           ·rcases plusaug24 with plusaug24|plusaug24
            ·rcases r7 with r7|r7
             ·rcases c2 with c2|c2
              ·linarith only[A,F,L,U,a0,a3,a9,b4,bad62,c,c2,d2,d6,e9,h1,j,j6,plusaug24,plusaug31,pluspolar62,r7]
              ·linarith only[A,B,C,J,L,U,a0,b4,bad62,c,c2,d2,d6,e9,j,p,plusaug24,plusaug31,pluspolar62,r7,w,x]
             ·linarith only[A,B,C,F,J,L,M,U,a0,a3,b4,bad62,c,d2,d6,e9,j,p,plusaug24,pluspolar62,r7,x]
            ·linarith only[A,B,C,J,L,U,a0,b4,bad62,c,d2,d6,e9,h1,j,j6,p,plusaug23,plusaug24,plusaug31,pluspolar62,w,x]
         ·linarith only[B,C,F,J,L,U,a0,b0,b3,b8,bad62,c,d2,d6,e2,e9,h1,j,j6,p,plusaug31,plusintD,score62]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases r9 with r9|r9
        ·rcases plusaug89 with plusaug89|plusaug89
         ·linarith only[A,B,C,F,M,Q,a0,a9,bad62,c8,d2,d4,e2,e9,h1,j,j6,n,plusaug24,plusaug89,r9]
         ·rcases c with c|c|c
          ·linarith only[c,plusaug89]
          ·linarith only[A,F,M,Q,a1,a9,b0,b8,bad62,c,d2,e9,h1,j,j6,plusaug24,plusaug89,r9]
          ·rcases plusintD with plusintD|plusintD
           ·linarith only[A,a9,d4,e2,plusintD]
           ·rcases c5 with c5|c5
            ·linarith only[A,B,C,L,M,U,rowX63,a9,bad62,c,c5,c8,d2,d6,e9,j,n,p,plusaug24,plusintD,r9]
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·linarith only[A,B,C,L,M,U,rowX63,bad62,c,c5,c8,d2,d6,e9,f3,h1,j,j6,n,p,plusaug24,plusaug89,plusintD,pluspolar62,r9]
             ·linarith only[A,B,C,L,U,b0,bad62,c,c5,c8,d6,f3,h1,j,j6,n,p,plusaug89,plusintD,pluspolar62,r9,score62]
        ·rcases plusaug89 with plusaug89|plusaug89
         ·rcases plusintD with plusintD|plusintD
          ·linarith only[A,a9,d4,e2,plusintD]
          ·linarith only[B,C,M,Q,a3,b0,bad62,c8,d2,d4,e9,j,n,plusaug24,plusaug89,plusintD,r9,w]
         ·rcases c with c|c|c
          ·linarith only[c,plusaug89]
          ·linarith only[A,B,C,F,M,Q,a1,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j,j6,n,plusaug24,plusaug89]
          ·rcases b4 with b4|b4
           ·linarith only[A,B,C,L,M,U,a9,b0,b4,b7,bad62,c,c8,d2,d6,d9,e9,h1,j,j6,n,n3,p,plusaug24,r9]
           ·linarith only[A,B,C,L,M,U,a9,b0,b4,bad62,c,c8,d6,e2,h1,j,j6,n,p,plusaug89,r9,score62]
       ·rcases c with c|c|c
        ·linarith only[A,B,C,F,a0,a3,a9,b0,bad62,c,c8,d2,e2,e9,h1,j,j6,n,plusaug23,plusaug24,score61]
        ·linarith only[A,B,C,F,Q,a0,a1,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j,j6,n,plusaug23,plusaug24]
        ·rcases b4 with b4|b4
         ·linarith only[A,B,C,L,N,U,a9,b0,b4,bad62,c,c8,d6,e2,h1,j6,n,p,plusaug24,score62,x]
         ·linarith only[A,B,C,L,U,W,a0,a9,b0,b4,b7,bad62,c,c8,d6,h1,j,j6,n,n3,p,plusaug24,score62,x]
    ·rcases plusintD with plusintD|plusintD
     ·rcases c with c|c|c
      ·linarith only[A,a0,a3,b1,b9,bad62,c,d0,d2,d4,e2,e9,h1,j,j6,plusaug23,plusintD,score61]
      ·linarith only[A,a0,a1,a3,b1,b8,b9,bad62,c,d0,d2,d6,e2,e9,h1,j,j6,plusaug23,plusintD,s3,score61]
      ·linarith only[A,L,a0,a3,a9,b1,b9,bad62,c,d0,d6,e2,h1,j,j6,n,plusaug23,plusintD,q,score61]
     ·rcases c with c|c|c
      ·rcases plusaug24 with plusaug24|plusaug24
       ·linarith only[F,K,M,Q,a0,a3,bad62,c,d2,d4,e9,j,plusaug24,plusintD,r,score61]
       ·linarith only[A,F,K,Q,a0,a3,b0,bad62,c,d0,d2,e9,h1,j,j6,plusaug23,plusaug24,r,score61]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·linarith only[F,M,Q,a1,a3,b0,b8,bad62,c,d2,d4,e9,h1,j,j6,plusaug24,plusintD,score61]
       ·linarith only[A,F,Q,a0,a1,a3,b0,b8,bad62,c,d0,d2,e9,h1,j,j6,plusaug23,plusaug24,score61]
      ·rcases h3 with h3|h3
       ·rcases C with C|C
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases n3 with n3|n3
          ·rcases r7 with r7|r7
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases I with I|I|I
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[A,B,C,I,J,K,L,N,U,b0,bad62,c,d6,h1,h3,j6,p,plusaug42,pluspolar62,r,r7,score62,x]
              ·linarith only[A,B,C,I,J,L,N,bad62,c,d6,e2,h1,h3,j,j6,n,p,plusaug42,pluspolar62,q,r7,score61,score62]
              ·linarith only[A,B,C,I,J,L,N,U,b0,bad62,c,d6,h1,h3,j,j6,n,p,plusaug42,pluspolar62,q,score62,x]
             ·linarith only[F,I,L,U,a3,b0,bad62,c,d2,d6,e2,e9,h3,j,plusaug23,plusaug31,score62,x]
             ·linarith only[A,B,C,I,J,L,N,U,b0,bad62,c,d2,d6,e9,h1,h3,j6,n,plusaug23,pluspolar62,q,r7,score62,x]
            ·rcases c2 with c2|c2
             ·linarith only[A,B,C,J,L,W,a0,b7,bad62,c,c2,d0,d6,e2,h3,j,n3,p,plusaug31,pluspolar62,score62,x]
             ·rcases b4 with b4|b4
              ·linarith only[B,C,J,L,U,b4,b7,bad62,c,d6,d9,h1,h3,j,j6,n3,p,plusaug31,pluspolar62,r7,score62,w,x]
              ·rcases I with I|I|I
               ·linarith only[A,B,C,I,J,L,U,b0,b4,bad62,c,d2,d6,e9,h3,j,n,p,pluspolar62,q,r7,x]
               ·linarith only[B,C,I,J,L,U,a3,b0,b4,bad62,c,c2,d6,h1,j,j6,plusaug31,pluspolar62,r7,score62,x]
               ·linarith only[A,B,C,I,J,L,N,U,b0,b4,bad62,c,d2,d6,e9,h3,plusaug23,pluspolar62,r7,score62,x]
           ·rcases b4 with b4|b4
            ·rcases plusaug24 with plusaug24|plusaug24
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases plusaug96 with plusaug96|plusaug96
               ·linarith only[B,C,J,M,b0,b3,bad62,c,d2,e2,e9,j,p,plusaug24,plusaug96,r7,score62,x]
               ·rcases plusaug84 with plusaug84|plusaug84
                ·linarith only[B,C,J,L,M,U,bad62,c,d6,e2,j,n,p,plusaug24,plusaug84,plusaug96,pluspolar62,q,r7,score62,x]
                ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[B,C,J,K,L,M,N,b0,bad62,c,d2,d6,e9,h1,j6,plusadv12,plusaug24,plusaug42,plusaug84,plusaug96,pluspolar62,r,x]
                  ·linarith only[C,J,L,M,U,a3,b0,b3,b7,bad62,c,d2,d6,d9,e9,j,n3,plusadv12,plusaug24,plusaug84,plusaug96,score62,x]
                  ·linarith only[A,B,C,J,L,M,N,b0,bad62,c,d6,e2,j,n,plusadv12,plusaug24,plusaug42,plusaug84,pluspolar62,q,score62,x]
                  ·linarith only[A,B,C,J,L,M,U,a0,b0,bad62,c,d2,d6,e2,e9,p,plusadv12,plusaug24,plusaug84,pluspolar62,score62,x]
                 ·linarith only[A,B,C,J,L,M,N,U,bad62,c,d6,e2,j,n,p,plusaug24,plusaug42,plusaug84,pluspolar62,q,score62,x]
                 ·linarith only[B,C,J,L,M,U,b0,bad62,c,d6,j,n,p,plusaug24,plusaug42,pluspolar62,q,r7,score62,x]
              ·linarith only[B,C,J,L,M,N,U,b4,bad62,c,d2,d6,e9,h3,j,p,plusaug24,plusaug31,pluspolar62,w,x]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases I with I|I|I
               ·linarith only[A,B,C,I,J,K,L,U,b0,bad62,c,d2,d6,e2,e9,j,n,p,plusaug24,pluspolar62,q,r,r7,x]
               ·linarith only[B,C,I,J,L,N,U,b0,b3,b4,bad62,c,d6,e2,plusaug24,plusaug31,r7,score62,x]
               ·linarith only[B,C,I,J,L,U,b0,bad62,c,d6,e2,j,n,plusaug23,plusaug24,pluspolar62,q,r7,score62,x]
              ·linarith only[L,U,a0,a3,b3,b4,bad62,c,d6,h1,h3,j,j6,plusaug24,pluspolar62,r7,score62,w,x]
            ·rcases plusaug24 with plusaug24|plusaug24
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases plusaug84 with plusaug84|plusaug84
               ·linarith only[B,C,J,L,M,U,b3,bad62,c,d2,d6,e2,e9,j,p,plusaug24,plusaug84,pluspolar62,r7,score62,x]
               ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[B,C,J,L,M,N,b0,b3,bad62,c,d2,d6,e9,h1,j6,p,plusadv12,plusaug24,plusaug42,plusaug84,score62,w,x]
                 ·linarith only[C,J,L,U,a3,b0,b2,b3,b7,bad62,c,d2,d6,d9,e9,j,n3,plusadv12,plusaug24,plusaug31,plusaug84,score62,x]
                 ·linarith only[A,B,C,J,L,M,N,b0,bad62,c,d6,e2,j,n,plusadv12,plusaug24,plusaug42,plusaug84,pluspolar62,q,score62,x]
                 ·linarith only[A,B,C,J,L,M,U,a0,b0,bad62,c,d2,d6,e2,e9,p,plusadv12,plusaug24,plusaug84,pluspolar62,score62,x]
                ·linarith only[A,B,C,J,L,M,N,U,bad62,c,d6,e2,j,n,p,plusaug24,plusaug42,plusaug84,pluspolar62,q,score62,x]
                ·linarith only[B,C,J,L,M,U,b0,bad62,c,d6,j,n,p,plusaug24,plusaug42,pluspolar62,q,r7,score62,x]
              ·linarith only[A,B,C,J,L,M,U,b4,bad62,c,d2,d6,e9,h3,j,n,p,plusaug24,pluspolar62,q,r7,x]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases I with I|I|I
               ·linarith only[A,B,C,I,J,K,L,U,b0,bad62,c,d2,d6,e2,e9,j,n,p,plusaug24,pluspolar62,q,r,r7,x]
               ·linarith only[B,C,I,J,L,U,b0,b3,bad62,c,d2,d6,e2,e9,j,plusaug23,plusaug24,plusaug31,r7,score62,x]
               ·linarith only[B,C,I,J,L,U,b0,bad62,c,d6,e2,j,n,plusaug23,plusaug24,pluspolar62,q,r7,score62,x]
              ·linarith only[B,C,J,L,U,a0,b4,bad62,c,d2,d6,e2,e9,h3,j,n,p,plusaug23,plusaug24,pluspolar62,q,r7,x]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases c2 with c2|c2
            ·linarith only[M,W,a0,b7,c2,e2,h3,n3,plusaug31]
            ·rcases r7 with r7|r7
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[L,W,b0,b7,d0,d6,h1,h3,j6,n3,plusadv12,plusaug31,r7]
               ·linarith only[L,U,a3,b0,bad62,c,c2,d2,d6,e9,h3,j,plusadv12,plusaug24,plusaug31,r7,score62,x]
               ·linarith only[A,B,C,J,L,N,W,b0,b7,bad62,c,d0,d6,h3,j,n,n3,plusadv12,plusaug24,pluspolar62,q,r7,w,x]
               ·linarith only[A,B,C,J,L,b0,b7,bad62,c,c2,d2,d6,d9,e9,n3,p,plusadv12,plusaug24,plusaug31,pluspolar62,r7,score62,w,x]
              ·rcases b4 with b4|b4
               ·linarith only[B,C,J,L,U,b4,b7,bad62,c,d6,d9,h1,h3,j,j6,n3,p,plusaug31,pluspolar62,r7,score62,w,x]
               ·linarith only[A,B,C,J,L,U,b0,b4,bad62,c,d2,d6,e9,h3,j,n,p,plusaug24,pluspolar62,q,r7,x]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·linarith only[A,B,C,J,L,M,U,b0,b7,bad62,c,d2,d6,d9,e2,e9,j,n,n3,p,plusaug24,pluspolar62,q,r7,x]
              ·rcases b4 with b4|b4
               ·linarith only[B,C,J,L,M,N,b3,b4,b7,bad62,c,d2,d6,d9,e9,h3,j,n3,p,plusaug24,plusaug31,pluspolar62,w,x]
               ·linarith only[A,B,C,J,L,M,U,b4,bad62,c,d2,d6,e9,h3,j,n,p,plusaug24,pluspolar62,q,r7,x]
           ·rcases b4 with b4|b4
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·linarith only[B,C,J,L,U,W,a0,b4,b7,bad62,c,d6,h1,h3,j,j6,n3,plusaug24,plusaug31,pluspolar62,score62,w,x]
             ·linarith only[L,U,a0,a3,b3,b4,bad62,c,d6,h1,h3,j,j6,plusaug24,plusaug31,pluspolar62,score62,w,x]
            ·rcases plusaug84 with plusaug84|plusaug84
             ·rcases I with I|I|I
              ·rcases pluspolar62 with pluspolar62|pluspolar62<;>linarith only[A,B,C,I,J,L,W,b4,b7,bad62,c,d0,d2,d6,e9,h1,h3,j,j6,n3,p,plusaug24,plusaug84,pluspolar62,x]
              ·linarith only[I,L,N,U,a3,b0,b4,bad62,c,d6,e2,h3,j,plusaug24,plusaug31,score62,x]
              ·linarith only[A,B,C,I,J,L,N,U,W,b3,b7,bad62,c,d2,d6,e2,e9,h3,n3,plusaug23,plusaug24,plusaug84,score62,x]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases I with I|I|I
               ·linarith only[A,B,C,I,J,L,N,U,W,b0,b4,b7,bad62,c,d6,j,n,n3,p,plusaug24,plusaug84,pluspolar62,q,x]
               ·linarith only[B,C,I,J,L,N,U,b0,b3,b4,bad62,c,d2,d6,e9,j,plusaug23,plusaug24,plusaug31,plusaug84,score62,x]
               ·linarith only[A,B,C,I,J,L,N,U,W,b0,b7,bad62,c,d2,d6,e9,j,n,n3,plusaug23,plusaug24,plusaug84,pluspolar62,q,x]
              ·rcases I with I|I|I
               ·linarith only[A,B,C,I,J,L,U,a0,b4,bad62,c,d6,h3,j,n,p,plusaug24,plusaug84,pluspolar62,q,w,x]
               ·linarith only[B,C,I,J,L,N,U,b0,b3,bad62,c,d2,d6,e9,j,plusaug23,plusaug24,plusaug31,plusaug84,pluspolar62,score62,x]
               ·linarith only[A,B,C,I,J,L,N,U,b4,bad62,c,d6,h3,j,n,plusaug23,plusaug24,plusaug84,pluspolar62,q,score62,x]
         ·linarith only[A,B,C,F,J,L,U,a0,b0,b3,bad62,c,d2,d6,e2,e9,h1,h3,j,j6,p,plusaug31,score62]
        ·linarith only[B,C,Q,a0,b0,b8,bad62,c,c8,d2,e2,e9,h1,h3,j,j6,n,p,plusaug23,score62,x]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases n3 with n3|n3
         ·rcases r7 with r7|r7
          ·rcases b4 with b4|b4
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases pluscut10 with pluscut10|pluscut10
             ·linarith only[A,L,M,N,U,a3,b0,b4,bad62,c,d6,h1,j6,plusaug31,pluscut10,pluspolar62,score62,w,x]
             ·rcases C with C|C
              ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,d0,d6,h1,h3,j6,p,pluscut10,plusintD,pluspolar62,score61,score62]
              ·linarith only[A,B,C,L,M,N,rowX63,b4,bad62,c,c8,d0,d6,h1,h3,j6,n,p,pluscut10,plusintD,pluspolar62,score62]
            ·rcases c2 with c2|c2
             ·rcases r9 with r9|r9
              ·linarith only[A,L,M,a3,a9,b4,bad62,c,c2,d6,h1,j,j6,p,pluspolar62,r9,score61,w]
              ·rcases plusaug24 with plusaug24|plusaug24
               ·rcases q4 with q4|q4
                ·linarith only[A,L,M,a3,a9,b4,bad62,c,d6,d7,h1,j,j6,p,plusaug24,plusintD,pluspolar62,q,q4,r9,w]
                ·linarith only[A,L,M,U,a3,a9,b4,bad62,c,c2,d2,d6,h1,j,j6,n,p,plusaug24,pluspolar62,q4,r9]
               ·linarith only[A,L,U,a0,a3,a9,b4,bad62,c,d6,h1,j,j6,n,plusaug23,plusaug24,pluspolar62,q,score61,w]
             ·linarith only[L,M,U,b4,c2,d6,h1,j6,pluspolar62,r7,w]
           ·rcases plusaug24 with plusaug24|plusaug24
            ·rcases q4 with q4|q4
             ·rcases C with C|C
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·rcases plusaug18 with plusaug18|plusaug18
                ·linarith only[A,B,C,J,L,M,N,b0,b4,bad62,c,d6,d7,h1,j6,p,plusaug18,plusaug24,plusaug31,pluspolar62,q,q4,score62,x]
                ·linarith only[A,B,C,F,J,L,N,b4,bad62,c,d6,d7,h1,h3,j,j6,p,plusaug18,plusaug24,plusaug31,plusintD,pluspolar62,q,q4]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[A,B,C,J,L,M,N,b0,b4,bad62,c,d6,d7,h1,j6,p,plusadv12,plusaug24,plusaug31,pluspolar62,q,q4,score62,x]
                ·linarith only[A,L,N,U,a3,b0,b1,b4,b9,bad62,c,d6,d7,plusadv12,plusaug24,plusaug31,q,q4,r7,score61,score62]
                ·rcases plusaug96 with plusaug96|plusaug96
                 ·linarith only[A,B,C,J,L,M,N,rowX63,b4,bad62,c,d6,d7,j,p,plusadv12,plusaug24,plusaug96,plusintD,pluspolar62,q,q4,score62]
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·linarith only[A,L,M,N,a3,b1,b4,b9,bad62,c,d6,d7,j,plusadv12,plusaug24,plusaug41,q,q4,score61,w]
                  ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,d0,d6,d7,h1,j6,p,plusaug24,plusaug41,plusaug96,pluspolar62,q,q4,w,x]
                  ·linarith only[A,B,C,F,J,L,N,b4,bad62,c,d6,d7,h1,j,j6,p,plusadv12,plusaug24,plusaug41,plusintD,pluspolar62,q,q4]
                ·linarith only[A,Q,a0,a3,b4,b8,bad62,c,d7,h1,j6,p,plusadv12,plusaug24,plusintD,q,q4,score61,w]
              ·linarith only[A,B,C,L,M,N,b4,b7,bad62,c,c8,d6,d7,d9,h1,j,j6,n,n3,p,plusaug31,q4,score62,w,x]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases C with C|C
               ·rcases c5 with c5|c5
                ·rcases r9 with r9|r9
                 ·linarith only[A,B,C,J,L,bad62,c,c5,d2,d6,h1,h3,j,j6,n,p,plusaug24,plusaug31,plusintD,pluspolar62,q4,r7,r9,score62]
                 ·rcases plusaug18 with plusaug18|plusaug18
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[B,C,J,L,M,N,b0,b4,bad62,c,d6,h1,j6,p,plusadv12,plusaug18,pluspolar62,r9,score62]
                   ·linarith only[A,L,M,N,U,a3,b0,b4,bad62,c,d6,plusadv12,plusaug18,plusaug31,r7,r9,score62]
                   ·linarith only[A,B,C,J,L,M,N,b0,b4,bad62,c,c5,d6,h3,n,p,plusadv12,plusaug18,plusaug24,pluspolar62,q,score62]
                   ·linarith only[A,B,C,J,L,M,U,b0,bad62,c,d2,d6,e9,h3,p,plusadv12,plusaug18,plusaug24,pluspolar62,r7,r9,score62]
                  ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                   ·linarith only[A,L,d6,h1,j6,plusaug18,plusaug42,r7]
                   ·linarith only[A,B,C,J,L,N,bad62,c,d6,e2,h1,j,j6,n,p,plusaug24,plusaug42,plusintD,pluspolar62,q,r7,r9,score62]
                   ·linarith only[plusaug18,plusaug42]
                ·rcases pluscut10 with pluscut10|pluscut10
                 ·rcases plusaug18 with plusaug18|plusaug18
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[B,C,J,L,M,N,b0,b4,bad62,c,d2,d6,j,n,p,plusadv12,plusaug18,plusaug24,plusaug31,pluspolar62,q4,score62,x]
                   ·linarith only[A,L,N,U,a3,b0,b1,b4,bad62,c,c5,d6,plusadv12,plusaug18,plusaug31,r7,score62,x]
                   ·linarith only[B,C,J,L,M,N,b0,b4,bad62,c,d2,d6,n,p,plusadv12,plusaug18,plusaug24,pluscut10,pluspolar62,q,q4,score62,x]
                   ·linarith only[A,B,C,J,L,M,U,b0,bad62,c,d2,d6,e9,n,p,plusadv12,plusaug18,plusaug24,plusaug31,pluspolar62,q4,score62,x]
                  ·linarith only[A,B,C,J,L,N,b0,b4,bad62,c,d2,d6,e9,h1,h3,j6,plusaug18,plusaug24,pluscut10,pluspolar62,r7,score61,score62]
                 ·rcases plusaug96 with plusaug96|plusaug96
                  ·linarith only[A,B,C,J,L,N,rowX63,b1,b9,bad62,c,d0,d6,h1,h3,j6,p,plusaug96,pluscut10,plusintD,pluspolar62,score62]
                  ·linarith only[A,B,C,J,L,M,N,bad62,c,d0,d6,h3,n,p,plusaug24,plusaug96,pluscut10,pluspolar62,q,score61]
               ·linarith only[A,B,C,L,M,N,b0,b4,b7,bad62,c,c8,d2,d6,d9,h1,j6,n,n3,p,plusaug24,plusaug31,pluspolar62,q4,score62,x]
              ·rcases c2 with c2|c2
               ·rcases C with C|C
                ·rcases r9 with r9|r9
                 ·rcases plusaug18 with plusaug18|plusaug18
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,d2,d6,h1,j6,n,p,plusadv12,plusaug18,plusaug24,plusaug31,pluspolar62,q4,r9,x]
                   ·linarith only[A,L,N,U,a3,b4,bad62,c,d6,plusadv12,plusaug18,plusaug31,r7,r9,score61,score62,x]
                   ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c2,d2,d6,j,n,p,plusadv12,plusaug18,plusaug24,pluspolar62,q4,score61]
                   ·linarith only[A,Q,a3,a9,bad62,c,c2,d2,n,p,plusadv12,plusaug18,plusaug24,q4,r9,score61]
                  ·rcases pluscut10 with pluscut10|pluscut10
                   ·linarith only[A,B,C,J,L,N,b4,bad62,c,d6,h1,j,j6,n,plusaug18,plusaug24,pluscut10,pluspolar62,q,r7,r9,score61]
                   ·linarith only[A,B,C,J,L,M,bad62,c,d0,d6,j,n,p,plusaug24,pluscut10,pluspolar62,q,r7,score61]
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c2,d2,d6,h1,h3,j6,n,p,plusadv12,plusaug24,plusaug31,pluspolar62,q4,r9]
                  ·linarith only[A,L,N,U,a3,b0,b4,bad62,c,d2,d6,e9,h1,j6,plusadv12,plusaug24,plusaug31,r7,r9,score62]
                  ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c2,d2,d6,j,n,p,plusadv12,plusaug24,pluspolar62,q,q4,r9]
                  ·linarith only[A,B,C,J,L,a0,a3,b4,bad62,c,c2,d2,d6,h1,j6,n,p,plusadv12,plusaug24,pluspolar62,q4,r7,r9]
                ·linarith only[A,B,C,L,M,N,b4,bad62,c,c2,c8,d6,h1,j,j6,n,p,plusaug31,score62,x]
               ·rcases plusaug96 with plusaug96|plusaug96
                ·linarith only[L,U,a0,a3,b4,bad62,c,c2,d2,d6,e9,h1,h3,j,j6,plusaug24,plusaug96,r7,w,x]
                ·rcases C with C|C
                 ·rcases r9 with r9|r9
                  ·rcases c5 with c5|c5
                   ·linarith only[B,C,J,L,U,a0,b4,bad62,c,c2,c5,d6,h1,j,j6,n,p,plusaug24,pluspolar62,q,r7,r9]
                   ·linarith only[A,B,C,J,L,N,U,bad62,c,c2,c5,d6,f3,j,n,p,plusaug24,pluspolar62,q,r7,r9,score61]
                  ·rcases plusaug55 with plusaug55|plusaug55
                   ·linarith only[C,J,L,M,U,d6,plusaug55,pluspolar62]
                   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                    ·linarith only[B,L,M,N,b0,b4,bad62,c,c2,d0,d6,h1,j6,n,plusadv12,plusaug24,plusaug55,plusaug96,pluspolar62,q,r9,w]
                    ·linarith only[A,L,M,N,U,a3,b0,b4,bad62,c,c2,d6,plusadv12,plusaug96,r7,r9,score62]
                    ·linarith only[A,B,L,M,N,b4,bad62,c,c2,d6,j,n,p,plusadv12,plusaug24,plusaug55,pluspolar62,q,r9,w]
                    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                     ·linarith only[A,B,L,U,b4,bad62,c,c2,d6,n,p,plusadv12,plusaug24,plusaug41,plusaug55,pluspolar62,q,r7,r9,w]
                     ·linarith only[A,B,L,U,b4,bad62,c,c2,d6,n,p,plusadv12,plusaug24,plusaug41,plusaug55,plusaug96,pluspolar62,q,r7,r9,w]
                     ·linarith only[A,B,L,U,b4,bad62,c,c2,d6,j,n,p,plusadv12,plusaug24,plusaug41,plusaug55,pluspolar62,q,r7,r9]
                 ·linarith only[B,C,L,M,N,U,b4,b7,bad62,c,c2,c8,d6,d9,n,n3,p,plusaug24,plusaug96,pluspolar62,q,score62,w,x]
            ·rcases plusaug96 with plusaug96|plusaug96
             ·linarith only[A,L,a0,a3,b4,bad62,c,d0,d6,h1,h3,j,j6,plusaug24,plusaug96,score62,w,x]
             ·rcases C with C|C
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·linarith only[A,B,C,J,L,N,b4,bad62,c,d0,d6,h1,h3,j6,n,p,plusaug23,plusaug24,plusaug96,pluspolar62,q,w,x]
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[U,plusaug24,plusaug41]
                ·linarith only[A,B,C,J,L,N,U,b4,bad62,c,d6,h1,h3,j6,n,plusaug23,plusaug24,plusaug41,plusaug96,pluspolar62,q,w,x]
                ·rcases I with I|I|I
                 ·linarith only[A,B,C,I,J,L,U,b4,bad62,c,d6,h1,j,j6,n,p,plusaug24,plusaug41,pluspolar62,q,score61]
                 ·linarith only[A,I,L,N,U,a3,b0,b4,bad62,c,d6,e2,plusaug24,plusaug96,r7,score61,score62]
                 ·linarith only[A,B,C,I,J,L,U,b4,bad62,c,d6,h1,j,j6,n,plusaug23,plusaug24,plusaug41,pluspolar62,q,score61]
              ·linarith only[A,B,C,L,N,U,b4,bad62,c,c8,d6,h1,h3,j6,n,p,plusaug24,plusaug96,score62,w,x]
          ·rcases C with C|C
           ·rcases plusaug96 with plusaug96|plusaug96
            ·linarith only[B,C,F,J,M,Q,a0,b3,b8,bad62,c,d2,e2,e9,h1,h3,j,j6,plusaug96,r7,score62]
            ·rcases b4 with b4|b4
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·linarith only[B,C,F,J,L,M,U,b4,bad62,c,d6,h1,h3,j,j6,n,p,plusaug96,pluspolar62,q,r7,score62,x]
              ·rcases I with I|I|I
               ·linarith only[I,L,M,U,a3,a9,b4,bad62,c,d6,h1,j,j6,n,p,pluspolar62,q,r7,score61,w]
               ·linarith only[A,F,I,L,M,N,U,a3,b0,b3,b4,bad62,c,d2,d6,e2,e9,plusaug96,r7,score62]
               ·linarith only[I,L,M,N,U,a3,a9,b4,bad62,c,d6,n,plusaug23,pluspolar62,q,r7,score61]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·linarith only[B,C,J,L,M,U,b4,bad62,c,d6,e2,h1,h3,j,j6,n,p,plusaug23,plusaug96,pluspolar62,q,r7,x]
              ·rcases I with I|I|I
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[B,C,I,J,L,M,N,b4,bad62,c,d0,d2,d6,e9,h1,h3,j6,plusadv12,plusaug96,pluspolar62,r7,w,x]
                ·linarith only[A,F,I,L,M,N,U,a3,b0,b4,bad62,c,d2,d6,e9,h3,plusadv12,plusaug96,score62]
                ·linarith only[B,C,I,J,L,M,N,b4,bad62,c,d6,j,n,p,plusadv12,pluspolar62,q,r7,score61]
                ·rcases pluscut10 with pluscut10|pluscut10
                 ·rcases r9 with r9|r9
                  ·rcases c5 with c5|c5
                   ·rcases plusaug18 with plusaug18|plusaug18
                    ·linarith only[I,U,a0,a3,a9,bad62,c,c5,j,n,p,plusadv12,plusaug18,pluspolar62,q,r7,r9,score61]
                    ·linarith only[F,I,L,M,U,a0,b4,bad62,c,d6,n,p,plusadv12,plusaug18,pluscut10,pluspolar62,q,r7,r9]
                   ·linarith only[F,I,M,U,a9,b8,bad62,c,c5,e2,f3,h1,j,j6,n,plusadv12,pluscut10,q,r7,r9]
                  ·rcases plusaug55 with plusaug55|plusaug55
                   ·linarith only[C,J,L,M,U,d6,plusaug55,pluspolar62]
                   ·rcases plusaug84 with plusaug84|plusaug84
                    ·rcases plusaug18 with plusaug18|plusaug18
                     ·linarith only[I,M,Q,a0,a3,a9,bad62,c,j,n,p,plusaug18,plusaug84,pluspolar62,q,r7,r9]
                     ·rcases c2 with c2|c2
                      ·linarith only[B,C,I,J,M,Q,a9,b8,bad62,c,c2,e2,h1,j,j6,n,pluscut10,q,r7,r9]
                      ·linarith only[B,I,M,U,a3,b4,bad62,c,c2,j,n,p,plusadv12,plusaug18,plusaug55,pluscut10,pluspolar62,q,r9]
                    ·linarith only[B,I,M,U,a0,b4,bad62,c,j,n,p,plusadv12,plusaug55,plusaug84,pluscut10,pluspolar62,q,r9,w]
                 ·rcases c5 with c5|c5
                  ·linarith only[A,B,C,I,J,L,M,U,a0,b4,bad62,c,c5,d6,e2,n,p,plusadv12,pluscut10,pluspolar62,q]
                  ·linarith only[A,B,C,I,J,L,M,U,a0,bad62,c,c5,d6,e2,f3,n,p,plusadv12,pluscut10,pluspolar62,q,r7]
               ·linarith only[A,F,I,L,M,N,U,a3,b0,b4,bad62,c,d2,d6,e2,e9,h3,plusaug96,score62]
               ·linarith only[B,C,I,J,L,M,U,b4,bad62,c,d6,j,n,plusaug23,pluspolar62,q,r7,score61]
           ·linarith only[B,C,M,N,Q,b8,bad62,c,c8,d2,e2,e9,h1,h3,j,j6,n,p,plusaug23,r7,x]
         ·rcases b4 with b4|b4
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·rcases pluscut10 with pluscut10|pluscut10
            ·linarith only[A,L,M,N,a3,b0,b4,b7,bad62,c,d6,d9,h1,j6,n3,plusaug31,pluscut10,pluspolar62,score62,w,x]
            ·rcases C with C|C
             ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,d0,d6,h1,h3,j6,p,pluscut10,plusintD,pluspolar62,score61,score62]
             ·linarith only[A,B,C,L,M,N,rowX63,b4,bad62,c,c8,d0,d6,h1,h3,j6,n,p,pluscut10,plusintD,pluspolar62,score62]
           ·rcases r9 with r9|r9
            ·linarith only[L,M,U,a3,a9,b4,bad62,c,d6,h1,j,j6,p,pluspolar62,r9,score61,w]
            ·rcases plusaug24 with plusaug24|plusaug24
             ·rcases r7 with r7|r7
              ·rcases q4 with q4|q4
               ·linarith only[A,L,M,a3,a9,b4,bad62,c,d6,d7,h1,j,j6,p,plusaug24,plusintD,pluspolar62,q,q4,r9,w]
               ·linarith only[L,M,U,a3,a9,b4,bad62,c,d2,d6,h1,j,j6,n,p,plusaug24,pluspolar62,q4,r7,r9,w]
              ·linarith only[L,M,U,a3,a9,b4,bad62,c,d6,h1,j,j6,n,p,plusaug24,pluspolar62,q,r7,r9,w]
             ·linarith only[A,L,U,a0,a3,a9,b4,bad62,c,d6,h1,j,j6,n,plusaug23,plusaug24,pluspolar62,q,score61,w]
          ·rcases C with C|C
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases plusaug24 with plusaug24|plusaug24
             ·rcases c5 with c5|c5
              ·rcases r7 with r7|r7
               ·rcases r9 with r9|r9
                ·linarith only[A,B,C,J,L,bad62,c,c5,d6,h1,h3,j,j6,n,p,plusaug24,plusaug31,plusintD,pluspolar62,q,r7,r9,score62]
                ·rcases c2 with c2|c2
                 ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                  ·linarith only[A,B,C,J,L,M,b4,bad62,c,c2,d6,h1,j,j6,p,plusaug31,plusaug42,pluspolar62,r7,r9,score62]
                  ·linarith only[A,B,C,J,L,N,bad62,c,d6,e2,h1,j,j6,n,p,plusaug24,plusaug42,plusintD,pluspolar62,q,r7,r9,score62]
                  ·linarith only[A,B,C,J,L,M,N,b0,b4,bad62,c,c2,d6,h1,j6,p,plusaug42,pluspolar62,r9,score62]
                 ·linarith only[A,B,C,J,L,N,U,b0,b4,bad62,c,c2,c5,d6,h3,n,p,plusaug24,pluspolar62,q,r7,w]
               ·linarith only[B,C,J,L,M,U,b4,bad62,c,c5,d2,d6,e2,e9,h1,h3,j,j6,n,p,plusaug24,pluspolar62,q,r7]
              ·rcases r7 with r7|r7
               ·rcases q4 with q4|q4
                ·rcases plusaug18 with plusaug18|plusaug18
                 ·linarith only[A,B,C,J,L,M,N,b0,b4,bad62,c,d6,d7,h1,j6,p,plusaug18,plusaug24,plusaug31,pluspolar62,q,q4,score62,x]
                 ·linarith only[A,B,C,F,J,L,N,b4,bad62,c,d6,d7,h1,h3,j,j6,p,plusaug18,plusaug24,plusaug31,plusintD,pluspolar62,q,q4]
                ·rcases pluscut10 with pluscut10|pluscut10
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[B,C,J,L,M,N,b0,b4,bad62,c,d2,d6,h1,j6,n,p,plusadv12,plusaug24,plusaug31,pluscut10,pluspolar62,q4,score62,x]
                  ·linarith only[A,L,N,U,a3,b0,b4,bad62,c,d2,d6,e9,h1,j6,plusadv12,plusaug24,plusaug31,r7,score61,score62]
                  ·linarith only[B,C,J,L,M,N,b0,b4,bad62,c,d2,d6,h1,j6,n,p,plusadv12,plusaug24,pluscut10,pluspolar62,q,q4,score62,x]
                  ·linarith only[A,B,C,J,L,M,U,b0,b7,bad62,c,d2,d6,d9,e9,n3,p,plusadv12,plusaug24,plusaug31,pluspolar62,score61,score62,x]
                 ·rcases plusaug96 with plusaug96|plusaug96
                  ·linarith only[A,B,C,J,L,N,rowX63,b1,b9,bad62,c,d0,d6,h1,h3,j6,p,plusaug96,pluscut10,plusintD,pluspolar62,score62]
                  ·linarith only[A,B,C,J,L,M,N,bad62,c,d0,d6,h3,n,p,plusaug24,plusaug96,pluscut10,pluspolar62,q,score61]
               ·linarith only[B,C,J,L,M,U,b4,bad62,c,c5,d2,d6,e2,e9,f3,h1,h3,j,j6,n,p,plusaug24,pluspolar62,q,r7]
             ·linarith only[A,B,C,J,L,b4,bad62,c,d0,d6,h1,h3,j,j6,n,p,plusaug23,plusaug24,pluspolar62,q,score62,w,x]
            ·rcases I with I|I|I
             ·rcases c5 with c5|c5
              ·rcases r7 with r7|r7
               ·rcases q4 with q4|q4
                ·rcases c2 with c2|c2
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[A,I,L,M,N,a3,b4,bad62,c,c2,c5,d6,d7,h1,j6,plusadv12,plusaug31,plusaug41,pluspolar62,q,q4,score62]
                   ·linarith only[A,I,L,N,U,a3,b0,b1,b4,b9,bad62,c,c5,d6,d7,plusadv12,plusaug31,pluspolar62,q,q4,r7,score62]
                   ·linarith only[A,I,L,M,N,a3,b1,b4,b9,bad62,c,d6,d7,j,plusadv12,plusaug41,q,q4,score61,w]
                   ·linarith only[A,I,M,Q,a3,b8,bad62,c,c2,d7,h1,j6,p,plusadv12,plusaug41,q,q4,score61,w]
                  ·linarith only[A,B,C,I,J,L,M,N,b4,bad62,c,c2,c5,d6,d7,h1,j6,p,plusaug31,plusaug41,pluspolar62,q,q4,score62]
                  ·linarith only[A,B,C,F,I,J,L,b4,bad62,c,c5,d6,d7,h1,j,j6,p,plusaug41,plusintD,pluspolar62,q,q4,r7]
                 ·linarith only[A,B,C,I,J,L,N,U,b4,bad62,c,c2,c5,d6,d7,j,p,pluspolar62,q,q4,r7,w]
                ·rcases r9 with r9|r9
                 ·rcases pluscut10 with pluscut10|pluscut10
                  ·rcases plusaug18 with plusaug18|plusaug18
                   ·linarith only[L,U,a0,a3,a9,bad62,c,c5,d6,h1,j,j6,p,plusaug18,pluspolar62,r9,score61]
                   ·linarith only[A,B,C,I,J,L,b4,bad62,c,c5,d6,h1,j,j6,n,plusaug18,pluscut10,pluspolar62,q,r7,r9,score61]
                  ·linarith only[A,B,C,I,J,L,a0,bad62,c,c5,d0,d2,d6,j,n,p,pluscut10,pluspolar62,q,q4,r7,r9]
                 ·rcases pluscut10 with pluscut10|pluscut10
                  ·rcases plusaug18 with plusaug18|plusaug18
                   ·rcases c2 with c2|c2
                    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                     ·linarith only[A,B,C,I,J,L,M,N,b4,bad62,c,c2,d2,d6,h1,j6,n,p,plusadv12,plusaug18,plusaug31,pluspolar62,q4,r9]
                     ·linarith only[A,L,M,N,U,a3,b0,b4,bad62,c,d6,plusadv12,plusaug18,plusaug31,r7,r9,score62]
                     ·linarith only[A,B,C,I,J,L,M,N,b4,bad62,c,c2,d2,d6,j,n,p,plusadv12,plusaug18,pluspolar62,q4,r9]
                     ·linarith only[A,I,M,a0,a3,a9,b4,bad62,c,c2,d2,n,p,plusadv12,plusaug18,pluspolar62,q4,r9]
                    ·rcases plusaug96 with plusaug96|plusaug96
                     ·linarith only[B,C,I,J,L,U,b4,bad62,c,c2,d2,d6,e9,h1,h3,j,j6,p,plusaug96,pluspolar62,r7,r9,w]
                     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                      ·linarith only[B,C,I,J,L,M,N,b0,b4,bad62,c,c2,c5,d0,d6,h1,j6,n,plusadv12,plusaug96,pluspolar62,q,w]
                      ·linarith only[A,L,M,N,U,a3,a9,b0,b4,bad62,c,c2,c5,d6,plusadv12,plusaug96,r7,score62]
                      ·linarith only[B,C,I,J,L,M,N,b4,bad62,c,c2,c5,d6,n,p,plusadv12,pluscut10,pluspolar62,q,r7,w]
                      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                       ·linarith only[A,B,C,I,J,L,U,b4,bad62,c,c2,c5,d6,n,p,plusadv12,plusaug41,pluspolar62,q,r7,w]
                       ·linarith only[A,B,C,I,J,L,U,b4,bad62,c,c2,c5,d6,n,p,plusadv12,plusaug41,plusaug96,pluspolar62,q,r7,w]
                       ·linarith only[plusaug18,plusaug41]
                   ·linarith only[A,B,C,I,J,L,N,b4,bad62,c,d2,d6,h1,j,j6,n,plusaug18,pluscut10,pluspolar62,q,q4,r7,r9]
                  ·linarith only[A,B,C,I,J,L,M,a0,bad62,c,d0,d6,j,n,p,pluscut10,pluspolar62,q,r7,r9,w]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[B,C,F,J,L,M,N,a3,b4,bad62,c,d2,d6,e9,h1,h3,j,j6,plusadv12,pluspolar62,r7,score62,x]
                ·linarith only[F,I,L,M,N,U,a3,b3,bad62,c,d2,d6,e2,e9,h3,j,plusadv12,plusaug31,pluspolar62,r7]
                ·linarith only[B,C,I,J,L,M,N,b4,bad62,c,c5,d6,h1,j,j6,n,p,plusadv12,pluspolar62,q,r7,w]
                ·rcases plusaug55 with plusaug55|plusaug55
                 ·linarith only[C,J,L,M,U,d6,plusaug55,pluspolar62]
                 ·rcases r9 with r9|r9
                  ·rcases pluscut10 with pluscut10|pluscut10
                   ·rcases plusaug18 with plusaug18|plusaug18
                    ·linarith only[I,U,a0,a3,a9,bad62,c,c5,j,n,p,plusadv12,plusaug18,pluspolar62,q,r7,r9,score61]
                    ·linarith only[F,I,L,M,U,a0,b4,bad62,c,d6,n,p,plusadv12,plusaug18,pluscut10,pluspolar62,q,r7,r9]
                   ·linarith only[B,I,M,U,a0,bad62,c,c5,e2,j,n,p,plusadv12,plusaug55,pluscut10,pluspolar62,q,r7,r9]
                  ·rcases pluscut10 with pluscut10|pluscut10
                   ·rcases plusaug84 with plusaug84|plusaug84
                    ·rcases plusaug18 with plusaug18|plusaug18
                     ·linarith only[I,M,Q,a0,a3,a9,bad62,c,j,n,p,plusaug18,plusaug84,pluspolar62,q,r7,r9]
                     ·rcases c2 with c2|c2
                      ·linarith only[B,C,I,J,M,Q,a9,b8,bad62,c,c2,e2,h1,j,j6,n,pluscut10,q,r7,r9]
                      ·linarith only[B,I,M,U,a3,b4,bad62,c,c2,j,n,p,plusadv12,plusaug18,plusaug55,pluscut10,pluspolar62,q,r9]
                    ·linarith only[B,I,M,U,a0,b4,bad62,c,j,n,p,plusadv12,plusaug55,plusaug84,pluscut10,pluspolar62,q,r9,w]
                   ·linarith only[A,B,I,M,U,a0,b4,bad62,c,c5,j,n,p,plusadv12,plusaug55,pluscut10,pluspolar62,q,r9]
              ·rcases r7 with r7|r7
               ·rcases pluscut10 with pluscut10|pluscut10
                ·rcases plusaug18 with plusaug18|plusaug18
                 ·rcases q4 with q4|q4
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[B,C,J,L,M,N,b0,b1,b4,bad62,c,c5,d6,h1,j6,p,plusadv12,plusaug18,plusaug31,pluspolar62,score62]
                   ·linarith only[A,L,N,U,a3,b0,b1,b4,bad62,c,c5,d6,plusadv12,plusaug18,plusaug31,r7,score62,x]
                   ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                    ·linarith only[A,I,L,M,N,a3,b1,b4,b9,bad62,c,d6,d7,j,plusadv12,plusaug41,q,q4,score61,w]
                    ·linarith only[A,B,C,I,J,L,M,N,b4,bad62,c,d6,d7,h1,j6,p,plusadv12,plusaug18,plusaug41,pluspolar62,q,q4,score62,x]
                    ·linarith only[plusaug18,plusaug41]
                   ·linarith only[A,I,Q,a0,a3,b4,b8,bad62,c,d7,h1,j6,p,plusadv12,plusintD,q,q4,score61,w]
                  ·rcases r9 with r9|r9
                   ·rcases plusaug55 with plusaug55|plusaug55
                    ·linarith only[C,J,L,M,U,d6,plusaug55,pluspolar62]
                    ·rcases c2 with c2|c2
                     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                      ·linarith only[B,I,L,M,N,b1,b4,bad62,c,c2,c5,d2,d6,n,p,plusadv12,plusaug18,plusaug31,plusaug55,pluspolar62,q4,r9,x]
                      ·linarith only[A,L,N,U,a3,b1,bad62,c,c5,d6,plusadv12,plusaug18,plusaug31,r7,r9,score61,score62,x]
                      ·linarith only[A,B,I,L,M,N,b1,b4,bad62,c,c2,c5,d2,d6,j,n,p,plusadv12,plusaug18,plusaug55,pluspolar62,q4]
                      ·linarith only[A,I,Q,a3,a9,bad62,c,c2,d2,n,p,plusadv12,plusaug18,q4,r9,score61]
                     ·linarith only[B,L,N,U,bad62,c,c2,c5,d6,f3,h1,j,j6,plusaug55,pluscut10,pluspolar62,r7,r9,score61,w]
                   ·rcases plusaug55 with plusaug55|plusaug55
                    ·linarith only[C,J,L,M,U,d6,plusaug55,pluspolar62]
                    ·rcases c2 with c2|c2
                     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                      ·linarith only[A,B,I,L,M,N,b4,bad62,c,c2,d2,d6,h1,j6,n,p,plusadv12,plusaug18,plusaug31,plusaug55,q4,r9,score62]
                      ·linarith only[A,L,M,N,U,a3,b0,b4,bad62,c,d6,plusadv12,plusaug18,plusaug31,r7,r9,score62]
                      ·linarith only[A,B,I,L,M,N,b4,bad62,c,c2,d2,d6,j,n,p,plusadv12,plusaug18,plusaug55,pluspolar62,q4,r9]
                      ·linarith only[A,I,M,a0,a3,a9,b4,bad62,c,c2,d2,n,p,plusadv12,plusaug18,pluspolar62,q4,r9]
                     ·rcases plusaug96 with plusaug96|plusaug96
                      ·linarith only[B,I,L,U,b4,bad62,c,c2,d2,d6,e9,h1,h3,j,j6,p,plusaug55,plusaug96,pluspolar62,r7,r9,w]
                      ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                       ·linarith only[B,I,L,M,N,b0,b4,bad62,c,c2,d0,d6,h1,j6,n,plusadv12,plusaug55,plusaug96,pluspolar62,q,r9,w]
                       ·linarith only[A,L,M,N,U,a3,b0,b1,b4,bad62,c,c2,c5,d6,plusadv12,plusaug96,r7,score62]
                       ·linarith only[B,I,L,M,N,b4,bad62,c,c2,d6,n,p,plusadv12,plusaug55,pluscut10,pluspolar62,q,r7,r9,w]
                       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                        ·linarith only[A,B,I,L,U,b4,bad62,c,c2,d6,n,p,plusadv12,plusaug41,plusaug55,pluspolar62,q,r7,r9,w]
                        ·linarith only[A,B,I,L,U,b4,bad62,c,c2,d6,n,p,plusadv12,plusaug41,plusaug55,plusaug96,pluspolar62,q,r7,r9,w]
                        ·linarith only[plusaug18,plusaug41]
                 ·linarith only[A,B,C,I,J,L,N,b4,bad62,c,d6,h1,j,j6,n,plusaug18,pluscut10,plusintD,pluspolar62,q,r7,score61]
                ·linarith only[A,B,C,I,J,L,M,bad62,c,d0,d6,j,n,p,pluscut10,pluspolar62,q,r7,score61]
               ·rcases c2 with c2|c2
                ·linarith only[B,C,F,I,J,M,a0,a3,a9,bad62,c,c2,e2,h1,j,j6,n,pluspolar62,q,r7]
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[B,C,J,L,M,N,a3,b4,bad62,c,c2,c5,d6,f3,h1,h3,j,j6,plusadv12,pluspolar62,r7,score62]
                 ·linarith only[I,L,M,N,U,a3,b3,bad62,c,c2,d2,d6,e9,h3,plusadv12,plusaug31,pluspolar62,r7,score62,x]
                 ·linarith only[B,C,I,J,L,M,N,b4,bad62,c,c5,d6,f3,h1,j,j6,n,p,plusadv12,pluspolar62,q,r7,w]
                 ·rcases plusaug55 with plusaug55|plusaug55
                  ·linarith only[C,J,L,M,U,d6,plusaug55,pluspolar62]
                  ·rcases plusaug18 with plusaug18|plusaug18
                   ·rcases plusaug84 with plusaug84|plusaug84
                    ·linarith only[I,M,Q,a0,a3,a9,bad62,c,c5,f3,j,n,p,plusaug18,plusaug84,pluspolar62,q,r7]
                    ·linarith only[B,I,M,U,a0,b4,bad62,c,c5,f3,j,n,p,plusadv12,plusaug55,plusaug84,pluspolar62,q,r7,w]
                   ·linarith only[B,I,M,U,a0,b4,bad62,c,c2,c5,f3,j,n,p,plusadv12,plusaug18,plusaug55,pluspolar62,q,r7]
             ·linarith only[A,F,I,L,N,U,a3,b0,b4,b7,bad62,c,d2,d6,d9,e2,e9,h3,n3,plusaug31,score62]
             ·linarith only[A,B,C,I,J,L,M,N,U,a3,b4,bad62,c,d6,j,n,plusaug23,pluspolar62,q,score61,w]
           ·linarith only[A,B,C,L,M,N,U,b0,b4,bad62,c,c8,d6,h1,j6,n,p,plusaug31,score62,x]
        ·linarith only[L,M,U,rowX63,a3,b0,b8,bad62,c,d6,h1,h3,j,j6,p,plusaug31,plusintD,score62]
  ·rcases plusintD with plusintD|plusintD
   ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
    ·linarith only[U,a0,b1,b9,e2,plusaug42,plusintD]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[Q,a0,a3,b1,b9,bad62,d2,d4,e2,e9,j,plusaug23,plusaug89,plusintD,score61]
     ·rcases c with c|c|c
      ·linarith only[c,plusaug89]
      ·linarith only[Q,a1,a3,b1,b8,b9,bad62,c,d2,e2,e9,j,plusaug20,plusaug23,plusaug89,plusintD,score61]
      ·rcases A with A|A
       ·linarith only[A,a9,d4,e2,plusintD]
       ·rcases I with I|I|I
        ·rcases d6 with d6|d6
         ·linarith only[F,I,K,L,N,Q,a3,b1,b9,bad62,c,d2,d6,e2,e9,j,p,plusaug42,r,score62]
         ·linarith only[A,I,L,a3,a9,b1,b9,bad62,c,d0,d6,e2,j,n,p,plusintD,q,score61]
        ·linarith only[I,a3,b1,b8,b9,bad62,c,e0,e2,j,j6,p,plusaug20,plusaug42,plusintD,score61,score62]
        ·rcases d6 with d6|d6
         ·linarith only[I,L,N,U,a3,b1,b9,bad62,c,d4,d6,e2,plusaug20,plusaug42,plusintD,s3,score61,score62]
         ·linarith only[A,I,L,a3,a9,b1,b9,bad62,c,d6,e2,j,n,plusaug23,plusintD,q,score61]
    ·linarith only[plusaug42,plusaug8,plusintD]
   ·rcases h3 with h3|h3
    ·rcases C with C|C
     ·rcases c with c|c|c
      ·linarith only[B,C,F,J,M,Q,b3,bad62,c,d2,d4,e2,e9,h3,j,p,plusintD,score62]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·linarith only[B,C,J,M,N,Q,W,a1,b3,b7,b8,bad62,c,c0,d2,d4,e2,e9,h3,p,plusaug24,r,x]
       ·linarith only[B,C,J,N,Q,W,a1,b3,b7,b8,bad62,c,c0,d2,d4,e2,e9,h3,p,plusaug23,plusaug24,r,x]
      ·rcases plusaug89 with plusaug89|plusaug89
       ·linarith only[B,C,F,J,K,b0,b3,bad62,c,d2,e0,e2,e9,h3,j,j6,p,plusaug89,plusintD,r,score62]
       ·rcases n3 with n3|n3
        ·rcases q4 with q4|q4
         ·rcases d6 with d6|d6
          ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
           ·linarith only[F,L,N,Q,U,a3,b0,bad62,c,d6,d7,e0,h3,j6,p,plusaug23,plusaug42,plusintD,q,q4,score62]
           ·linarith only[F,L,N,Q,a3,bad62,c,d6,e2,e9,h3,j,p,plusaug20,plusaug23,plusaug42,q,q4,score62]
           ·linarith only[B,C,J,L,N,Q,a3,b0,b3,bad62,c,d6,h3,p,plusaug20,plusaug42,score61,score62,x]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases I with I|I|I
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·linarith only[B,C,I,J,L,U,rowX63,b0,bad62,c,d6,d7,h3,j,p,plusaug20,plusintD,pluspolar62,q,q4,score61]
             ·linarith only[B,C,I,J,L,U,b0,bad62,c,d6,d7,e0,e2,h3,j,j6,p,plusaug20,plusaug31,pluspolar62,q,q4,x]
            ·linarith only[I,L,U,a3,b0,bad62,c,d6,d7,e2,h3,j,plusaug20,plusaug23,plusaug31,q,q4,score61,score62]
            ·linarith only[F,I,L,N,U,a3,b0,b1,b9,bad62,c,d6,d7,e0,h3,j6,plusaug20,plusaug23,plusintD,q,q4,score61]
           ·linarith only[B,C,J,L,U,W,rowX63,b0,b3,b7,bad62,c,d6,h3,j,n3,p,plusaug31,plusaug89,plusintD,score62]
         ·rcases r7 with r7|r7
          ·rcases d6 with d6|d6
           ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
            ·linarith only[B,C,F,J,K,L,N,Q,U,b0,b3,bad62,c,d6,h3,p,plusaug23,plusaug42,plusintD,r,r7,score62]
            ·linarith only[F,K,L,N,Q,a3,bad62,c,d2,d6,e2,e9,h3,p,plusaug20,plusaug23,plusaug42,r,score62]
            ·linarith only[B,C,J,L,N,Q,a3,b0,b3,bad62,c,d6,h3,p,plusaug20,plusaug42,score61,score62,x]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·rcases r9 with r9|r9
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
               ·linarith only[F,K,N,U,bad62,c,e0,e2,h3,j6,p,plusaug31,plusaug42,r,r7,r9,score61,x]
               ·linarith only[B,C,J,L,N,U,bad62,c,d6,e0,e2,h3,j,j6,n,p,plusaug20,plusaug23,plusaug42,pluspolar62,q,score61,score62]
               ·linarith only[B,C,J,L,U,b0,bad62,c,d6,h3,j,p,plusaug20,plusaug42,pluspolar62,r9,score61,x]
              ·linarith only[B,C,J,L,U,W,b7,bad62,c,d6,e0,e2,h3,j,j6,n3,p,plusaug20,plusaug31,pluspolar62,r9,score62,x]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases I with I|I|I
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[B,C,I,J,K,L,N,b0,bad62,c,d0,d2,d6,e0,e2,e9,h3,j6,p,plusadv12,plusaug31,pluspolar62,r,r9]
                ·linarith only[I,L,N,U,a3,b0,bad62,c,d2,d6,e0,e2,e9,h3,j,j6,plusadv12,plusaug31,r9,score62]
                ·linarith only[B,C,I,J,K,L,N,b0,bad62,c,d0,d6,e0,e2,h3,j6,p,plusadv12,plusaug31,pluspolar62,r,r7,r9]
                ·linarith only[B,C,I,J,K,L,U,b0,bad62,c,d2,d6,e0,e2,e9,j6,n,p,plusadv12,plusaug20,plusaug31,pluspolar62,q4,r,r9]
               ·linarith only[I,L,N,U,a3,b0,bad62,c,d2,d6,e0,e2,e9,h3,j,j6,plusaug23,plusaug31,r9,score62]
               ·linarith only[B,C,I,J,L,N,U,b0,bad62,c,d2,d6,e0,e2,e9,h3,j6,n,plusaug23,pluspolar62,q,r7,score61,score62]
              ·rcases I with I|I|I
               ·linarith only[B,C,I,J,L,N,U,b0,b3,bad62,c,d2,d6,e0,e2,e9,h3,j,j6,p,plusaug20,pluspolar62,r9]
               ·linarith only[I,L,N,U,a3,b0,bad62,c,d2,d6,e0,e2,e9,h3,j,j6,plusaug23,plusaug31,r9,score62]
               ·linarith only[B,C,I,J,L,N,U,b0,b3,bad62,c,d2,d6,e0,e2,e9,h3,j,j6,plusaug20,plusaug23,pluspolar62,r9]
            ·linarith only[B,C,J,L,U,W,rowX63,b0,b3,b7,bad62,c,d6,h3,j,n3,p,plusaug31,plusaug89,plusintD,score62]
          ·rcases d6 with d6|d6
           ·linarith only[B,C,F,J,L,M,N,Q,b0,b3,bad62,c,d2,d6,e0,e2,e9,j6,p,plusaug23,r7,score62]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases I with I|I|I
             ·linarith only[B,C,F,I,J,K,L,M,N,U,b3,bad62,c,d2,d6,e0,e2,e9,j6,p,pluspolar62,r,r7,x]
             ·linarith only[B,C,I,J,L,W,b0,b3,b7,bad62,c,d2,d6,d9,e2,e9,j,n3,plusaug23,plusaug89,r7,score62,x]
             ·linarith only[B,C,F,I,J,L,M,N,U,b0,bad62,c,d2,d6,e0,e2,e9,j6,plusaug23,pluspolar62,r7,score61,score62]
            ·linarith only[B,C,J,L,N,U,b0,b3,b7,bad62,c,d2,d6,d9,e0,e2,e9,h3,j6,n3,p,plusaug23,pluspolar62,r7,x]
        ·rcases c2 with c2|c2
         ·linarith only[W,a0,b7,c,c2,e0,e2,h3,j6,n3,p,plusaug89]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases d6 with d6|d6
           ·linarith only[B,C,J,L,M,N,Q,W,b0,b3,b7,bad62,c,c2,d2,d6,e9,h3,n3,plusaug23,plusaug31,score62,x]
           ·rcases plusaug24 with plusaug24|plusaug24
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·linarith only[B,C,J,L,N,U,W,b0,b7,bad62,c,c2,d2,d6,e0,e2,e9,h3,j6,n3,p,plusaug20,plusaug24,pluspolar62,x]
             ·linarith only[B,C,J,L,N,U,b0,b3,bad62,c,c2,d2,d6,e0,e2,e9,h3,j6,p,plusaug20,plusaug24,pluspolar62,x]
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·rcases I with I|I|I
              ·linarith only[B,C,I,J,L,N,U,W,b0,b7,bad62,c,c2,d2,d6,e0,e2,e9,h3,j6,n3,p,plusaug20,pluspolar62,x]
              ·linarith only[I,L,N,U,W,a3,b0,b7,bad62,c,c2,d2,d6,e0,e9,j6,n3,plusaug23,plusaug24,plusaug31,score62,x]
              ·linarith only[B,C,I,J,L,N,U,W,b0,b7,bad62,c,c2,d2,d6,e0,e2,e9,h3,j6,n3,plusaug23,plusaug24,pluspolar62,x]
             ·rcases I with I|I|I
              ·linarith only[B,C,I,J,L,N,U,b0,b3,bad62,c,c2,d2,d6,e0,e2,e9,h3,j6,p,plusaug20,pluspolar62,x]
              ·linarith only[B,C,I,J,L,N,U,a3,b0,bad62,c,c2,d2,d6,e0,e9,j6,plusaug23,plusaug24,plusaug31,pluspolar62,score62,x]
              ·linarith only[B,C,I,J,L,N,U,b0,b3,bad62,c,c2,d2,d6,e0,e2,e9,h3,j6,plusaug20,plusaug23,pluspolar62,x]
          ·linarith only[N,W,a3,b0,b7,bad62,c,c2,d2,e0,e9,h3,j,j6,n3,p,plusaug20,plusaug23,plusaug31,x]
     ·rcases c with c|c|c
      ·linarith only[B,C,M,Q,bad62,c,c8,d2,d4,e2,e9,h3,j,n,plusaug23,score61]
      ·rcases d6 with d6|d6
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[B,C,M,N,Q,U,a1,bad62,c,c8,d2,d4,d6,e2,e9,h3,n,plusaug24,s3,x]
        ·linarith only[B,C,N,Q,U,a1,bad62,c,c8,d2,d4,d6,e2,e9,h3,n,plusaug23,plusaug24,s3,x]
       ·linarith only[B,C,F,M,Q,U,a1,bad62,c,c8,d2,d4,d6,e2,e9,h3,j,n,plusaug23,s3]
      ·linarith only[B,C,Q,b0,bad62,c,c8,d2,d4,e2,e9,h3,j,n,p,plusaug20,plusaug23,score62,x]
    ·rcases r9 with r9|r9
     ·rcases C with C|C
      ·rcases c with c|c|c
       ·linarith only[B,C,F,J,M,N,Q,b3,b8,bad62,c,d2,d4,e9,h3,j,p,plusintD,score62]
       ·rcases plusaug89 with plusaug89|plusaug89
        ·linarith only[B,C,F,J,M,N,Q,b3,b8,bad62,d2,d4,e9,h3,j,p,plusaug89,plusintD,score62]
        ·rcases d6 with d6|d6
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases plusaug31 with plusaug31|plusaug31
           ·linarith only[F,M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,s3]
           ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
            ·linarith only[N,Q,U,rowX63,a1,a3,b8,bad62,c,d2,d6,e9,plusaug24,plusaug89,plusintD,plusparA2,s3,w]
            ·rcases plusaug55 with plusaug55|plusaug55
             ·linarith only[B,C,F,J,K,N,a1,b1,b3,b9,bad62,c,h3,p,plusaug24,plusaug55,plusaug89,plusintD,plusparA2,r]
             ·rcases n3 with n3|n3
              ·linarith only[B,C,J,N,Q,rowX63,a1,b1,b7,b9,bad62,c,c0,d6,d9,h3,n3,p,plusaug24,plusaug31,plusaug55,plusintD,plusparA2,r,s3]
              ·linarith only[B,C,J,K,N,Q,rowX63,a1,b1,b7,b9,bad62,c,d6,d9,h3,n3,p,plusaug24,plusaug31,plusaug55,plusintD,plusparA2,r,s3]
            ·linarith only[B,C,J,Q,U,rowX63,a1,b1,b3,b7,b9,bad62,c,c0,d2,d6,d9,e9,p,plusaug24,plusaug31,plusaug89,plusintD,plusparA2,r,s3]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·linarith only[B,C,F,J,L,N,Q,U,a1,a3,a9,b1,b9,bad62,c,d2,d6,e9,plusaug23,plusaug24,plusaug31,plusintD,s3]
           ·rcases n3 with n3|n3
            ·rcases plusaug55 with plusaug55|plusaug55
             ·linarith only[C,J,N,W,a1,a3,b1,b2,b3,b7,b9,bad62,c,n3,p,plusaug24,plusaug31,plusaug55,plusintD,score61,score62]
             ·linarith only[B,C,J,N,Q,U,W,rowX63,a1,b7,bad62,c,d6,h3,n3,p,plusaug24,plusaug31,plusaug55,plusintD,s3,score62]
            ·linarith only[B,C,J,N,Q,U,W,rowX63,a1,a3,b3,b7,bad62,c,d6,h3,n3,plusaug24,plusaug31,plusintD,s3,score62]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[B,C,J,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,p,plusaug24,plusaug31,pluspolar62,s3,x]
            ·linarith only[F,M,N,Q,a1,a3,b1,b3,b8,b9,bad62,c,d2,e2,e9,plusaug24,plusaug31,pluspolar62]
           ·linarith only[F,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d2,d6,e9,plusaug23,plusaug24,plusaug31,plusintD,s3]
          ·linarith only[B,C,J,Q,U,rowX63,a1,a3,a9,bad62,c,d6,h3,j,plusaug31,plusaug89,plusintD,s3,score62]
       ·rcases d6 with d6|d6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases I with I|I|I
          ·linarith only[B,C,F,I,J,K,L,N,Q,a9,b0,b1,b9,bad62,c,d2,d6,e9,plusaug31,plusintD,r,r9,score61]
          ·linarith only[F,I,K,L,N,U,a3,b0,bad62,c,d6,e2,plusaug23,plusaug31,r,r9,s3,score61]
          ·linarith only[F,I,K,L,N,a3,b0,b1,b9,bad62,c,d2,d6,e9,plusaug23,plusaug31,plusintD,r,r9,score61]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[F,L,N,U,a3,b0,bad62,c,d2,d6,e0,e9,j6,p,plusaug31,plusaug42,plusintD,r9,s3,score62]
          ·linarith only[F,L,N,U,a3,bad62,c,d2,d6,e9,h3,p,plusaug20,plusaug23,plusaug31,plusaug42,plusintD,s3,score62]
          ·linarith only[L,N,rowX63,a3,b0,b8,bad62,c,d6,j,p,plusaug20,plusaug31,plusaug42,score62]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases q4 with q4|q4
          ·rcases c5 with c5|c5
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[B,C,J,L,U,bad62,c,c5,d6,e2,h3,j,p,plusaug20,plusaug31,plusintD,pluspolar62,r9,score62]
            ·rcases I with I|I|I
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·linarith only[I,Q,U,a3,a9,bad62,c,c5,d7,e0,j,j6,p,plusaug41,plusintD,pluspolar62,q,q4,r9,score61]
              ·linarith only[B,C,I,J,L,U,a3,bad62,c,c5,d2,d6,e0,e2,e9,j,j6,plusaug20,plusaug31,plusaug41,plusintD,pluspolar62,r9]
              ·rcases b4 with b4|b4
               ·linarith only[I,L,N,U,a3,a9,b4,bad62,c,c5,d6,d7,n,p,plusaug41,plusintD,pluspolar62,q,q4,r9]
               ·linarith only[B,C,F,I,J,L,N,U,b4,bad62,c,c5,d6,d7,j,p,plusaug41,plusintD,pluspolar62,q,q4,r9]
             ·linarith only[I,L,N,U,a3,b0,b8,bad62,c,d6,e0,e2,j,j6,plusaug31,r9,score61]
             ·linarith only[I,L,N,U,a3,a9,bad62,c,c5,d6,e0,e2,j6,plusaug20,pluspolar62,r9,score61]
           ·rcases I with I|I|I
            ·rcases b4 with b4|b4
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·linarith only[B,C,J,L,N,U,rowX63,b4,bad62,c,d6,e0,h3,j6,p,plusaug31,plusintD,plusparA2,pluspolar62,score62,w]
               ·linarith only[B,C,I,J,K,L,N,U,rowX63,b0,b1,b4,b9,bad62,c,d6,d7,p,plusaug20,plusintD,plusparA2,pluspolar62,q,q4,r]
               ·linarith only[B,C,I,J,L,U,b0,b4,bad62,c,d6,d7,e0,h3,j6,p,plusaug31,plusintD,plusparA2,pluspolar62,q,q4,r9,score61]
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·linarith only[B,C,F,I,J,L,N,U,b1,bad62,c,c5,d6,d7,e0,j6,p,plusaug41,plusintD,pluspolar62,q,q4,r9,score61]
               ·linarith only[B,C,I,J,L,N,U,b1,b4,b9,bad62,c,c5,d6,d7,e0,j6,p,plusaug31,plusaug41,pluspolar62,q,q4,r9,x]
               ·linarith only[B,C,I,J,L,N,U,a3,b4,bad62,c,c5,d6,d7,f3,n,p,plusaug41,plusintD,pluspolar62,q,q4,r9]
             ·rcases plusaug18 with plusaug18|plusaug18
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·linarith only[F,N,U,a3,b1,b8,bad62,c,c5,e0,j6,old62,p,plusaug18,plusaug41,r9,score61]
               ·rcases A with A|A
                ·linarith only[A,L,N,U,a3,a9,bad62,c,c5,d6,e0,f3,j6,plusaug18,plusaug31,plusaug41,r9,score62,x]
                ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                 ·linarith only[A,L,N,a3,b4,bad62,c,d0,d6,e0,j6,plusaug18,plusaug31,plusaug41,plusparA2,r9,score61,x]
                 ·linarith only[b1,b9,plusaug18,plusaug20,plusaug41,plusparA2,r9,x]
                 ·rcases pluspolar62 with pluspolar62|pluspolar62
                  ·linarith only[A,B,C,J,L,b4,bad62,c,d0,d6,p,plusaug18,plusaug31,plusaug41,plusparA2,pluspolar62,r9,score61,x]
                  ·linarith only[A,B,C,J,L,b1,b4,bad62,c,c5,d6,p,plusaug18,plusaug31,plusaug41,plusparA2,pluspolar62,r9,score61,x]
               ·linarith only[plusaug18,plusaug41]
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·linarith only[B,C,I,J,L,N,U,rowX63,b0,b4,bad62,c,d6,d7,e0,h3,j6,p,plusaug18,plusaug20,plusintD,pluspolar62,q,q4]
               ·linarith only[B,C,I,J,L,N,U,b4,bad62,c,c5,d6,d7,e0,f3,j,j6,p,plusaug18,plusaug20,plusintD,pluspolar62,q,q4]
            ·linarith only[I,L,N,U,a3,b0,b8,bad62,c,d6,e0,e2,j,j6,plusaug31,r9,score61]
            ·linarith only[F,I,L,N,U,b1,bad62,c,c5,d6,d7,e0,e2,j6,old62,plusaug20,plusintD,q,q4,r9,score61]
          ·rcases c5 with c5|c5
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[B,C,F,J,L,U,bad62,c,c5,d2,d6,e2,h3,j,n,p,plusaug23,plusintD,pluspolar62,q4,r9,score62]
            ·rcases I with I|I|I
             ·rcases n3 with n3|n3
              ·rcases plusaug18 with plusaug18|plusaug18
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[Q,U,a3,a9,bad62,c,c5,e0,j,j6,p,plusaug18,plusaug41,pluspolar62,r9,score61]
                ·linarith only[I,L,U,a3,a9,bad62,c,c5,d2,d6,e0,j,j6,n,plusaug18,plusaug20,plusaug31,plusaug41,pluspolar62,q4,r9,x]
                ·linarith only[plusaug18,plusaug41]
               ·rcases r7 with r7|r7
                ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                 ·linarith only[L,U,c5,d6,e0,j6,p,plusaug18,plusaug42,plusintD,pluspolar62,r7,r9]
                 ·rcases b4 with b4|b4
                  ·linarith only[F,I,L,N,U,a9,b4,bad62,c,c5,d2,d6,n,p,plusaug18,plusintD,pluspolar62,q4,r7,r9]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[F,I,L,N,a9,b4,bad62,c,d0,d2,d6,n,p,plusadv12,plusaug18,plusaug42,plusintD,pluspolar62,q4,r7,r9]
                   ·linarith only[F,I,L,N,U,a3,b8,bad62,c,d2,d6,e9,j,plusadv12,plusaug31,plusaug42,plusintD,r7,score62]
                   ·linarith only[B,C,I,J,L,N,b4,bad62,c,c5,d0,d2,d6,j,n,plusadv12,plusaug18,plusintD,pluspolar62,q4,r7,r9]
                   ·linarith only[B,C,F,I,J,L,U,a0,b4,bad62,c,d2,d6,e0,j6,n,p,plusadv12,plusaug18,pluspolar62,q,q4,r7]
                 ·linarith only[plusaug18,plusaug42]
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[F,I,L,M,N,bad62,c,c5,d0,d2,d6,e0,e2,e9,h3,j6,p,plusadv12,pluspolar62,r7,r9]
                 ·linarith only[F,I,L,M,N,U,b2,b7,bad62,c,d2,d6,d9,e0,e9,h3,j6,n3,plusadv12,plusaug31,pluspolar62,r7,r9,score62]
                 ·linarith only[F,I,L,N,a9,bad62,c,c5,d0,d6,e0,e2,j6,n,p,plusadv12,pluspolar62,q,r7,r9]
                 ·linarith only[F,I,Q,U,a9,bad62,c,c5,e0,e2,j6,n,p,plusadv12,plusaug20,pluspolar62,q,r7,r9]
              ·rcases plusaug18 with plusaug18|plusaug18
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[Q,U,a3,a9,bad62,c,c5,e0,j,j6,p,plusaug18,plusaug41,pluspolar62,r9,score61]
                ·linarith only[I,L,U,a3,a9,bad62,c,c5,d2,d6,e0,j,j6,n,plusaug18,plusaug20,plusaug31,plusaug41,pluspolar62,q4,r9,x]
                ·linarith only[plusaug18,plusaug41]
               ·rcases r7 with r7|r7
                ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                 ·linarith only[L,U,c5,d6,e0,j6,p,plusaug18,plusaug42,plusintD,pluspolar62,r7,r9]
                 ·rcases b4 with b4|b4
                  ·linarith only[F,I,L,N,U,a9,b4,bad62,c,c5,d2,d6,n,p,plusaug18,plusintD,pluspolar62,q4,r7,r9]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[F,I,L,N,a9,b4,bad62,c,d0,d2,d6,n,p,plusadv12,plusaug18,plusaug42,plusintD,pluspolar62,q4,r7,r9]
                   ·linarith only[F,I,L,N,U,a3,b8,bad62,c,d2,d6,e9,j,plusadv12,plusaug31,plusaug42,plusintD,r7,score62]
                   ·linarith only[B,C,I,J,L,N,b4,bad62,c,c5,d0,d2,d6,j,n,plusadv12,plusaug18,plusintD,pluspolar62,q4,r7,r9]
                   ·linarith only[B,C,F,I,J,L,U,a0,b4,bad62,c,d2,d6,e0,j6,n,p,plusadv12,plusaug18,pluspolar62,q,q4,r7]
                 ·linarith only[plusaug18,plusaug42]
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[F,I,L,M,N,bad62,c,c5,d0,d2,d6,e0,e2,e9,h3,j6,p,plusadv12,pluspolar62,r7,r9]
                 ·linarith only[F,I,L,M,N,U,b7,bad62,c,d2,d6,d9,e0,e2,e9,j6,n3,plusadv12,plusaug31,r7,r9,score62]
                 ·linarith only[F,I,L,N,a9,bad62,c,c5,d0,d6,e0,e2,j6,n,p,plusadv12,pluspolar62,q,r7,r9]
                 ·linarith only[F,I,Q,U,a9,bad62,c,c5,e0,e2,j6,n,p,plusadv12,plusaug20,pluspolar62,q,r7,r9]
             ·linarith only[I,L,N,U,rowX63,a3,b8,bad62,c,d6,e0,e2,j,j6,plusaug31,r9,score61]
             ·linarith only[I,L,N,U,a3,a9,bad62,c,c5,d6,e0,e2,j6,plusaug20,pluspolar62,r9,score61]
           ·rcases I with I|I|I
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·rcases pluscut10 with pluscut10|pluscut10
               ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                ·linarith only[B,C,F,I,J,L,N,U,bad62,c,d2,d6,e0,e2,e9,j6,n,p,plusaug31,plusaug42,pluscut10,plusparA2,pluspolar62,q4]
                ·linarith only[B,C,I,J,K,L,M,N,U,b0,bad62,c,d2,d6,e2,n,p,pluscut10,plusparA2,pluspolar62,q4,r,r9,x]
                ·linarith only[B,C,I,J,K,L,U,rowX63,b0,bad62,c,d2,d6,e0,e2,e9,j6,n,p,plusaug42,plusintD,plusparA2,pluspolar62,q4,r]
               ·linarith only[B,C,I,J,K,L,N,U,rowX63,bad62,c,d6,e0,e2,h3,j6,p,plusaug42,pluscut10,plusintD,pluspolar62,r,score61]
              ·linarith only[B,C,F,I,J,L,N,U,bad62,c,d6,e0,e2,j,j6,n,p,plusaug42,plusintD,pluspolar62,q,score61,score62]
              ·linarith only[B,C,I,J,L,N,U,b0,bad62,c,d2,d6,e0,h3,j6,n,p,plusaug31,plusaug42,pluspolar62,q4,r9,score61,x]
             ·rcases plusaug18 with plusaug18|plusaug18
              ·linarith only[B,C,I,J,L,N,U,a3,b1,bad62,c,c5,d2,d6,e0,f3,j6,n,p,plusaug18,pluspolar62,q4,r9,score61]
              ·rcases r7 with r7|r7
               ·rcases b4 with b4|b4
                ·linarith only[F,I,L,N,U,a9,b4,bad62,c,c5,d2,d6,f3,n,p,plusaug18,plusintD,pluspolar62,q4,r7,r9]
                ·rcases plusaug55 with plusaug55|plusaug55
                 ·linarith only[C,J,L,M,U,d6,plusaug55,pluspolar62]
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[B,I,L,N,U,b4,bad62,c,c5,d2,d6,e0,f3,j6,n,p,plusadv12,plusaug18,plusaug31,plusaug55,plusintD,pluspolar62,q4,r7]
                  ·linarith only[B,F,I,L,N,U,b4,bad62,c,d2,d6,e0,e2,e9,j6,plusadv12,plusaug31,plusaug55,plusintD,pluspolar62,r9,score61]
                  ·linarith only[B,I,L,N,b4,bad62,c,c5,d0,d2,d6,e0,f3,j6,n,p,plusadv12,plusaug18,plusaug55,plusintD,pluspolar62,q4,r7]
                  ·linarith only[B,I,U,a0,a3,b4,bad62,c,c5,d2,e0,f3,j,j6,n,p,plusadv12,plusaug18,plusaug55,pluspolar62,q4,r7]
               ·linarith only[F,I,L,M,U,a9,bad62,c,c5,d6,e0,e2,f3,j,j6,n,p,pluspolar62,q,r7,r9]
            ·linarith only[I,L,N,U,a3,b0,b8,bad62,c,d6,e0,e2,j,j6,plusaug31,r9,score61]
            ·linarith only[F,I,L,N,U,b1,bad62,c,c5,d6,e0,e2,f3,j6,old62,plusaug20,plusintD,r9,score61]
         ·linarith only[L,N,U,rowX63,a3,b0,bad62,c,d6,e0,h3,j,j6,p,plusaug31,plusintD,s3,score62]
      ·rcases c with c|c|c
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[F,M,Q,a3,bad62,c,d2,d4,e9,h3,j,plusaug24,plusintD,score61]
        ·linarith only[N,Q,a3,b8,bad62,c,d2,d4,e9,h3,j,plusaug23,plusaug24,plusintD,score61]
       ·rcases d6 with d6|d6
        ·rcases q4 with q4|q4
         ·rcases n3 with n3|n3
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[F,M,Q,a3,bad62,d2,d4,e9,j,plusaug24,plusaug89,plusintD,q,q4,score61]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[F,M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d6,e2,e9,plusaug24,plusaug31,q,q4,s3]
             ·rcases plusaug18 with plusaug18|plusaug18
              ·rcases c2 with c2|c2
               ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                ·linarith only[N,Q,U,rowX63,a1,a3,b8,bad62,c,d2,d6,e9,plusaug24,plusaug89,plusintD,plusparA2,s3,w]
                ·linarith only[b1,b9,c2,plusaug18,plusaug20,plusparA2]
                ·linarith only[Q,U,a1,a3,b1,b9,bad62,c,c2,d2,d6,e9,plusaug18,plusaug24,plusaug31,plusaug89,plusparA2,s3,x]
               ·linarith only[C,N,U,a1,a3,b1,b7,b9,bad62,c,c0,c2,c8,d6,d9,e9,h3,n3,plusaug24,plusaug31,q4,s3,w,x]
              ·rcases plusaug55 with plusaug55|plusaug55
               ·linarith only[C,K,N,rowX63,a1,a3,b1,b2,b3,b9,bad62,c,c8,e9,h3,plusaug18,plusaug24,plusaug31,plusaug55,plusintD,q4]
               ·linarith only[F,N,a1,a3,b1,b7,b9,bad62,c,c0,d6,d9,h3,n3,plusaug18,plusaug24,plusaug31,plusaug55,plusaug89,plusintD,r,s3]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[B,C,F,N,Q,U,a1,b1,b8,b9,bad62,c,c8,d2,d6,e9,n,plusaug23,plusaug24,plusaug31,plusintD,s3]
            ·rcases plusaug89 with plusaug89|plusaug89
             ·linarith only[N,Q,a3,b8,bad62,d2,d4,e9,h3,j,plusaug23,plusaug24,plusaug89,plusintD,score61]
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·linarith only[U,plusaug24,plusaug41]
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·rcases a5 with a5|a5|a5|a5|a5
                ·linarith only[N,Q,U,rowX63,a1,a3,a5,bad62,c,d2,d4,d6,e9,plusaug24,plusintD,plusparA2,s3,w]
                ·linarith only[Q,a1,a3,a5,b8,bad62,c,h3,j,plusaug41,plusaug89,plusintD,r9,score61,w]
                ·linarith only[a5,plusparA2]
                ·linarith only[N,a1,a3,a5,b8,bad62,c,h3,plusaug24,plusaug31,plusaug41,plusintD,plusparA2,r9,score61]
                ·linarith only[a1,a5,c,plusaug89]
               ·linarith only[N,U,W,rowX63,a1,a3,b1,b2,b3,b7,b9,bad62,c,c0,d6,n3,plusaug23,plusaug24,plusaug31,plusintD,plusparA2,r,s3]
               ·linarith only[Q,U,W,a1,a3,b1,b2,b3,b7,b9,bad62,c,d6,n3,plusaug24,plusaug31,plusaug41,plusintD,plusparA2,r9,s3,score61]
              ·linarith only[C,F,N,U,W,a1,a3,b2,b3,b7,bad62,c,c0,c8,d6,e9,n3,plusaug23,plusaug24,plusaug31,plusaug41,plusintD,q4,s3]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[F,M,Q,a3,bad62,d2,d4,e9,j,plusaug24,plusaug89,plusintD,q,q4,score61]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[F,M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d6,e2,e9,plusaug24,plusaug31,q,q4,s3]
             ·rcases plusaug18 with plusaug18|plusaug18
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·linarith only[N,Q,U,rowX63,a1,a3,b8,bad62,c,d2,d6,e9,plusaug24,plusaug89,plusintD,plusparA2,s3,w]
               ·linarith only[K,N,Q,a1,a3,b1,b7,b9,bad62,c,d6,d9,h3,n3,plusaug18,plusaug24,plusaug31,plusparA2,r,s3,x]
               ·linarith only[Q,U,a1,a3,b1,b7,b9,bad62,c,d2,d6,d9,e9,n3,plusaug18,plusaug24,plusaug31,plusaug89,plusparA2,s3,x]
              ·linarith only[F,K,N,a1,a3,b1,b7,b9,bad62,c,d6,d9,h3,n3,plusaug18,plusaug24,plusaug31,plusaug89,plusintD,r,s3]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[B,C,F,N,Q,U,a1,b1,b8,b9,bad62,c,c8,d2,d6,e9,n,plusaug23,plusaug24,plusaug31,plusintD,s3]
            ·rcases a5 with a5|a5|a5|a5|a5
             ·linarith only[N,Q,U,W,rowX63,a1,a3,a5,b7,bad62,c,d2,d4,d6,e9,n3,plusaug24,plusintD,s3,w]
             ·linarith only[B,C,a1,a5,b8,bad62,c,c8,d2,e9,h3,j,n,plusaug23,plusaug24,plusaug31,plusintD,score61,w]
             ·linarith only[N,U,W,rowX63,a1,a3,a5,b7,bad62,c,d2,d6,e9,n3,plusaug23,plusaug24,plusaug31,plusintD,s3,score61]
             ·linarith only[N,U,W,rowX63,a1,a3,a5,b7,bad62,c,d2,d6,e9,n3,plusaug23,plusaug24,plusaug31,plusintD,s3,score61]
             ·linarith only[a1,a3,a5,bad62,c,d2,e9,h3,j,plusaug23,plusaug24,plusaug31,plusintD,score61,w]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases plusaug89 with plusaug89|plusaug89
           ·linarith only[F,M,Q,a3,bad62,d2,d4,e9,h3,j,plusaug24,plusaug89,plusintD,score61]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[F,M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,s3]
            ·rcases plusaug55 with plusaug55|plusaug55
             ·linarith only[F,K,N,a1,a3,b1,b2,b3,b9,bad62,c,d2,h3,n,plusaug24,plusaug31,plusaug55,plusaug89,plusintD,q4,r]
             ·rcases n3 with n3|n3<;>linarith only[B,N,Q,U,rowX63,a1,b3,b7,bad62,c,d2,d6,d9,h3,n,n3,plusaug24,plusaug31,plusaug55,plusaug89,plusintD,q4,s3]
          ·linarith only[F,N,Q,U,a1,a3,b1,b3,b9,bad62,c,d2,d4,d6,h3,n,plusaug23,plusaug24,plusintD,q4,s3]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases plusaug89 with plusaug89|plusaug89
          ·linarith only[F,M,Q,a3,bad62,d2,d4,e9,h3,j,plusaug24,plusaug89,plusintD,score61]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases c2 with c2|c2
            ·linarith only[F,M,N,Q,a1,a3,b1,b8,b9,bad62,c,c2,d2,e2,e9,plusaug24,plusaug31]
            ·linarith only[M,N,Q,U,a1,a3,b8,bad62,c,c2,d2,d6,e9,plusaug24,plusaug31,s3,w,x]
           ·linarith only[Q,U,rowX63,a1,a3,bad62,c,d2,d6,e9,j,plusaug24,plusaug31,plusaug89,plusintD,s3,w]
         ·rcases I with I|I|I
          ·linarith only[I,N,Q,U,rowX63,a1,a3,b8,bad62,c,d2,d6,e9,j,plusaug24,plusintD,s3,w]
          ·linarith only[B,C,I,U,a1,bad62,c,c8,d2,d6,e9,h3,j,n,plusaug23,plusaug24,plusintD,s3,score61,w]
          ·linarith only[F,I,N,U,a1,a3,b8,bad62,c,d2,d6,e9,j,plusaug23,plusaug24,plusintD,s3,score61]
       ·rcases d6 with d6|d6
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[B,C,F,L,N,Q,b0,b1,b8,b9,bad62,c,c8,d2,d6,e9,n,plusaug24,plusaug31,plusintD,r9,score61]
          ·linarith only[L,N,rowX63,a3,b0,bad62,c,d2,d6,e0,e9,h3,j,j6,p,plusaug24,plusaug31,plusintD,score62]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[U,plusaug24,plusaug42]
          ·linarith only[B,C,F,L,N,Q,a3,b8,bad62,c,c8,d2,d6,e9,n,p,plusaug23,plusaug42,plusintD,r9,score62]
          ·rcases I with I|I|I
           ·linarith only[B,C,I,L,N,Q,rowX63,a3,b8,bad62,c,c8,d2,d6,e9,n,p,plusaug24,plusintD,r9,w]
           ·linarith only[I,L,N,rowX63,a3,b8,bad62,c,d6,j,p,plusaug20,plusaug42,r9,score62]
           ·linarith only[I,L,N,U,rowX63,a3,b1,b9,bad62,c,d4,d6,plusaug24,plusaug42,r9,s3,score61,x]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases I with I|I|I
          ·rcases c5 with c5|c5
           ·linarith only[B,C,I,L,N,U,a9,b0,bad62,c,c5,c8,d2,d6,e0,e9,j,j6,n,p,plusaug31,plusintD,r9,score62]
           ·rcases A with A|A
            ·linarith only[A,B,C,I,L,N,U,a9,b0,b1,bad62,c,c5,c8,d2,d6,e0,e9,f3,j6,n,p,plusaug31,plusintD,r9]
            ·linarith only[A,B,C,I,L,N,b0,b1,bad62,c,c5,c8,d0,d2,d6,e0,e9,j6,n,p,plusaug31,plusintD,r9,score62]
          ·linarith only[I,L,N,U,rowX63,a3,b8,bad62,c,d6,e0,e2,j,j6,plusaug31,r9,score61]
          ·linarith only[B,C,I,L,N,U,rowX63,b1,b8,b9,bad62,c,c8,d6,e0,e2,j6,n,plusaug20,r9,score61,x]
         ·linarith only[L,N,U,rowX63,a3,b0,bad62,c,d6,e0,h3,j,j6,p,plusaug31,plusintD,s3,score62]
     ·rcases C with C|C
      ·rcases c with c|c|c
       ·linarith only[B,C,F,J,M,N,Q,b0,b3,b8,bad62,c,d2,d4,e9,h3,p,plusintD,r9,score62]
       ·rcases plusaug89 with plusaug89|plusaug89
        ·linarith only[B,C,F,J,M,N,Q,b0,b3,b8,bad62,d2,d4,e9,h3,p,plusaug89,plusintD,r9,score62]
        ·rcases r7 with r7|r7
         ·rcases d6 with d6|d6
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
            ·linarith only[N,Q,U,a1,a3,b0,b8,bad62,c,d2,d6,e9,plusaug24,plusaug89,plusintD,plusparA2,r9,s3,w]
            ·linarith only[B,C,J,K,N,Q,U,a1,b0,b1,b3,b9,bad62,c,d2,d6,e9,p,plusaug24,plusintD,plusparA2,r,r7,r9,s3]
            ·linarith only[M,Q,U,a1,a3,b0,b1,b9,bad62,c,d2,d6,e9,p,plusaug24,plusaug89,plusintD,plusparA2,r7,r9,s3]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[N,Q,U,a1,a3,b0,b1,b9,bad62,c,d2,d6,e9,plusaug23,plusaug24,plusaug31,plusintD,r9,s3]
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[U,plusaug24,plusaug42]
             ·linarith only[N,Q,U,a1,a3,b1,b9,bad62,c,d6,p,plusaug20,plusaug31,plusaug42,plusintD,r7,r9,s3,score62]
             ·rcases plusaug55 with plusaug55|plusaug55
              ·linarith only[B,C,J,N,W,a1,b0,b1,b3,b7,b9,bad62,c,c0,h3,p,plusaug23,plusaug24,plusaug42,plusaug55,r,r9,score62]
              ·linarith only[B,C,J,N,Q,U,W,a1,b0,b7,bad62,c,c0,d4,d6,p,plusaug23,plusaug24,plusaug42,plusaug55,r,r9,s3,score62]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases plusaug24 with plusaug24|plusaug24
            ·linarith only[B,C,J,N,Q,a1,b0,b1,b3,b8,b9,bad62,c,d2,e2,e9,p,plusaug24,plusaug31,r7,r9]
            ·linarith only[N,Q,U,a1,a3,b0,b1,b8,b9,bad62,c,d2,d6,e9,plusaug23,plusaug24,plusaug31,plusintD,r9,s3]
           ·linarith only[B,C,J,Q,U,a1,a3,a9,b0,bad62,c,d6,h3,j,plusaug31,plusaug89,plusintD,r9,s3,score62]
         ·rcases q4 with q4|q4
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases d6 with d6|d6
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[B,C,J,M,N,Q,U,a1,a3,a9,b1,b8,b9,bad62,c,d6,e2,e9,plusaug24,plusaug31,q,q4,r7,r9,s3]
             ·linarith only[B,C,J,N,Q,U,a1,b1,b3,b7,b9,bad62,c,c0,d2,d6,d9,e9,p,plusaug24,plusaug31,plusaug89,plusintD,r,r7,r9,s3]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[B,C,J,M,N,Q,U,a1,b1,b3,b8,b9,bad62,c,d6,e2,e9,p,plusaug24,plusaug31,q,q4,r7,r9,s3]
             ·linarith only[B,C,J,Q,U,a1,a3,a9,bad62,c,d2,d6,e9,j,plusaug24,plusaug31,plusaug89,plusintD,r7,r9,s3]
           ·rcases d6 with d6|d6
            ·linarith only[B,C,J,N,Q,U,a1,b1,b3,b9,bad62,c,d2,d4,d6,e9,p,plusaug23,plusaug24,plusintD,r7,r9,s3,score62]
            ·linarith only[B,C,J,N,Q,U,a1,a3,b3,b8,bad62,c,d2,d6,e9,p,plusaug23,plusaug24,plusintD,r7,r9,s3,score62]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases d6 with d6|d6
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[B,C,J,M,N,Q,U,a1,a3,a9,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,r7,r9,s3]
             ·linarith only[B,C,J,N,Q,U,a1,b1,b3,b7,b9,bad62,c,c0,d2,d6,d9,n,p,plusaug24,plusaug31,plusaug89,plusintD,q4,r,r7,r9,s3]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[B,C,J,M,N,Q,U,a1,b1,b3,b8,b9,bad62,c,d2,d6,e2,e9,p,plusaug24,plusaug31,r7,r9,s3]
             ·linarith only[B,C,J,Q,U,a1,a3,b3,bad62,c,d2,d6,h3,j,n,plusaug24,plusaug31,plusaug89,plusintD,q4,r7,r9,s3]
           ·rcases d6 with d6|d6
            ·linarith only[B,C,J,N,Q,U,a1,a3,b3,bad62,c,d2,d4,d6,h3,n,p,plusaug23,plusaug24,plusintD,q4,r7,r9,s3]
            ·linarith only[B,C,J,N,Q,U,a1,b3,b8,bad62,c,d2,d6,h3,n,p,plusaug23,plusaug24,plusintD,q4,r7,r9,s3]
       ·rcases d6 with d6|d6
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·linarith only[B,C,J,K,L,M,N,Q,b0,bad62,c,d6,e2,n,p,plusaug24,plusaug31,plusintD,pluspolar62,q,r,r9]
           ·linarith only[B,C,F,J,L,M,N,Q,a3,a9,b0,b1,b9,bad62,c,d2,d6,e9,plusaug24,plusaug31,plusintD,pluspolar62]
          ·linarith only[L,N,a3,b0,bad62,c,d2,d6,e0,e9,h3,j,j6,p,plusaug24,plusaug31,plusintD,r9,score62]
         ·rcases I with I|I|I
          ·linarith only[I,L,N,Q,a3,b0,bad62,c,d2,d6,e9,h3,j,p,plusaug24,plusintD,r9,w]
          ·linarith only[I,L,N,U,a3,b0,bad62,c,d2,d6,e9,h3,p,plusaug23,plusaug24,plusintD,r9,s3,score62]
          ·linarith only[I,K,L,N,a3,b0,bad62,c,d2,d4,d6,e9,h3,plusaug23,plusaug24,plusintD,r,r9,score62]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases r7 with r7|r7
          ·rcases q4 with q4|q4
           ·rcases plusaug24 with plusaug24|plusaug24
            ·rcases plusaug18 with plusaug18|plusaug18
             ·rcases b4 with b4|b4
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·rcases c2 with c2|c2
                ·linarith only[N,Q,U,a3,b1,b8,b9,bad62,c,c2,d7,e0,j6,p,plusaug18,plusaug24,plusaug41,q,q4,r9]
                ·rcases pluspolar62 with pluspolar62|pluspolar62
                 ·linarith only[B,C,J,L,N,U,b0,b4,bad62,c,c2,d6,d7,h3,p,plusaug24,plusaug31,plusaug41,pluspolar62,q,q4,r9,w]
                 ·linarith only[N,U,a3,a9,b1,b4,b9,bad62,c,c2,d7,p,plusaug24,plusaug41,pluspolar62,q,q4,r9,w]
               ·rcases pluspolar62 with pluspolar62|pluspolar62
                ·linarith only[B,C,J,K,L,N,U,b0,b4,bad62,c,d6,e0,h3,j6,p,plusaug18,plusaug24,plusintD,pluspolar62,r,r9,score62]
                ·rcases c2 with c2|c2
                 ·linarith only[L,N,U,a3,a9,b1,b4,b9,bad62,c,c2,d6,e0,j6,plusaug18,plusaug31,plusaug41,pluspolar62,r9,score62]
                 ·linarith only[L,N,U,a3,a9,b1,b4,b9,bad62,c,c2,d6,d7,e9,p,plusaug24,plusaug41,pluspolar62,q,q4,r9,w]
               ·linarith only[plusaug18,plusaug41]
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·rcases A with A|A
                ·linarith only[A,L,N,U,a3,b0,b4,bad62,c,d6,d7,e0,h3,j6,plusaug24,plusaug31,pluspolar62,q,q4,r7,r9,x]
                ·linarith only[A,B,C,J,L,N,U,b0,bad62,c,d6,d7,e0,j6,n,p,plusaug18,plusaug24,plusaug31,pluspolar62,q,q4,r9,score62]
               ·rcases c2 with c2|c2
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[B,C,J,L,N,b0,b1,b4,b9,bad62,c,c2,d6,n,p,plusadv12,plusaug18,plusaug24,plusaug31,pluspolar62,q,r9,score62]
                 ·linarith only[L,N,U,a3,b0,b4,bad62,c,d6,e0,j6,plusadv12,plusaug18,plusaug31,r9,s3,score62]
                 ·linarith only[B,C,J,L,N,b1,b4,b9,bad62,c,d0,d6,d7,e0,j,j6,p,plusadv12,plusaug24,pluspolar62,q,q4,r9,w]
                 ·linarith only[B,C,J,Q,U,a3,b4,bad62,c,e0,j6,n,p,plusadv12,plusaug24,plusintD,pluspolar62,q,r9,w]
                ·linarith only[B,C,J,L,N,U,b4,bad62,c,c2,d6,d7,e0,j,j6,p,plusaug20,plusaug24,pluspolar62,q,q4,r9,w]
             ·rcases b4 with b4|b4
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·linarith only[B,C,J,K,L,N,U,b0,b4,bad62,c,d6,d7,h3,p,plusaug18,plusaug24,plusaug31,plusintD,pluspolar62,q,q4,r,r9]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[L,N,a3,a9,b1,b4,b9,bad62,c,d0,d6,d7,e9,p,plusadv12,plusaug18,plusaug24,plusintD,pluspolar62,q,q4,r9]
                ·linarith only[L,N,U,a3,b0,b4,bad62,c,d6,e0,e9,j6,plusadv12,plusaug24,plusaug31,plusintD,pluspolar62,q,q4,r9,s3,score62]
                ·linarith only[F,L,N,a3,a9,b1,b4,b9,bad62,c,d0,d6,d7,p,plusadv12,plusaug18,plusaug24,plusintD,pluspolar62,q,q4]
                ·linarith only[Q,U,a3,a9,b1,b4,b9,bad62,c,d7,n,p,plusadv12,plusaug18,plusaug24,plusintD,pluspolar62,q,q4,r9]
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·linarith only[B,C,J,L,N,U,b0,b4,bad62,c,d6,d7,e0,h3,j6,p,plusaug18,plusaug20,plusaug24,plusintD,pluspolar62,q,q4,r9]
               ·linarith only[B,C,J,L,N,U,b4,bad62,c,d6,d7,e0,j,j6,p,plusaug18,plusaug20,plusaug24,plusintD,pluspolar62,q,q4,r9]
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·rcases A with A|A
              ·linarith only[A,B,C,J,L,N,U,b0,b8,bad62,c,d6,e2,e9,h3,p,plusaug23,plusaug24,plusaug31,pluspolar62,q,q4,r9]
              ·rcases I with I|I|I
               ·linarith only[A,B,C,I,J,L,N,b0,bad62,c,d0,d6,e9,n,p,plusaug24,plusaug31,pluspolar62,q,q4,r9,w]
               ·linarith only[A,I,L,N,U,a3,b0,bad62,c,d6,e2,e9,plusaug23,plusaug24,plusaug31,q,q4,r9,s3,score62]
               ·linarith only[A,B,C,I,J,L,N,U,b0,bad62,c,d2,d6,e2,e9,plusaug23,plusaug24,plusaug31,pluspolar62,q,q4,r9,score62]
             ·rcases b4 with b4|b4
              ·rcases I with I|I|I
               ·linarith only[I,L,N,U,a3,a9,b1,b4,b9,bad62,c,d6,n,p,plusaug24,plusintD,pluspolar62,q,r9,w]
               ·linarith only[I,L,N,U,a3,b0,b4,bad62,c,d6,e2,plusaug24,plusaug31,pluspolar62,r9,s3,score62]
               ·linarith only[I,L,N,U,a3,a9,b1,b4,b9,bad62,c,d6,n,plusaug23,plusaug24,pluspolar62,q,score61,w]
              ·rcases I with I|I|I
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[B,C,I,J,L,N,U,b0,b1,b4,b9,bad62,c,d6,n,p,plusadv12,plusaug24,plusaug31,pluspolar62,q,r9,w]
                ·linarith only[I,L,N,U,a3,b0,b4,bad62,c,d6,e0,e9,j6,plusadv12,plusaug24,plusaug31,plusintD,q,q4,r9,score62]
                ·linarith only[B,C,I,J,L,N,b4,bad62,c,d0,d6,e0,j,j6,n,plusadv12,plusaug24,plusintD,pluspolar62,q,r9,w]
                ·linarith only[B,C,I,J,Q,U,a3,b4,bad62,c,e0,j6,n,p,plusadv12,plusintD,pluspolar62,q,r9,w]
               ·linarith only[I,L,N,U,a3,b0,b4,bad62,c,d6,e2,h3,plusaug24,plusaug31,plusintD,r9,score62]
               ·linarith only[B,C,I,J,L,N,U,b4,bad62,c,d6,e0,j,j6,n,plusaug23,plusaug24,plusintD,pluspolar62,q,score61,w]
           ·rcases b4 with b4|b4
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·rcases plusaug24 with plusaug24|plusaug24
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·linarith only[B,C,J,L,N,U,b4,bad62,c,d2,d6,e0,h3,j6,n,p,plusaug24,plusaug31,plusintD,plusparA2,pluspolar62,q4,r7,r9]
               ·linarith only[B,C,J,K,L,M,N,U,b0,b4,bad62,c,d6,e0,e2,j6,p,plusaug24,plusparA2,pluspolar62,r,r9]
               ·linarith only[B,C,J,K,L,U,b0,b4,bad62,c,d2,d6,e0,e9,h3,j6,n,p,plusaug24,plusintD,plusparA2,pluspolar62,q4,r,r9]
              ·linarith only[B,C,J,L,N,U,b0,b1,b4,b9,bad62,c,d2,d6,e0,h3,j6,n,p,plusaug23,plusaug24,plusintD,pluspolar62,q4,r9]
             ·rcases I with I|I|I
              ·rcases c2 with c2|c2
               ·rcases plusaug18 with plusaug18|plusaug18
                ·linarith only[I,L,N,U,a3,a9,b1,b4,b9,bad62,c,c2,d2,d6,e0,j6,n,p,plusaug18,pluspolar62,q4,r9]
                ·rcases plusaug96 with plusaug96|plusaug96
                 ·linarith only[B,C,I,J,L,M,N,U,a3,b0,b4,bad62,c,d2,d6,e9,p,plusaug18,plusaug96,plusintD,pluspolar62,r9]
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[F,I,L,M,N,a3,a9,b1,b4,b9,bad62,c,c2,d2,d6,e2,n,p,plusadv12,plusaug96,pluspolar62,q4]
                  ·linarith only[I,K,L,N,U,a3,b0,b1,b9,bad62,c,d6,e0,e2,j6,plusadv12,plusaug96,r,r7,s3,score61]
                  ·linarith only[F,I,L,M,N,a3,a9,b4,bad62,c,c2,d2,d6,n,p,plusadv12,plusaug18,pluspolar62,q4,r7]
                  ·linarith only[I,L,M,U,a3,a9,b4,bad62,c,c2,d2,d6,n,p,plusadv12,plusaug18,pluspolar62,q4,r7,r9]
               ·rcases plusaug55 with plusaug55|plusaug55
                ·linarith only[C,J,L,M,U,d6,plusaug55,pluspolar62]
                ·rcases c5 with c5|c5
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[B,I,L,M,N,a3,b1,b4,b9,bad62,c,c2,c5,d2,d6,e9,p,plusadv12,plusaug41,plusaug55,pluspolar62,w]
                   ·linarith only[I,L,N,U,a3,b0,bad62,c,c2,d2,d6,e0,e9,h3,j6,plusadv12,plusaug31,r7,r9,score62]
                   ·linarith only[I,L,M,N,a3,a9,b4,bad62,c,c2,c5,d6,n,plusadv12,plusaug41,pluspolar62,q,r7,w]
                   ·linarith only[I,M,Q,U,a3,a9,b4,bad62,c,c2,c5,n,p,plusadv12,pluspolar62,q,r7,w]
                  ·linarith only[B,I,L,M,N,U,a3,b1,b4,b9,bad62,c,c2,c5,d2,d6,e9,p,plusaug41,plusaug55,pluspolar62,w]
                  ·linarith only[I,L,M,N,U,a3,a9,b4,bad62,c,c2,c5,d6,n,p,plusaug41,pluspolar62,q,r7]
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[B,I,L,M,N,a3,b1,b4,b9,bad62,c,c2,c5,d2,d6,e9,p,plusadv12,plusaug41,plusaug55,pluspolar62,w]
                   ·linarith only[I,L,N,U,a3,b0,bad62,c,c2,d2,d6,e0,e9,h3,j6,plusadv12,plusaug31,r7,r9,score62]
                   ·linarith only[I,L,M,N,a3,a9,b1,b4,bad62,c,c2,c5,d6,n,plusadv12,plusaug41,pluspolar62,q,r7,w]
                   ·linarith only[I,M,Q,U,a3,a9,b1,b4,bad62,c,c2,c5,f3,n,p,plusadv12,pluspolar62,q,w]
                  ·linarith only[B,I,L,M,N,U,a3,b1,b4,b9,bad62,c,c2,c5,d2,d6,e9,p,plusaug41,plusaug55,pluspolar62,w]
                  ·linarith only[I,L,M,N,U,a3,a9,b1,b4,bad62,c,c2,c5,d6,n,p,plusaug41,pluspolar62,q,r7]
              ·linarith only[I,L,N,U,a3,b0,b4,bad62,c,d6,e0,e2,j6,plusaug31,pluspolar62,r9,s3,score62]
              ·linarith only[I,L,M,N,U,a3,a9,b1,b4,b9,bad62,c,d6,n,plusaug23,pluspolar62,q,score61,w]
            ·rcases c2 with c2|c2
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases I with I|I|I
               ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                ·linarith only[B,C,I,J,L,N,U,bad62,c,d2,d6,e0,e2,h3,j6,n,p,plusaug31,plusintD,plusparA2,pluspolar62,q4,r7,r9]
                ·linarith only[B,C,I,J,K,L,M,N,U,b0,bad62,c,d2,d6,e0,e2,j6,n,p,plusparA2,pluspolar62,q,q4,r,r9]
                ·linarith only[B,C,I,J,K,L,U,b0,bad62,c,d2,d6,e0,e2,e9,h3,j6,n,p,plusintD,plusparA2,pluspolar62,q4,r,r9]
               ·linarith only[I,L,N,U,a3,b0,b4,bad62,c,d6,e0,e2,j6,plusaug31,plusintD,r7,r9,score62]
               ·linarith only[B,C,I,J,L,M,N,U,b0,b4,bad62,c,d2,d6,e0,e2,j6,n,plusaug23,pluspolar62,q,q4,score61,score62]
              ·rcases I with I|I|I
               ·linarith only[B,C,I,J,L,N,U,a3,b4,bad62,c,c2,d2,d6,e0,j,j6,n,p,pluspolar62,q4,r7,r9]
               ·linarith only[I,L,N,U,a3,b0,b4,bad62,c,d6,e0,e2,j6,plusaug31,plusintD,r7,r9,score62]
               ·linarith only[B,C,I,J,L,N,U,a3,b1,b4,b9,bad62,c,d2,d6,e0,j6,n,plusaug23,plusintD,pluspolar62,q4,r7,score61]
             ·rcases I with I|I|I
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·linarith only[B,C,I,J,L,N,U,b0,b4,bad62,c,c2,d2,d6,e0,e9,h3,j6,n,p,pluspolar62,q,r9,w]
               ·linarith only[B,C,I,J,L,N,U,b4,bad62,c,c2,d6,e0,j,j6,n,p,pluspolar62,q,r7,r9,w]
              ·linarith only[I,L,N,U,a3,b0,b4,bad62,c,c2,d6,h3,plusaug31,r7,r9,score61,score62]
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·linarith only[B,C,I,J,L,N,U,b0,b4,bad62,c,c2,d6,e0,h3,j6,n,plusaug23,pluspolar62,q,r7,score61,score62]
               ·linarith only[B,C,I,J,L,M,N,U,b4,bad62,c,c2,d6,e0,j6,n,plusaug23,pluspolar62,q,r7,score61,w]
          ·rcases plusaug96 with plusaug96|plusaug96
           ·linarith only[B,C,F,J,M,N,Q,b3,b8,bad62,c,d2,e2,e9,h3,p,plusaug23,plusaug96,r7,score62]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[B,C,J,L,M,N,U,bad62,c,d2,d6,e0,e2,e9,h3,j6,p,plusaug23,plusaug96,pluspolar62,r7,r9,x]
            ·rcases plusaug24 with plusaug24|plusaug24
             ·rcases b4 with b4|b4
              ·rcases plusaug18 with plusaug18|plusaug18
               ·rcases plusaug84 with plusaug84|plusaug84
                ·linarith only[M,N,Q,a3,a9,bad62,c,e0,j6,n,p,plusaug18,plusaug24,plusaug84,pluspolar62,q,r7,r9]
                ·rcases c5 with c5|c5
                 ·linarith only[L,M,N,U,a3,a9,b4,bad62,c,c5,d6,e0,j6,n,p,plusaug24,plusaug84,pluspolar62,q,w]
                 ·linarith only[L,M,N,U,a3,a9,b4,bad62,c,c5,d6,f3,n,p,plusaug24,plusaug84,pluspolar62,q,r7,w]
               ·linarith only[L,M,N,U,a3,a9,b4,bad62,c,d6,e0,j6,n,p,plusaug18,plusaug24,pluspolar62,q,r7,r9]
              ·linarith only[B,C,J,M,N,Q,U,a3,b4,bad62,c,e0,e2,j6,n,p,plusaug24,pluspolar62,q,r7,r9]
             ·rcases b4 with b4|b4
              ·linarith only[L,N,U,a3,a9,b4,bad62,c,d6,j,n,p,plusaug23,plusaug24,pluspolar62,q,r7,r9,w]
              ·linarith only[B,C,J,L,U,a3,b4,bad62,c,d6,e0,j,j6,n,p,plusaug23,plusaug24,pluspolar62,q,r7,r9,w]
         ·linarith only[L,N,U,a3,b0,bad62,c,d6,e0,h3,j,j6,p,plusaug31,plusintD,r9,s3,score62]
      ·rcases q4 with q4|q4
       ·rcases c with c|c|c
        ·rcases plusaug24 with plusaug24|plusaug24
         ·linarith only[K,M,Q,a3,bad62,c,d2,d4,e0,e9,j,j6,plusaug24,plusintD,r,r9]
         ·linarith only[Q,a3,b0,bad62,c,d2,d4,e9,h3,j,plusaug23,plusaug24,plusintD,r9,score61]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases plusaug89 with plusaug89|plusaug89
          ·linarith only[K,M,Q,a3,bad62,d2,d4,e0,e9,j,j6,plusaug24,plusaug89,plusintD,r,r9]
          ·rcases d6 with d6|d6
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[F,M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d6,e2,e9,plusaug24,plusaug31,q,q4,s3]
            ·rcases n3 with n3|n3
             ·rcases plusaug18 with plusaug18|plusaug18
              ·rcases c2 with c2|c2
               ·linarith only[N,Q,U,a1,a3,b0,b1,b9,bad62,c,c2,d2,d6,e9,plusaug18,plusaug24,plusaug31,plusaug89,r9,s3]
               ·linarith only[C,N,U,a1,a3,b0,b1,b7,b9,bad62,c,c0,c2,c8,d6,d9,e9,h3,n3,plusaug24,plusaug31,q4,r9,s3,w]
              ·linarith only[C,N,U,a1,a3,b0,b1,b7,b9,bad62,c,c0,c8,d6,d9,e9,h3,n3,plusaug18,plusaug24,plusaug31,plusintD,q4,r9,s3]
             ·rcases plusaug18 with plusaug18|plusaug18
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·linarith only[N,Q,U,a1,a3,b0,b8,bad62,c,d2,d6,e9,plusaug24,plusaug89,plusintD,plusparA2,r9,s3,w]
               ·linarith only[K,N,Q,a1,a3,b0,b1,b7,b9,bad62,c,d6,d9,h3,n3,plusaug18,plusaug24,plusaug31,plusparA2,r,r9,s3]
               ·linarith only[Q,U,a1,a3,b0,b1,b7,b9,bad62,c,d2,d6,d9,e9,n3,plusaug18,plusaug24,plusaug31,plusaug89,plusparA2,r9,s3]
              ·linarith only[K,N,a1,a3,b0,b1,b7,b9,bad62,c,d6,d9,h3,n3,plusaug18,plusaug24,plusaug31,plusaug89,plusintD,r,r9,s3]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·rcases b4 with b4|b4
             ·linarith only[B,C,M,N,Q,U,a1,a3,b1,b4,b8,b9,bad62,c,c8,d6,e2,e9,plusaug24,plusaug31,q,q4,r9,s3]
             ·linarith only[M,N,Q,U,a1,a3,b1,b4,b8,b9,bad62,c,d6,e2,e9,plusaug24,plusaug31,q,q4,r9,s3]
            ·linarith only[Q,U,a1,a3,b0,bad62,c,d2,d6,e9,j,plusaug24,plusaug31,plusaug89,plusintD,r9,s3,w]
         ·rcases n3 with n3|n3
          ·rcases d6 with d6|d6
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[B,C,N,Q,U,a1,b0,b1,b9,bad62,c,c8,d2,d6,e9,n,plusaug23,plusaug24,plusaug31,plusintD,r9,s3]
            ·rcases plusaug89 with plusaug89|plusaug89
             ·linarith only[Q,a3,b0,bad62,d2,d4,e9,h3,j,plusaug23,plusaug24,plusaug89,plusintD,r9,score61]
             ·rcases a5 with a5|a5|a5|a5|a5
              ·linarith only[N,Q,U,a1,a3,a5,b0,b1,b9,bad62,c,d2,d4,d6,e9,plusaug24,plusintD,r9,s3]
              ·linarith only[a1,a5,b8,c,plusaug20,plusaug31,plusaug89]
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·linarith only[a5,plusparA2]
               ·linarith only[N,U,W,a1,a3,b0,b1,b2,b3,b7,b9,bad62,c,c0,d6,n3,plusaug23,plusaug24,plusaug31,plusintD,plusparA2,r,r9,s3]
               ·linarith only[Q,U,a1,a3,b0,b1,b9,bad62,c,d2,d4,d6,e9,plusaug23,plusaug24,plusintD,plusparA2,r9,s3]
              ·linarith only[N,U,a1,a3,a5,b0,b1,b9,bad62,c,d2,d6,e9,plusaug23,plusaug24,plusaug31,plusintD,r9,s3]
              ·linarith only[a1,a5,c,plusaug89]
           ·rcases I with I|I|I
            ·linarith only[I,N,Q,U,a1,a3,b0,b8,bad62,c,d2,d6,e9,j,plusaug24,plusintD,r9,s3,w]
            ·linarith only[B,C,I,U,a1,b0,bad62,c,c8,d2,d6,e9,h3,j,n,plusaug23,plusaug24,plusintD,r9,s3,w]
            ·linarith only[I,N,U,a1,a3,b0,b8,bad62,c,d2,d6,e9,j,plusaug23,plusaug24,plusintD,r9,s3,score61]
          ·rcases d6 with d6|d6
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[B,C,N,Q,U,a1,b0,b1,b9,bad62,c,c8,d2,d6,e9,n,plusaug23,plusaug24,plusaug31,plusintD,r9,s3]
            ·rcases a5 with a5|a5|a5|a5|a5
             ·linarith only[N,Q,U,W,a1,a3,a5,b0,b7,bad62,c,d2,d4,d6,e9,n3,plusaug24,plusintD,r9,s3,w]
             ·linarith only[B,C,a1,a5,b8,bad62,c,c8,d2,e9,h3,j,n,plusaug23,plusaug24,plusaug31,plusintD,score61,w]
             ·linarith only[N,U,W,a1,a3,a5,b0,b1,b7,b9,bad62,c,d2,d6,e9,n3,plusaug23,plusaug24,plusaug31,plusintD,r9,s3]
             ·linarith only[N,U,a1,a3,a5,b0,b1,b9,bad62,c,d2,d6,e9,plusaug23,plusaug24,plusaug31,plusintD,r9,s3]
             ·linarith only[a1,a3,a5,bad62,c,d2,e9,h3,j,plusaug23,plusaug24,plusaug31,plusintD,score61,w]
           ·rcases I with I|I|I
            ·linarith only[I,N,Q,U,a1,a3,b0,b8,bad62,c,d2,d6,e9,j,plusaug24,plusintD,r9,s3,w]
            ·linarith only[B,C,I,U,a1,b0,bad62,c,c8,d2,d6,e9,h3,j,n,plusaug23,plusaug24,plusintD,r9,s3,w]
            ·linarith only[I,N,U,a1,a3,b0,b8,bad62,c,d2,d6,e9,j,plusaug23,plusaug24,plusintD,r9,s3,score61]
        ·rcases d6 with d6|d6
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[B,C,F,L,N,Q,a3,b0,b1,b8,b9,bad62,c,c8,d2,d6,e9,n,plusaug24,plusaug31,plusintD,q,q4]
           ·linarith only[B,C,L,N,Q,U,b0,b1,b9,bad62,c,c8,d2,d6,e9,n,plusaug23,plusaug24,plusaug31,plusintD,r9,s3]
          ·linarith only[L,N,U,a3,b0,bad62,c,d2,d6,e9,h3,p,plusaug23,plusaug31,plusintD,q,q4,r9,s3,score62]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases b4 with b4|b4
            ·linarith only[B,C,L,N,U,a9,b0,b1,b4,b9,bad62,c,c8,d2,d6,e9,p,plusaug24,plusaug31,plusintD,q4,r9,score62,w]
            ·linarith only[B,C,L,N,U,b0,b1,b4,b9,bad62,c,c8,d6,d7,e0,j6,n,p,plusaug24,plusaug31,plusintD,q,q4,r9,score62]
           ·rcases b4 with b4|b4
            ·rcases I with I|I|I
             ·linarith only[B,C,I,K,L,N,U,a9,b0,b1,b4,b9,bad62,c,c8,d2,d6,e9,n,p,plusaug24,plusintD,r9,score62]
             ·linarith only[B,C,I,K,L,N,U,a3,b0,b4,bad62,c,c8,d6,e9,plusaug23,plusaug24,plusaug31,plusintD,q4,r9,s3,score62]
             ·linarith only[B,C,I,L,N,U,a3,a9,b0,b1,b4,b9,bad62,c,c8,d2,d6,e9,plusaug23,plusaug24,plusintD,q4,score61,score62]
            ·linarith only[B,C,K,L,N,U,b0,b1,b4,b9,bad62,c,c8,d6,n,p,plusaug23,plusaug24,plusaug31,plusintD,r9,score62]
          ·linarith only[L,N,U,a3,b0,bad62,c,d6,e0,h3,j,j6,p,plusaug31,plusintD,r9,s3,score62]
       ·rcases c with c|c|c
        ·rcases plusaug24 with plusaug24|plusaug24
         ·linarith only[K,M,Q,a3,bad62,c,d2,d4,e0,e9,j,j6,plusaug24,plusintD,r,r9]
         ·linarith only[F,N,Q,a3,a9,b8,bad62,c,d2,d4,h3,j,n,plusaug23,plusaug24,plusintD,q4]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases plusaug89 with plusaug89|plusaug89
          ·linarith only[K,M,Q,a3,bad62,d2,d4,e0,e9,j,j6,plusaug24,plusaug89,plusintD,r,r9]
          ·rcases d6 with d6|d6
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[F,M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,s3]
            ·rcases plusaug55 with plusaug55|plusaug55
             ·linarith only[K,N,a1,a3,b0,b1,b2,b3,b9,bad62,c,d2,h3,n,plusaug24,plusaug31,plusaug55,plusaug89,plusintD,q4,r,r9]
             ·rcases n3 with n3|n3<;>linarith only[B,N,Q,U,a1,b0,b3,b7,bad62,c,d2,d6,d9,h3,n,n3,plusaug24,plusaug31,plusaug55,plusaug89,plusintD,q4,r9,s3]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·linarith only[B,C,F,M,N,Q,U,a1,b8,bad62,c,c8,d2,d6,e2,e9,n,plusaug24,plusaug31,pluspolar62,q4,s3]
             ·linarith only[F,M,N,Q,a1,a3,b1,b3,b8,b9,bad62,c,d2,e2,e9,plusaug24,plusaug31,pluspolar62]
            ·linarith only[Q,U,a1,a3,a9,b0,bad62,c,d2,d6,h3,j,n,plusaug24,plusaug31,plusaug89,plusintD,q4,r9,s3]
         ·rcases d6 with d6|d6
          ·linarith only[N,Q,U,a1,a3,b0,b1,b3,b9,bad62,c,d2,d6,e2,h3,n,plusaug23,plusaug24,plusintD,q4,r9,s3]
          ·linarith only[B,C,N,Q,U,a1,b0,b3,b8,bad62,c,c8,d2,d6,j,n,plusaug23,plusaug24,plusintD,q4,r9,s3]
        ·rcases plusaug89 with plusaug89|plusaug89
         ·linarith only[F,M,N,Q,a3,b0,b8,bad62,c,d2,e2,e9,h3,p,plusaug89,plusintD,score62]
         ·rcases r7 with r7|r7
          ·rcases d6 with d6|d6
           ·rcases plusaug24 with plusaug24|plusaug24
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[B,C,F,L,M,N,Q,a3,a9,b0,b1,b9,bad62,c,c8,d2,d6,e9,n,plusaug24,plusaug31,plusintD,q4]
             ·linarith only[B,C,L,N,a3,b0,b3,bad62,c,c8,d2,d6,e9,h3,n,p,plusaug24,plusaug31,plusaug89,plusintD,q4,r9]
            ·linarith only[B,C,L,N,Q,b0,b3,b8,bad62,c,c8,d2,d6,j,n,p,plusaug23,plusaug24,plusintD,q4,r9]
           ·rcases I with I|I|I
            ·rcases plusaug31 with plusaug31|plusaug31
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·linarith only[B,C,I,L,M,N,U,b0,b8,bad62,c,c8,d2,d6,e0,e2,j6,n,p,plusaug31,pluspolar62,q4,r7,r9]
              ·rcases c2 with c2|c2
               ·rcases plusaug18 with plusaug18|plusaug18
                ·linarith only[B,C,I,L,N,U,a9,b0,b1,b8,b9,bad62,c,c2,c8,d2,d6,e0,j6,n,p,plusaug18,plusaug31,q4,r9]
                ·rcases b4 with b4|b4
                 ·linarith only[B,C,I,L,M,N,U,a3,a9,b1,b4,b9,bad62,c,c8,d2,d6,e9,n,p,plusaug18,plusintD,pluspolar62,r9]
                 ·linarith only[B,C,I,L,M,N,U,b4,bad62,c,c8,d2,d6,e0,j6,n,p,plusaug18,plusaug31,plusintD,pluspolar62,q4,r7,r9]
               ·rcases b4 with b4|b4
                ·linarith only[B,C,I,L,M,N,U,a9,b0,b1,b4,b9,bad62,c,c2,c8,d2,d6,e9,n,p,pluspolar62,w,x]
                ·linarith only[B,C,I,L,M,N,U,b0,b4,bad62,c,c2,c8,d2,d6,e0,e9,j6,n,p,r9,w]
             ·linarith only[I,L,U,a3,a9,b0,b3,bad62,c,d2,d6,h3,j,n,p,plusaug31,plusaug89,plusintD,q4,r9]
            ·linarith only[I,L,U,a3,b0,bad62,c,d6,h3,j,p,plusaug89,plusintD,r9,s3,score62]
            ·rcases c5 with c5|c5<;>linarith only[B,C,I,L,N,U,a9,b0,b1,b8,b9,bad62,c,c5,c8,d2,d6,e0,e2,e9,j6,n,plusaug23,q4]
          ·linarith only[B,C,M,N,Q,b8,bad62,c,c8,d2,e0,e2,e9,h3,j6,n,p,plusaug23,r7,r9,x]
 ·linarith only[b3,d7,e9,n]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64nr (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v):
 0≤17*k-3*l-19*s+4*a+7*d+1*o-4*(a%2)+60*i-8*b+8*yy+1*P-1*R+4*v:=by
 have old62:=row_r r pr
 simp only[grade] at old62
 have score61:=row_r61 r pr
 have score62:=row62r r pr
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
 refine tree64nr (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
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
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r0 r11 r3 r40 r9;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tw;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - eu ex na nb;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·simp only[grade61] at score61;clear * - score61;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
