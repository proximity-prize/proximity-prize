import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat67Part5
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part61 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ d)
 (j8:0≤ -g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases C with C|C
 ·rcases plusrootb157 with plusrootb157|plusrootb157
  ·rcases r7 with r7|r7
   ·rcases n9 with n9|n9
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[F,M,Q,rowX63,a4,b1,b7,b8,b9,bad62,e0,j,j4,m4,n3,p,plusaug89,r7,score62,w]
     ·rcases c with c|c|c
      ·linarith only[c,plusaug89]
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[F,N,U,a1,a3,a4,b1,b4,b8,b9,bad62,c,p,plusaug31,plusaug41,plusrootb157,r7,score62,w,x]
        ·linarith only[F,N,U,rowX63,a1,a3,a4,b0,b1,b8,b9,bad62,c,e1,p,plusaug31,plusaug41,plusaug89,r7,score62]
       ·rcases d6 with d6|d6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,U,a1,a3,a4,b1,b4,b9,bad62,c,d2,e9,p,plusaug23,plusaug31,plusaug41,r7,score62,w,x]
         ·linarith only[B,C,F,J,N,U,rowX63,a1,b3,b4,b7,bad62,c,d2,d6,e0,e9,m4,n3,n9,plusaug31,plusaug41,plusaug89,s3,score62,x]
        ·rcases I with I|I|I
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[B,C,I,J,N,Q,U,rowX63,a1,a4,b3,b4,b8,bad62,c,d2,d6,e0,e9,m4,plusaug41,plusaug89,plusparA2,s3,x]
          ·linarith only[B,C,F,I,J,N,Q,U,a1,a4,b1,b3,b4,b9,bad62,c,d2,d6,e9,p,plusaug41,plusparA2,r7,s3,x]
          ·linarith only[F,I,M,Q,U,a1,a3,a4,a9,b8,bad62,c,d2,d6,e9,j8,plusaug89,plusparA2,s3,x]
         ·linarith only[B,C,I,J,Q,U,rowX63,a1,a4,b3,b4,b7,bad62,c,d6,e0,j,m4,n3,plusaug23,plusaug41,plusaug89,s3,score62,x]
         ·linarith only[F,I,L,N,U,rowX63,a1,a3,a4,b1,b4,b8,b9,bad62,c,d6,e0,e1,m4,r7,s3,score61]
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[F,N,U,rowX63,a1,a4,b0,b1,b4,b9,bad62,c,d4,e1,e9,p,plusaug41,plusaug42,q,q4,r7,score62]
        ·linarith only[F,N,Q,rowX63,a1,a4,b1,b8,b9,bad62,c,d2,e1,e9,p,plusaug20,plusaug23,plusaug41,plusaug42,r7]
        ·linarith only[plusaug41,plusaug42]
      ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
       ·linarith only[B,C,J,N,Q,U,a4,b3,b4,b8,bad62,c,e0,m4,p,plusaug20,plusaug23,plusaug89,plusparA2,plusrootb157,score62,x]
       ·linarith only[B,C,F,J,N,U,a3,a4,b0,b1,b3,b4,b7,b9,bad62,c,d2,e9,n3,p,plusparA2,plusrootb157,score61,x]
       ·linarith only[B,C,F,J,U,a3,a4,b0,b3,b4,b7,bad62,c,d2,e0,e9,m4,n3,p,plusparA2,plusrootb157,score61,score62,x]
    ·rcases c with c|c|c
     ·linarith only[F,M,Q,rowX63,b1,b7,b9,bad62,c,d4,e0,j,j4,m4,n3,n9,p,r7,score62,w]
     ·linarith only[B,C,J,N,Q,U,a1,b1,b3,b4,b8,b9,bad62,c,d4,e2,n9,p,plusaug20,plusaug23,r7,score62,x]
     ·linarith only[F,N,Q,U,rowX63,a3,b0,b4,b7,bad62,c,e0,j4,m4,n3,n9,p,plusrootb157,score62,x]
   ·rcases c with c|c|c
    ·linarith only[B,C,F,J,M,Q,rowX63,a0,a4,a9,b7,b8,bad62,c,j,j4,n3,score62,w]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[B,C,F,J,M,Q,rowX63,a0,a4,a9,b7,b8,bad62,j,j4,n3,plusaug89,score62,w]
     ·rcases plusaug18 with plusaug18|plusaug18
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·rcases d6 with d6|d6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[B,C,F,J,N,Q,U,a1,a4,a9,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,q,q4,s3,score62,w,x]
         ·linarith only[B,C,F,J,N,Q,U,a1,b1,b3,b7,b9,bad62,c,d6,n3,p,plusaug18,plusaug31,plusaug41,plusaug89,s3,score62,x]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases I with I|I|I
          ·linarith only[B,C,I,J,M,N,Q,U,a1,a4,b1,b3,b8,b9,bad62,c,d6,e9,p,plusaug18,plusaug31,q,q4,s3,x]
          ·linarith only[F,I,M,N,U,rowX63,a1,a3,a4,b8,bad62,c,d6,plusaug18,plusaug31,s3,score61]
          ·linarith only[F,I,M,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d6,plusaug18,plusaug31,s3,score61,x]
         ·linarith only[U,a1,c,d6,plusaug31,plusaug41,plusaug89,s3]
       ·rcases d6 with d6|d6
        ·linarith only[B,C,J,M,N,Q,U,a1,a4,b1,b3,b7,b9,bad62,c,d6,n3,plusaug18,plusaug23,plusaug41,plusaug89,r7,s3,score62,x]
        ·linarith only[B,C,J,M,N,Q,U,a1,a4,a9,b3,b8,bad62,c,d6,plusaug18,plusaug23,plusaug41,plusaug89,r7,s3,score62,x]
       ·linarith only[plusaug18,plusaug41]
      ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
       ·linarith only[plusaug23,plusone62]
       ·rcases d6 with d6|d6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug18,plusaug31,plusone62,q,q4,s3,x]
         ·linarith only[B,C,J,N,Q,U,rowX63,a1,b3,b7,bad62,c,d2,d6,e1,e9,n3,p,plusaug18,plusaug31,plusaug89,plusone62,s3,score62]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug18,plusaug31,plusone62,q,q4,s3,x]
         ·linarith only[B,C,J,Q,U,rowX63,a1,a4,b3,bad62,c,d2,d6,e1,e9,j,plusaug18,plusaug31,plusaug89,plusone62,plusrootb157,s3]
       ·rcases d6 with d6|d6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug18,plusaug31,q,q4,s3,score61,x]
         ·linarith only[B,C,F,J,N,Q,U,rowX63,a1,b3,b7,bad62,c,d6,e1,n3,p,plusaug18,plusaug31,plusaug89,plusone62,s3,score62]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[plusone62,plusparA2]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases I with I|I|I
           ·linarith only[F,I,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug18,plusaug31,q,q4,s3,x]
           ·linarith only[F,I,K,N,U,rowX63,a1,a3,b1,b7,b9,bad62,c,d6,d7,n3,plusaug31,plusparA2,q,q4,r,s3,score61]
           ·linarith only[F,I,N,U,rowX63,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug18,plusparA2,q,q4,s3,score61]
          ·linarith only[B,C,F,J,N,Q,U,rowX63,a1,a3,a9,b7,bad62,c,d6,j4,n3,plusaug18,plusaug31,plusparA2,s3,score62]
         ·linarith only[F,M,Q,U,rowX63,a1,a4,b8,bad62,c,d6,d7,e1,e9,plusaug18,plusparA2,q,q4,s3,score61]
       ·linarith only[B,C,J,Q,rowX63,a1,a4,b3,b8,bad62,c,d2,e1,e9,j,plusaug18,plusaug20,plusaug23,plusaug89,plusone62,plusrootb157]
       ·rcases d6 with d6|d6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug18,plusaug31,q,q4,s3,score61,x]
         ·linarith only[B,C,F,J,N,U,rowX63,a1,b3,b7,bad62,c,d2,d6,e1,e9,n3,p,plusaug18,plusaug31,plusaug89,plusone62,s3,score62]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases I with I|I|I
          ·linarith only[F,I,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug18,plusaug31,q,q4,s3,x]
          ·linarith only[F,I,N,U,rowX63,a1,a3,a4,b8,bad62,c,d6,d7,e1,plusaug18,plusaug31,q,q4,s3,score61]
          ·linarith only[F,I,N,U,rowX63,a1,a4,b1,b8,b9,bad62,c,d6,d7,e1,e9,plusaug18,q,q4,s3,score61]
         ·linarith only[F,U,rowX63,a1,a4,bad62,c,d2,d6,e1,e9,j,plusaug18,plusaug23,plusaug31,plusaug89,plusone62,s3]
       ·linarith only[Q,d4,plusaug20,plusone62]
       ·linarith only[a1,c,plusaug89,plusone62]
    ·linarith only[B,C,F,J,M,N,U,a4,b0,b3,b4,b8,bad62,c,d7,j,p,plusaug23,plusrootb157,q,q4,r7,x]
  ·rcases c with c|c|c
   ·linarith only[F,M,rowX63,a0,a3,a4,a9,b7,bad62,c,d7,e1,j,j8,n3,old62,p,plusrootb157,q,q4]
   ·linarith only[F,N,a1,a3,a4,a9,b8,bad62,c,d2,e9,j,j8,p,plusaug20,plusrootb157,score61,w,x]
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·linarith only[N,a3,a4,b7,bad62,c,d7,e0,e2,j,j8,m4,n3,p,plusaug20,plusaug23,pluspolar62,plusrootb157,q,q4,x]
    ·rcases d6 with d6|d6
     ·linarith only[A,B,C,J,L,Q,U,b4,b7,bad62,c,d6,d7,e2,j,j8,n3,plusaug20,plusaug23,pluspolar62,plusrootb157,q,q4,score62,x]
     ·linarith only[F,L,U,a0,a4,a9,b4,bad62,c,d6,d7,j,j8,p,plusaug20,plusaug23,pluspolar62,plusrootb157,q,q4,w,x]
 ·rcases plusrootb157 with plusrootb157|plusrootb157
  ·rcases q2 with q2|q2
   ·rcases plusaug89 with plusaug89|plusaug89
    ·linarith only[B,C,F,M,N,Q,rowX63,b1,b7,b8,b9,bad62,c8,d4,e1,e9,j,j8,n3,plusaug89,q4,score61]
    ·rcases c with c|c|c
     ·linarith only[c,plusaug89]
     ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
      ·linarith only[plusaug23,plusone62]
      ·rcases d6 with d6|d6
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[B,C,M,N,Q,U,a1,a4,b1,b4,b9,bad62,c,c8,d6,e9,j8,plusaug31,plusone62,q,q2,q4,s3,w,x]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[N,Q,rowX63,a1,a3,a4,b7,b8,bad62,c,d2,e1,e9,n3,plusaug89,plusone62,plusparA2]
         ·linarith only[B,C,F,K,M,N,Q,U,a1,b1,b7,b9,bad62,c,d2,d6,e9,j8,n3,plusaug31,plusone62,plusparA2,q4,s3,x]
         ·linarith only[B,C,Q,U,rowX63,a1,a3,b1,b7,b9,bad62,c,c8,d2,d6,e1,e9,j8,n3,plusaug31,plusaug89,plusone62,plusparA2,q4,s3]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[B,C,N,Q,U,rowX63,a1,a4,a9,b8,bad62,c,c8,d2,d6,e1,e9,j8,plusaug89,plusone62,plusparA2,q4,s3]
        ·linarith only[B,C,N,Q,U,rowX63,a1,a4,b1,b4,b9,bad62,c,c8,d6,d7,e9,j8,plusone62,plusparA2,q,q2,q4,s3,x]
        ·linarith only[B,C,M,Q,U,rowX63,a1,a4,a9,b8,bad62,c,c8,d2,d6,e1,e9,j8,plusaug89,plusone62,plusparA2,q4,s3]
      ·rcases d6 with d6|d6
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[B,C,N,Q,U,a1,a4,b1,b4,b9,bad62,c,c8,d6,d7,e9,j8,plusaug23,plusaug31,q,q2,q4,s3,w,x]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[plusone62,plusparA2]
         ·linarith only[B,C,F,K,M,N,Q,U,a1,b1,b7,b9,bad62,c,d2,d6,e9,j8,n3,plusaug31,plusparA2,q4,s3,score61,x]
         ·linarith only[B,C,F,Q,U,rowX63,a1,a3,b7,bad62,c,c8,d6,e1,e9,j8,n3,plusaug31,plusaug89,plusone62,plusparA2,q4,s3,score61]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[plusone62,plusparA2]
        ·linarith only[B,C,F,N,Q,U,a1,a4,b1,b4,b9,bad62,c,c8,d6,d7,e9,j8,plusparA2,q,q2,q4,s3,score61,x]
        ·linarith only[B,C,F,M,Q,U,rowX63,a1,a4,b1,b4,b9,bad62,c,c8,d6,e1,e9,j8,plusone62,plusparA2,q2,q4,s3,score61]
      ·linarith only[B,C,Q,rowX63,a1,a4,a9,b8,bad62,c,c8,e1,e9,j,j8,plusaug20,plusaug23,plusaug89,plusone62,q4,score61]
      ·rcases d6 with d6|d6
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[B,C,K,N,Q,U,a1,a4,b1,b7,b9,bad62,c,c8,d6,d7,e2,j8,n3,plusaug23,plusaug31,pluspolar62,q4,s3,x]
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[B,C,F,N,rowX63,a1,a3,a4,b8,bad62,c,c8,e1,e9,j8,plusaug31,plusaug89,plusone62,plusparA2,q4,score61]
          ·linarith only[B,C,F,K,M,N,Q,U,a1,b1,b7,b9,bad62,c,d2,d6,e9,j8,n3,plusaug31,plusparA2,q4,s3,score61,x]
          ·linarith only[B,C,F,Q,U,rowX63,a1,a3,b7,bad62,c,c8,d6,e1,e9,j8,n3,plusaug31,plusaug89,plusone62,plusparA2,q4,s3,score61]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[B,C,N,Q,U,a1,a4,b1,b4,b9,bad62,c,c8,d7,e9,j8,plusaug23,plusaug31,pluspolar62,q,q2,q4,score61,x]
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[B,C,F,N,rowX63,a1,a3,a4,b8,bad62,c,c8,e1,e9,plusaug31,plusaug89,plusone62,plusparA2,pluspolar62,q4,score61]
          ·linarith only[B,C,F,K,M,N,Q,U,a1,b1,b7,b9,bad62,c,d2,d6,e9,n3,plusaug31,plusparA2,pluspolar62,q4,s3,score61,x]
          ·linarith only[B,C,F,Q,U,rowX63,a1,b7,bad62,c,c8,d6,e1,e9,j8,n3,plusaug31,plusaug89,plusone62,plusparA2,pluspolar62,q4,s3,score61]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[B,C,N,Q,U,a1,a4,a9,b4,b8,bad62,c,c8,e9,j8,plusaug23,plusaug89,plusone62,plusparA2,q2,q4,score61,x]
        ·linarith only[B,C,F,N,Q,U,a1,a4,b1,b4,b9,bad62,c,c8,d6,d7,e9,j8,plusparA2,q,q2,q4,s3,score61,x]
        ·linarith only[B,C,F,M,Q,U,rowX63,a1,a4,a9,b4,bad62,c,c8,d6,e9,j8,plusaug89,plusparA2,q2,q4,s3,score61,x]
      ·linarith only[Q,d4,plusaug20,plusone62]
      ·linarith only[a1,c,plusaug89,plusone62]
     ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
      ·linarith only[B,C,N,U,a4,b4,b7,bad62,c,c8,d4,e0,e9,j8,m4,n3,p,plusaug23,plusaug89,plusparA2,plusrootb157,q2,q4,score62,x]
      ·linarith only[B,C,F,N,U,a3,a4,b1,b4,b7,b9,bad62,c,c8,d2,e9,j8,n3,p,plusparA2,plusrootb157,q2,q4,score61,x]
      ·linarith only[B,C,F,Q,U,rowX63,a3,a4,b4,b7,bad62,c,c8,d2,e0,e1,e9,j8,m4,n3,p,plusparA2,q2,q4,score61]
   ·rcases c with c|c|c
    ·linarith only[B,C,F,M,N,Q,rowX63,b1,b7,b8,b9,bad62,c,c8,d4,e1,e9,j,j8,n3,q4,score61]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[B,C,F,M,N,Q,rowX63,b1,b7,b8,b9,bad62,c8,d4,e1,e9,j,j8,n3,plusaug89,q4,score61]
     ·rcases d6 with d6|d6
      ·rcases pluscut3 with pluscut3|pluscut3
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[B,C,F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,c8,d2,d6,e9,j8,plusaug31,q,q4,s3,score61,x]
         ·linarith only[B,C,F,N,Q,U,a1,b1,b7,b9,bad62,c,c8,d2,d6,e9,n3,plusaug31,plusaug41,plusaug89,pluscut3,q2,q4,s3,score61,x]
        ·linarith only[b3,plusaug41,q2]
        ·rcases n9 with n9|n9
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,plusaug41,q,q4,s3,score61,x]
          ·linarith only[B,C,N,Q,U,rowX63,a1,b3,b7,bad62,c,c8,d2,d6,e1,e9,n3,n9,plusaug23,plusaug31,plusaug41,pluscut3,q2,q4,s3]
         ·linarith only[B,C,F,K,M,N,Q,U,a1,b1,b9,bad62,c,d4,d6,e2,e9,j4,j8,n9,old62,q4,r,s3]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[B,C,K,N,Q,U,a1,a4,b1,b7,b9,bad62,c,c8,d6,d7,e2,j8,n3,plusaug23,plusaug31,pluspolar62,q4,s3,x]
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[B,C,F,N,Q,U,a1,b1,b7,b9,bad62,c,c8,d2,d6,e9,j8,n3,plusaug31,plusaug41,plusaug89,q4,s3,score61,x]
          ·linarith only[a1,c,plusaug41,plusaug89,pluscut3]
          ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
           ·linarith only[B,C,N,Q,U,rowX63,a1,b7,b8,bad62,c,c8,d2,d6,e1,e9,j8,n3,plusaug23,plusaug41,plusaug89,plusparA2,q4,s3]
           ·linarith only[F,M,N,Q,U,a1,b1,b2,b3,b7,b9,bad62,c,c0,d2,d6,e9,n3,plusaug31,plusaug41,plusparA2,r,s3,score61]
           ·linarith only[B,C,F,Q,U,rowX63,a1,b7,bad62,c,c8,d2,d6,e1,e9,j8,n3,plusaug23,plusaug31,plusaug41,plusaug89,plusparA2,q4,s3]
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[B,C,F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,c8,d2,d6,e9,plusaug31,pluspolar62,q,q4,s3,score61,x]
          ·linarith only[B,C,F,N,Q,U,a1,b1,b7,b9,bad62,c,c8,d2,d6,e9,n3,plusaug31,plusaug41,plusaug89,pluspolar62,q4,s3,score61,x]
         ·linarith only[a1,c,plusaug41,plusaug89,pluscut3]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,plusaug41,q,q4,s3,score61,x]
          ·linarith only[F,M,N,Q,U,a1,b2,b3,b7,bad62,c,c0,d2,d6,e1,e9,n3,plusaug31,plusaug41,pluspolar62,r,s3,score61]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases I with I|I|I
        ·linarith only[B,C,I,N,Q,U,a1,a4,b1,b8,b9,bad62,c,c8,d2,d6,e2,e9,j8,plusaug31,q,q4,s3,x]
        ·linarith only[B,C,F,I,M,N,U,rowX63,a1,a3,a4,b8,bad62,c,c8,d6,d7,e1,j8,plusaug31,q4,s3,score61]
        ·linarith only[B,C,F,I,N,U,rowX63,a1,a4,b1,b8,b9,bad62,c,c8,d2,d6,e9,j8,plusaug31,q,q4,s3,score61]
       ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
    ·linarith only[F,N,Q,a3,a4,a9,b3,b8,bad62,c,d2,e9,j,p,plusaug20,plusrootb157,q2,score61,x]
  ·rcases c with c|c|c
   ·linarith only[B,C,F,rowX63,a0,a3,a4,a9,b1,b7,b9,bad62,c,c8,d7,e1,j,j8,n3,p,plusrootb157,q4,score61]
   ·linarith only[B,C,F,N,rowX63,a1,a4,a9,b8,bad62,c,c8,d2,e9,j,j8,n,p,plusaug20,plusrootb157,score61]
   ·linarith only[B,C,N,U,rowX63,a4,b1,b4,b8,b9,bad62,c,c8,e0,e2,e9,j8,m4,p,plusaug20,plusaug23,plusrootb157,q4,score61,x]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part62 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (n3:0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ d)
 (j8:0≤ -g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (q4:0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases C with C|C
 ·rcases plusrootb157 with plusrootb157|plusrootb157
  ·rcases r7 with r7|r7
   ·rcases n9 with n9|n9
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[F,M,Q,rowX63,a9,b7,b8,bad62,d2,d4,e0,j,m4,n,n3,p,plusaug89,q4,r7,score62,w,x]
     ·rcases d6 with d6|d6
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases q2 with q2|q2
         ·rcases r9 with r9|r9
          ·rcases plusaug18 with plusaug18|plusaug18
           ·linarith only[B,C,F,J,N,U,a1,b7,bad62,c,d2,d6,e0,j8,m4,n,n3,n9,plusaug18,plusaug23,plusaug89,pluspolar62,q2,q4,r9,s3,x]
           ·linarith only[F,N,U,rowX63,a1,b1,b4,b7,b9,bad62,c,d2,d6,e1,j8,n,n3,n9,p,plusaug18,plusaug23,q2,q4,r7,s3]
          ·linarith only[B,C,F,J,N,Q,U,a1,a4,b0,b3,b7,bad62,c,d6,e1,n3,p,plusaug89,pluspolar62,r7,r9,s3,score62]
         ·linarith only[F,N,Q,U,a1,a9,b3,b7,b8,bad62,c,d2,d6,n,n3,p,plusaug23,pluspolar62,q2,q4,r7,s3,w,x]
        ·linarith only[B,C,F,J,N,U,a4,b0,b3,b4,b8,bad62,c,d2,e0,m4,n,p,plusaug89,pluspolar62,plusrootb157,q4,score62,x]
       ·rcases r9 with r9|r9
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·rcases q2 with q2|q2
          ·rcases plusaug31 with plusaug31|plusaug31
           ·linarith only[F,L,N,U,a1,a4,b1,b4,b8,b9,bad62,c,d2,d6,j8,n,plusaug31,plusrootb157,q2,q4,r7,r9,score61,x]
           ·linarith only[B,C,F,J,N,U,rowX63,a1,b7,bad62,c,d2,d6,e0,e1,j8,m4,n,n3,n9,plusaug23,plusaug31,plusaug89,pluspolar62,q2,q4,s3]
          ·linarith only[F,N,Q,U,a1,a4,a9,b3,b7,b8,bad62,c,d2,d6,n,n3,p,plusaug23,q2,q4,r7,s3,w,x]
         ·linarith only[F,M,N,U,a4,b0,b3,b4,bad62,c,d2,e0,m4,n,p,plusaug89,pluspolar62,plusrootb157,q4,r9,score62,x]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[B,C,F,J,N,Q,U,a1,a4,b0,b3,bad62,c,d6,e1,p,plusaug89,pluspolar62,r7,r9,s3,score62]
         ·linarith only[F,N,Q,U,a3,a4,b0,b3,b4,bad62,c,e0,m4,p,plusaug89,pluspolar62,plusrootb157,r7,r9,score62]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases I with I|I|I
         ·linarith only[B,C,I,J,N,Q,U,rowX63,a1,a4,b4,b8,bad62,c,d2,d6,e1,j8,n,p,plusaug89,pluspolar62,q4,r7,s3]
         ·linarith only[B,C,F,I,J,Q,U,a1,a4,b3,bad62,c,d2,d6,j,n,plusaug23,plusaug89,pluspolar62,plusrootb157,q4,s3,x]
         ·linarith only[F,I,L,N,U,rowX63,a1,a3,a4,b8,bad62,c,d2,d6,e0,e1,e9,m4,n,pluspolar62,q4,r7,s3,score61]
        ·linarith only[B,C,F,J,N,Q,U,a4,b0,b4,bad62,c,d2,d6,j8,n,p,plusaug89,pluspolar62,plusrootb157,q4,s3,score62,x]
       ·rcases r9 with r9|r9
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[F,N,Q,U,a1,a4,b1,b3,b4,b8,b9,bad62,c,d2,d6,n,p,plusaug23,plusaug31,q4,r7,r9,s3,x]
          ·linarith only[B,C,F,J,Q,U,a1,a4,a9,b3,bad62,c,d2,d6,j,n,plusaug23,plusaug31,plusaug89,plusrootb157,q4,s3,x]
         ·linarith only[F,L,N,U,a4,a9,b4,bad62,c,d2,d6,j8,n,p,plusaug89,pluspolar62,plusrootb157,q4,r9,s3,score62,x]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[F,M,N,Q,U,a1,a3,a4,a9,b4,b8,bad62,c,d6,e1,j8,plusaug89,r7,r9,s3,score62]
         ·linarith only[F,N,Q,U,a3,a4,b0,b3,b4,bad62,c,e0,m4,p,plusaug89,pluspolar62,plusrootb157,r7,r9,score62]
    ·rcases c with c|c|c
     ·linarith only[F,M,Q,rowX63,b1,b7,b9,bad62,c,d4,e0,j,j4,m4,n3,n9,p,r7,score62,w]
     ·linarith only[B,C,J,N,Q,U,a1,b1,b3,b4,b8,b9,bad62,c,d4,e2,n9,p,plusaug20,plusaug23,r7,score62,x]
     ·linarith only[F,N,Q,U,rowX63,a3,b0,b4,b7,bad62,c,e0,j4,m4,n3,n9,p,plusrootb157,score62,x]
   ·rcases c with c|c|c
    ·linarith only[B,C,F,J,M,Q,rowX63,a0,a4,a9,b7,b8,bad62,c,j,j4,n3,score62,w]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[B,C,F,J,M,Q,rowX63,a0,a4,a9,b7,b8,bad62,j,j4,n3,plusaug89,score62,w]
     ·rcases d6 with d6|d6
      ·rcases plusaug31 with plusaug31|plusaug31
       ·linarith only[B,C,F,J,M,N,Q,U,a1,a4,a9,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score62,w,x]
       ·linarith only[B,C,F,J,N,Q,U,a1,a9,b3,b7,bad62,c,d2,d6,n,n3,plusaug23,plusaug31,plusaug89,q4,s3,score62,w,x]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases I with I|I|I
        ·linarith only[B,C,F,I,J,M,N,Q,U,a1,a4,b1,b3,b8,b9,bad62,c,d2,d6,e9,p,plusaug31,s3,x]
        ·linarith only[F,I,M,N,U,rowX63,a1,a3,a4,b8,bad62,c,d2,d6,e1,e9,plusaug31,s3,score61]
        ·linarith only[F,I,M,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,x]
       ·linarith only[B,C,F,J,Q,U,a1,a4,a9,b3,bad62,c,d2,d6,j,n,plusaug23,plusaug31,plusaug89,plusrootb157,q4,s3,x]
    ·linarith only[B,C,F,J,M,N,U,a4,b0,b3,b4,b8,bad62,c,d2,e9,j,p,plusrootb157,r7,score62,x]
  ·rcases c with c|c|c
   ·linarith only[F,M,a0,a3,a4,a9,b7,bad62,c,d2,e1,e9,j,j4,j8,n3,old62,p,plusrootb157]
   ·linarith only[F,N,Q,a1,a4,a9,b8,bad62,c,d2,e9,j,n,p,plusaug23,plusrootb157,q4,score61,w,x]
   ·rcases r7 with r7|r7
    ·rcases d6 with d6|d6
     ·linarith only[A,B,C,F,J,L,N,Q,U,a9,b0,b4,b7,bad62,c,d6,j8,n3,plusaug23,plusrootb157,r7,score61,x]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·linarith only[B,C,J,L,U,b4,b7,bad62,c,d6,e0,e2,j,j8,m4,n3,p,plusaug20,plusaug23,pluspolar62,plusrootb157,r7,score62,x]
      ·linarith only[L,U,a0,a9,b4,d6,j8,p,plusaug20,pluspolar62,plusrootb157,r7,w]
    ·rcases d6 with d6|d6
     ·linarith only[A,B,C,F,J,L,M,N,Q,a4,b0,b3,b4,b7,bad62,c,d2,d6,e9,n3,plusrootb157,r7,score61,x]
     ·rcases I with I|I|I
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·linarith only[B,C,I,J,L,M,U,a0,a4,b0,b7,bad62,c,d2,d6,e2,e9,j,j8,n3,p,pluspolar62,plusrootb157,x]
       ·rcases r9 with r9|r9
        ·rcases plusaug18 with plusaug18|plusaug18
         ·linarith only[I,L,M,U,a0,a3,a4,a9,bad62,c,d2,d6,e9,j,j8,p,plusaug18,pluspolar62,plusrootb157,r9,x]
         ·linarith only[F,I,L,U,a0,a4,b4,bad62,c,d2,d6,e9,j,j8,p,plusaug18,pluspolar62,plusrootb157,r7,r9,x]
        ·linarith only[B,C,I,J,L,M,U,a4,b4,bad62,c,d2,d6,e0,e9,j,j8,m4,p,pluspolar62,plusrootb157,r9,w,x]
      ·linarith only[B,C,F,I,J,L,U,a0,a3,b0,b3,b7,bad62,c,d6,e2,j,n3,p,plusrootb157,r7,score62,x]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·linarith only[B,C,I,J,L,M,U,a4,b0,b7,bad62,c,d2,d6,e0,e2,e9,j,j8,m4,n3,plusaug23,pluspolar62,plusrootb157,x]
       ·linarith only[B,C,F,I,J,L,M,U,a0,a4,b4,bad62,c,d2,d6,e0,e9,j,j8,m4,pluspolar62,score61,score62,x]
 ·rcases plusrootb157 with plusrootb157|plusrootb157
  ·rcases r7 with r7|r7
   ·rcases n9 with n9|n9
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[F,M,Q,rowX63,a9,b7,b8,bad62,d2,d4,e0,j,m4,n,n3,p,plusaug89,q4,r7,score62,w,x]
     ·rcases d6 with d6|d6
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,U,a1,a3,a4,b1,b4,b9,bad62,c,d2,d6,e9,j8,n,p,plusaug23,plusaug31,pluspolar62,q4,r7,s3,x]
         ·linarith only[F,N,Q,U,a1,b3,b7,bad62,c,d2,d6,n,n3,n9,plusaug23,plusaug31,plusaug89,pluspolar62,q4,s3,w,x]
        ·linarith only[B,C,F,N,U,a4,b0,b3,b4,b8,bad62,c,c8,d2,e0,m4,n,p,plusaug89,pluspolar62,plusrootb157,q4,score62,x]
       ·rcases r9 with r9|r9
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·rcases q2 with q2|q2
          ·rcases plusaug31 with plusaug31|plusaug31
           ·linarith only[F,L,N,U,a1,a4,a9,b1,b4,b8,b9,bad62,c,d2,d6,j8,n,plusaug31,q2,q4,r7,r9,score61,x]
           ·linarith only[F,N,Q,U,a1,b3,b7,bad62,c,d2,d6,n,n3,plusaug23,plusaug31,plusaug89,pluspolar62,q2,q4,r9,s3,x]
          ·linarith only[F,N,Q,U,a1,a4,a9,b3,b7,b8,bad62,c,d2,d6,n,n3,p,plusaug23,q2,q4,r7,s3,w,x]
         ·linarith only[F,M,N,U,a4,b0,b3,b4,bad62,c,d2,e0,m4,n,p,plusaug89,pluspolar62,plusrootb157,q4,r9,score62,x]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[F,N,Q,U,a1,a3,a4,b0,b4,b7,bad62,c,d6,e1,j8,n3,p,pluspolar62,r7,r9,s3,score62]
         ·linarith only[B,C,F,N,Q,U,a3,a4,b0,b4,bad62,c,c8,e0,m4,n,p,plusaug89,plusrootb157,r7,r9,score62]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases I with I|I|I
         ·linarith only[B,C,F,I,N,Q,U,a1,a4,b4,b8,bad62,c,c8,d2,d6,j8,n,p,plusaug89,pluspolar62,q4,r7,s3,x]
         ·linarith only[B,C,F,I,Q,U,rowX63,a1,a4,b3,bad62,c,c8,d2,d6,j,n,plusaug23,plusaug89,pluspolar62,q4,s3]
         ·linarith only[F,I,L,N,U,rowX63,a1,a3,a4,b8,bad62,c,d2,d6,e0,e1,e9,m4,n,pluspolar62,q4,r7,s3,score61]
        ·linarith only[B,C,F,N,Q,U,a4,b0,b4,bad62,c,c8,d2,d6,j8,n,p,plusaug89,pluspolar62,plusrootb157,q4,s3,score62,x]
       ·rcases r9 with r9|r9
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[F,N,Q,U,a1,a4,b1,b3,b4,b8,b9,bad62,c,d2,d6,n,p,plusaug23,plusaug31,q4,r7,r9,s3,x]
          ·linarith only[B,C,F,Q,U,rowX63,a1,a4,a9,b3,bad62,c,c8,d2,d6,j,n,plusaug23,plusaug31,plusaug89,q4,s3]
         ·linarith only[F,L,N,U,a4,a9,b4,bad62,c,d2,d6,j8,n,p,plusaug89,pluspolar62,plusrootb157,q4,r9,s3,score62,x]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[F,M,N,Q,U,a1,a3,a4,a9,b4,b8,bad62,c,d6,e1,j8,plusaug89,r7,r9,s3,score62]
         ·linarith only[B,C,F,N,Q,U,a3,a4,b0,b4,bad62,c,c8,e0,m4,n,p,plusaug89,plusrootb157,r7,r9,score62]
    ·rcases c with c|c|c
     ·linarith only[F,M,Q,rowX63,b1,b7,b9,bad62,c,d4,e0,j,j4,m4,n3,n9,p,r7,score62,w]
     ·linarith only[F,N,Q,U,a1,a3,b1,b4,b8,b9,bad62,c,d4,e2,n9,p,plusaug20,r7,score62,x]
     ·linarith only[F,N,Q,U,rowX63,a3,b0,b4,b7,bad62,c,e0,j4,m4,n3,n9,p,plusrootb157,score62,x]
   ·rcases c with c|c|c
    ·linarith only[F,M,Q,a0,a3,b7,b8,bad62,c,d2,d4,e1,e9,j,j4,n3,old62]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[F,M,Q,a1,a3,b7,b8,bad62,c,d2,d4,e1,e9,j,j4,n3,old62,plusaug89]
     ·rcases d6 with d6|d6
      ·rcases plusaug31 with plusaug31|plusaug31
       ·linarith only[F,M,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,w,x]
       ·linarith only[F,N,Q,U,a1,b1,b3,b7,b9,bad62,c,d2,d6,n,n3,plusaug23,plusaug31,plusaug89,q4,s3,score61,w,x]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases I with I|I|I
        ·linarith only[F,I,M,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,x]
        ·linarith only[F,I,M,N,U,rowX63,a1,a3,a4,b8,bad62,c,d2,d6,e1,e9,plusaug31,s3,score61]
        ·linarith only[F,I,M,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,x]
       ·linarith only[B,C,F,Q,U,rowX63,a1,a4,a9,b3,bad62,c,c8,d2,d6,j,n,plusaug23,plusaug31,plusaug89,q4,s3]
    ·linarith only[B,C,F,M,N,U,a4,b0,b4,b8,bad62,c,c8,d2,e9,j,n,p,plusrootb157,r7,score62,x]
  ·rcases c with c|c|c
   ·linarith only[B,C,F,K,M,a0,a4,b7,bad62,c,d2,e1,e9,j,j4,n,n3,old62,p,plusrootb157]
   ·linarith only[B,C,F,N,Q,a1,a4,a9,b8,bad62,c,c8,d2,e9,j,n,p,plusaug23,plusrootb157,q4,score61,x]
   ·linarith only[B,C,M,N,U,a3,a4,b1,b4,b8,b9,bad62,c,c8,e0,e2,m4,n,p,plusaug23,plusrootb157,score61,x]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part63 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ d)
 (j8:0≤ -g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases q4 with q4|q4
 ·exact tree67NrFlat_part61 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 q4 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·exact tree67NrFlat_part62 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 B J c8 n3 C K F d2 e0 e1 j8 n9 e9 q2 r9 q4 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug89 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part64 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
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
 (e0:0≤ 1-rB)
 (e1:0≤ d)
 (j8:0≤ -g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases n3 with n3|n3
 ·exact tree67NrFlat_part60 M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C K c0 F d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact tree67NrFlat_part63 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 q4 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part65 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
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
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases e1 with e1|e1
 ·linarith only[a9,d4,e1,e2,j8]
 ·exact tree67NrFlat_part64 M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part66 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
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
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug89:0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases n3 with n3|n3
 ·rcases plusaug31 with plusaug31|plusaug31
  ·rcases d6 with d6|d6
   ·rcases c with c|c|c
    ·linarith only[c,plusaug89]
    ·linarith only[F,L,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,d2,d6,e9,plusaug31,r7,r9,s3,score61,x]
    ·rcases plusrootb157 with plusrootb157|plusrootb157
     ·linarith only[F,L,N,Q,U,a4,b1,b4,b8,b9,bad62,c,d2,d6,e9,plusaug31,plusrootb157,r7,r9,score61,x]
     ·linarith only[F,K,L,N,Q,a4,b0,b1,b9,bad62,c,d6,e0,m4,plusaug20,plusaug23,pluscut3,plusrootb157,r,r9,x]
   ·rcases c with c|c|c
    ·linarith only[c,plusaug89]
    ·linarith only[F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,d2,d6,e9,p,plusaug31,r7,r9,s3,score62,x]
    ·rcases plusrootb157 with plusrootb157|plusrootb157
     ·linarith only[F,N,Q,U,a4,b1,b4,b8,b9,bad62,c,d2,e9,p,plusaug31,plusrootb157,r7,r9,score61,x]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·linarith only[L,U,a3,a4,bad62,c,d6,e2,j,p,plusaug20,plusaug23,pluscross67,pluscut3,pluspolar62,plusrootb157,r9,score62]
       ·rcases e1 with e1|e1
        ·linarith only[F,L,U,a4,a9,b1,b9,bad62,c,d6,e0,e1,e2,j,m4,n,p,plusaug20,pluscross67,pluspolar62,q,score61]
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·linarith only[F,L,N,a4,b1,b4,b9,bad62,c,d0,d6,e2,n,p,plusadv12,plusaug20,plusaug23,pluscross67,pluspolar62,plusrootb157,q,r9]
         ·linarith only[L,U,d6,e0,e2,j8,m4,plusadv12,plusaug20,pluscross67,pluscut3,pluspolar62,plusrootb157,r9]
         ·linarith only[F,L,N,a4,b4,bad62,c,d0,d6,e1,j,j4,old62,p,plusadv12,pluscross67,pluspolar62,r7,r9]
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[F,Q,U,a4,b4,bad62,c,e0,e1,j4,m4,old62,p,plusadv12,plusaug41,pluscross67,pluspolar62,r7,r9]
          ·linarith only[A,L,d6,e0,e2,j8,m4,plusaug41,pluscross67,pluspolar62,plusrootb157,r9]
          ·rcases I with I|I|I
           ·rcases q4 with q4|q4
            ·linarith only[F,I,Q,U,a3,a4,b4,bad62,c,d7,e0,e1,m4,p,plusadv12,plusaug20,plusaug41,pluscross67,pluspolar62,q,q4]
            ·rcases q2 with q2|q2
             ·linarith only[F,I,Q,U,a4,b4,bad62,c,d2,e0,e2,m4,n,p,plusadv12,pluscross67,pluspolar62,q2,q4,r7,r9]
             ·linarith only[F,I,L,U,a0,a4,b4,bad62,c,d2,d6,j,n,p,plusaug20,plusaug41,pluscross67,pluspolar62,q2,q4,r7]
           ·linarith only[I,L,U,d6,e0,e2,j8,m4,plusaug20,pluscross67,pluscut3,pluspolar62,plusrootb157,r9]
           ·linarith only[I,U,d1,plusadv12]
      ·rcases I with I|I|I
       ·rcases C with C|C
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·linarith only[B,C,I,J,K,L,N,U,a4,b1,b9,bad62,c,d6,e0,e2,m4,n,p,pluscross67,pluscut3,pluspolar62,plusrootb157,q,r,r9]
         ·rcases e1 with e1|e1
          ·linarith only[F,I,Q,a3,a4,a9,b1,b9,bad62,c,e0,e1,e2,j,m4,n,p,pluscross67,pluspolar62,q]
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·linarith only[B,C,I,J,L,M,N,a4,b1,b4,b7,b9,bad62,c,d6,e2,n,n3,p,plusadv12,pluscross67,pluspolar62,plusrootb157,q,r9]
           ·linarith only[B,C,I,J,L,N,U,b7,bad62,c,d6,e0,e2,m4,n3,plusadv12,plusaug20,plusaug31,pluscut3,pluspolar62,plusrootb157,r9,score62,x]
           ·linarith only[B,C,I,J,L,M,N,a4,b4,bad62,c,d6,e0,e1,m4,n,p,plusadv12,pluscross67,pluspolar62,q,r7,score61]
           ·linarith only[B,C,F,I,J,Q,U,a3,a4,b4,bad62,c,e0,e1,m4,n,p,plusadv12,pluscross67,pluspolar62,q,r7]
        ·linarith only[B,C,I,K,L,M,N,U,a4,b1,b4,b9,bad62,c,c8,d2,d6,e0,e2,e9,m4,n,p,pluscross67,plusrootb157]
       ·linarith only[I,L,U,b0,d6,plusaug20,pluscut3,plusrootb157]
       ·linarith only[F,I,L,N,U,a3,a4,b1,b9,bad62,c,d6,e0,e2,j4,m4,old62,pluscross67,r9]
  ·rcases c with c|c|c
   ·linarith only[c,plusaug89]
   ·linarith only[F,N,Q,U,rowX63,a1,a3,b1,b2,b4,b7,b8,b9,bad62,c,e2,j8,n3,plusaug20,plusaug31,r7,score62,x]
   ·linarith only[M,N,rowX63,a3,a4,b0,b2,b7,bad62,c,e0,e2,j8,m4,n3,p,plusaug23,plusaug31,score61,x]
 ·rcases l9 with l9|l9
  ·rcases e1 with e1|e1
   ·rcases c with c|c|c
    ·linarith only[c,plusaug89]
    ·linarith only[F,Q,rowX63,a1,a4,b1,b8,b9,bad62,c,d2,e1,e2,e9,l9,plusaug20,plusaug89,score61]
    ·linarith only[F,rowX63,a4,b1,b7,b9,bad62,c,d2,e0,e1,e2,e9,l9,m4,n3,p,plusaug20,plusaug89,score61]
   ·rcases d6 with d6|d6
    ·rcases plusrootb157 with plusrootb157|plusrootb157
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·linarith only[F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,d2,d6,e9,plusaug31,plusrootb157,r7,r9,s3,score61,x]
       ·linarith only[F,L,N,Q,U,a4,b1,b4,b9,bad62,c,d2,d6,e9,l9,plusaug31,plusrootb157,r7,r9,score61,x]
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
        ·linarith only[plusaug23,plusone62]
        ·linarith only[F,N,Q,U,rowX63,a1,a3,b2,b7,bad62,c,c0,d2,d6,e1,e9,j8,n3,plusaug31,plusaug89,plusone62,r,s3]
        ·linarith only[F,N,Q,U,rowX63,a1,a3,b2,b7,bad62,c,c0,d6,e1,j8,n3,plusaug31,plusaug89,plusone62,r,r7,r9,s3,score62]
        ·linarith only[a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62]
        ·linarith only[F,N,Q,U,rowX63,a1,a3,b2,b7,bad62,c,c0,d6,e1,j8,n3,plusaug31,plusaug89,plusone62,r,r7,r9,s3,score62]
        ·linarith only[Q,d4,plusaug20,plusone62]
        ·linarith only[a1,c,plusaug89,plusone62]
       ·linarith only[F,N,U,rowX63,a3,b4,b7,bad62,c,d6,e0,m4,n3,p,plusaug20,plusaug31,plusaug89,plusrootb157,s3,score62,x]
     ·rcases c with c|c|c
      ·linarith only[A,F,L,Q,b4,b7,bad62,c,d1,d2,d6,e0,e9,j4,l9,m4,n3,old62,pluscut3,plusrootb157,r7,r9]
      ·linarith only[F,K,L,N,Q,a1,a4,b1,b7,b9,bad62,c,d6,l9,n3,plusaug20,plusrootb157,r,score61,w,x]
      ·linarith only[A,F,K,L,Q,U,b1,b4,b7,b9,bad62,c,d1,d6,l9,n3,plusaug20,plusrootb157,r,r9,score61,x]
    ·rcases plusaug31 with plusaug31|plusaug31
     ·rcases q4 with q4|q4
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·linarith only[F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,d2,d6,e9,p,plusaug31,r7,r9,s3,score62,x]
       ·rcases plusrootb157 with plusrootb157|plusrootb157
        ·linarith only[F,N,Q,U,a4,b1,b4,b8,b9,bad62,c,d2,e9,p,plusaug31,plusrootb157,r7,r9,score61,x]
        ·rcases pluscross67 with pluscross67|pluscross67
         ·linarith only[F,K,a4,b1,b7,b9,bad62,c,d1,e2,j8,l9,n3,p,plusaug20,plusaug23,pluscross67,plusrootb157,r,r9]
         ·linarith only[F,b1,b7,b9,bad62,c,d1,d7,e0,e2,l9,m4,n3,p,plusaug20,pluscross67,plusrootb157,q,q4,r9,score61]
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·linarith only[F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,d2,d6,j8,n,p,plusaug23,plusaug31,q4,r7,r9,s3,x]
       ·rcases pluspolar62 with pluspolar62|pluspolar62<;>linarith only[F,L,U,a4,b0,b4,b7,bad62,c,d2,d6,e0,e2,j8,l9,m4,n,n3,p,pluspolar62,q4,r9,score61,x]
     ·rcases c with c|c|c
      ·linarith only[c,plusaug89]
      ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
      ·linarith only[F,L,U,a3,b4,b7,bad62,c,d6,e0,l9,m4,n3,p,plusaug20,plusaug31,plusaug89,r9,s3,score62,x]
  ·rcases c with c|c|c
   ·linarith only[c,plusaug89]
   ·linarith only[F,M,N,Q,a1,a4,b1,b8,b9,bad62,c,d2,e9,j,l9,old62]
   ·rcases plusrootb157 with plusrootb157|plusrootb157
    ·linarith only[F,N,Q,U,a4,b4,b8,bad62,c,d2,e0,e9,j,l9,m4,plusrootb157,r7,score61,w,x]
    ·rcases d6 with d6|d6
     ·linarith only[A,F,K,L,N,Q,a4,b4,b7,bad62,c,d0,d6,e0,m4,n3,plusaug20,plusrootb157,r,r9,score61,x]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases pluscross67 with pluscross67|pluscross67
       ·linarith only[L,U,a3,a4,bad62,c,d6,e2,j,p,plusaug20,plusaug23,pluscross67,pluscut3,pluspolar62,plusrootb157,r9,score62]
       ·rcases C with C|C
        ·rcases q4 with q4|q4
         ·linarith only[B,C,J,L,M,N,U,a4,b1,b7,b9,bad62,c,d6,d7,e0,e2,m4,n3,p,plusaug23,pluscross67,pluspolar62,plusrootb157,q,q4,r9]
         ·linarith only[B,C,J,L,M,N,U,a4,b7,bad62,c,d2,d6,e0,e2,m4,n,n3,p,plusaug23,pluscross67,pluscut3,pluspolar62,plusrootb157,q4,r9]
        ·linarith only[B,C,L,M,N,U,a4,b1,b9,bad62,c,c8,d6,e0,e2,m4,n,p,plusaug23,pluscross67,pluspolar62,plusrootb157,q,r9,score61]
      ·rcases C with C|C
       ·rcases pluscross67 with pluscross67|pluscross67
        ·rcases I with I|I|I
         ·rcases q4 with q4|q4
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·linarith only[B,C,F,I,J,L,N,a4,b1,b4,b9,bad62,c,d0,d6,e2,n,p,plusadv12,pluscross67,pluspolar62,plusrootb157,q,r9]
           ·linarith only[L,U,d6,e0,e2,j8,m4,plusadv12,plusaug20,pluscross67,pluscut3,pluspolar62,plusrootb157,r9]
           ·linarith only[F,L,N,a4,b4,bad62,c,d0,d6,d7,e0,j,j4,m4,old62,p,plusadv12,pluscross67,pluspolar62,q,q4,r9]
           ·linarith only[F,I,Q,U,a3,a4,a9,b4,bad62,c,d7,e0,m4,n,p,plusadv12,plusaug20,pluscross67,pluspolar62,q,q4]
          ·rcases plusaug18 with plusaug18|plusaug18
           ·linarith only[I,L,U,a3,a4,a9,bad62,c,d2,d6,e0,j,m4,n,p,plusaug18,pluscross67,pluspolar62,q,q4,r7,r9]
           ·rcases e1 with e1|e1
            ·linarith only[F,I,L,U,a4,a9,b1,b9,bad62,c,d2,d6,e0,e1,e2,j,m4,n,p,pluscross67,pluscut3,pluspolar62,q4]
            ·rcases q2 with q2|q2
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[B,C,F,I,J,L,N,a4,b4,bad62,c,d0,d2,d6,e2,n,p,plusadv12,pluscross67,pluspolar62,plusrootb157,q4,r7,r9]
              ·linarith only[L,U,d6,e0,e2,j8,m4,plusadv12,plusaug20,pluscross67,pluscut3,pluspolar62,plusrootb157,r9]
              ·linarith only[B,C,I,J,L,N,a4,b4,bad62,c,d0,d2,d6,e1,j,n,plusadv12,plusaug18,pluscross67,pluspolar62,q4,r7,r9]
              ·linarith only[B,C,I,J,U,a4,b4,bad62,c,d1,d2,e0,e1,e2,m4,n,p,plusadv12,pluscross67,pluspolar62,q2,q4,r7]
             ·linarith only[F,I,L,U,a0,a4,b4,bad62,c,d2,d6,j,n,p,plusaug18,plusaug20,pluscross67,pluspolar62,q2,q4,r7]
         ·linarith only[I,L,U,d6,e0,e2,j8,m4,plusaug20,pluscross67,pluscut3,pluspolar62,plusrootb157,r9]
         ·linarith only[B,C,F,I,J,L,N,U,a4,b4,bad62,c,d6,e0,e2,j,m4,n,pluscross67,pluspolar62,q,r7,score61]
        ·rcases I with I|I|I
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[B,C,I,J,L,M,N,a4,b1,b4,b7,b9,bad62,c,d6,e2,n,n3,p,plusadv12,pluscross67,pluspolar62,plusrootb157,q,r9]
          ·linarith only[F,L,U,a3,b7,bad62,c,d6,e0,e2,j,l9,m4,n3,plusadv12,plusaug20,pluscut3,plusrootb157,r9,score62,x]
          ·rcases q4 with q4|q4
           ·linarith only[B,C,F,I,J,L,N,a4,b1,b4,b9,bad62,c,d0,d6,d7,e0,m4,p,plusadv12,pluscross67,pluspolar62,q,q4,score61]
           ·linarith only[B,C,F,I,J,L,M,N,a4,b4,bad62,c,d2,d6,e0,e2,m4,n,p,plusadv12,pluscross67,pluspolar62,q4,r7]
          ·linarith only[B,C,F,I,J,Q,U,a3,a4,b4,bad62,c,e0,e2,m4,n,p,plusadv12,pluscross67,pluspolar62,q,r7]
         ·linarith only[F,I,L,U,a3,b7,bad62,c,d6,e0,e2,j,l9,m4,n3,plusaug20,pluscut3,plusrootb157,r9,score62,x]
         ·linarith only[B,C,F,I,J,L,M,N,U,a4,b4,bad62,c,d6,e0,e2,m4,pluscross67,pluspolar62,r7,r9,score61]
       ·linarith only[B,C,L,M,N,U,rowX63,a4,b1,b4,b9,bad62,c,c8,d6,e0,e2,m4,n,p,plusaug23,plusrootb157,score61,x]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part67 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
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
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug89:0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases r7 with r7|r7
 ·exact tree67NrFlat_part66 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug89 pluscross67 pluscut3 plusone62 pluspolar62 plusrootb157 bad62
 ·rcases e1 with e1|e1
  ·rcases c with c|c|c
   ·linarith only[c,plusaug89]
   ·linarith only[F,Q,rowX63,a1,a4,b1,b8,b9,bad62,c,d2,e1,e2,e9,j,plusaug20,plusaug89,score61]
   ·linarith only[F,M,N,Q,a4,a9,b1,b8,b9,bad62,c,e1,e2,n,old62,pluscut3,q,r7]
  ·rcases d6 with d6|d6
   ·rcases c with c|c|c
    ·linarith only[c,plusaug89]
    ·rcases plusaug31 with plusaug31|plusaug31
     ·linarith only[F,M,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,w,x]
     ·rcases n3 with n3|n3
      ·linarith only[F,N,Q,U,rowX63,a1,a3,b1,b2,b7,b9,bad62,c,d6,e1,j8,n3,old62,plusaug31,plusaug89,s3,score61]
      ·rcases pluscross67 with pluscross67|pluscross67
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[N,Q,a1,a3,a4,b7,b8,bad62,c,d2,e1,e9,j8,n3,plusaug23,plusaug89,pluscross67,plusparA2]
        ·linarith only[F,N,Q,U,a1,a3,b1,b2,b7,b9,bad62,c,c0,d6,j8,n3,plusaug31,pluscross67,pluscut3,plusparA2,r,r9,s3,score61]
        ·linarith only[F,Q,U,a1,a3,b2,b7,bad62,c,c0,d2,d6,e1,e9,j8,n3,plusaug23,plusaug31,plusaug89,pluscross67,plusparA2,r,s3]
       ·rcases plusaug18 with plusaug18|plusaug18
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·linarith only[plusaug23,plusone62]
         ·linarith only[N,Q,U,rowX63,a1,a3,b1,b2,b7,b9,bad62,c,c0,d6,e1,j8,n3,plusaug18,plusaug31,plusaug89,plusone62,r,s3]
         ·linarith only[F,N,Q,U,a1,a3,b1,b7,b9,bad62,c,d6,n3,plusaug18,plusaug31,pluscross67,plusone62,r9,s3,score61,x]
         ·linarith only[a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62]
         ·linarith only[F,N,U,a1,a3,b1,b7,b9,bad62,c,d6,n3,plusaug18,plusaug31,plusaug89,pluscross67,plusone62,r9,s3,score61,x]
         ·linarith only[Q,d4,plusaug20,plusone62]
         ·linarith only[a1,c,plusaug89,plusone62]
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·linarith only[plusaug23,plusone62]
         ·linarith only[F,N,Q,U,a1,a3,b4,b7,bad62,c,d2,d6,e1,e9,n3,plusaug18,plusaug31,plusaug89,pluscross67,plusone62,s3]
         ·linarith only[F,N,Q,U,a1,a3,b2,b7,bad62,c,c0,d6,e1,j8,n3,plusaug18,plusaug31,plusaug89,pluscut3,plusone62,r,r9,s3]
         ·linarith only[a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62]
         ·linarith only[F,N,Q,U,a1,b2,b7,bad62,c,c0,d2,d6,e1,e9,j8,n3,plusaug18,plusaug31,plusaug89,pluscut3,plusone62,r,r9,s3]
         ·linarith only[Q,d4,plusaug20,plusone62]
         ·linarith only[a1,c,plusaug89,plusone62]
    ·linarith only[F,L,M,N,Q,a4,bad62,c,d2,d6,e2,e9,p,plusaug89,pluscut3,r7,r9,score62,x]
   ·rcases l9 with l9|l9
    ·rcases c with c|c|c
     ·linarith only[c,plusaug89]
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases I with I|I|I
       ·linarith only[F,I,M,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,x]
       ·linarith only[F,I,M,U,rowX63,a1,a3,a4,bad62,c,d2,d6,e1,e9,l9,plusaug31,s3,score61]
       ·linarith only[F,I,M,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,l9,plusaug31,s3,score61,x]
      ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
     ·linarith only[F,M,a4,bad62,c,d2,e2,e9,l9,p,plusaug89,pluscut3,r7,r9,score62,x]
    ·rcases c with c|c|c
     ·linarith only[c,plusaug89]
     ·linarith only[F,M,N,Q,a1,a3,a4,b8,bad62,c,d2,e1,e9,j,j4,l9,old62]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·rcases q2 with q2|q2
       ·linarith only[F,M,a4,bad62,c,e2,j,n,p,pluscross67,pluscut3,q,q2,r7,r9,score61]
       ·rcases plusrootb158 with plusrootb158|plusrootb158
        ·linarith only[F,N,Q,a4,b8,bad62,c,d2,e9,j,j8,old62,p,pluscross67,plusrootb158,q2,r7,score61,w]
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·linarith only[L,U,a3,a4,bad62,c,d6,e2,j,n,p,plusaug20,plusaug23,pluscross67,pluscut3,pluspolar62,plusrootb158,q,q2,r9]
         ·rcases I with I|I|I
          ·rcases plusaug18 with plusaug18|plusaug18
           ·linarith only[I,L,U,a0,a3,a4,a9,bad62,c,d6,j,n,p,plusaug18,pluscross67,pluspolar62,q,r7,r9,score61]
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[F,I,L,N,a4,b1,b4,b9,bad62,c,d0,d6,e2,n,p,plusadv12,pluscross67,pluspolar62,plusrootb158,q,r7,r9]
            ·linarith only[A,L,U,d6,e2,plusadv12,plusaug20,pluscross67,pluscut3,pluspolar62,plusrootb158,r9,x]
            ·linarith only[F,I,L,M,N,a4,b4,bad62,c,d6,j,n,p,plusadv12,plusaug18,pluscross67,pluspolar62,q,q2,r9]
            ·rcases C with C|C
             ·linarith only[B,C,F,I,J,U,a4,b4,bad62,c,d1,n,p,plusadv12,plusaug18,pluscross67,pluscut3,pluspolar62,q,q2,r7]
             ·linarith only[B,C,I,L,M,U,a4,a9,b4,bad62,c,c8,d6,e2,j,n,p,plusadv12,pluscross67,pluspolar62,plusrootb158,q,r7]
          ·linarith only[A,I,L,U,d6,e2,plusaug20,pluscross67,pluscut3,pluspolar62,plusrootb158,r9,x]
          ·linarith only[F,I,L,M,U,a0,a3,a4,b4,bad62,c,d6,j,n,pluscross67,pluspolar62,q,q2,r9,score61]
      ·linarith only[F,L,M,U,a4,a9,bad62,c,d6,e2,j,n,p,pluscross67,pluscut3,q,r7,r9,score61]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part68 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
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
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug89:0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases pluscut3 with pluscut3|pluscut3
 ·exact tree67NrFlat_part67 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug89 pluscross67 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62
 ·rcases q2 with q2|q2
  ·rcases C with C|C
   ·rcases c with c|c|c
    ·linarith only[c,plusaug89]
    ·linarith only[B,C,J,M,N,Q,rowX63,a1,a4,b1,b7,b8,b9,bad62,c,c0,d4,e2,p,plusaug23,plusaug89,pluscut3,q2,r]
    ·rcases plusrootb157 with plusrootb157|plusrootb157
     ·linarith only[c,plusaug89,pluscut3,plusrootb157]
     ·rcases d6 with d6|d6
      ·linarith only[B,C,F,J,L,N,Q,rowX63,a4,b1,b7,b9,bad62,c,c0,d6,e0,j8,m4,p,plusaug23,plusrootb157,r,r9]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases I with I|I|I
        ·rcases pluscross67 with pluscross67|pluscross67
         ·linarith only[B,C,F,I,J,K,L,N,U,a4,bad62,c,d6,e0,e2,j,j8,m4,p,pluscross67,pluspolar62,plusrootb157,r,r9]
         ·rcases r7 with r7|r7
          ·rcases l9 with l9|l9
           ·linarith only[B,C,F,I,J,K,L,U,a4,b0,bad62,c,d6,e0,e2,j8,l9,m4,p,pluspolar62,plusrootb157,r,x]
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[B,C,I,J,K,L,M,N,a4,bad62,c,d6,e0,e2,l9,m4,p,plusadv12,pluscross67,pluspolar62,plusrootb157,r,r7,r9]
            ·linarith only[B,C,F,I,J,L,N,U,rowX63,a3,a4,b7,bad62,c,c0,d6,e0,j,j8,l9,m4,plusadv12,plusrootb157,r,r7]
            ·linarith only[B,C,I,J,K,L,M,N,a4,bad62,c,d6,e0,e2,l9,m4,p,plusadv12,pluscross67,pluspolar62,plusrootb157,r,r7,r9]
            ·linarith only[B,C,I,J,K,Q,U,a4,bad62,c,d2,e0,e2,e9,l9,m4,n,p,plusadv12,pluscross67,pluspolar62,q,r,r7,r9]
          ·linarith only[B,C,I,J,L,M,U,a4,bad62,c,d6,e2,j,j8,p,pluscross67,pluspolar62,r7,r9,score61]
        ·linarith only[B,C,F,I,J,L,N,U,rowX63,a4,b0,b7,bad62,c,c0,d6,e0,e2,j,j8,m4,p,plusaug23,plusrootb157,r]
        ·linarith only[B,C,F,I,J,L,M,N,U,a4,bad62,c,d6,e0,e2,j,j8,m4,pluspolar62,r9,score61,x]
       ·rcases pluscross67 with pluscross67|pluscross67
        ·linarith only[B,C,F,J,L,M,U,a0,a4,bad62,c,d6,e2,j,p,pluscross67,pluscut3,pluspolar62,r9,score61]
        ·linarith only[B,C,J,L,M,N,U,a4,bad62,c,d6,e0,e2,j,m4,p,plusaug23,pluscross67,pluscut3,pluspolar62,r9,score61]
   ·rcases c with c|c|c
    ·linarith only[c,plusaug89]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·rcases d6 with d6|d6
      ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
       ·linarith only[N,Q,U,a1,a3,a4,b1,b2,b7,b8,b9,bad62,c,c0,d6,e2,plusaug23,plusaug89,pluscross67,pluscut3,plusparA2,q2,r,s3]
       ·linarith only[M,N,Q,U,a1,a3,a4,b1,b2,b7,b9,bad62,c,c0,d4,d6,e2,plusaug23,pluscross67,pluscut3,plusparA2,q2,r,s3]
       ·linarith only[F,Q,U,a1,a3,a4,b1,b2,b7,b9,bad62,c,c0,d6,e2,n,plusaug23,plusaug89,pluscross67,pluscut3,plusparA2,q,q2,r,s3]
      ·rcases I with I|I|I
       ·linarith only[I,M,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d6,e2,n,plusaug89,pluscross67,pluscut3,q,q2,s3]
       ·linarith only[I,U,a1,c,d6,plusaug20,plusaug89,s3]
       ·linarith only[F,I,M,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d6,n,plusaug89,pluscross67,pluscut3,q,q2,s3,score61]
     ·rcases d6 with d6|d6
      ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
       ·linarith only[N,Q,U,a1,a3,a4,b1,b2,b7,b8,b9,bad62,c,c0,d6,e2,plusaug23,plusaug89,pluscross67,pluscut3,plusparA2,q2,r,s3]
       ·linarith only[M,N,Q,U,a1,a3,a4,b1,b2,b7,b9,bad62,c,c0,d4,d6,e2,plusaug23,pluscross67,pluscut3,plusparA2,q2,r,s3]
       ·linarith only[F,Q,U,a1,a3,a4,b1,b2,b7,b9,bad62,c,c0,d6,e2,n,plusaug23,plusaug89,pluscross67,pluscut3,plusparA2,q,q2,r,s3]
      ·rcases I with I|I|I
       ·linarith only[I,M,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d6,e2,n,plusaug89,pluscross67,pluscut3,q,q2,s3]
       ·linarith only[I,U,a1,c,d6,plusaug20,plusaug89,s3]
       ·linarith only[F,I,M,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d6,n,plusaug89,pluscross67,pluscut3,q,q2,s3,score61]
    ·linarith only[B,C,F,M,N,rowX63,a4,b7,bad62,c,c0,c8,e0,e2,j,j8,m4,n,p,plusaug23,pluscut3,score61]
  ·rcases c with c|c|c
   ·linarith only[c,plusaug89]
   ·rcases d6 with d6|d6
    ·rcases plusaug31 with plusaug31|plusaug31
     ·linarith only[F,M,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,w,x]
     ·rcases n3 with n3|n3
      ·linarith only[F,N,Q,U,rowX63,a1,a3,b1,b2,b7,b8,b9,bad62,c,d6,e2,j8,n3,plusaug31,plusaug89,s3,score61]
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[F,N,Q,U,a1,a3,b1,b2,b7,b9,bad62,c,c0,d6,j8,n3,plusaug31,plusaug41,plusaug89,r,s3,score61,x]
       ·linarith only[j8,plusaug41,q2]
       ·rcases e1 with e1|e1
        ·linarith only[a1,b1,b8,b9,c,e1,e2,plusaug20,plusaug31,plusaug89]
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·linarith only[plusaug23,plusone62]
         ·linarith only[F,N,Q,U,rowX63,a1,a3,b7,bad62,c,d2,d6,e1,e9,n3,plusaug31,plusaug41,plusaug89,plusone62,s3]
         ·linarith only[F,N,Q,U,a1,a3,b2,b7,bad62,c,c0,d6,e1,j8,n3,plusaug23,plusaug31,plusaug41,plusaug89,plusone62,r,s3]
         ·linarith only[a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62]
         ·linarith only[F,N,Q,U,a1,b2,b7,bad62,c,c0,d2,d6,e1,e9,j8,n3,plusaug23,plusaug31,plusaug41,plusaug89,plusone62,r,s3]
         ·linarith only[Q,d4,plusaug20,plusone62]
         ·linarith only[a1,c,plusaug89,plusone62]
    ·rcases plusaug31 with plusaug31|plusaug31
     ·rcases I with I|I|I
      ·linarith only[F,I,M,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,x]
      ·linarith only[F,I,M,N,U,rowX63,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61]
      ·linarith only[F,I,M,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,x]
     ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·linarith only[N,a3,a4,bad62,c,e0,e2,j,j8,m4,p,plusaug20,plusaug23,pluspolar62,q2,r9,score61,x]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·rcases d6 with d6|d6
      ·linarith only[F,L,Q,a3,a4,bad62,c,d2,d6,e9,j,j8,p,plusaug20,plusaug89,pluscross67,pluscut3,pluspolar62,q2,score61]
      ·linarith only[F,L,M,U,a0,a4,bad62,c,d6,e2,j,n,p,pluscross67,pluscut3,pluspolar62,q,q2,r9,score61]
     ·linarith only[M,a0,a3,a4,bad62,c,e0,e2,j,m4,p,plusaug23,pluscross67,pluscut3,pluspolar62,q2,r9,score61]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part69 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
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
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases r9 with r9|r9
 ·exact tree67NrFlat_part68 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug89 pluscross67 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62
 ·rcases l9 with l9|l9
  ·rcases e1 with e1|e1
   ·rcases c with c|c|c
    ·linarith only[c,plusaug89]
    ·linarith only[A,Q,a1,a3,a4,b1,b8,b9,bad62,c,d0,e1,e2,l9,plusaug20,plusaug23,plusaug89,r9,score61]
    ·linarith only[N,Q,a3,a4,b1,b2,b7,b9,bad62,c,c0,e0,e1,e2,j,j8,l9,m4,p,plusaug23,r,r9,score62]
   ·rcases c with c|c|c
    ·linarith only[c,plusaug89]
    ·rcases d6 with d6|d6
     ·rcases plusaug31 with plusaug31|plusaug31
      ·linarith only[F,M,N,Q,U,a1,a3,a4,b1,b4,b8,b9,bad62,c,d2,d6,e9,plusaug31,r9,s3,score61]
      ·rcases n9 with n9|n9
       ·rcases n3 with n3|n3
        ·linarith only[U,a1,a3,b1,b2,b4,b7,b8,b9,bad62,c,d6,e1,j8,l9,n3,n9,plusaug23,plusaug31,r9,s3,score61,w]
        ·linarith only[N,Q,U,a1,a3,b4,b7,bad62,c,d2,d6,e1,e9,n3,n9,plusaug23,plusaug31,plusaug89,r9,s3,score61]
       ·linarith only[F,K,M,N,Q,U,a1,a3,bad62,c,d4,d6,e2,j4,n9,old62,r,s3]
     ·rcases I with I|I|I
      ·linarith only[I,M,N,Q,U,a1,a3,a4,b0,b1,b4,b9,bad62,c,d2,d6,e1,e9,l9,r9,s3]
      ·linarith only[I,Q,U,a1,a3,a4,b2,b4,b7,bad62,c,c0,d2,d6,e1,e9,j8,l9,plusaug23,plusaug89,r,r9,s3,score61]
      ·linarith only[F,I,M,U,a1,a3,a4,b1,b4,b8,b9,bad62,c,d2,d6,e1,e9,l9,r9,s3,score61]
    ·rcases plusrootb157 with plusrootb157|plusrootb157
     ·linarith only[F,N,Q,U,a3,a4,b0,b4,bad62,c,l9,p,plusaug23,plusaug89,plusrootb157,r9,score62]
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases C with C|C
       ·rcases d6 with d6|d6
        ·linarith only[B,C,F,J,K,L,N,Q,a4,b0,b1,b9,bad62,c,d6,e1,j8,l9,plusaug23,plusaug31,plusrootb157,r,r9]
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·linarith only[B,C,J,K,L,U,a4,b0,bad62,c,d1,d2,d6,e0,e2,e9,j8,l9,m4,p,plusaug23,pluspolar62,plusrootb157,r,r9]
         ·linarith only[B,C,J,L,M,U,a4,b0,b1,b4,b9,bad62,c,d1,d6,e2,l9,n,p,plusaug23,pluspolar62,plusrootb157,q,r9]
       ·linarith only[B,C,K,U,a3,a4,b0,b1,b4,b9,bad62,c,c8,d1,e0,e2,l9,m4,n,p,plusaug23,plusrootb157,r9]
      ·linarith only[a0,a3,a4,b0,b2,b7,bad62,c,c0,e0,e2,j,j8,l9,m4,p,plusaug20,plusaug23,plusaug31,plusrootb157,r,r9]
  ·rcases c with c|c|c
   ·linarith only[c,plusaug89]
   ·linarith only[A,F,M,N,Q,a1,a3,a4,b1,b4,b8,b9,bad62,c,d2,e9,j,l9,r9,score61]
   ·rcases C with C|C
    ·rcases plusrootb157 with plusrootb157|plusrootb157
     ·linarith only[B,C,F,J,M,N,Q,U,a4,b4,b8,bad62,c,e0,j,j8,l9,m4,plusrootb157,r9,score62,w]
     ·rcases d6 with d6|d6
      ·linarith only[B,C,J,L,M,N,Q,a4,b0,b7,bad62,c,c0,d6,e0,e2,j8,l9,m4,plusaug23,r,r9,score61,score62]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases I with I|I|I
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·rcases r7 with r7|r7
          ·linarith only[B,C,I,J,K,L,N,U,a4,b0,bad62,c,d6,e0,e2,l9,m4,n,p,plusaug42,pluspolar62,q,r,r7,r9]
          ·rcases plusrootb158 with plusrootb158|plusrootb158
           ·linarith only[B,C,I,J,L,M,N,U,a4,b4,bad62,c,d2,d6,e2,e9,j,j8,p,pluspolar62,plusrootb158,r7,x]
           ·rcases pluscross67 with pluscross67|pluscross67
            ·linarith only[B,C,I,J,K,L,M,N,U,a4,b0,bad62,c,d6,e0,e2,j,j8,m4,p,pluscross67,pluspolar62,r,score62]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[B,C,I,J,K,L,M,N,a4,b0,bad62,c,d6,e2,j8,l9,plusadv12,plusaug42,pluspolar62,plusrootb158,r,r7,x]
             ·linarith only[A,B,C,I,J,L,M,U,a4,b0,b7,bad62,c,c0,d6,j,j8,l9,plusadv12,plusrootb158,r,r7,r9]
             ·linarith only[B,C,I,J,K,L,M,N,a4,bad62,c,d2,d6,e0,e2,e9,j,j8,m4,plusadv12,plusaug42,pluspolar62,r,x]
             ·rcases plusrootb160 with plusrootb160|plusrootb160
              ·linarith only[A,B,C,I,J,K,M,U,a4,bad62,c,d2,e0,e2,e9,j8,m4,p,plusadv12,pluscross67,pluspolar62,plusrootb160,r,x]
              ·linarith only[B,C,I,J,K,M,U,a0,a4,b0,bad62,c,d1,e0,e2,m4,n,p,plusadv12,pluspolar62,plusrootb160,q,r,x]
         ·linarith only[B,C,I,J,K,L,M,N,U,a4,bad62,c,d6,e0,e2,j,m4,n,p,plusaug42,pluspolar62,q,r,r9,x]
         ·linarith only[B,C,I,J,K,L,M,N,U,a4,bad62,c,d2,d6,e0,e9,j,j8,m4,p,plusaug42,pluspolar62,r,x]
        ·linarith only[B,C,F,I,J,L,M,N,U,a4,b0,b7,bad62,c,c0,d6,e0,j,j8,l9,m4,plusaug23,plusrootb157,r,r9]
        ·linarith only[B,C,I,J,K,L,M,N,U,a4,b0,bad62,c,d6,e0,e2,j,m4,plusaug23,pluspolar62,r,score61,score62,x]
       ·rcases n3 with n3|n3
        ·rcases plusrootb158 with plusrootb158|plusrootb158
         ·rcases I with I|I|I
          ·rcases r7 with r7|r7
           ·linarith only[B,C,I,J,L,M,N,U,a4,b4,bad62,c,d6,e0,m4,n,p,pluspolar62,plusrootb158,q,r7,r9,score62,w]
           ·linarith only[B,C,I,J,M,N,Q,a4,bad62,c,d2,e2,e9,j,j8,p,pluspolar62,plusrootb158,r7,r9,x]
          ·linarith only[A,B,C,F,I,J,L,U,a0,b7,bad62,c,d6,e0,j,j8,l9,m4,n3,pluspolar62,plusrootb157,r9,score62,x]
          ·linarith only[B,C,I,J,L,M,N,U,a4,b4,bad62,c,d6,e0,e2,j8,m4,plusaug23,pluspolar62,plusrootb158,r9,score62,x]
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases I with I|I|I
           ·rcases r7 with r7|r7
            ·linarith only[B,C,I,J,L,M,N,U,a3,a4,b4,bad62,c,d6,e0,m4,n,p,pluspolar62,q,r7,r9,w]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[B,C,I,J,L,M,N,a4,b4,b7,bad62,c,d0,d6,e2,n,n3,p,plusadv12,pluspolar62,plusrootb158,q,r7,x]
             ·linarith only[L,U,b0,d6,plusadv12,plusaug20,pluscut3,plusrootb158]
             ·linarith only[B,C,I,J,L,M,N,a4,b4,bad62,c,d6,j,n,p,plusadv12,pluscut3,pluspolar62,q,r7,r9,w]
             ·rcases q2 with q2|q2
              ·linarith only[B,C,I,J,M,U,a4,b4,bad62,c,d1,e0,m4,n,p,plusadv12,pluscut3,pluspolar62,q,q2,r9,w]
              ·linarith only[B,C,I,J,M,U,a0,a4,b4,bad62,c,d1,n,p,plusadv12,pluspolar62,q,q2,r9,w]
           ·linarith only[I,L,U,b0,d6,plusaug20,pluscut3,plusrootb158]
           ·linarith only[B,C,I,J,L,M,N,U,a4,b4,bad62,c,d6,e0,m4,n,plusaug23,pluscut3,pluspolar62,q,r9,score61,w]
          ·rcases pluscross67 with pluscross67|pluscross67
           ·rcases I with I|I|I
            ·linarith only[B,C,I,J,L,M,U,a0,a4,bad62,c,d6,e0,e2,j,m4,n,p,pluscross67,pluscut3,pluspolar62,q]
            ·linarith only[B,C,I,J,L,U,a0,b0,b7,bad62,c,d6,e2,j,n3,p,plusaug20,plusaug23,pluscross67,pluspolar62,plusrootb158,score62]
            ·linarith only[B,C,I,J,L,M,U,a0,a4,bad62,c,d6,e0,e2,j,m4,n,plusaug23,pluscross67,pluscut3,pluspolar62,q]
           ·rcases I with I|I|I
            ·linarith only[B,C,I,J,L,M,U,a0,a4,bad62,c,d6,e0,e2,j,m4,n,p,pluscross67,pluscut3,pluspolar62,q]
            ·linarith only[A,B,C,F,I,J,L,U,a0,b7,bad62,c,d6,e2,j,n3,p,plusaug20,plusaug23,pluspolar62,plusrootb158,score62,x]
            ·linarith only[B,C,I,J,L,M,U,a0,a4,bad62,c,d6,e0,e2,j,m4,n,plusaug23,pluscross67,pluscut3,pluspolar62,q]
        ·rcases I with I|I|I
         ·rcases r7 with r7|r7
          ·linarith only[B,C,I,J,L,M,N,U,a3,a4,b4,bad62,c,d6,e0,m4,n,p,pluspolar62,q,r7,r9,w]
          ·rcases plusrootb158 with plusrootb158|plusrootb158
           ·linarith only[B,C,I,J,M,N,Q,a4,bad62,c,d2,e2,e9,j,j8,p,pluspolar62,plusrootb158,r7,r9,x]
           ·rcases pluscross67 with pluscross67|pluscross67
            ·rcases pluscut3 with pluscut3|pluscut3
             ·rcases n9 with n9|n9
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[B,C,I,J,L,M,N,a4,b4,b7,bad62,c,d0,d6,e2,n,n3,p,plusadv12,pluscross67,pluspolar62,plusrootb158,q,r7]
               ·linarith only[B,C,I,J,L,U,a0,b4,b7,bad62,c,d6,j,j8,n3,n9,plusadv12,plusaug20,pluscut3,plusrootb158,r7,score62,x]
               ·linarith only[B,C,I,J,L,M,N,a4,b4,bad62,c,d6,j,n,p,plusadv12,pluscross67,pluspolar62,q,r7,r9,w]
               ·rcases q2 with q2|q2
                ·linarith only[B,C,I,J,M,U,a4,b4,bad62,c,d1,e0,m4,n,p,plusadv12,pluscross67,pluscut3,pluspolar62,q,q2,r7]
                ·linarith only[B,C,I,J,M,U,a0,a4,b4,bad62,c,d1,n,p,plusadv12,pluspolar62,q,q2,r9,w]
              ·linarith only[B,C,F,I,J,L,M,N,U,b4,bad62,c,d6,j,n9,p,pluscross67,pluscut3,pluspolar62,score61]
             ·linarith only[B,C,I,J,L,M,U,a0,a4,bad62,c,d6,e0,e2,j,m4,n,p,pluscross67,pluscut3,pluspolar62,q]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[B,C,I,J,L,M,N,a4,b4,b7,bad62,c,d0,d6,e2,n,n3,p,plusadv12,pluscross67,pluspolar62,plusrootb158,q,r7]
             ·linarith only[A,B,C,F,I,J,L,U,a0,b7,bad62,c,d6,e2,j,j8,n3,p,plusadv12,plusrootb158,r7,score62,x]
             ·linarith only[B,C,I,J,L,M,N,a4,b4,bad62,c,d6,e2,j,n,p,plusadv12,pluscross67,pluspolar62,q,r7]
             ·linarith only[B,C,I,J,M,U,a0,a4,b4,bad62,c,d1,e0,m4,n,p,plusadv12,pluscross67,pluspolar62,q,r7,r9]
         ·linarith only[B,C,F,I,J,L,U,a0,b7,bad62,c,d6,e0,e2,j,j8,l9,m4,n3,pluspolar62,plusrootb157,r9,score62,x]
         ·rcases pluscross67 with pluscross67|pluscross67
          ·linarith only[B,C,I,J,L,M,U,a4,b4,bad62,c,d6,e2,j,plusaug23,pluscross67,pluspolar62,r9,score61]
          ·linarith only[B,C,I,J,L,M,N,U,a4,b4,bad62,c,d6,e0,e2,j,m4,n,plusaug23,pluscross67,pluspolar62,q,score61]
    ·linarith only[B,C,M,N,U,a3,a4,b0,b4,bad62,c,c8,e0,e2,l9,m4,n,p,plusaug23,r9,score61,score62]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part70 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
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
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusaug89 with plusaug89|plusaug89
 ·linarith only[F,M,Q,a0,a3,a4,b1,b2,b7,b8,b9,bad62,c0,d4,j,j8,old62,plusaug89,r]
 ·exact tree67NrFlat_part69 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscross67 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part71 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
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
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases j8 with j8|j8
 ·exact tree67NrFlat_part65 M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact tree67NrFlat_part70 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscross67 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part72 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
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
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases m4 with m4|m4
 ·exact tree67NrFlat_part57 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 plusaug8 plusaug89 pluscross67 pluscut3 pluslocal67 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
 ·exact tree67NrFlat_part71 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscross67 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb160 bad62

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
