import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat67Part3
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part40 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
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
 rcases C with C|C
 ·exact tree67NrFlat_part35 M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J r n3 C K c0 F d2 e0 c9 e1 n9 e9 q2 r9 l9 r7 m4 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact tree67NrFlat_part39 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B c8 r n3 C K c0 F d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part41 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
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
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusrootb157 with plusrootb157|plusrootb157
 ·rcases r7 with r7|r7
  ·rcases d6 with d6|d6
   ·rcases plusaug89 with plusaug89|plusaug89
    ·linarith only[A,F,M,Q,rowX63,a0,a4,a9,b0,b7,b8,bad62,j,j4,n3,plusaug89,r7,score62,w]
    ·rcases m4 with m4|m4
     ·rcases l9 with l9|l9
      ·rcases n9 with n9|n9
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases I with I|I|I
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[F,I,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,c9,l9,m4,p,plusaug31,r,r7,w,x]
          ·linarith only[I,N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,e1,m4,p,plusaug31,plusaug89,r,s3]
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug23,plusone62]
          ·linarith only[I,N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,e1,m4,p,plusaug89,plusone62,r,s3]
          ·linarith only[F,I,N,U,rowX63,a1,a3,b0,b1,b7,b9,bad62,c,c9,d6,m4,n3,n9,plusaug23,plusone62,plusrootb157,r,s3,x]
          ·linarith only[I,a1,b8,c,plusaug20,plusaug89,plusone62]
          ·linarith only[F,I,N,U,rowX63,a1,a3,b0,b7,bad62,c,c9,d6,e1,m4,n3,n9,plusaug89,plusone62,plusrootb157,r,s3,score62]
          ·linarith only[Q,d4,plusaug20,plusone62]
          ·linarith only[a1,c,plusaug89,plusone62]
         ·linarith only[F,I,L,N,U,rowX63,a1,a3,a4,b0,b1,b9,bad62,c,c9,d4,d6,l9,m4,plusrootb157,r,s3,score61]
        ·rcases plusaug18 with plusaug18|plusaug18
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[A,Q,rowX63,a3,a4,a9,b0,bad62,c,d2,e9,l9,p,plusaug18,plusaug89,plusone62,plusrootb157,x]
           ·linarith only[plusone62,plusparA2]
           ·linarith only[U,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w]
           ·linarith only[A,B,C,F,J,U,a3,a4,a9,b4,b8,bad62,c,l9,plusaug89,plusone62,plusparA2,plusrootb157,score61,w,x]
           ·linarith only[Q,d4,plusaug20,plusone62]
           ·linarith only[b0,c,plusaug89,plusone62,plusrootb157]
          ·linarith only[F,N,U,a3,a4,b0,b1,b4,b7,b9,bad62,c,c9,m4,n3,p,plusaug23,plusparA2,plusrootb157,r,w,x]
          ·linarith only[A,Q,U,rowX63,a3,a4,a9,b0,b4,bad62,c,p,plusaug18,plusaug23,plusaug89,plusparA2,plusrootb157,score61,x]
         ·linarith only[F,L,N,U,rowX63,a4,b4,b7,bad62,c,c9,d6,e1,m4,n3,p,plusaug18,plusaug23,plusaug89,plusrootb157,r,s3]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[F,N,Q,U,rowX63,a1,a3,b0,b1,b9,bad62,c,c9,d4,d6,j4,m4,n9,p,r,s3,score62,x]
        ·linarith only[F,N,Q,U,rowX63,a3,b0,b4,bad62,c,j,j4,l9,n9,p,plusrootb157,score62]
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·linarith only[A,B,C,F,J,N,U,a1,a3,a4,a9,b4,b8,bad62,c,c9,j,l9,m4,plusrootb157,r,r7,score61,x]
       ·linarith only[A,F,M,N,U,a3,a4,a9,b4,b8,bad62,c,j,l9,plusrootb157,r7,score61,w,x]
     ·rcases n9 with n9|n9
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·rcases plusaug18 with plusaug18|plusaug18
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[A,F,L,N,U,a1,a3,a4,a9,b1,b4,b9,bad62,c,d6,plusaug31,plusaug41,plusrootb157,r7,score61,w,x]
          ·linarith only[F,N,U,a1,a3,b0,b1,b7,b9,bad62,c,d6,n3,n9,plusaug18,plusaug31,plusaug41,plusaug89,r7,s3,score62,x]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[F,N,U,a1,a3,a4,b1,b4,b9,bad62,c,d2,e9,p,plusaug23,plusaug31,plusaug41,r7,score62,w,x]
          ·linarith only[B,C,J,N,Q,U,a1,a9,b3,b7,bad62,c,d6,e0,m4,n3,n9,plusaug18,plusaug23,plusaug31,plusaug41,plusaug89,s3,score62,x]
         ·linarith only[plusaug18,plusaug41]
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·linarith only[F,N,U,rowX63,a1,a4,b0,b1,b4,b9,bad62,c,d6,e1,e9,p,plusaug18,plusaug42,q,q4,r7,s3,score62]
         ·linarith only[Q,U,b1,b9,d6,e1,plusaug18,plusaug20,plusaug42,plusrootb157,r7,s3]
         ·linarith only[plusaug18,plusaug42]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[B,C,J,N,Q,U,a4,b3,b4,b8,bad62,c,e0,m4,p,plusaug20,plusaug23,plusaug89,plusparA2,plusrootb157,score62,x]
        ·linarith only[B,C,F,J,N,U,a3,a4,b0,b1,b3,b4,b7,b9,bad62,c,d2,e9,n3,p,plusparA2,plusrootb157,score61,x]
        ·linarith only[B,C,F,J,U,a3,a4,b0,b3,b4,b7,bad62,c,d2,e0,e9,m4,n3,p,plusparA2,plusrootb157,score61,score62,x]
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·linarith only[B,C,F,J,N,Q,U,rowX63,a1,b1,b3,b7,b9,bad62,c,d6,e2,j4,n3,n9,p,s3,score62,x]
       ·linarith only[F,N,Q,U,rowX63,a3,b0,b4,b7,bad62,c,e0,j4,m4,n3,n9,p,plusrootb157,score62,x]
   ·rcases m4 with m4|m4
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[A,F,M,Q,rowX63,a0,a4,a9,b0,b7,b8,bad62,j,j4,n3,plusaug89,r7,score62,w]
     ·rcases l9 with l9|l9
      ·rcases r9 with r9|r9
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases I with I|I|I
         ·linarith only[A,F,I,Q,U,a1,a3,a4,a9,b4,b8,bad62,c,c9,d6,l9,m4,p,plusaug89,r,r9,s3,x]
         ·linarith only[I,U,a1,c,d6,plusaug20,plusaug89,s3]
         ·linarith only[F,I,L,M,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,e1,l9,m4,plusaug89,r,s3,score61]
        ·linarith only[A,F,Q,U,a4,a9,b0,b4,bad62,c,c9,d6,l9,m4,p,plusaug89,plusrootb157,r,r9,s3,score62,x]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[F,M,N,Q,U,a1,a3,a4,b0,b4,bad62,c,d6,e1,l9,plusaug89,r7,r9,s3,score62]
        ·linarith only[F,N,Q,U,a3,a4,b0,b4,b7,bad62,c,l9,n3,p,plusaug23,plusrootb157,r9,score62]
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·linarith only[A,B,C,F,J,N,U,a1,a3,a4,a9,b4,b8,bad62,c,c9,j,l9,m4,plusrootb157,r,r7,score61,x]
       ·linarith only[A,F,M,N,U,a3,a4,a9,b4,b8,bad62,c,j,l9,plusrootb157,r7,score61,w,x]
    ·rcases n9 with n9|n9
     ·rcases q2 with q2|q2
      ·rcases c with c|c|c
       ·linarith only[A,F,Q,U,rowX63,a4,a9,b7,bad62,c,d6,e0,j,j4,m4,n3,p,q2,r7,s3,score62,w]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[A,B,C,F,J,N,U,a1,a4,b1,b4,b9,bad62,c,d2,d6,e9,p,plusaug31,q2,r7,s3,score62,w,x]
        ·linarith only[A,B,C,F,J,Q,U,rowX63,a1,b4,b7,bad62,c,d6,e0,j,m4,n3,n9,plusaug31,q2,r7,s3,score62,x]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[A,F,L,N,U,a4,b1,b4,b9,bad62,c,d2,d6,e9,p,plusaug31,plusrootb157,q2,r7,score61,w,x]
        ·linarith only[B,C,F,J,U,a4,b4,b7,bad62,c,d2,d6,e0,e9,j,m4,n3,p,plusaug31,plusrootb157,q,q2,q4,s3,score62,x]
      ·linarith only[Q,U,a9,d6,plusaug20,plusrootb157,q2,r7,s3]
     ·rcases c with c|c|c
      ·linarith only[F,M,Q,rowX63,b1,b7,b9,bad62,c,d4,e0,j,j4,m4,n3,n9,p,r7,score62,w]
      ·linarith only[B,C,F,J,N,Q,U,rowX63,a1,a9,b1,b8,b9,bad62,c,d6,e2,j4,n9,plusaug20,s3,score62,x]
      ·linarith only[F,N,Q,U,rowX63,a3,b0,b4,b7,bad62,c,e0,j4,m4,n3,n9,p,plusrootb157,score62,x]
  ·rcases c with c|c|c
   ·linarith only[B,C,F,J,M,Q,rowX63,a0,a4,a9,b7,b8,bad62,c,j,j4,n3,score62,w]
   ·rcases plusaug89 with plusaug89|plusaug89
    ·linarith only[B,C,F,J,M,Q,rowX63,a0,a4,a9,b7,b8,bad62,j,j4,n3,plusaug89,score62,w]
    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
     ·rcases d6 with d6|d6
      ·rcases plusaug31 with plusaug31|plusaug31
       ·linarith only[B,C,F,J,N,Q,U,a1,a4,a9,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,q,q4,s3,score62,w,x]
       ·linarith only[B,C,F,J,N,Q,U,rowX63,a1,b1,b3,b7,b9,bad62,c,d6,j4,n3,plusaug31,plusaug41,plusaug89,s3,score62,x]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases I with I|I|I
        ·linarith only[B,C,F,I,J,N,Q,U,a1,a4,b1,b3,b8,b9,bad62,c,d2,d6,e9,p,plusaug31,q,q4,s3,x]
        ·linarith only[F,I,M,N,U,rowX63,a1,a3,a4,b8,bad62,c,d6,d7,e1,plusaug31,q,q4,s3,score61]
        ·linarith only[F,I,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,q,q4,s3,score61,x]
       ·linarith only[U,a1,c,d6,plusaug31,plusaug41,plusaug89,s3]
     ·rcases d6 with d6|d6
      ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
       ·linarith only[B,C,J,N,Q,U,rowX63,a1,a4,b3,b4,b7,b8,bad62,c,c0,plusaug23,plusaug41,plusaug89,plusparA2,r,r7,score62,x]
       ·linarith only[B,C,J,M,N,Q,U,a1,a4,b3,b7,bad62,c,c0,d6,d7,e2,n3,plusaug23,plusaug41,plusparA2,q,q4,r,r7,s3,x]
       ·linarith only[B,C,J,M,Q,U,a1,a4,b3,b7,bad62,c,c0,d6,d7,e2,plusaug23,plusaug41,plusaug89,plusparA2,q,q4,r,r7,s3,score62,x]
      ·linarith only[B,C,J,M,N,Q,U,rowX63,a1,a4,b3,b4,bad62,c,d6,e2,plusaug23,plusaug41,plusaug89,r7,s3,score62,x]
     ·rcases d6 with d6|d6
      ·rcases plusaug31 with plusaug31|plusaug31
       ·linarith only[F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,plusaug41,q,q4,s3,score61,x]
       ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
        ·linarith only[plusaug23,plusone62]
        ·linarith only[B,C,J,N,Q,U,rowX63,a1,b3,b7,bad62,c,d2,d6,e1,e9,n3,p,plusaug31,plusaug41,plusaug89,plusone62,s3,score62]
        ·linarith only[B,C,F,J,N,Q,U,rowX63,a1,b3,b7,bad62,c,d6,e1,n3,p,plusaug31,plusaug41,plusaug89,plusone62,s3,score62]
        ·linarith only[a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62]
        ·linarith only[B,C,F,J,N,U,rowX63,a1,b3,b7,bad62,c,d2,d6,e1,e9,n3,p,plusaug31,plusaug41,plusaug89,plusone62,s3,score62]
        ·linarith only[Q,d4,plusaug20,plusone62]
        ·linarith only[a1,c,plusaug89,plusone62]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases I with I|I|I
        ·linarith only[F,I,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,plusaug41,q,q4,s3,x]
        ·linarith only[F,I,N,U,rowX63,a1,a3,a4,b8,bad62,c,d6,d7,e1,plusaug31,plusaug41,q,q4,s3,score61]
        ·linarith only[F,I,N,U,rowX63,a1,a4,b1,b8,b9,bad62,c,d6,d7,e1,e9,plusaug41,q,q4,s3,score61]
       ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
   ·linarith only[B,C,F,J,M,N,U,a4,b0,b3,b4,b8,bad62,c,d7,j,p,plusaug23,plusrootb157,q,q4,r7,x]
 ·rcases c with c|c|c
  ·linarith only[A,F,M,rowX63,a0,a3,a4,a9,b7,bad62,c,d7,e1,j,n3,old62,p,plusrootb157,q,q4]
  ·linarith only[A,F,N,a1,a3,a4,a9,b8,bad62,c,d2,e9,j,p,plusaug20,plusrootb157,score61,w,x]
  ·rcases d6 with d6|d6
   ·linarith only[A,B,C,F,J,L,N,Q,U,a9,b0,b4,b7,bad62,c,d6,d7,j,n3,plusaug23,plusrootb157,q,q4,score61,x]
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·linarith only[A,B,C,F,J,L,U,a0,b0,b4,b7,bad62,c,d6,d7,j,n3,p,plusaug23,pluspolar62,plusrootb157,q,q4,score62,x]
    ·linarith only[A,F,L,U,a0,a4,a9,b4,bad62,c,d6,d7,j,p,plusaug20,plusaug23,pluspolar62,plusrootb157,q,q4,w,x]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part42 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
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
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr)
 (C:0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusrootb157 with plusrootb157|plusrootb157
 ·rcases m4 with m4|m4
  ·rcases r9 with r9|r9
   ·rcases plusaug89 with plusaug89|plusaug89
    ·linarith only[A,B,C,F,M,Q,rowX63,a9,b0,b7,b8,bad62,c8,c9,e1,e9,j,m4,n3,p,plusaug89,q4,score62,w]
    ·rcases r7 with r7|r7
     ·rcases d6 with d6|d6
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[A,F,L,N,Q,U,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,d6,m4,plusaug23,plusaug31,r,r7,r9,x]
        ·linarith only[A,B,C,F,L,N,U,a4,a9,b1,b4,b9,bad62,c,c9,d6,e9,m4,plusaug31,plusrootb157,q4,r,r7,r9,score61,x]
       ·rcases plusaug18 with plusaug18|plusaug18
        ·rcases l9 with l9|l9
         ·rcases n9 with n9|n9
          ·rcases c with c|c|c
           ·linarith only[c,plusaug89]
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,e1,m4,p,plusaug31,plusaug89,plusone62,r,s3]
            ·linarith only[N,U,a1,a3,b1,b7,b9,bad62,c,c9,d6,m4,n3,n9,p,plusaug18,plusaug23,plusaug31,plusone62,r,r9,s3,x]
            ·linarith only[a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62]
            ·linarith only[F,N,U,rowX63,a1,a3,b0,b7,bad62,c,c9,d6,e1,m4,n3,n9,plusaug18,plusaug31,plusaug89,plusone62,r,s3,score62]
            ·linarith only[Q,d4,plusaug20,plusone62]
            ·linarith only[a1,c,plusaug89,plusone62]
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[Q,rowX63,a3,a4,b0,bad62,c,d2,e1,e9,l9,p,plusaug31,plusaug89,plusone62,plusrootb157]
            ·linarith only[N,U,a3,b0,b1,b7,b9,bad62,c,c9,d6,m4,n3,n9,plusaug18,plusaug23,plusaug31,plusone62,plusrootb157,r,r9,s3,x]
            ·linarith only[U,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w]
            ·linarith only[F,N,U,rowX63,a3,b0,b7,bad62,c,d6,n3,n9,plusaug18,plusaug31,plusaug89,plusone62,plusrootb157,s3,score62]
            ·linarith only[Q,d4,plusaug20,plusone62]
            ·linarith only[b0,c,plusaug89,plusone62,plusrootb157]
          ·rcases c with c|c|c
           ·linarith only[c,plusaug89]
           ·linarith only[F,N,Q,U,rowX63,a1,a3,b1,b9,bad62,c,d4,d6,j4,n9,plusaug18,r7,r9,s3,score62,x]
           ·linarith only[F,N,Q,U,rowX63,a3,b4,bad62,c,j,j4,l9,n9,p,plusrootb157,r9,score62]
         ·rcases c with c|c|c
          ·linarith only[c,plusaug89]
          ·linarith only[F,M,N,rowX63,a1,a3,a4,b8,bad62,c,j,l9,plusaug18,plusaug31,score61]
          ·linarith only[F,L,M,N,rowX63,a3,a4,b0,bad62,c,d6,j,l9,plusaug18,plusaug31,score61]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[A,B,C,N,Q,U,rowX63,a1,a4,b4,b7,bad62,c,c8,c9,d6,e1,e9,m4,n3,p,plusaug18,plusaug23,plusaug31,plusaug89,q4,s3]
         ·linarith only[F,L,N,U,rowX63,a4,b4,b7,bad62,c,c9,d6,e1,m4,n3,p,plusaug18,plusaug23,plusaug89,plusrootb157,r,s3]
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·rcases I with I|I|I
        ·linarith only[A,B,C,I,M,N,Q,U,rowX63,a1,a4,a9,b4,b8,bad62,c,c8,c9,d6,e9,m4,p,plusaug89,q4,s3]
        ·linarith only[I,U,a1,c,d6,plusaug20,plusaug89,s3]
        ·linarith only[A,B,C,F,I,L,N,U,rowX63,a1,a4,b0,b1,b8,b9,bad62,c,c8,c9,d6,e1,e9,m4,plusaug89,q4,s3,score61]
       ·linarith only[A,B,C,F,N,Q,U,a4,a9,b4,bad62,c,c9,d6,e9,m4,p,plusaug89,plusrootb157,q4,r,r9,s3,score62,x]
     ·rcases c with c|c|c
      ·linarith only[c,plusaug89]
      ·linarith only[F,M,N,Q,U,rowX63,a1,a4,b1,b4,b7,b8,b9,bad62,c,c9,m4,n3,plusaug23,r,r7,r9,x]
      ·linarith only[A,B,C,M,N,Q,U,a4,b4,b8,bad62,c,c8,c9,d7,e2,j,m4,p,plusaug23,plusaug89,q4,r7,x]
   ·rcases c with c|c|c
    ·linarith only[A,B,C,F,M,N,Q,a3,a4,b0,b7,b8,bad62,c,c8,c9,e1,e9,j,m4,n3,q4,r9,score62]
    ·rcases d6 with d6|d6
     ·linarith only[A,B,C,F,M,N,Q,U,a1,a4,b0,b1,b7,b8,b9,bad62,c,c8,c9,d6,e1,e9,m4,n3,q4,r9,s3,score62]
     ·linarith only[A,B,C,F,M,N,Q,U,a1,a4,a9,b0,b4,b8,bad62,c,c8,c9,d6,e1,e9,m4,q4,r9,s3,score62]
    ·linarith only[A,B,C,N,Q,U,a3,a4,a9,b0,b4,bad62,c,c8,e1,e9,j,p,plusaug23,plusrootb157,q4,r9,score62]
  ·rcases q2 with q2|q2
   ·rcases plusaug89 with plusaug89|plusaug89
    ·linarith only[A,B,C,F,M,N,Q,rowX63,b1,b7,b8,b9,bad62,c8,d4,e1,e9,j,n3,plusaug89,q4,score61]
    ·rcases c with c|c|c
     ·linarith only[c,plusaug89]
     ·rcases d6 with d6|d6
      ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
       ·linarith only[plusaug23,plusone62]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[A,B,C,M,N,Q,U,a1,a4,b1,b4,b9,bad62,c,c8,d6,e9,plusaug31,plusone62,q,q2,q4,s3,w,x]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[N,Q,rowX63,a1,a3,a4,b7,b8,bad62,c,d2,e1,e9,n3,plusaug89,plusone62,plusparA2]
         ·linarith only[A,B,C,F,K,M,N,Q,U,a1,b1,b7,b9,bad62,c,d2,d6,e9,n3,plusaug31,plusone62,plusparA2,q4,s3,x]
         ·linarith only[A,B,C,Q,U,rowX63,a1,a3,b1,b7,b9,bad62,c,c8,d2,d6,e1,e9,n3,plusaug31,plusaug89,plusone62,plusparA2,q4,s3]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[A,B,C,N,Q,U,a1,a4,b1,b4,b9,bad62,c,c8,d6,d7,e9,plusaug23,plusaug31,q,q2,q4,s3,w,x]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[plusone62,plusparA2]
         ·linarith only[A,B,C,F,K,M,N,Q,U,a1,b1,b7,b9,bad62,c,d2,d6,e9,n3,plusaug31,plusparA2,q4,s3,score61,x]
         ·linarith only[A,B,C,F,Q,U,rowX63,a1,a3,b7,bad62,c,c8,d6,e1,e9,n3,plusaug31,plusaug89,plusone62,plusparA2,q4,s3,score61]
       ·linarith only[A,B,C,Q,rowX63,a1,a4,a9,b8,bad62,c,c8,e1,e9,j,plusaug20,plusaug23,plusaug89,plusone62,q4,score61]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[A,B,C,N,Q,U,a1,a4,b1,b4,b9,bad62,c,c8,d6,d7,e9,plusaug23,plusaug31,q,q2,q4,s3,w,x]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[A,B,C,F,N,rowX63,a1,a3,a4,b8,bad62,c,c8,e1,e9,plusaug31,plusaug89,plusone62,plusparA2,q4,score61]
         ·linarith only[A,B,C,F,K,M,N,Q,U,a1,b1,b7,b9,bad62,c,d2,d6,e9,n3,plusaug31,plusparA2,q4,s3,score61,x]
         ·linarith only[A,B,C,F,Q,U,rowX63,a1,a3,b7,bad62,c,c8,d6,e1,e9,n3,plusaug31,plusaug89,plusone62,plusparA2,q4,s3,score61]
       ·linarith only[Q,d4,plusaug20,plusone62]
       ·linarith only[a1,c,plusaug89,plusone62]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·linarith only[A,B,C,M,N,Q,U,a1,a4,b1,b4,b9,bad62,c,c8,d6,d7,plusaug23,plusaug31,q,q2,q4,s3,w,x]
       ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
     ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
      ·linarith only[A,B,C,N,U,a4,b4,b7,bad62,c,c8,d4,e0,e9,m4,n3,p,plusaug23,plusaug89,plusparA2,plusrootb157,q2,q4,score62,x]
      ·linarith only[A,B,C,F,N,U,a3,a4,b1,b4,b7,b9,bad62,c,c8,d2,e9,n3,p,plusparA2,plusrootb157,q2,q4,score61,x]
      ·linarith only[A,B,C,F,Q,U,rowX63,a3,a4,b4,b7,bad62,c,c8,d2,e0,e1,e9,m4,n3,p,plusparA2,q2,q4,score61]
   ·rcases c with c|c|c
    ·linarith only[A,B,C,F,M,N,Q,rowX63,b1,b7,b8,b9,bad62,c,c8,d4,e1,e9,j,n3,q4,score61]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[A,B,C,F,M,N,Q,rowX63,b1,b7,b8,b9,bad62,c8,d4,e1,e9,j,n3,plusaug89,q4,score61]
     ·rcases d6 with d6|d6
      ·rcases pluscut3 with pluscut3|pluscut3
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[A,B,C,F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,c8,d2,d6,e9,plusaug31,q,q4,s3,score61,x]
         ·linarith only[B,C,F,N,Q,U,a1,b1,b7,b9,bad62,c,c8,d2,d6,e9,n3,plusaug31,plusaug41,plusaug89,pluscut3,q2,q4,s3,score61,x]
        ·linarith only[b3,plusaug41,q2]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,plusaug41,q,q4,s3,score61,x]
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[B,C,N,Q,U,rowX63,a1,b7,b8,bad62,c,c8,d2,d6,e1,e9,n3,plusaug23,plusaug41,plusaug89,pluscut3,plusparA2,q2,q4,s3]
          ·linarith only[F,M,N,Q,U,a1,b1,b2,b3,b7,b9,bad62,c,c0,d2,d6,e9,n3,plusaug31,plusaug41,plusparA2,r,s3,score61]
          ·linarith only[B,C,F,Q,U,rowX63,a1,b7,bad62,c,c8,d2,d6,e1,e9,n3,plusaug23,plusaug31,plusaug41,plusaug89,pluscut3,plusparA2,q2,q4,s3]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[A,B,C,K,N,Q,U,a1,a4,b1,b7,b9,bad62,c,c8,d6,d7,e2,n3,plusaug23,plusaug31,pluspolar62,q4,s3,x]
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[A,B,C,F,N,Q,U,a1,b1,b7,b9,bad62,c,c8,d2,d6,e9,n3,plusaug31,plusaug41,plusaug89,q4,s3,score61,x]
          ·linarith only[a1,c,plusaug41,plusaug89,pluscut3]
          ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
           ·linarith only[A,B,C,N,Q,U,rowX63,a1,b7,b8,bad62,c,c8,d2,d6,e1,e9,n3,plusaug23,plusaug41,plusaug89,plusparA2,q4,s3]
           ·linarith only[F,M,N,Q,U,a1,b1,b2,b3,b7,b9,bad62,c,c0,d2,d6,e9,n3,plusaug31,plusaug41,plusparA2,r,s3,score61]
           ·linarith only[A,B,C,F,Q,U,rowX63,a1,b7,bad62,c,c8,d2,d6,e1,e9,n3,plusaug23,plusaug31,plusaug41,plusaug89,plusparA2,q4,s3]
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
        ·linarith only[A,B,C,I,N,Q,U,a1,a4,b1,b8,b9,bad62,c,c8,d2,d6,e2,e9,plusaug31,q,q4,s3,x]
        ·linarith only[A,B,C,F,I,M,N,U,rowX63,a1,a3,a4,b8,bad62,c,c8,d6,d7,e1,plusaug31,q4,s3,score61]
        ·linarith only[A,B,C,F,I,N,U,rowX63,a1,a4,b1,b8,b9,bad62,c,c8,d2,d6,e9,plusaug31,q,q4,s3,score61]
       ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
    ·linarith only[F,N,Q,a3,a4,a9,b3,b8,bad62,c,d2,e9,j,p,plusaug20,plusrootb157,q2,score61,x]
 ·rcases c with c|c|c
  ·linarith only[A,B,C,F,rowX63,a0,a3,a4,a9,b1,b7,b9,bad62,c,c8,d7,e1,j,n3,p,plusrootb157,q4,score61]
  ·linarith only[A,B,C,F,N,rowX63,a1,a4,a9,b8,bad62,c,c8,d2,e9,j,n,p,plusaug20,plusrootb157,score61]
  ·rcases d6 with d6|d6
   ·linarith only[A,B,C,K,L,N,Q,U,rowX63,a9,b4,b7,bad62,c,c8,d6,d7,e9,n3,plusaug20,plusaug23,plusrootb157,q4,score61,x]
   ·linarith only[A,B,C,L,N,U,rowX63,a4,a9,b4,b7,bad62,c,c8,d6,d7,j,n3,p,plusaug20,plusaug23,plusrootb157,q,q4,x]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part43 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (A:0≤ -g)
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
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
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
 ·exact tree67NrFlat_part41 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 I c b4 A b7 B J r n3 C q c0 F d7 d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·exact tree67NrFlat_part42 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B c8 r n3 C q K c0 F d7 d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part44 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases C with C|C
 ·rcases plusrootb157 with plusrootb157|plusrootb157
  ·rcases r7 with r7|r7
   ·rcases d6 with d6|d6
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[A,F,M,Q,rowX63,a0,a4,a9,b0,b7,b8,bad62,j,j4,n3,plusaug89,r7,score62,w]
     ·rcases m4 with m4|m4
      ·rcases l9 with l9|l9
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[F,N,Q,a1,a4,a9,b3,b7,b8,bad62,c,d2,n,n3,plusaug23,plusaug89,plusparA2,q4,w,x]
         ·linarith only[F,N,Q,U,a1,a3,a4,b0,b1,b4,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug23,plusparA2,r,s3,x]
         ·linarith only[A,F,Q,U,a1,a4,a9,b0,bad62,c,c9,d2,d6,m4,n,p,plusaug23,plusaug89,plusparA2,q4,r,s3,score61,w,x]
        ·linarith only[F,N,U,a4,a9,b0,b3,bad62,c,d2,d6,l9,n,p,plusaug23,plusaug89,plusrootb157,q4,s3,score62,w,x]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[A,B,C,F,J,N,U,a1,a3,a4,a9,b4,b8,bad62,c,c9,j,l9,m4,plusrootb157,r,r7,score61,x]
        ·linarith only[A,F,M,N,U,a3,a4,a9,b4,b8,bad62,c,j,l9,plusrootb157,r7,score61,w,x]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[A,F,N,U,a1,a3,a4,b1,b4,b9,bad62,c,d2,d6,e9,n,p,plusaug23,plusaug31,pluspolar62,q4,r7,s3,x]
         ·linarith only[B,C,F,J,N,Q,U,a1,b3,b7,bad62,c,d2,d6,n,n3,plusaug23,plusaug31,plusaug89,pluspolar62,q4,s3,score62,w,x]
        ·linarith only[B,C,F,J,N,U,a4,b0,b3,b4,b8,bad62,c,d2,e0,m4,n,p,plusaug89,pluspolar62,plusrootb157,q4,score62,x]
       ·rcases r9 with r9|r9
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·rcases q2 with q2|q2
          ·rcases plusaug31 with plusaug31|plusaug31
           ·linarith only[A,F,L,N,U,a1,a4,a9,b1,b4,b8,b9,bad62,c,d2,d6,n,plusaug31,q2,q4,r7,r9,score61,x]
           ·linarith only[F,N,Q,U,a1,b3,b7,bad62,c,d2,d6,n,n3,plusaug23,plusaug31,plusaug89,pluspolar62,q2,q4,r9,s3,x]
          ·linarith only[F,N,Q,U,a1,a4,a9,b3,b7,b8,bad62,c,d2,d6,n,n3,p,plusaug23,q2,q4,r7,s3,w,x]
         ·linarith only[F,M,N,U,a4,b0,b3,b4,bad62,c,d2,e0,m4,n,p,plusaug89,pluspolar62,plusrootb157,q4,r9,score62,x]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[B,C,F,J,N,Q,U,a1,a4,b0,b3,bad62,c,d6,e1,p,plusaug89,pluspolar62,r7,r9,s3,score62]
         ·linarith only[F,N,Q,U,a3,a4,b0,b3,b4,bad62,c,e0,m4,p,plusaug89,pluspolar62,plusrootb157,r7,r9,score62]
    ·rcases m4 with m4|m4
     ·rcases plusaug89 with plusaug89|plusaug89
      ·linarith only[A,F,M,Q,rowX63,a0,a4,a9,b0,b7,b8,bad62,j,j4,n3,plusaug89,r7,score62,w]
      ·rcases l9 with l9|l9
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,c9,l9,m4,p,plusaug23,plusaug31,r,r7,w,x]
         ·linarith only[B,C,F,J,Q,U,a1,a4,a9,b3,bad62,c,d2,d6,l9,n,plusaug23,plusaug31,plusaug89,plusrootb157,q4,s3,x]
        ·linarith only[F,Q,U,a4,a9,b0,b3,bad62,c,d2,d6,l9,n,p,plusaug89,plusrootb157,q4,s3,score62,w,x]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[A,B,C,F,J,N,U,a1,a3,a4,a9,b4,b8,bad62,c,c9,j,l9,m4,plusrootb157,r,r7,score61,x]
        ·linarith only[A,F,M,N,U,a3,a4,a9,b4,b8,bad62,c,j,l9,plusrootb157,r7,score61,w,x]
     ·rcases q2 with q2|q2
      ·rcases c with c|c|c
       ·linarith only[A,F,Q,U,rowX63,a4,a9,b7,bad62,c,d2,d6,e0,j,m4,n,n3,p,q2,q4,r7,s3,score62,w]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[A,F,L,N,U,a1,a4,b1,b4,b9,bad62,c,d2,d6,n,p,plusaug31,q2,q4,r7,s3,score62,w,x]
        ·linarith only[A,B,C,F,J,Q,U,rowX63,a1,b4,b7,bad62,c,d2,d6,e0,j,m4,n,n3,plusaug31,q2,q4,r7,s3,score62,x]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[F,L,N,U,a4,b1,b4,b9,bad62,c,d2,d6,e9,n,p,plusaug31,plusrootb157,q2,q4,r7,score61,w,x]
        ·linarith only[B,C,F,J,U,a4,b3,b4,b7,bad62,c,d2,d6,e0,e9,j,m4,n3,p,plusaug31,plusrootb157,r7,s3,score62,x]
      ·linarith only[Q,U,a9,d6,plusaug20,plusrootb157,q2,r7,s3]
   ·rcases c with c|c|c
    ·linarith only[B,C,F,J,M,Q,rowX63,a0,a4,a9,b7,b8,bad62,c,j,j4,n3,score62,w]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[B,C,F,J,M,Q,rowX63,a0,a4,a9,b7,b8,bad62,j,j4,n3,plusaug89,score62,w]
     ·rcases d6 with d6|d6
      ·rcases plusaug31 with plusaug31|plusaug31
       ·linarith only[B,C,F,J,M,N,Q,U,a1,a4,a9,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score62,w,x]
       ·linarith only[B,C,F,J,N,Q,U,a1,a9,b3,b7,bad62,c,d2,d6,n,n3,plusaug23,plusaug31,plusaug89,q4,s3,score62,w,x]
      ·rcases l9 with l9|l9
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases I with I|I|I
         ·linarith only[B,C,F,I,J,M,N,Q,U,a1,a4,b1,b3,b8,b9,bad62,c,d2,d6,e9,p,plusaug31,s3,x]
         ·linarith only[F,I,M,U,rowX63,a1,a3,a4,bad62,c,d2,d6,e1,e9,l9,plusaug31,s3,score61]
         ·linarith only[F,I,M,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,l9,plusaug31,s3,score61,x]
        ·linarith only[B,C,F,J,Q,U,a1,a4,a9,b3,bad62,c,d2,d6,l9,n,plusaug23,plusaug31,plusaug89,plusrootb157,q4,s3,x]
       ·linarith only[A,B,C,F,J,M,N,Q,a1,a4,a9,b8,bad62,c,d2,e9,j,l9,plusrootb157,score61,x]
    ·linarith only[B,C,F,J,M,N,U,a4,b0,b3,b4,b8,bad62,c,d2,e9,j,p,plusrootb157,r7,score62,x]
  ·rcases c with c|c|c
   ·linarith only[A,F,M,a0,a3,a4,a9,b7,bad62,c,d2,e1,e9,j,j4,n3,old62,p,plusrootb157]
   ·linarith only[F,N,Q,a1,a4,a9,b8,bad62,c,d2,e9,j,n,p,plusaug23,plusrootb157,q4,score61,w,x]
   ·rcases d6 with d6|d6
    ·linarith only[A,B,C,F,J,L,M,N,Q,U,a4,a9,b4,b7,bad62,c,d2,d6,e9,j,n3,plusrootb157,score61,x]
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·rcases I with I|I|I
      ·linarith only[A,B,C,I,J,L,M,U,a0,a4,b0,b7,bad62,c,d2,d6,e2,e9,j,n3,p,pluspolar62,plusrootb157,x]
      ·linarith only[F,I,L,U,rowX63,a0,a3,b0,b7,bad62,c,d6,j,j4,n3,p,plusaug20,plusrootb157,score62]
      ·linarith only[A,B,C,I,J,L,M,U,a0,a4,b0,b7,bad62,c,d2,d6,e2,e9,j,n3,plusaug23,pluspolar62,plusrootb157,x]
     ·rcases pluscut3 with pluscut3|pluscut3
      ·rcases I with I|I|I
       ·rcases r9 with r9|r9
        ·rcases plusaug18 with plusaug18|plusaug18
         ·linarith only[A,I,L,M,U,a0,a3,a4,a9,bad62,c,d2,d6,e9,j,p,plusaug18,pluspolar62,plusrootb157,r9,x]
         ·linarith only[A,B,C,F,I,J,L,U,a4,b4,bad62,c,d2,d6,e9,j,p,plusaug18,pluscut3,pluspolar62,plusrootb157,r9,x]
        ·linarith only[A,B,C,I,J,L,M,U,a0,a4,b4,bad62,c,d2,d6,e9,j,p,pluspolar62,plusrootb157,r9,w,x]
       ·linarith only[I,L,U,b0,d6,plusaug20,pluscut3,plusrootb157]
       ·linarith only[A,B,C,F,I,J,L,M,U,a4,b4,bad62,c,d2,d6,e9,j,pluscut3,pluspolar62,plusrootb157,score61,score62,x]
      ·linarith only[A,B,C,J,L,M,U,a0,a4,b0,bad62,c,d2,d6,e2,e9,j,p,plusaug23,pluscut3,pluspolar62,x]
 ·rcases plusrootb157 with plusrootb157|plusrootb157
  ·rcases r7 with r7|r7
   ·rcases d6 with d6|d6
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[A,F,M,Q,rowX63,a0,a4,a9,b0,b7,b8,bad62,j,j4,n3,plusaug89,r7,score62,w]
     ·rcases m4 with m4|m4
      ·rcases l9 with l9|l9
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[F,N,Q,a1,a4,a9,b3,b7,b8,bad62,c,d2,n,n3,plusaug23,plusaug89,plusparA2,q4,w,x]
         ·linarith only[F,N,Q,U,a1,a3,a4,b0,b1,b4,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug23,plusparA2,r,s3,x]
         ·linarith only[A,F,Q,U,a1,a4,a9,b0,bad62,c,c9,d2,d6,m4,n,p,plusaug23,plusaug89,plusparA2,q4,r,s3,score61,w,x]
        ·linarith only[F,N,U,a4,a9,b0,b3,bad62,c,d2,d6,l9,n,p,plusaug23,plusaug89,plusrootb157,q4,s3,score62,w,x]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[A,B,C,F,N,U,a1,a3,a4,a9,b4,b8,bad62,c,c9,j,l9,m4,n,plusrootb157,r7,score61,w,x]
        ·linarith only[A,F,M,N,U,a3,a4,a9,b4,b8,bad62,c,j,l9,plusrootb157,r7,score61,w,x]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases r9 with r9|r9
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[A,F,L,N,U,a1,a4,b1,b4,b9,bad62,c,d2,d6,n,p,plusaug23,plusaug31,pluspolar62,q4,r7,r9,s3,x]
          ·linarith only[F,N,Q,U,a1,b3,b7,bad62,c,d2,d6,n,n3,plusaug23,plusaug31,plusaug89,pluspolar62,q4,r7,r9,s3,score62,w,x]
         ·linarith only[A,F,N,Q,U,a1,a3,a4,b0,b4,b7,bad62,c,d6,e1,n3,p,pluspolar62,r7,r9,s3,score62]
        ·linarith only[B,C,F,N,U,a4,b0,b3,b4,b8,bad62,c,c8,d2,e0,m4,n,p,plusaug89,pluspolar62,plusrootb157,q4,score62,x]
       ·rcases r9 with r9|r9
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·rcases q2 with q2|q2
          ·rcases plusaug31 with plusaug31|plusaug31
           ·linarith only[A,F,L,N,U,a1,a4,a9,b1,b4,b8,b9,bad62,c,d2,d6,n,plusaug31,q2,q4,r7,r9,score61,x]
           ·linarith only[F,N,Q,U,a1,b3,b7,bad62,c,d2,d6,n,n3,plusaug23,plusaug31,plusaug89,pluspolar62,q2,q4,r9,s3,x]
          ·linarith only[F,N,Q,U,a1,a4,a9,b3,b7,b8,bad62,c,d2,d6,n,n3,p,plusaug23,q2,q4,r7,s3,w,x]
         ·linarith only[F,M,N,U,a4,b0,b3,b4,bad62,c,d2,e0,m4,n,p,plusaug89,pluspolar62,plusrootb157,q4,r9,score62,x]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[A,F,N,Q,U,a1,a3,a4,b0,b4,b7,bad62,c,d6,e1,n3,p,pluspolar62,r7,r9,s3,score62]
         ·linarith only[B,C,F,N,Q,U,a3,a4,b0,b4,bad62,c,c8,e0,m4,n,p,plusaug89,plusrootb157,r7,r9,score62]
    ·rcases m4 with m4|m4
     ·rcases plusaug89 with plusaug89|plusaug89
      ·linarith only[A,F,M,Q,rowX63,a0,a4,a9,b0,b7,b8,bad62,j,j4,n3,plusaug89,r7,score62,w]
      ·rcases l9 with l9|l9
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,c9,l9,m4,p,plusaug23,plusaug31,r,r7,w,x]
         ·linarith only[B,C,F,Q,U,rowX63,a1,a4,a9,b3,bad62,c,c8,d2,d6,l9,n,plusaug23,plusaug31,plusaug89,q4,s3]
        ·linarith only[F,Q,U,a4,a9,b0,b3,bad62,c,d2,d6,l9,n,p,plusaug89,plusrootb157,q4,s3,score62,w,x]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[A,B,C,F,N,U,a1,a3,a4,a9,b4,b8,bad62,c,c9,j,l9,m4,n,plusrootb157,r7,score61,w,x]
        ·linarith only[A,F,M,N,U,a3,a4,a9,b4,b8,bad62,c,j,l9,plusrootb157,r7,score61,w,x]
     ·rcases q2 with q2|q2
      ·rcases c with c|c|c
       ·linarith only[A,F,Q,U,rowX63,a4,a9,b7,bad62,c,d2,d6,e0,j,m4,n,n3,p,q2,q4,r7,s3,score62,w]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[A,F,L,N,U,a1,a4,b1,b4,b9,bad62,c,d2,d6,n,p,plusaug31,q2,q4,r7,s3,score62,w,x]
        ·linarith only[A,F,Q,U,rowX63,a1,a4,a9,b7,bad62,c,d2,d6,e0,j,m4,n,n3,plusaug31,q2,q4,r7,s3,score62,w]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[F,L,N,U,a4,b1,b4,b9,bad62,c,d2,d6,e9,n,p,plusaug31,plusrootb157,q2,q4,r7,score61,w,x]
        ·linarith only[B,C,F,U,a4,b4,b7,bad62,c,c8,d2,d6,e0,e9,j,m4,n,n3,p,plusaug31,plusrootb157,r7,s3,score62,x]
      ·linarith only[Q,U,a9,d6,plusaug20,plusrootb157,q2,r7,s3]
   ·rcases c with c|c|c
    ·linarith only[F,M,Q,a0,a3,b7,b8,bad62,c,d2,d4,e1,e9,j,j4,n3,old62]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[F,M,Q,a1,a3,b7,b8,bad62,c,d2,d4,e1,e9,j,j4,n3,old62,plusaug89]
     ·rcases d6 with d6|d6
      ·rcases plusaug31 with plusaug31|plusaug31
       ·linarith only[F,M,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,w,x]
       ·linarith only[F,N,Q,U,a1,b1,b3,b7,b9,bad62,c,d2,d6,n,n3,plusaug23,plusaug31,plusaug89,q4,s3,score61,w,x]
      ·rcases l9 with l9|l9
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases I with I|I|I
         ·linarith only[F,I,M,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,x]
         ·linarith only[F,I,M,U,rowX63,a1,a3,a4,bad62,c,d2,d6,e1,e9,l9,plusaug31,s3,score61]
         ·linarith only[F,I,M,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,l9,plusaug31,s3,score61,x]
        ·linarith only[B,C,F,Q,U,rowX63,a1,a4,a9,b3,bad62,c,c8,d2,d6,l9,n,plusaug23,plusaug31,plusaug89,q4,s3]
       ·linarith only[A,F,M,N,Q,a1,a4,a9,b8,bad62,c,d2,e9,j,l9,score61,w,x]
    ·linarith only[B,C,F,M,N,U,a4,b0,b4,b8,bad62,c,c8,d2,e9,j,n,p,plusrootb157,r7,score62,x]
  ·rcases c with c|c|c
   ·linarith only[B,C,F,K,M,a0,a4,b7,bad62,c,d2,e1,e9,j,j4,n,n3,old62,p,plusrootb157]
   ·linarith only[B,C,F,N,Q,a1,a4,a9,b8,bad62,c,c8,d2,e9,j,n,p,plusaug23,plusrootb157,q4,score61,x]
   ·rcases d6 with d6|d6
    ·linarith only[A,B,C,L,M,N,Q,U,a4,a9,b4,b7,bad62,c,c8,d6,e2,j,n,n3,plusaug23,plusrootb157,score61,x]
    ·linarith only[A,B,C,L,M,N,U,a4,a9,b0,b4,bad62,c,c8,d6,e2,j,n,p,plusaug23,plusrootb157,score62,x]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part45 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (A:0≤ -g)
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
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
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
 ·exact tree67NrFlat_part43 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·exact tree67NrFlat_part44 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 B J c8 r n3 C K F d2 e0 c9 e1 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug89 pluscut3 plusparA2 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part46 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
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
 (e1:0≤ d)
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
 ·exact tree67NrFlat_part40 M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C K c0 F d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact tree67NrFlat_part45 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part47 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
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
 ·linarith only[A,a9,d4,e1,e2]
 ·exact tree67NrFlat_part46 M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part48 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases n3 with n3|n3
 ·rcases plusrootb157 with plusrootb157|plusrootb157
  ·rcases l9 with l9|l9
   ·rcases plusaug31 with plusaug31|plusaug31
    ·rcases c with c|c|c
     ·linarith only[c,plusaug89]
     ·linarith only[F,M,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,c9,l9,m4,p,plusaug23,plusaug31,r,w,x]
     ·linarith only[F,L,M,N,U,a4,b1,b4,b9,bad62,c,c9,d6,l9,m4,p,plusaug23,plusaug31,plusrootb157,r,w,x]
    ·rcases e1 with e1|e1
     ·rcases c with c|c|c
      ·linarith only[c,plusaug89]
      ·linarith only[a1,b1,b8,b9,c,e1,e2,plusaug20,plusaug31,plusaug89]
      ·linarith only[U,b1,b4,b8,b9,c,e1,e2,plusaug20,plusaug89,plusrootb157]
     ·rcases r9 with r9|r9
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
        ·linarith only[plusaug23,plusone62]
        ·linarith only[N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,e1,m4,p,plusaug31,plusaug89,plusone62,r,s3]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[plusone62,plusparA2]
         ·linarith only[C,F,J,N,U,a1,a3,b0,b1,b2,b3,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug20,plusaug31,plusparA2,r,r9,s3,x]
         ·linarith only[F,Q,U,rowX63,a1,a3,a4,b0,b1,b9,bad62,c,c9,d6,e1,m4,p,plusaug23,plusaug31,plusone62,plusparA2,r,s3]
        ·linarith only[a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62]
        ·linarith only[F,N,U,a1,a4,b0,b1,b2,b3,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug23,plusaug31,plusaug89,plusone62,r,r9,s3,x]
        ·linarith only[Q,d4,plusaug20,plusone62]
        ·linarith only[a1,c,plusaug89,plusone62]
       ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
        ·linarith only[plusaug23,plusone62]
        ·linarith only[Q,rowX63,a3,a4,b0,bad62,c,d2,e1,e9,l9,p,plusaug31,plusaug89,plusone62,plusrootb157]
        ·linarith only[N,U,rowX63,a3,a4,b0,bad62,c,c9,d6,e1,m4,p,plusaug20,plusaug23,plusaug31,plusone62,plusrootb157,r,s3]
        ·linarith only[U,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w]
        ·linarith only[F,N,U,rowX63,a4,b0,bad62,c,c9,d6,e1,m4,p,plusaug23,plusaug31,plusaug89,plusone62,plusrootb157,r,s3,w]
        ·linarith only[Q,d4,plusaug20,plusone62]
        ·linarith only[b0,c,plusaug89,plusone62,plusrootb157]
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·linarith only[C,J,N,Q,U,a1,a3,b0,b1,b2,b3,b7,b9,bad62,c,d6,e1,n3,p,plusaug23,plusaug31,plusaug89,r9,s3,score62]
       ·linarith only[N,Q,U,a3,a4,b0,b4,bad62,c,l9,p,plusaug23,plusaug31,plusaug89,plusrootb157,r9,score62]
   ·rcases c with c|c|c
    ·linarith only[c,plusaug89]
    ·linarith only[A,F,M,N,Q,a1,a4,b1,b4,b8,b9,bad62,c,c9,j,l9,m4,plusrootb157,r,score61,w,x]
    ·linarith only[A,B,C,F,J,M,N,U,a4,a9,b4,b8,bad62,c,j,l9,old62,plusrootb157,w,x]
  ·rcases c with c|c|c
   ·linarith only[c,plusaug89]
   ·linarith only[F,K,L,N,Q,rowX63,a1,a3,a4,bad62,c,d6,p,plusaug20,plusaug89,plusrootb157,r,score61]
   ·rcases l9 with l9|l9
    ·rcases r9 with r9|r9
     ·rcases n9 with n9|n9
      ·rcases plusaug31 with plusaug31|plusaug31
       ·linarith only[A,B,C,F,J,L,Q,rowX63,a4,a9,b1,b9,bad62,c,c9,d0,d6,l9,m4,plusaug20,plusaug23,plusaug31,plusrootb157,r,r9]
       ·rcases j8 with j8|j8
        ·rcases plusaug18 with plusaug18|plusaug18
         ·rcases c1 with c1|c1|c1
          ·linarith only[A,K,Q,rowX63,a0,a3,a4,bad62,c,c1,d0,l9,p,plusaug18,plusaug31,plusrootb157,r,r9,x]
          ·linarith only[L,rowX63,a3,a4,a9,bad62,c,c1,c9,d6,j8,l9,m4,p,plusaug18,plusaug20,plusaug23,plusaug31,plusrootb157,r,r9]
          ·linarith only[L,rowX63,a3,a4,b1,b9,bad62,c,c1,c9,d4,d6,l9,m4,plusaug18,plusaug23,plusrootb157,r,r9,score61]
         ·linarith only[A,F,L,a3,a4,b0,b2,b3,b7,bad62,c,c9,d0,d6,l9,m4,n3,p,plusaug18,plusaug20,plusaug31,plusrootb157,r,r9]
        ·linarith only[A,B,C,J,L,rowX63,b1,b7,b9,bad62,c,d0,d6,j8,l9,n3,n9,plusaug20,plusaug23,plusaug31,r9,score61]
      ·linarith only[A,F,K,L,N,Q,rowX63,a3,b0,bad62,c,c9,d0,d6,l9,m4,n9,p,plusaug20,r,score62]
     ·linarith only[A,B,C,J,L,Q,a3,a4,b0,b3,bad62,c,c9,d0,d1,d6,l9,m4,p,plusaug23,plusrootb157,r,r9,score62]
    ·linarith only[A,B,C,F,J,L,N,Q,a4,a9,b0,bad62,c,c9,d0,d6,j,l9,m4,plusrootb157,r,score61,w,x]
 ·rcases r7 with r7|r7
  ·rcases j8 with j8|j8
   ·rcases l9 with l9|l9
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·rcases plusrootb157 with plusrootb157|plusrootb157
      ·rcases n9 with n9|n9
       ·rcases r9 with r9|r9
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[F,N,U,a1,a4,b0,b1,b9,bad62,c,c9,d6,j8,m4,p,plusaug23,plusaug42,plusaug89,pluspolar62,r,r7,r9,s3,x]
          ·linarith only[F,N,Q,U,rowX63,a1,a9,b7,b8,bad62,c,c9,d6,j8,m4,n3,p,plusaug20,plusaug23,plusaug42,pluspolar62,r,s3,w]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·linarith only[F,L,U,a1,a4,b1,b4,b9,bad62,c,c9,d6,j8,l9,m4,plusaug23,plusaug31,plusaug42,pluspolar62,r,r9,s3,score61,x]
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug23,plusone62]
            ·linarith only[N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,j8,m4,p,plusaug31,plusaug42,plusaug89,plusone62,pluspolar62,r,s3]
            ·linarith only[N,U,a1,a3,b1,b7,b9,bad62,c,c9,d6,m4,n3,n9,p,plusaug23,plusaug31,plusaug42,plusone62,r,r9,s3,x]
            ·linarith only[a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62]
            ·linarith only[F,N,U,rowX63,a1,a3,b0,b7,bad62,c,c9,d6,j8,m4,n3,n9,plusaug31,plusaug42,plusaug89,plusone62,pluspolar62,r,s3,score62]
            ·linarith only[Q,d4,plusaug20,plusone62]
            ·linarith only[a1,c,plusaug89,plusone62]
         ·rcases plusaug18 with plusaug18|plusaug18
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[Q,U,rowX63,a3,a4,b0,b4,b7,bad62,c,d2,e9,j8,l9,n3,p,plusaug18,plusaug89,plusone62,pluspolar62,plusrootb157]
           ·linarith only[N,U,a3,b1,b7,b9,bad62,c,c9,d6,j8,m4,n3,n9,p,plusaug18,plusaug23,plusone62,pluspolar62,plusrootb157,r,r9,s3,x]
           ·linarith only[U,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w]
           ·linarith only[F,N,U,a3,b7,bad62,c,c9,d6,j8,m4,n3,n9,plusaug18,plusaug89,plusone62,pluspolar62,plusrootb157,r,r9,s3,score62,x]
           ·linarith only[Q,d4,plusaug20,plusone62]
           ·linarith only[b0,c,plusaug89,plusone62,plusrootb157]
          ·linarith only[F,N,U,rowX63,a4,b1,b4,b7,b9,bad62,c,c9,d6,j8,m4,n3,p,plusaug18,plusaug23,plusaug89,pluspolar62,plusrootb157,r,s3]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[B,C,F,J,N,Q,U,a1,a4,b0,b4,b7,bad62,c,c9,d6,j8,m4,n3,p,plusaug89,pluspolar62,r,r9,s3,score62]
         ·linarith only[B,C,F,J,N,U,a3,a4,b0,b4,b7,bad62,c,l9,n3,p,plusaug23,pluspolar62,plusrootb157,r9,score62]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[F,N,Q,U,rowX63,a1,a3,b0,b1,b9,bad62,c,c9,d4,d6,j4,m4,n9,p,r,s3,score62,x]
        ·linarith only[A,F,N,Q,U,rowX63,a3,b0,b4,bad62,c,j,j4,n9,p,plusrootb157,score62,x]
      ·rcases c with c|c|c
       ·linarith only[A,F,L,Q,rowX63,b4,b7,bad62,c,d0,d1,d6,j4,j8,l9,n3,pluspolar62,plusrootb157,r7,score62,x]
       ·linarith only[B,C,F,J,L,N,Q,a1,b7,bad62,c,d2,d6,e9,j8,l9,n3,plusaug20,plusaug23,pluspolar62,plusrootb157,score61,x]
       ·linarith only[A,B,C,F,J,L,N,Q,U,b0,b4,b7,bad62,c,d6,e2,j8,l9,n3,pluspolar62,plusrootb157,score62,x]
     ·rcases plusrootb157 with plusrootb157|plusrootb157
      ·rcases r9 with r9|r9
       ·rcases plusaug18 with plusaug18|plusaug18
        ·rcases q2 with q2|q2
         ·rcases c with c|c|c
          ·linarith only[c,plusaug89]
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[N,Q,U,a1,a3,a4,a9,b0,b8,bad62,c,c9,d6,j8,m4,p,plusaug18,plusaug89,plusone62,r,r9,s3,x]
           ·linarith only[U,d6,j8,plusaug18,plusone62,pluspolar62,q2,r9,s3,x]
           ·linarith only[B,C,J,Q,rowX63,a1,a4,a9,b8,bad62,c,l9,plusaug18,plusaug20,plusaug23,plusaug89,plusone62,plusrootb157,score61]
           ·linarith only[F,U,a1,a3,a4,a9,bad62,c,d6,j8,l9,plusaug18,plusaug89,plusone62,pluspolar62,q2,r9,s3,score61,x]
           ·linarith only[Q,d4,plusaug20,plusone62]
           ·linarith only[a1,c,plusaug89,plusone62]
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug23,plusone62]
           ·linarith only[Q,rowX63,a3,a4,a9,bad62,c,d2,e9,j8,l9,p,plusaug18,plusaug89,plusone62,plusrootb157,r9,x]
           ·linarith only[U,d6,j8,plusaug18,plusone62,pluspolar62,q2,r9,s3,x]
           ·linarith only[U,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w]
           ·linarith only[F,U,a3,a4,a9,bad62,c,d6,j8,l9,plusaug18,plusaug89,plusone62,pluspolar62,plusrootb157,q2,r9,s3,score61,x]
           ·linarith only[Q,d4,plusaug20,plusone62]
           ·linarith only[b0,c,plusaug89,plusone62,plusrootb157]
         ·rcases c with c|c|c
          ·linarith only[c,plusaug89]
          ·linarith only[F,N,Q,U,a1,a4,a9,b3,b7,b8,bad62,c,c9,d6,m4,n3,p,plusaug20,plusaug23,q2,r,s3,w,x]
          ·linarith only[F,Q,a3,a4,a9,b3,b7,b8,bad62,c,c9,j,m4,n3,p,plusaug20,plusaug23,plusrootb157,q2,r,x]
        ·rcases e1 with e1|e1
         ·linarith only[a9,d4,e1,e2,j8]
         ·rcases c with c|c|c
          ·linarith only[c,plusaug89]
          ·linarith only[F,N,Q,U,rowX63,a1,a4,b3,b4,b7,bad62,c,c9,d6,e1,m4,n3,p,plusaug18,plusaug23,pluspolar62,r,r7,s3]
          ·linarith only[F,N,U,rowX63,a4,b3,b4,b7,bad62,c,c9,e1,m4,n3,p,plusaug18,plusaug23,plusaug89,pluspolar62,plusrootb157,r,r7]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[B,C,F,J,N,Q,U,a1,a4,b0,b1,b4,b9,bad62,c,c9,d6,m4,p,plusaug89,pluspolar62,r,r7,r9,s3,score62]
        ·linarith only[B,C,F,J,N,U,a3,a4,b0,b4,b7,bad62,c,l9,n3,p,plusaug23,pluspolar62,plusrootb157,r9,score62]
      ·linarith only[L,Q,a0,b0,d6,j8,plusaug20,pluspolar62,plusrootb157,r7]
    ·rcases c with c|c|c
     ·linarith only[c,plusaug89]
     ·linarith only[F,L,N,Q,U,a1,a4,a9,b4,b8,bad62,c,d2,d6,e9,j,j8,l9,r7,score61,w,x]
     ·linarith only[A,B,C,F,J,L,N,Q,a4,a9,b0,b4,b7,bad62,c,d6,j,j8,l9,n3,r7,score61,x]
   ·rcases l9 with l9|l9
    ·rcases plusrootb157 with plusrootb157|plusrootb157
     ·rcases c with c|c|c
      ·linarith only[c,plusaug89]
      ·rcases e1 with e1|e1
       ·linarith only[B,C,J,Q,rowX63,a1,a4,b1,b8,b9,bad62,c,e1,e2,j8,l9,plusaug20,plusaug23,plusaug89,plusrootb157,score62]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[B,C,J,N,Q,rowX63,a1,a4,b7,b8,bad62,c,e1,j8,n3,p,plusaug23,plusaug89,plusparA2,score62,w]
        ·linarith only[B,C,F,J,N,Q,U,a1,a4,b0,b1,b4,b7,b9,bad62,c,c9,d6,j8,m4,n3,p,plusaug23,plusparA2,r,s3,x]
        ·linarith only[B,C,F,J,Q,U,rowX63,a1,a4,b0,b1,b8,b9,bad62,c,c9,d6,e1,j8,m4,p,plusaug23,plusaug89,plusparA2,r,s3]
      ·linarith only[B,C,F,J,N,U,rowX63,a4,b0,b1,b4,b9,bad62,c,d6,j8,l9,p,plusaug23,plusaug89,plusrootb157,s3,score62]
     ·rcases c with c|c|c
      ·linarith only[F,L,M,Q,rowX63,b7,bad62,c,d1,d6,j4,l9,n3,old62,plusrootb157,score62,w]
      ·linarith only[F,K,L,N,Q,a1,a4,b1,b7,b9,bad62,c,d6,l9,n3,plusaug20,plusrootb157,r,score61,w,x]
      ·linarith only[A,B,C,F,J,L,Q,U,b0,b1,b4,b7,b9,bad62,c,c9,d6,j8,l9,m4,n3,plusaug23,plusrootb157,r,score61,x]
    ·rcases c with c|c|c
     ·linarith only[c,plusaug89]
     ·linarith only[A,B,C,F,J,L,M,N,Q,rowX63,a1,a4,b1,b4,b8,b9,bad62,c,c9,d6,j,j8,l9,m4,old62,r]
     ·linarith only[A,B,C,F,J,L,M,N,Q,rowX63,a4,b1,b4,b7,b9,bad62,c,d6,j,j8,l9,n3,score61,x]
  ·rcases c with c|c|c
   ·linarith only[c,plusaug89]
   ·linarith only[B,C,F,J,M,N,Q,U,a1,a4,b3,b4,b8,bad62,c,c9,d6,m4,plusaug23,plusaug89,r,r7,s3,x]
   ·linarith only[B,C,F,J,L,M,Q,U,a4,b0,b3,b4,b7,bad62,c,c9,d6,j,m4,n3,p,r,r7,score62,x]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part49 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusaug89 with plusaug89|plusaug89
 ·linarith only[F,M,Q,rowX63,a0,a4,b0,b1,b9,bad62,c9,d4,j,j4,m4,old62,p,plusaug89,r,score62]
 ·exact tree67NrFlat_part48 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c1 c b4 A b7 b2 B J r n3 C K F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part50 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases pluspolar62 with pluspolar62|pluspolar62
 ·rcases r9 with r9|r9
  ·rcases n9 with n9|n9
   ·rcases e1 with e1|e1
    ·linarith only[A,B,C,F,J,L,rowX63,a4,b1,b9,bad62,c,c9,d0,d2,d6,e1,e2,j,m4,n,p,plusaug20,pluspolar62,q4,r,score61]
    ·rcases n3 with n3|n3
     ·rcases I with I|I|I
      ·rcases plusaug18 with plusaug18|plusaug18
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[A,B,C,I,J,L,M,N,a4,bad62,c,c9,d6,j,m4,p,plusadv12,plusaug41,pluspolar62,plusrootb157,r,r9,x]
          ·linarith only[A,F,I,L,a3,a4,b0,bad62,c,c9,d6,j,m4,p,plusadv12,plusaug41,plusrootb157,r,r9,w,x]
          ·linarith only[A,B,C,I,J,L,M,N,a4,bad62,c,c9,d6,j,m4,plusadv12,plusaug18,plusaug41,pluspolar62,plusrootb157,r,r9,score61,x]
          ·linarith only[A,B,C,I,J,U,a4,bad62,c,c9,d1,m4,p,plusadv12,plusaug41,pluspolar62,plusrootb157,r,r7,r9,score61,w,x]
         ·rcases j8 with j8|j8
          ·linarith only[A,I,K,L,a0,a3,a4,b0,bad62,c,d0,d6,j,j8,p,plusaug18,pluspolar62,plusrootb157,r,r9,x]
          ·rcases pluslocal67 with pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67
           ·linarith only[A,B,C,I,J,L,M,N,a4,bad62,c,c9,d6,j8,m4,p,plusaug41,pluslocal67,plusparA2,plusrootb157,r,r9,w,x]
           ·linarith only[A,B,C,I,J,L,N,b7,bad62,c,c0,d0,d6,j8,n3,n9,plusaug41,pluslocal67,plusparA2,plusrootb157,r,r9,w,x]
           ·linarith only[A,B,C,I,J,L,M,b7,bad62,c,d0,d6,j,j8,n3,n9,plusaug41,pluslocal67,r9,score61,w,x]
           ·linarith only[pluslocal67,plusparA2]
           ·linarith only[A,B,C,I,J,L,M,rowX63,b0,b1,b7,b9,bad62,c,c9,d6,e1,j,j8,m4,n3,p,pluslocal67,plusrootb157,r,w]
           ·linarith only[A,B,C,I,J,L,b1,b7,bad62,c,c0,d0,d6,j,j8,n3,n9,plusaug18,plusaug41,pluslocal67,plusrootb157,r,r9,score61,x]
           ·linarith only[plusaug18,pluslocal67]
           ·linarith only[B,C,I,J,L,U,b7,bad62,c,d6,j,j8,n3,n9,plusaug18,plusaug41,pluslocal67,r7,r9,score61,x]
         ·linarith only[plusaug18,plusaug41]
        ·linarith only[A,B,C,I,J,K,L,N,a4,b1,b9,bad62,c,d0,d2,d6,n,p,plusaug18,plusparA2,pluspolar62,q,q4,r,r9,x]
        ·rcases l9 with l9|l9
         ·linarith only[A,B,C,I,J,K,L,rowX63,a3,a4,b0,bad62,c,d0,d1,d6,l9,p,plusaug18,pluspolar62,plusrootb157,r,x]
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[A,B,C,I,J,L,M,a4,bad62,c,d0,d6,j,l9,plusadv12,plusaug18,plusparA2,pluspolar62,r9,score61,x]
          ·linarith only[A,I,K,L,a3,a4,bad62,c,c9,d6,j,l9,m4,plusadv12,plusaug18,plusparA2,plusrootb157,r,r7,r9,x]
          ·linarith only[A,B,C,I,J,L,M,a4,bad62,c,d0,d6,j,l9,plusadv12,plusaug18,plusparA2,pluspolar62,r9,score61,x]
          ·linarith only[A,B,C,I,J,L,a0,a4,bad62,c,c9,d6,j,l9,m4,n,p,plusadv12,plusaug18,pluspolar62,q,r,r9,x]
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[A,B,C,I,J,L,N,U,a4,bad62,c,c9,d6,m4,n,p,plusaug18,plusaug42,pluspolar62,plusrootb157,q,r,r7,r9,x]
        ·linarith only[A,B,C,I,J,L,M,N,rowX63,a4,bad62,c,c9,d0,d6,j,m4,n,p,plusaug42,pluspolar62,q,r,r7,x]
        ·linarith only[plusaug18,plusaug42]
      ·rcases c1 with c1|c1|c1
       ·linarith only[A,I,L,rowX63,a0,a3,a4,b0,bad62,c,c1,c9,d0,d6,j,m4,p,plusrootb157,r,x]
       ·linarith only[F,I,L,U,a4,b0,b2,b7,bad62,c,c1,c9,d6,e1,j,m4,n3,p,plusaug20,pluspolar62,plusrootb157,r,r9,w]
       ·linarith only[A,F,I,L,U,a3,a4,b0,bad62,c,c1,c9,d6,j,m4,plusaug23,plusrootb157,r,r9,score61,x]
      ·linarith only[A,B,C,F,I,J,L,N,U,a4,bad62,c,c9,d6,e2,j,m4,pluspolar62,plusrootb157,r,r7,r9,score61,x]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[B,C,J,L,U,a0,b7,bad62,c,c9,d2,d6,e2,j,m4,n,n3,p,plusaug20,plusaug23,pluscross67,pluspolar62,plusrootb157,q4,r,r9,score62]
      ·rcases I with I|I|I
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[A,B,C,I,J,L,M,N,a4,b7,bad62,c,c9,d2,d6,m4,n,n3,p,plusaug42,pluscross67,pluspolar62,plusrootb157,q4,r,r7,r9]
        ·linarith only[A,B,C,I,J,L,M,N,a4,b7,bad62,c,d6,e1,e2,j,n,n3,p,plusaug42,pluscross67,pluspolar62,q,r7]
        ·linarith only[A,B,C,I,J,L,M,N,a4,b7,bad62,c,d0,d2,d6,j,n,n3,p,plusaug42,pluscross67,pluspolar62,plusrootb157,q4,r9]
       ·linarith only[A,F,I,L,U,a0,a3,b7,bad62,c,d6,e2,j,n3,n9,plusaug20,pluscross67,plusrootb157,r9,score62]
       ·linarith only[A,B,C,I,J,L,M,N,a4,b7,bad62,c,c9,d6,e2,m4,n3,plusaug23,pluscross67,pluspolar62,plusrootb157,r,r7,r9,score61]
   ·linarith only[A,B,C,F,J,L,N,bad62,c,c9,d0,d6,e2,j,m4,n9,p,plusaug20,pluspolar62,r,r9,score61,score62,x]
  ·rcases I with I|I|I
   ·rcases plusrootb158 with plusrootb158|plusrootb158
    ·rcases pluscut3 with pluscut3|pluscut3
     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
      ·linarith only[A,B,C,I,J,L,N,a4,b0,b4,bad62,c,c9,d0,d2,d6,m4,n,p,plusadv12,pluscut3,pluspolar62,plusrootb157,q4,r,r9]
      ·linarith only[L,U,b0,d6,plusadv12,plusaug20,pluscut3,plusrootb157]
      ·linarith only[B,C,I,J,L,M,N,a4,b0,b4,bad62,c,d2,d6,n,p,plusadv12,pluscut3,pluspolar62,plusrootb157,q,q4,r9,w]
      ·linarith only[A,B,C,I,J,L,U,a4,b0,bad62,c,d1,d2,d6,e9,p,plusadv12,pluscut3,pluspolar62,plusrootb157,r9,x]
     ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
      ·rcases pluslocal67 with pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·linarith only[A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,j,m4,p,plusadv12,pluslocal67,pluspolar62,plusrootb157,r,r9]
        ·linarith only[A,I,L,U,a0,a3,a4,b0,bad62,c,c9,d6,j,m4,p,plusadv12,pluslocal67,plusrootb157,r,r9]
        ·linarith only[A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,m4,plusadv12,pluslocal67,plusparA2,pluspolar62,plusrootb157,r,r7,r9,w]
        ·linarith only[A,B,C,I,J,U,a4,b0,bad62,c,c9,d1,m4,p,plusadv12,pluslocal67,plusparA2,pluspolar62,plusrootb157,r,r7,r9,w]
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·linarith only[A,B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d6,j,m4,p,plusadv12,pluslocal67,pluspolar62,plusrootb157,r,r9]
        ·linarith only[A,C,I,J,L,a3,a4,b0,b3,b7,bad62,c,c0,d0,d6,j,p,plusadv12,pluslocal67,plusrootb157,r,r9]
        ·linarith only[A,B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d2,d6,e9,j,m4,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r9]
        ·linarith only[A,B,C,I,J,L,U,a4,b0,bad62,c,c9,d2,d6,e9,j,m4,p,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r9]
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·linarith only[A,B,C,I,J,L,M,a4,b0,bad62,c,c9,d0,d6,j,m4,p,plusadv12,pluslocal67,pluspolar62,plusrootb157,r,r9]
        ·linarith only[A,C,I,J,L,a0,a3,a4,b0,b3,b7,bad62,c,c0,c9,d0,d6,j,m4,p,plusadv12,plusrootb157,r,r9]
        ·linarith only[A,B,C,I,J,L,M,a4,b0,bad62,c,d0,d6,j,plusadv12,pluslocal67,pluspolar62,r7,r9,score61,w]
        ·linarith only[A,B,C,I,J,U,a0,a4,b0,bad62,c,c9,d1,d2,e9,m4,p,plusadv12,pluspolar62,plusrootb158,r,r7,r9,score62]
       ·linarith only[pluslocal67,plusparA2]
       ·linarith only[A,B,C,I,J,L,a0,a4,b0,bad62,c,c9,d2,d6,e9,j,m4,p,pluslocal67,pluspolar62,plusrootb157,r,r9]
       ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·linarith only[A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,j,m4,p,plusadv12,plusaug40,pluspolar62,plusrootb157,r,r9]
         ·linarith only[A,I,L,U,a0,a3,a4,b0,bad62,c,c9,d6,j,m4,p,plusadv12,plusaug40,plusrootb157,r,r9]
         ·linarith only[A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,m4,plusadv12,plusaug40,plusparA2,pluspolar62,plusrootb157,r,r7,r9,w]
         ·linarith only[A,B,C,I,J,U,a4,b0,bad62,c,c9,d1,m4,p,plusadv12,plusaug40,plusparA2,pluspolar62,plusrootb157,r,r7,r9,w]
        ·linarith only[A,B,C,I,J,L,U,a4,b0,bad62,c,c9,d2,d6,e2,e9,j,m4,p,plusaug40,pluspolar62,plusrootb158,r,r7,r9]
        ·linarith only[plusaug40,pluslocal67]
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[A,B,C,I,J,L,N,U,a4,b0,bad62,c,c9,d6,m4,p,plusaug42,pluslocal67,plusparA2,pluspolar62,plusrootb157,r,r7,r9]
        ·linarith only[A,B,C,I,J,L,N,U,a4,bad62,c,d2,d6,e2,j,n,p,plusaug42,pluspolar62,plusrootb158,q4,r7,r9,score62]
        ·linarith only[plusaug42,pluslocal67]
       ·rcases j8 with j8|j8
        ·linarith only[A,B,C,I,J,L,U,a4,b0,bad62,c,c9,d2,d6,e2,e9,j,j8,m4,p,pluspolar62,plusrootb158,r,r7,r9]
        ·linarith only[A,B,C,I,J,L,N,a4,b0,bad62,c,d2,d6,e2,e9,j,j8,p,pluscut3,pluslocal67,plusrootb158,r7,r9]
      ·linarith only[A,B,C,I,J,L,M,N,a4,b0,b1,b9,bad62,c,c9,d6,e2,m4,p,pluscut3,plusparA2,pluspolar62,plusrootb158,r,r9]
      ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
       ·linarith only[A,B,C,I,J,L,M,a4,b0,bad62,c,c9,d0,d6,j,m4,p,plusadv12,plusparA2,pluspolar62,plusrootb157,r,r9]
       ·linarith only[A,C,I,J,L,a0,a3,a4,b0,b3,b7,bad62,c,c0,c9,d0,d6,j,m4,p,plusadv12,plusrootb157,r,r9]
       ·linarith only[A,B,C,I,J,L,M,a4,b0,bad62,c,d0,d6,n,plusadv12,plusparA2,pluspolar62,plusrootb158,q,r7,r9,score61,w]
       ·linarith only[A,B,C,I,J,U,a0,a4,b0,bad62,c,c9,d1,d2,e9,m4,p,plusadv12,pluspolar62,plusrootb158,r,r7,r9,score62]
    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
     ·linarith only[A,B,C,I,J,L,N,U,a4,b0,bad62,c,c9,d6,m4,n,p,plusaug41,pluspolar62,plusrootb158,q,r,r7,w,x]
     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
      ·linarith only[A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d0,d6,j,m4,p,plusadv12,pluspolar62,plusrootb158,r,r9]
      ·linarith only[A,C,I,J,L,a0,a3,a4,b0,b3,b7,bad62,c,c0,c9,d0,d6,j,m4,p,plusadv12,plusrootb158,r,r9]
      ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
       ·rcases pluslocal67 with pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67
        ·linarith only[A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,m4,plusadv12,pluslocal67,plusparA2,pluspolar62,plusrootb158,r,r7,r9,w]
        ·linarith only[A,B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d6,j,m4,n,plusadv12,pluslocal67,pluspolar62,plusrootb158,q,r,r7,x]
        ·linarith only[A,B,C,I,J,K,L,M,a4,b0,bad62,c,d0,d6,j,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r7,r9,w]
        ·linarith only[pluslocal67,plusparA2]
        ·linarith only[A,B,C,I,J,L,M,a4,b0,bad62,c,c9,d0,d6,j,m4,p,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r9]
        ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
         ·linarith only[A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,m4,plusadv12,plusaug40,plusparA2,pluspolar62,plusrootb158,r,r7,r9,w]
         ·linarith only[B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d6,e2,j,m4,p,plusadv12,plusaug40,pluspolar62,plusrootb158,r,r7,r9]
         ·linarith only[plusaug40,pluslocal67]
        ·linarith only[A,B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d6,m4,p,plusadv12,pluslocal67,plusparA2,pluspolar62,plusrootb158,r,r7,r9]
        ·linarith only[A,B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d6,j,m4,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r7,r9,x]
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,m4,n,plusadv12,plusaug42,plusparA2,pluspolar62,plusrootb158,q,r,r7,x]
        ·linarith only[plusaug41,plusaug42]
        ·linarith only[A,B,C,I,J,K,L,M,N,a4,b0,bad62,c,d0,d6,n,p,plusaug42,plusparA2,pluspolar62,q,r,r9,x]
       ·linarith only[A,B,C,I,J,K,L,M,a4,b0,bad62,c,d0,d6,n,plusadv12,plusparA2,pluspolar62,plusrootb158,q,r,r7,w,x]
      ·rcases j8 with j8|j8
       ·linarith only[A,B,C,I,J,L,a4,b0,bad62,c,c9,d0,d6,j,j8,m4,p,plusaug20,pluspolar62,plusrootb158,r,r7,x]
       ·rcases plusrootb159 with plusrootb159|plusrootb159
        ·linarith only[A,B,C,I,J,K,L,a4,bad62,c,c9,d1,d2,d6,e9,j8,m4,p,plusadv12,plusaug41,pluspolar62,plusrootb159,r,w,x]
        ·linarith only[A,B,C,I,J,K,L,a4,b0,bad62,c,d0,d6,n,p,plusadv12,plusaug20,pluspolar62,plusrootb159,q,r,r7,w,x]
     ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
      ·linarith only[A,B,C,I,J,L,N,U,a4,b0,bad62,c,c9,d6,m4,n,p,plusaug41,plusaug42,pluspolar62,plusrootb158,q,r,r7,x]
      ·linarith only[A,B,C,I,J,L,N,a4,bad62,c,c9,d0,d6,j,m4,n,p,plusaug20,plusaug41,plusaug42,pluspolar62,q,r,r7,r9]
      ·linarith only[plusaug41,plusaug42]
   ·linarith only[A,B,C,I,J,L,a3,a4,b0,b3,bad62,c,c9,d0,d6,j,m4,p,plusaug20,plusaug23,plusrootb157,r,r9,score62]
   ·linarith only[A,B,C,I,J,L,N,U,a4,b0,bad62,c,c9,d2,d6,e9,j,m4,plusaug23,pluspolar62,r,r7,r9,score61,x]
 ·rcases pluscross67 with pluscross67|pluscross67
  ·rcases I with I|I|I
   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
    ·linarith only[A,B,C,I,J,L,N,a4,b0,b4,bad62,c,d0,d6,e2,p,plusadv12,pluscross67,pluspolar62,plusrootb157,r7,score62]
    ·linarith only[B,C,I,J,L,U,a0,a4,b0,b7,bad62,c,c0,d6,e2,j,p,plusadv12,plusaug20,pluscross67,pluspolar62,plusrootb157,r]
    ·linarith only[B,C,I,J,L,M,N,a3,a4,b4,bad62,c,d2,d6,j,n,p,plusadv12,pluscross67,pluspolar62,q4,r7,w]
    ·rcases r9 with r9|r9
     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
      ·linarith only[A,F,I,U,a4,a9,b4,bad62,c,d1,d2,n,p,plusadv12,plusaug41,pluscross67,pluspolar62,q4,r7,r9]
      ·linarith only[A,L,U,a0,b4,d6,e2,plusaug41,pluscross67,pluspolar62,plusrootb157,r9,x]
      ·rcases q2 with q2|q2
       ·linarith only[A,B,C,I,J,U,a4,b4,bad62,c,d1,d2,n,p,plusadv12,plusaug41,pluscross67,pluspolar62,q2,q4,r7,r9]
       ·linarith only[F,I,L,U,a0,a4,b4,bad62,c,d2,d6,j,n,p,plusaug20,plusaug41,pluscross67,pluspolar62,q2,q4,r7]
     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
      ·linarith only[A,B,C,I,J,U,a4,b4,bad62,c,d1,n,p,plusadv12,plusaug41,pluspolar62,q,r7,r9,score61,w]
      ·linarith only[A,B,C,I,J,L,U,a4,b4,bad62,c,d2,d6,e9,j,p,plusadv12,plusaug41,pluscross67,pluspolar62,plusrootb157,r7,w]
      ·linarith only[A,B,C,I,J,U,a0,a4,b4,bad62,c,d1,d2,n,p,plusadv12,plusaug41,pluspolar62,q,q4,r7,r9]
   ·linarith only[B,C,I,J,L,U,a0,a4,b0,b7,bad62,c,c0,d6,e2,j,p,plusaug20,plusaug23,pluscross67,pluspolar62,plusrootb157,r]
   ·linarith only[A,B,C,F,I,J,L,N,U,a3,a4,b4,bad62,c,d6,j,plusaug23,pluscross67,pluspolar62,r7,score61]
  ·rcases I with I|I|I
   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
    ·linarith only[B,C,I,J,L,M,N,a4,b0,b4,bad62,c,d0,d2,d6,e2,n,p,plusadv12,pluspolar62,plusrootb157,q4,x]
    ·linarith only[A,B,C,I,J,L,U,a0,a4,b0,b7,bad62,c,c0,d6,e2,j,p,plusadv12,plusaug20,pluspolar62,plusrootb157,r,x]
    ·rcases r9 with r9|r9
     ·rcases pluscut3 with pluscut3|pluscut3
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[A,B,C,F,J,L,M,N,a3,a4,b4,bad62,c,d6,plusadv12,plusaug41,pluscross67,pluspolar62,r7,r9,score61]
       ·linarith only[A,B,C,I,J,L,M,N,a4,b4,bad62,c,d2,d6,e2,n,p,plusaug41,pluscross67,pluscut3,pluspolar62,plusrootb157,q4,r9]
       ·linarith only[A,B,C,F,I,J,L,M,N,a4,b4,bad62,c,d2,d6,n,plusadv12,plusaug41,pluscross67,pluscut3,pluspolar62,q4,r7]
      ·linarith only[A,B,C,I,J,L,M,a4,bad62,c,d0,d6,e2,j,n,p,plusadv12,pluscross67,pluscut3,pluspolar62,q]
     ·rcases pluscut3 with pluscut3|pluscut3
      ·linarith only[B,C,I,J,L,M,N,a4,b4,bad62,c,d2,d6,j,n,p,plusadv12,pluscut3,pluspolar62,q,q4,r9,w]
      ·linarith only[A,B,C,I,J,L,M,a4,bad62,c,d0,d6,j,n,p,pluscross67,pluscut3,pluspolar62,q,r7,r9]
    ·rcases r9 with r9|r9
     ·rcases plusaug18 with plusaug18|plusaug18
      ·linarith only[A,F,I,Q,a3,a4,a9,bad62,c,d1,d2,n,p,plusadv12,plusaug18,pluscross67,pluspolar62,q4,r9,score61]
      ·rcases q2 with q2|q2
       ·linarith only[A,B,C,I,J,U,a4,b4,bad62,c,d1,d2,n,p,plusadv12,plusaug18,pluscross67,pluspolar62,q2,q4,r7,r9]
       ·linarith only[I,L,U,a0,a3,a4,a9,bad62,c,d2,d6,e2,j,n,p,pluscross67,pluspolar62,q2,q4,r7,r9]
     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
      ·linarith only[A,B,C,I,J,U,a4,b4,bad62,c,d1,n,p,plusadv12,plusaug41,pluspolar62,q,r7,r9,score61,w]
      ·linarith only[A,B,C,I,J,U,a4,b4,bad62,c,d1,d2,e9,n,p,plusadv12,plusaug41,pluscross67,pluspolar62,plusrootb157,q,r7,w]
      ·linarith only[A,B,C,I,J,U,a0,a4,b4,bad62,c,d1,d2,n,p,plusadv12,plusaug41,pluspolar62,q,q4,r7,r9]
   ·linarith only[A,B,C,I,J,L,U,a0,a4,b0,b7,bad62,c,c0,d6,e2,j,p,plusaug20,plusaug23,pluspolar62,plusrootb157,r,x]
   ·linarith only[A,B,C,F,I,J,L,M,N,U,a4,b4,bad62,c,d6,plusaug23,pluscross67,pluspolar62,r7,score61,w]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
