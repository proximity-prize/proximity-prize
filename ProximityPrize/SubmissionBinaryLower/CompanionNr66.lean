import ProximityPrize.SubmissionBinaryLower.CompanionNr65
import ProximityPrize.SubmissionBinaryLower.CompanionNr64
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66nr {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (d9:0≤ -H+e)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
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
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (h1:0≤ rB)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (e1:0≤ -1-d∨0≤ d)
 (f1:0≤ -2-k+l-2*d+o∨0≤ k-l+2*d-o)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug99:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut16:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluscut26:0≤ (-2)-(-1*xr-1*uu+2*P)∨0≤ (-1*xr-1*uu+2*P)-(0))
 (pluscut28:0≤ (0)-(-1*xr+2*P+rB)∨0≤ (-1*xr+2*P+rB)-(2))
 (pluscut31:0≤ (4)-(k-2*P)∨0≤ (k-2*P)-(6))
 (plusintB:0≤ -b∨0≤ b-1)
 (plusintH:0≤ -H∨0≤ H-1)
 (plusn64:0≤ 17*k-3*l-19*s+4*a+7*d+o-4*z+60*i-8*b+8*yy+P-R+4*v)
 (plusn65:0≤ 74*k-8*l-92*s+24*a+38*d+6*o-24*z+265*i-56*b+50*yy-3*R+25*v)
 (plusp4:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ -y∨0≤ 1-o∨0≤ o-3∨0≤ 2-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z):
 0≤161*k-26*l-188*s+42*a+86*d-42*z+568*i-68*b+68*yy+18*P-6*R+34*v:=by
 by_contra! bad62
 rcases g5 with g5|g5
 ·rcases d6 with d6|d6
  ·linarith only[L,Q,a0,b1,b9,d6,g5,plusaug20]
  ·rcases A with A|A
   ·linarith only[A,L,a4,a9,d6,d9,g5,p]
   ·rcases j6 with j6|j6
    ·rcases g8 with g8|g8
     ·linarith only[A,Q,a0,b1,b8,b9,d0,g5,g8,h1,j6,p,w]
     ·rcases c with c|c|c
      ·linarith only[A,F,L,M,rowX63,a0,b1,b9,bad62,c,c9,d0,d6,g5,g8,j,j6,old62,p,plusn65,r]
      ·linarith only[A,F,N,Q,a1,a9,b8,bad62,c,d0,g5,g8,h1,j,j6,n,p,plusn65,q,score61,x]
      ·rcases e1 with e1|e1
       ·linarith only[A,F,L,a0,b1,b8,b9,bad62,c,d0,d6,e1,e2,h1,j,j4,j6,old62,plusn65]
       ·rcases a2 with a2|a2
        ·rcases c5 with c5|c5
         ·linarith only[A,L,M,N,a2,a3,a8,bad62,c,c5,c8,d0,d6,e1,g5,g8,j4,n,p,plusn64,plusn65]
         ·rcases C with C|C<;>linarith only[A,B,C,L,M,N,a2,a8,b1,b9,bad62,c,c5,c8,d0,d6,e1,g5,g8,n,p,plusn65,q]
        ·rcases c4 with c4|c4
         ·rcases I with I|I|I
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·linarith only[A,B,F,I,L,M,N,a4,bad62,c,c4,c7,d6,g5,h1,j,j6,n,p,plusaug41,q,score61,w,x]
           ·linarith only[A,L,M,d0,d6,g5,h1,j6,plusaug41,w]
           ·linarith only[A,B,F,I,L,M,N,rowX63,a4,bad62,c,c4,c7,d0,d6,e1,g5,h1,j6,n,p,plusaug41,q,score61]
          ·linarith only[I,L,U,a0,b1,b9,d6,e1,g5,p,w]
          ·linarith only[A,B,F,I,L,M,N,U,a4,bad62,c,c4,c7,d6,g5,g8,h1,j6,n,plusaug23,q,score61,w,x]
         ·rcases c5 with c5|c5
          ·rcases pluscut28 with pluscut28|pluscut28
           ·rcases b4 with b4|b4
            ·linarith only[F,M,a2,a8,b2,b4,bad62,c,c4,c5,h1,j,j4,j6,p,plusn64,plusn65]
            ·rcases C with C|C
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[L,M,W,a2,a8,b7,c4,c5,d0,d6,g5,g8,h1,plusadv12,pluscut28]
              ·linarith only[L,W,rowX63,a0,b1,b7,b9,d6,d9,g5,g8,h1,p,plusadv12,pluscut28,w]
              ·linarith only[B,C,J,L,M,N,b4,b7,bad62,c,c4,c5,d6,d9,e2,h1,j,n,p,plusadv12,plusaug23,pluscut28,plusn65,q]
              ·rcases pluscut26 with pluscut26|pluscut26
               ·rcases plusintH with plusintH|plusintH
                ·rcases m4 with m4|m4
                 ·rcases I with I|I|I
                  ·linarith only[B,I,U,a0,a8,b4,b7,bad62,c,c4,c5,d1,h1,j6,m4,n,p,plusadv12,pluscut26,plusintH,q,w]
                  ·linarith only[I,L,U,W,a0,a8,b7,c5,d6,g5,g8,pluscut26,plusintH]
                  ·linarith only[I,U,d1,plusadv12]
                 ·rcases f4 with f4|f4
                  ·linarith only[a2,c4,e0,f4]
                  ·rcases r9 with r9|r9
                   ·rcases pluscut16 with pluscut16|pluscut16
                    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                     ·linarith only[F,U,a2,a8,b2,bad62,c,c5,j,j4,p,plusaug41,pluscut16,plusn64,plusn65,r9]
                     ·linarith only[M,g5,j6,m4,plusaug41]
                     ·linarith only[F,U,a2,a8,b2,b4,b7,bad62,c,c5,d1,h1,j6,n,p,plusadv12,plusaug41,pluscut16,pluscut26,plusintH,plusn65,q,r9]
                    ·linarith only[B,a0,a8,bad62,c,c4,c5,e2,f4,h1,j,m4,n,p,plusaug20,pluscut16,plusn65,q,r9]
                   ·rcases I with I|I|I
                    ·rcases pluscut16 with pluscut16|pluscut16
                     ·linarith only[B,C,I,J,M,U,a0,b4,b7,bad62,c,c4,d1,d9,n,p,plusadv12,pluscut16,pluscut26,q,r9,w]
                     ·linarith only[B,C,I,J,M,U,a0,b4,bad62,c,c4,c5,f4,j,m4,n,p,plusadv12,pluscut16,q,r9]
                    ·linarith only[I,L,b7,d6,d9,g5,g8,m4,p,pluscut28,plusintH,r9,w]
                    ·linarith only[I,U,d1,plusadv12]
                ·linarith only[Q,W,d1,d9,plusadv12,plusintH]
               ·rcases m4 with m4|m4
                ·rcases r9 with r9|r9
                 ·rcases pluscut16 with pluscut16|pluscut16
                  ·linarith only[A,B,J,a0,a2,a4,bad62,c,c4,c7,d1,h1,j6,m4,p,plusadv12,pluscut16,pluscut26,plusn64,r9]
                  ·rcases I with I|I|I
                   ·linarith only[A,B,I,a0,a2,a4,a8,bad62,c,c4,c5,c7,d1,h1,m4,n,p,plusadv12,pluscut16,pluscut26,q,r9]
                   ·linarith only[I,L,W,rowX63,a0,b7,d1,d6,d9,g5,g8,h1,p,plusadv12,pluscut28,w]
                   ·linarith only[I,U,d1,plusadv12]
                 ·rcases plusaug84 with plusaug84|plusaug84
                  ·linarith only[W,b4,b7,d1,d9,h1,plusadv12,plusaug84,pluscut28,r9,w]
                  ·rcases I with I|I|I
                   ·rcases plusintH with plusintH|plusintH
                    ·rcases pluscut16 with pluscut16|pluscut16
                     ·linarith only[B,I,U,b4,bad62,c,c4,c5,d1,h1,m4,n,p,plusadv12,plusaug84,pluscut16,q,w]
                     ·rcases pluscut31 with pluscut31|pluscut31
                      ·linarith only[A,B,C,I,J,M,a0,b7,bad62,c,c4,d1,h1,m4,n,p,plusadv12,pluscut16,pluscut28,pluscut31,plusintH,q]
                      ·linarith only[A,B,I,J,M,U,a0,a2,a4,b4,bad62,c,c4,c7,j,n,p,plusadv12,pluscut26,pluscut31,q,w]
                    ·linarith only[Q,W,d1,d9,plusadv12,plusintH]
                   ·linarith only[I,L,M,U,d6,g5,p,plusaug84,w]
                   ·linarith only[I,U,d1,plusadv12]
                ·rcases r9 with r9|r9
                 ·linarith only[B,F,J,M,Q,U,a2,a4,bad62,c,c4,c7,e2,j4,j6,m4,p,plusadv12,pluscut26,pluscut28,plusn65,r9]
                 ·rcases I with I|I|I
                  ·linarith only[B,I,J,M,U,a0,a2,a4,b4,bad62,c,c4,c7,j,m4,n,p,plusadv12,pluscut26,pluscut28,plusn65,q,r9]
                  ·linarith only[I,L,W,b7,d1,d6,d9,g5,g8,m4,p,plusadv12,pluscut28,r9,w]
                  ·linarith only[I,U,d1,plusadv12]
             ·linarith only[A,B,C,L,M,W,a2,a8,b4,b7,bad62,c,c5,c8,d0,d6,e1,g5,g8,h1,j,j4,n,p,pluscut28,plusn65]
           ·rcases b4 with b4|b4
            ·linarith only[B,M,a2,a4,a8,b4,bad62,c,c4,c7,e1,h1,j,j4,j6,p,pluscut28,plusn64,plusn65,w]
            ·rcases C with C|C
             ·rcases r9 with r9|r9
              ·linarith only[A,B,C,J,L,M,a0,a4,bad62,c,c4,c5,c7,d0,d6,e2,j,j4,j6,p,pluscut28,plusn65,r9]
              ·rcases f1 with f1|f1
               ·rcases f4 with f4|f4
                ·linarith only[a2,c4,e0,f4]
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[A,B,C,J,L,b4,c4,d0,d6,f1,g5,g8,h1,j6,p,plusadv12]
                 ·linarith only[A,B,C,J,L,a0,c4,d0,d6,f1,g5,g8,h1,j6,p,plusadv12,w]
                 ·rcases I with I|I|I
                  ·linarith only[A,B,C,I,J,L,M,N,b4,bad62,c,c4,c5,d6,e2,j,n,p,plusadv12,plusn65,q]
                  ·linarith only[A,B,C,I,J,L,W,b7,bad62,c,c0,c4,d0,d6,f1,g5,g8,h1,j,j6,plusadv12,plusn65,r,r9,w]
                  ·linarith only[A,B,C,I,J,L,M,N,U,a4,b4,bad62,c,c4,c7,d6,e2,f4,j,n,plusaug23,pluscut28,plusn65,q]
                 ·linarith only[A,B,C,J,M,U,a0,a4,b4,bad62,c,c4,c7,d1,e2,f4,n,p,plusadv12,plusaug23,pluscut28,plusn65,q]
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[A,L,M,N,a2,a8,b2,bad62,c,c4,c5,d6,f1,g5,j,n,p,plusaug23,plusaug41,plusn65,q,w]
                ·linarith only[A,B,C,J,L,M,N,b1,b4,b9,bad62,c,c4,c5,d0,d6,g5,j4,p,plusaug41,plusn65,w]
                ·linarith only[A,L,M,N,a2,a8,b2,bad62,c,c4,c5,d0,d6,f1,g5,j,n,p,plusaug23,plusaug41,plusn65,q]
             ·linarith only[A,B,C,L,M,N,a2,a8,b1,b9,bad62,c,c5,c8,d0,d6,e1,g5,g8,j4,n,p,plusn65]
          ·rcases f1 with f1|f1
           ·rcases C with C|C
            ·rcases b4 with b4|b4
             ·linarith only[F,M,a2,a8,b2,b4,bad62,c,c4,h1,j,j4,j6,old62,p,plusn64,w]
             ·rcases pluscut26 with pluscut26|pluscut26
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[A,B,C,J,L,b4,c4,d0,d6,f1,g5,g8,h1,j6,p,plusadv12]
               ·linarith only[A,B,C,J,L,U,W,rowX63,a0,b7,d6,f1,g5,g8,h1,j6,p,plusadv12,pluscut26,w]
               ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                ·linarith only[A,B,C,J,L,M,N,b1,b4,b7,bad62,c,c5,d6,d9,e1,f3,j,j4,plusadv12,plusaug40,pluscut26,plusn65]
                ·linarith only[L,a8,a9,b7,b8,c5,d6,d9,f3,g5,g8,j,p,plusadv12,plusaug40,pluscut26]
                ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                 ·linarith only[A,B,C,J,L,M,N,b1,b4,b7,bad62,c,c5,d6,d9,e1,j,j4,plusadv12,plusaug40,plusaug41,pluscut26,plusn65]
                 ·linarith only[A,B,C,J,L,b4,c4,d0,d6,f1,g5,g8,h1,j6,p,plusaug41,w]
                 ·linarith only[A,B,C,J,L,M,N,W,b4,b7,bad62,c,c5,d6,d9,e1,h1,j4,j6,p,plusaug40,plusaug41,pluscut26,plusn65]
               ·linarith only[A,B,C,J,Q,a0,b4,b7,b8,bad62,c,c5,d1,d9,f3,h1,j4,j6,p,plusadv12,pluscut26,plusn65,w]
              ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
               ·rcases m4 with m4|m4
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[A,B,C,J,L,b4,c4,d6,f1,g5,g8,h1,j6,p,plusadv12,plusaug40]
                 ·linarith only[A,B,C,J,L,a0,c4,d6,f1,g5,g8,h1,j6,p,plusadv12,plusaug40,w]
                 ·linarith only[A,B,C,J,L,M,N,a4,b4,bad62,c,c4,c5,c7,d6,f3,h1,j4,m4,n,plusadv12,plusaug40,pluscut26,plusn65,q]
                 ·rcases r9 with r9|r9
                  ·linarith only[A,B,C,J,U,a4,bad62,c,c4,c7,d1,h1,j4,j6,m4,p,plusadv12,plusaug40,pluscut26,plusn64,plusn65,r9]
                  ·linarith only[A,B,C,J,M,U,b4,bad62,c,c4,c5,d1,f3,j4,n,p,plusadv12,plusn65,q,r9,w]
                ·linarith only[B,C,J,L,M,N,U,b4,bad62,c,c4,c5,d6,e0,e2,f3,j,j4,j6,m4,p,plusn65]
               ·linarith only[L,M,U,a9,d6,g5,p,plusaug40]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[A,B,C,J,L,b4,c4,d0,d6,f1,g5,g8,h1,j6,p,plusadv12]
                ·linarith only[A,B,C,J,L,a0,c4,d0,d6,f1,g5,g8,h1,j6,p,plusadv12,w]
                ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                 ·linarith only[A,B,C,J,L,M,N,a4,b4,bad62,c,c4,c5,c7,d6,e1,h1,j4,j6,plusadv12,plusaug40,plusaug41,pluscut26,plusn65]
                 ·linarith only[A,B,C,J,L,b4,c4,d0,d6,f1,g5,g8,h1,j6,p,plusaug41,w]
                 ·rcases pluscut16 with pluscut16|pluscut16
                  ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c4,c5,d6,e1,h1,j4,j6,plusadv12,plusaug40,plusaug41,pluscut16,plusn65]
                  ·rcases r9 with r9|r9
                   ·rcases pluscut28 with pluscut28|pluscut28
                    ·rcases plusintH with plusintH|plusintH
                     ·linarith only[A,B,C,J,L,M,N,b7,bad62,c,c4,c5,d6,e1,h1,j,n,plusadv12,plusaug40,plusaug41,pluscut16,pluscut28,plusintH,plusn65,q]
                     ·linarith only[A,B,C,J,L,M,N,bad62,c,c4,c7,d0,d6,e2,j,j4,p,pluscut16,pluscut26,plusintH,plusn65,r9]
                    ·linarith only[A,B,C,J,L,M,N,a4,bad62,c,c4,c5,c7,d0,d6,e2,j,j6,n,p,plusaug40,pluscut28,plusn65,q,r9]
                   ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c4,c5,d6,j,j4,p,plusaug40,plusaug41,pluscut16,plusn65,r9]
                ·linarith only[A,B,C,F,J,U,a3,b4,bad62,c,c4,c5,d1,h1,j4,j6,p,plusadv12,plusaug40,plusn64,plusn65]
            ·linarith only[A,B,C,L,b8,bad62,c,c5,c8,d0,d6,e1,f1,f3,g5,g8,h1,j,j4,j6,n,p,plusn65]
           ·rcases C with C|C
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[L,b1,b9,d0,d6,g5,p,plusadv12]
             ·linarith only[A,B,C,J,L,rowX63,a0,b7,bad62,c,c0,c4,d6,d9,e1,g5,g8,h1,j,j6,p,plusadv12,plusn65,r,w]
             ·rcases I with I|I|I
              ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
               ·linarith only[A,B,I,L,M,N,b1,bad62,c,c4,c5,d6,f1,f3,g5,n,plusadv12,plusaug40,plusn65,q,score61,w]
               ·linarith only[L,M,N,a9,d6,g5,p,plusadv12,plusaug40]
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[A,B,C,J,L,M,N,bad62,c,c4,c5,d6,f1,g5,h1,j6,n,old62,plusadv12,plusaug40,plusaug41,plusn65,q,w]
                ·linarith only[A,L,M,d0,d6,g5,h1,j6,plusaug41,w]
                ·rcases pluscut28 with pluscut28|pluscut28
                 ·rcases plusintH with plusintH|plusintH
                  ·linarith only[A,B,I,L,M,N,b7,bad62,c,c4,c5,d0,d6,e1,f1,g5,h1,j6,n,plusaug40,plusaug41,pluscut28,plusintH,plusn65,q]
                  ·rcases pluscut26 with pluscut26|pluscut26
                   ·linarith only[A,B,C,J,L,M,N,W,b7,bad62,c,c5,d0,d6,e1,f1,g5,h1,j4,j6,p,plusaug40,plusaug41,pluscut26,plusn65]
                   ·linarith only[A,B,I,L,M,N,a2,a8,bad62,c,c4,c7,d0,d6,f1,g5,h1,j6,n,p,plusaug41,pluscut26,plusintH,plusn65,q]
                 ·linarith only[A,B,I,L,M,N,a2,a4,a8,bad62,c,c4,c7,d0,d6,f1,g5,j,j6,n,p,plusaug41,pluscut28,plusn65,q]
              ·linarith only[I,L,b1,b9,d0,d6,g5,j,plusadv12]
              ·linarith only[A,B,C,I,J,L,M,N,U,b1,bad62,c,c4,c5,d6,f1,f3,g5,h1,j6,n,plusn65,q,w]
             ·linarith only[A,B,C,J,M,U,bad62,c,c4,c5,d1,f1,f3,g5,h1,j6,n,p,plusadv12,plusn65,q,score61,w]
            ·linarith only[A,B,C,L,M,N,a2,a8,b1,b9,bad62,c,c5,c8,d0,d6,e1,g5,g8,n,p,plusn65,q]
    ·rcases a2 with a2|a2
     ·rcases c with c|c|c
      ·linarith only[F,K,Q,rowX63,a0,a3,b1,b9,bad62,c,g5,j,j4,old62,p,plusn65,r]
      ·linarith only[F,Q,rowX63,a1,a3,a9,b1,b8,b9,bad62,c,e2,g5,j,n,p,plusaug20,plusn65,q]
      ·rcases b4 with b4|b4
       ·linarith only[F,N,Q,a2,a3,a8,b1,b4,b8,b9,bad62,c,c8,g5,j,n,p,plusaug20,plusn65,q,score61]
       ·rcases C with C|C<;>linarith only[B,C,L,N,U,rowX63,a2,a8,b1,b4,b8,b9,bad62,c,c8,d6,e0,g5,j,j6,n,p,plusn65,q,w]
     ·rcases c with c|c|c
      ·linarith only[F,K,Q,rowX63,a0,a3,b1,b9,bad62,c,g5,j,j4,old62,p,plusn65,r]
      ·linarith only[F,Q,rowX63,a1,a3,a9,b1,b8,b9,bad62,c,e2,g5,j,n,p,plusaug20,plusn65,q]
      ·rcases e1 with e1|e1
       ·linarith only[A,F,L,b1,b8,b9,bad62,c,d0,d6,e1,e2,j,j4,old62,p,plusaug20,plusn65]
       ·rcases c4 with c4|c4
        ·rcases m4 with m4|m4
         ·rcases I with I|I|I
          ·rcases C with C|C
           ·linarith only[A,B,C,I,J,L,N,rowX63,a4,b1,b9,bad62,c,c4,c7,d0,d6,e0,e1,g5,j6,n,p,q,score61,w]
           ·linarith only[A,B,C,I,L,N,rowX63,a4,b1,b8,b9,bad62,c,c4,c7,c8,d0,d6,e0,e1,g5,j6,n,p,q,w]
          ·linarith only[I,L,U,b1,b9,d6,e0,e1,g5,j6,m4,p,w]
          ·linarith only[A,B,F,I,L,N,U,a4,b1,b8,b9,bad62,c,c4,c7,d6,g5,j6,m4,n,plusaug23,q,score61,w,x]
         ·linarith only[B,F,M,N,rowX63,a4,b1,b9,bad62,c,c4,c7,e0,e1,e2,g5,m4,n,p,plusaug23,q,score61]
        ·rcases f4 with f4|f4
         ·linarith only[a2,c4,e0,f4]
         ·rcases g8 with g8|g8
          ·linarith only[Q,b1,b8,b9,e1,g5,g8,p,w]
          ·rcases c5 with c5|c5
           ·rcases C with C|C
            ·rcases b4 with b4|b4
             ·rcases r9 with r9|r9
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[L,b1,b9,d0,d6,g5,p,plusadv12]
               ·linarith only[A,B,C,J,L,U,W,b7,bad62,c,c0,c4,c5,d6,e1,f4,g5,g8,j,j6,p,plusadv12,plusn65,r,w]
               ·linarith only[B,C,F,L,N,a8,b4,b8,bad62,c,c5,d0,d6,f4,j4,j6,p,plusadv12,plusn65,r9]
               ·linarith only[B,F,Q,U,a3,a8,a9,b4,bad62,c,c4,c5,e1,f4,j6,n,p,plusadv12,plusaug20,plusn65,q]
              ·linarith only[F,N,a2,a3,a8,a9,b4,bad62,c,c4,c5,e2,f4,j4,j6,p,plusn64,r9]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[L,b1,b9,d0,d6,g5,p,plusadv12]
              ·linarith only[A,B,C,J,L,U,W,b7,bad62,c,c0,c4,c5,d6,e1,f4,g5,g8,j,j6,p,plusadv12,plusn65,r,w]
              ·linarith only[B,C,F,J,L,N,b4,bad62,c,c5,d0,d6,e2,f4,j,j4,j6,p,plusadv12,plusn65]
              ·rcases I with I|I|I
               ·linarith only[B,C,I,Q,U,b4,b8,bad62,c,c5,e1,e2,f4,j,j6,n,p,plusadv12,plusaug20,q]
               ·linarith only[A,B,C,I,J,L,U,W,b7,bad62,c,c0,c4,c5,d6,e1,f4,g5,g8,j,j6,p,plusn65,r,w]
               ·linarith only[I,U,d1,plusadv12]
            ·linarith only[A,B,C,L,N,a2,a8,b1,b9,bad62,c,c5,c8,d0,d6,e0,e1,e2,g5,g8,j4,j6,n,p,plusn65]
           ·rcases C with C|C
            ·rcases b4 with b4|b4
             ·rcases pluscut28 with pluscut28|pluscut28
              ·rcases plusaug99 with plusaug99|plusaug99
               ·rcases r9 with r9|r9
                ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                 ·linarith only[F,L,N,U,a2,a8,b1,b2,b7,bad62,c,c5,d6,d9,f3,f4,j4,j6,n,p,plusaug40,pluscut28,plusn65,q,r9]
                 ·linarith only[L,M,U,a9,d6,g5,p,plusaug40]
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·linarith only[B,C,J,L,N,U,a3,b1,b7,bad62,c,c4,c5,d6,d9,e1,h1,j4,j6,p,plusaug40,plusaug41,pluscut28,plusn65]
                  ·linarith only[a2,a8,b1,b4,b9,c4,g5,p,plusaug41,w]
                  ·linarith only[B,C,J,L,N,b4,b7,bad62,c,c4,c5,d6,d9,e1,f4,j4,j6,n,p,plusaug40,plusaug41,pluscut28,plusn65,q,r9]
                ·linarith only[B,N,a2,a3,a8,a9,b1,b4,bad62,c,c4,c5,f4,j6,p,plusaug99,plusn64,r9]
               ·linarith only[B,L,N,W,a2,a8,b1,b4,b7,b9,bad62,c,c4,c5,d6,d9,e2,h1,n,p,plusaug99,pluscut28,plusn64,plusn65,q]
              ·linarith only[B,C,N,a4,a8,b1,b4,b9,bad62,c,c4,c7,e1,e2,f4,j4,j6,p,pluscut28,plusn64,plusn65]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[L,b1,b9,d0,d6,g5,p,plusadv12]
              ·linarith only[A,B,C,J,L,U,W,rowX63,b1,b7,b9,bad62,c,c0,d6,e1,f4,g5,g8,j,j6,p,plusadv12,plusn65,r,w]
              ·linarith only[B,C,J,L,N,b1,b4,bad62,c,c5,d0,d6,e0,e1,e2,f3,f4,j6,n,p,plusadv12,plusn65,q]
              ·rcases I with I|I|I
               ·linarith only[A,B,C,I,J,Q,U,b4,b8,bad62,c,c5,e1,f3,f4,j6,n,p,plusadv12,plusaug20,q,w]
               ·linarith only[A,B,C,I,J,L,U,W,rowX63,b1,b7,b9,bad62,c,c0,d6,e1,f4,g5,g8,j,j6,p,plusn65,r,w]
               ·linarith only[I,U,d1,plusadv12]
            ·linarith only[A,B,C,L,M,N,a2,a8,b1,b9,bad62,c,c5,c8,d0,d6,e0,e2,g5,g8,j6,n,p,plusn65,q]
 ·rcases b4 with b4|b4
  ·rcases c with c|c|c
   ·linarith only[F,M,Q,rowX63,bad62,c,d4,j,j4,plusn64,plusn65,w]
   ·rcases pluscut28 with pluscut28|pluscut28
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[F,M,Q,rowX63,bad62,d4,j,j4,plusaug89,plusn64,plusn65,w]
     ·rcases d6 with d6|d6
      ·rcases c5 with c5|c5
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[F,N,Q,a1,a3,a9,b3,b7,b8,bad62,c,c5,c9,d6,d9,e2,j4,plusaug31,pluscut28,plusn65,r,s3]
        ·rcases plusintB with plusintB|plusintB
         ·rcases g8 with g8|g8
          ·linarith only[N,Q,U,W,rowX63,a1,a3,b3,b7,bad62,c,c5,c9,d6,g8,h1,plusaug31,plusaug89,pluscut28,plusintB,r,s3]
          ·linarith only[N,U,W,a1,a3,b3,b7,bad62,c,d6,d9,e2,g8,h1,n,plusaug31,plusaug89,pluscut28,plusn65,q,s3,x]
         ·linarith only[F,N,Q,U,W,a1,a9,b3,b7,bad62,c,c5,d4,d6,h1,plusaug89,pluscut28,plusintB,plusn65,s3,w]
       ·rcases g8 with g8|g8
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,Q,W,a1,b1,b7,b8,bad62,c,c5,c9,d6,d9,e2,g8,j4,plusaug31,pluscut28,plusn65,r,s3]
         ·rcases plusintH with plusintH|plusintH
          ·rcases plusintB with plusintB|plusintB
           ·linarith only[N,Q,U,rowX63,a1,a3,b7,bad62,c,c9,d6,g8,h1,plusaug31,plusaug89,pluscut28,plusintB,plusintH,r,s3,x]
           ·linarith only[F,N,Q,U,rowX63,a1,a3,b7,bad62,c,d6,h1,plusaug31,pluscut28,plusintB,plusintH,plusn65,s3,w,x]
          ·linarith only[Q,W,a1,b1,b9,c,d6,d9,g8,plusaug31,plusaug89,plusintH,s3]
        ·linarith only[N,Q,W,a1,a3,b3,b7,bad62,c,c5,d6,d9,e2,f3,g8,h1,n,plusaug89,pluscut28,plusn65,q,s3,x]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases c5 with c5|c5
        ·linarith only[F,N,Q,a1,a3,a9,b3,b7,b8,bad62,c,c5,c9,d6,d9,e2,j4,plusaug31,pluscut28,plusn65,r,s3]
        ·rcases plusintH with plusintH|plusintH
         ·linarith only[F,N,Q,a1,a3,b1,b7,b8,bad62,c,c5,c9,e2,f3,h1,plusaug31,pluscut28,plusintH,plusn65,r]
         ·linarith only[F,N,Q,W,a1,b1,b8,bad62,c,c5,d6,d9,j4,plusaug31,plusintH,plusn64,plusn65,s3]
       ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[F,M,N,Q,rowX63,a4,b1,b9,bad62,c7,d4,e0,j,j4,plusaug89,pluscut28,plusn64,plusn65]
     ·rcases d6 with d6|d6
      ·rcases e1 with e1|e1
       ·linarith only[Q,rowX63,a1,a3,b1,b8,b9,bad62,c,e1,e2,j,j4,plusaug20,plusaug89,plusn65]
       ·rcases r9 with r9|r9
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases f1 with f1|f1
          ·rcases g8 with g8|g8
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[F,N,Q,U,a1,b1,b8,b9,bad62,c,d6,e2,f1,g8,j4,plusaug41,plusn64,s3]
            ·linarith only[a4,b1,b9,c7,e0,e1,g8,plusaug31,plusaug41,pluscut28,r9]
            ·linarith only[F,N,Q,U,a1,b1,b9,bad62,c,d6,e1,f1,g8,j4,plusaug41,plusn64,plusn65,s3]
           ·linarith only[F,N,Q,U,a1,a4,b3,bad62,c,c7,d6,e0,e2,f1,g8,n,plusaug31,pluscut28,plusn64,q,s3,x]
          ·linarith only[K,M,N,Q,U,a1,a4,b1,b9,bad62,c,c7,d6,e0,e2,f1,plusaug31,pluscut28,plusn65,r,s3,x]
         ·rcases n3 with n3|n3
          ·rcases g8 with g8|g8
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[U,a1,a3,b1,b2,b3,b7,b9,c,d6,d9,g8,n3,plusaug31,plusaug41,plusaug89,s3]
            ·linarith only[N,Q,a1,a3,b1,b2,b3,b9,bad62,c,c0,d4,e0,e1,g8,n3,plusaug41,plusaug89,pluscut28,plusn65,r,r9]
            ·linarith only[Q,a3,b1,b2,b3,b7,b9,d6,d9,e1,g8,n3,plusaug31,plusaug41,s3]
           ·linarith only[N,Q,W,a1,a3,b2,b3,b7,bad62,c,d6,d9,e2,g8,n3,plusaug31,plusaug89,plusn64,s3,x]
          ·rcases plusaug99 with plusaug99|plusaug99
           ·rcases f1 with f1|f1
            ·rcases plusintH with plusintH|plusintH
             ·rcases g8 with g8|g8
              ·linarith only[N,Q,U,a1,a3,b7,bad62,c,d6,e0,e1,g8,j4,n3,plusaug31,plusaug89,pluscut28,plusintH,plusn65,s3]
              ·linarith only[N,Q,U,a1,a3,b3,b7,bad62,c,d6,e2,g8,n,n3,plusaug31,plusaug89,plusintH,plusn65,q,s3,x]
             ·linarith only[Q,W,a3,e2,f1,plusaug31,plusintH]
            ·rcases plusintH with plusintH|plusintH
             ·linarith only[N,Q,U,a1,b1,b7,b9,bad62,c,d6,e0,e1,f1,j4,n3,plusaug31,plusaug89,pluscut28,plusintH,plusn65,s3]
             ·linarith only[N,W,a1,c,d6,d9,plusaug31,plusaug89,plusaug99,plusintH,s3]
           ·linarith only[F,K,M,Q,W,a1,b1,b7,b9,bad62,c,d6,d9,e0,e2,n3,plusaug31,plusaug99,pluscut28,plusn64,r,s3]
        ·rcases f1 with f1|f1
         ·linarith only[N,Q,U,a1,a3,b0,b3,b4,bad62,c,d6,e1,e2,f1,plusaug89,plusn64,r9,s3]
         ·rcases n3 with n3|n3
          ·linarith only[M,N,Q,a1,b0,b1,b2,b3,b7,b9,bad62,c,d4,d6,d9,e2,f1,j4,n3,plusn64,plusn65,r9,s3]
          ·linarith only[M,N,Q,U,a1,b0,b7,bad62,c,d6,d9,f1,j4,n3,plusaug89,plusn64,plusn65,r9,s3]
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases c5 with c5|c5
        ·linarith only[F,M,N,Q,a1,a9,b1,b3,b8,b9,bad62,c,c5,e2,j4,plusaug31,plusn64]
        ·rcases plusaug99 with plusaug99|plusaug99
         ·rcases g8 with g8|g8
          ·rcases f1 with f1|f1
           ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
            ·linarith only[F,N,Q,U,a1,b8,bad62,c,e2,f1,j4,plusaug31,plusaug42,plusaug99,plusn64]
            ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
             ·linarith only[F,N,Q,U,a1,b8,bad62,c,e2,f1,j4,plusaug31,plusaug41,plusaug99,plusn64]
             ·linarith only[plusaug41,plusaug42]
             ·rcases e1 with e1|e1
              ·linarith only[F,N,Q,a1,a3,a4,b1,b8,b9,bad62,c,c7,e0,e1,e2,j4,plusaug31,pluscut28,plusn65]
              ·linarith only[F,N,Q,a1,b8,bad62,c,e1,f1,g8,j4,plusaug31,plusaug41,plusaug99,plusn64]
            ·linarith only[N,Q,a1,a3,b1,b8,bad62,c,c5,f1,plusaug31,plusaug42,plusaug99,plusn64]
           ·linarith only[M,N,Q,a1,b1,b8,bad62,c,c5,e2,f1,j4,plusaug31,plusaug99,plusn65]
          ·linarith only[M,N,Q,a1,a3,b8,bad62,c,c5,e2,f3,g8,plusaug31,plusaug99,plusn64]
         ·linarith only[M,N,Q,U,a1,a3,b1,b8,bad62,c,c5,d6,e2,plusaug99,plusn64,s3]
       ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
   ·rcases plusaug89 with plusaug89|plusaug89
    ·linarith only[F,Q,rowX63,b0,bad62,c,d4,g5,j,j4,p,plusaug89,plusn64,plusn65,x]
    ·rcases d6 with d6|d6
     ·rcases g8 with g8|g8
      ·rcases f4 with f4|f4
       ·linarith only[J,K,N,rowX63,a3,a9,b0,b1,b3,b9,bad62,c,e0,e2,f4,g5,g8,p,plusaug89,plusn65,r]
       ·rcases j6 with j6|j6
        ·linarith only[M,a3,a9,b0,b4,b8,bad62,c,g5,g8,h1,j,j6,plusaug89,score61,w,x]
        ·rcases r9 with r9|r9
         ·rcases plusintB with plusintB|plusintB
          ·rcases plusaug31 with plusaug31|plusaug31
           ·linarith only[F,L,M,N,Q,a8,b4,b8,bad62,c,c9,d6,f4,g5,n,p,plusaug31,plusintB,q,r,r9,x]
           ·linarith only[N,Q,rowX63,a3,a8,b4,b8,bad62,c,c9,f4,g5,j,j6,p,plusaug31,plusaug89,plusintB,r,x]
          ·linarith only[F,N,Q,U,b0,b1,b9,bad62,c,d6,g5,g8,p,plusaug20,plusintB,plusn65,r9,s3,x]
         ·linarith only[F,L,M,N,Q,a8,a9,b0,b4,bad62,c,d6,e2,f4,j4,j6,p,plusn64,r9]
      ·rcases c4 with c4|c4
       ·rcases j6 with j6|j6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[B,F,L,M,N,Q,rowX63,a4,b0,b4,bad62,c,c4,c7,c9,d6,j,j6,plusaug31,plusn65,r,score61]
         ·linarith only[L,rowX63,a0,a3,b0,b3,b4,bad62,c,c9,d6,e2,g8,h1,j,j6,plusaug31,plusaug89,plusn65,r]
        ·rcases r9 with r9|r9
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
           ·linarith only[F,K,L,N,Q,U,rowX63,bad62,c,d6,e0,g8,j4,j6,plusaug42,plusaug89,plusn65,plusparA2,r,x]
           ·linarith only[F,K,L,N,Q,U,b0,bad62,c,d6,e2,g8,p,plusaug42,plusn65,plusparA2,r,r9,x]
           ·linarith only[F,K,L,Q,U,b0,bad62,c,d6,e0,e2,g8,j6,p,plusaug42,plusn65,plusparA2,r,r9,x]
          ·linarith only[F,K,L,N,Q,rowX63,a3,b3,bad62,c,d6,e2,g8,j,n,p,plusaug42,plusn65,q,r]
          ·linarith only[L,N,Q,a3,bad62,c,d6,g5,g8,j,p,plusaug20,plusaug42,plusn64,r9,x]
         ·linarith only[B,L,N,Q,a4,b0,b4,bad62,c,c4,c7,d6,e0,e2,j,j4,j6,p,plusn64,plusn65,r9]
       ·linarith only[B,F,L,M,N,Q,b0,b3,b4,bad62,c,c4,d6,e2,g8,n,p,plusn65,q,x]
     ·rcases g8 with g8|g8
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases f4 with f4|f4
        ·linarith only[J,b1,b3,b9,e0,f4,g5,g8,plusaug31]
        ·rcases plusaug99 with plusaug99|plusaug99
         ·rcases r9 with r9|r9
          ·rcases c5 with c5|c5
           ·linarith only[F,N,Q,a3,a9,b4,b8,bad62,c,c5,e2,g5,g8,j4,plusaug31,plusn65,r9]
           ·linarith only[F,N,a3,a8,a9,b1,b4,b8,bad62,c,c5,c9,e2,f4,g5,g8,n,plusaug31,plusn65,q,r,r9]
          ·linarith only[F,M,N,a9,b0,b4,b8,bad62,c,e2,g5,g8,j4,p,plusaug99,plusn64,r9]
         ·linarith only[Q,U,b1,b8,b9,d1,d6,g8,plusaug99,s3]
       ·linarith only[U,b0,c,d6,g5,g8,plusaug20,plusaug31,plusaug89,s3]
      ·rcases j6 with j6|j6
       ·rcases a2 with a2|a2
        ·linarith only[F,M,a2,a8,b0,b4,bad62,c,c8,c9,g5,g8,h1,j,j6,n,plusaug89,plusn65,score61,w]
        ·rcases c4 with c4|c4
         ·rcases pluscut28 with pluscut28|pluscut28
          ·linarith only[B,M,rowX63,a0,a2,a4,a8,b4,bad62,c,c4,c7,g5,g8,h1,j,j4,j6,pluscut28,plusn65,x]
          ·rcases f4 with f4|f4
           ·rcases plusaug31 with plusaug31|plusaug31
            ·rcases plusintB with plusintB|plusintB
             ·rcases m4 with m4|m4
              ·rcases r9 with r9|r9
               ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                ·rcases A with A|A
                 ·linarith only[A,B,U,a0,a2,a4,a8,b4,bad62,c,c4,c7,c9,e2,h1,j,m4,plusaug31,plusaug42,plusn65,r,r9,x]
                 ·linarith only[A,B,F,J,L,U,a0,a4,bad62,c,c4,c7,d6,f4,g5,h1,j,m4,old62,plusaug31,plusaug42,r9,score61,x]
                ·linarith only[B,F,a0,a4,bad62,c,c4,c7,c9,e2,g5,j,j6,n,p,plusaug20,plusaug42,plusintB,q,r,r9,x]
                ·linarith only[B,J,Q,a0,a3,a4,bad62,c,c4,c7,f4,g5,h1,j,j6,m4,plusaug31,plusaug42,r9,score61,x]
               ·rcases C with C|C
                ·rcases A with A|A
                 ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                  ·linarith only[A,U,a0,a2,a4,a8,b0,c4,c7,h1,m4,plusaug31,plusaug42]
                  ·linarith only[A,a0,a2,a4,a8,c4,c7,h1,j6,m4,plusaug42]
                  ·linarith only[A,B,a2,a4,a8,b0,bad62,c,c4,c7,j,j4,p,plusaug20,plusaug31,plusaug42,plusn64,plusn65,x]
                 ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[A,B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d6,h1,j4,j6,m4,plusadv12,plusaug31,plusaug42,plusn65,r,r9]
                   ·linarith only[A,L,M,U,a3,b0,bad62,c,c9,d6,h1,j,j4,m4,plusadv12,plusaug31,plusn65,r,r9,x]
                   ·linarith only[A,B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d6,h1,j,j4,m4,plusadv12,plusaug42,plusn65,r,r9,x]
                   ·linarith only[A,B,C,J,U,a4,b0,bad62,c,c4,c7,c9,d1,h1,j4,m4,p,plusadv12,plusaug42,plusn64,plusn65,r,r9,x]
                  ·linarith only[A,B,C,J,L,M,N,a4,bad62,c,c4,c7,c9,d0,d6,e2,j,m4,n,p,plusaug42,plusintB,q,r,r9,x]
                  ·rcases plusp4 with plusp4|plusp4|plusp4|plusp4|plusp4|plusp4|plusp4|plusp4
                   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                    ·linarith only[B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d6,f4,h1,j6,plusadv12,plusaug31,plusaug42,plusn65,plusp4,r,r9]
                    ·linarith only[A,L,M,U,a3,b0,bad62,c,c9,d6,j,j4,m4,plusadv12,plusaug31,plusaug42,plusn65,r,r9,x]
                    ·linarith only[A,B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d6,j,j4,m4,plusadv12,plusaug42,plusn65,plusp4,r,r9,x]
                    ·linarith only[A,B,C,J,U,a4,b0,bad62,c,c4,c7,c9,d1,j4,m4,p,plusadv12,plusaug42,plusn64,plusn65,plusp4,r,r9,x]
                   ·linarith only[A,B,C,J,L,N,a4,b0,bad62,c,c4,c7,c9,d0,d6,h1,j,j4,j6,p,plusaug42,plusn65,plusp4,r,x]
                   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                    ·linarith only[B,C,J,L,M,a4,b0,bad62,c,c4,c7,d0,d6,j,j4,plusadv12,plusaug31,plusaug42,plusn64,plusn65,plusp4,r9]
                    ·linarith only[A,L,M,U,a3,b0,bad62,c,c9,d6,j,j4,m4,plusadv12,plusaug31,plusaug42,plusn65,r,r9,x]
                    ·linarith only[A,B,C,J,L,M,a4,b0,bad62,c,c4,c7,d0,d6,j,j4,old62,plusadv12,plusaug42,plusn65,plusp4,r9,x]
                    ·linarith only[A,B,C,J,L,a4,b0,bad62,c,c4,c7,c9,d0,d1,d6,j4,j6,p,plusadv12,plusaug31,plusaug42,plusn65,plusp4,r,x]
                   ·linarith only[A,B,C,J,K,L,M,N,a4,b0,bad62,c,c4,c7,d0,d6,g5,n,p,plusaug42,plusintB,plusp4,q,r,x]
                   ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                     ·linarith only[B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d6,f4,h1,j6,plusadv12,plusaug31,plusaug40,plusaug42,plusn65,r,r9]
                     ·linarith only[A,L,M,U,a3,b0,bad62,c,c9,d6,j,j4,m4,plusadv12,plusaug31,plusaug42,plusn65,r,r9,x]
                     ·linarith only[A,B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d6,j,j4,m4,plusadv12,plusaug40,plusaug42,plusn65,r,r9,x]
                     ·linarith only[A,B,C,J,U,a4,b0,bad62,c,c4,c7,c9,d1,j4,m4,p,plusadv12,plusaug40,plusaug42,plusn64,plusn65,r,r9,x]
                    ·linarith only[B,a2,a4,a8,b0,bad62,c,c4,c7,j,j4,p,plusaug20,plusaug31,plusaug40,plusaug42,plusn64,plusn65,x]
                    ·linarith only[plusaug40,plusp4]
                   ·linarith only[A,B,C,J,L,a4,b0,bad62,c,c4,c7,c9,d0,d6,g5,j,j4,j6,p,plusaug42,plusn64,plusn65,plusp4,r,r9]
                   ·rcases plusaug84 with plusaug84|plusaug84
                    ·linarith only[plusaug42,plusaug84,plusp4]
                    ·linarith only[A,B,C,J,K,L,M,N,a4,b0,bad62,c,c4,c7,d0,d6,j,j4,p,plusaug42,plusaug84,plusn65,r,x]
                   ·linarith only[A,B,C,J,L,a4,b0,bad62,c,c4,c7,c9,d0,d6,j,j4,j6,p,plusaug42,plusn64,plusn65,plusp4,r,r9,x]
                ·linarith only[B,C,M,N,a2,a8,b0,b4,bad62,c,c8,e2,f4,g5,g8,j4,j6,n,plusaug31,plusn65,r9]
              ·rcases C with C|C
               ·rcases plusaug84 with plusaug84|plusaug84
                ·linarith only[B,C,J,M,a4,b0,bad62,c,c4,c7,e2,j,j4,j6,m4,p,plusaug84,plusn64,plusn65,x]
                ·linarith only[B,C,J,K,M,N,a4,b0,bad62,c,c4,c7,e0,e2,j,j4,m4,p,plusaug84,plusn65,r,x]
               ·linarith only[B,C,M,N,a2,a4,a8,b3,b4,bad62,c,c7,c8,e2,f4,j4,j6,m4,n,plusaug31,pluscut28,plusn65,x]
             ·rcases I with I|I|I
              ·linarith only[I,plusintB]
              ·linarith only[F,I,L,U,rowX63,a3,b0,bad62,c,d6,e2,j,plusaug31,plusintB,plusn65,score61]
              ·rcases A with A|A
               ·linarith only[A,B,F,I,L,U,a2,a4,a8,b0,bad62,c,c4,c7,d6,e2,j,plusaug31,plusintB,plusn65,score61,x]
               ·linarith only[A,B,F,I,L,M,N,U,a4,b0,bad62,c,c4,c7,d6,e2,j,n,plusaug23,plusn64,plusn65,q,x]
            ·linarith only[B,L,U,rowX63,a0,a3,a4,b0,b4,bad62,c,c4,c7,c9,d6,e2,h1,j,j6,plusaug31,plusaug89,plusn65,r]
           ·linarith only[F,M,a4,a8,b4,bad62,c,c7,f4,g5,h1,j,j4,j6,old62,p,plusaug89,pluscut28,plusn64,x]
         ·linarith only[F,M,a2,a8,b2,b4,bad62,c,c4,g5,h1,j,j4,j6,p,plusn64,plusn65,x]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases e1 with e1|e1
         ·linarith only[F,K,a3,a9,b0,b4,bad62,c,e1,e2,g5,g8,j,plusaug20,plusaug31,plusn65,r,score61]
         ·rcases c4 with c4|c4
          ·rcases I with I|I|I
           ·rcases a2 with a2|a2
            ·linarith only[F,I,M,N,Q,a2,a3,a8,b0,b4,bad62,c,c8,g5,g8,n,p,plusaug31,q,x]
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
              ·linarith only[B,F,I,K,N,U,rowX63,a4,bad62,c,c4,c7,e0,e2,g5,j6,n,p,plusaug31,plusaug42,plusparA2,q,r]
              ·rcases C with C|C
               ·linarith only[B,C,I,J,K,N,a4,b0,bad62,c,c4,c7,e0,e2,g5,j6,n,p,plusparA2,q,r,x]
               ·linarith only[B,C,I,M,N,a2,a8,b0,b4,b7,bad62,c,c0,c8,d9,e2,g8,n,p,plusaug31,plusaug42,q,x]
              ·rcases C with C|C
               ·linarith only[B,C,I,J,K,U,rowX63,a4,b0,b4,bad62,c,c4,c7,e0,e2,j6,p,plusaug31,plusaug42,plusparA2,r]
               ·linarith only[B,C,I,K,M,a2,a8,b0,b4,b7,bad62,c,c0,c8,d9,e2,g8,n,p,plusaug31,plusaug42,plusparA2,x]
             ·linarith only[B,F,I,K,N,a4,bad62,c,c4,c7,e0,e2,g5,j,j6,n,p,plusaug20,plusaug42,q,r,x]
             ·rcases r9 with r9|r9
              ·linarith only[B,I,Q,a3,a4,bad62,c,c4,c7,g5,j,n,p,plusaug31,plusaug42,q,r9,score61,x]
              ·rcases C with C|C
               ·linarith only[B,C,I,J,K,N,a4,b0,bad62,c,c4,c7,e0,g5,j6,n,p,plusaug20,plusaug42,plusn65,q,r,r9]
               ·linarith only[B,C,I,M,N,a2,a8,b0,b4,bad62,c,c8,g8,n,p,plusaug42,plusn65,q,r9,x]
           ·linarith only[I,K,L,N,U,rowX63,a3,b0,b3,b4,bad62,c,d6,e0,e1,e2,j,j6,plusaug31,plusn65,r]
           ·linarith only[B,F,I,L,N,U,a4,b0,b4,bad62,c,c4,c7,d6,e0,e2,g5,j6,n,plusaug20,plusaug23,q,score61,x]
          ·rcases a2 with a2|a2
           ·linarith only[B,F,M,N,a2,a8,b0,b1,b4,b9,bad62,c,c4,c8,g8,n,p,plusaug23,plusn65,q,x]
           ·rcases f4 with f4|f4
            ·linarith only[a2,c4,e0,f4]
            ·rcases f1 with f1|f1
             ·rcases I with I|I|I
              ·rcases pluscut26 with pluscut26|pluscut26
               ·rcases c5 with c5|c5
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[F,N,Q,W,a3,a8,b3,b4,b7,bad62,c,c5,d0,f4,g8,j6,n,p,plusadv12,plusaug31,pluscut26,plusn65,q]
                 ·linarith only[B,L,N,U,rowX63,a3,a8,b3,b4,bad62,c,c4,c5,c9,d6,e2,f4,g8,j6,plusadv12,plusaug31,plusn65,r]
                 ·linarith only[F,L,N,a2,a8,b2,b4,bad62,c,c5,d0,d6,e2,f4,j4,j6,p,plusadv12,plusn64,plusn65]
                 ·linarith only[B,F,I,Q,U,W,a3,a8,a9,b4,b7,bad62,c,c4,c5,f4,g5,g8,j6,n,p,plusadv12,pluscut26,q]
                ·linarith only[B,F,L,M,N,W,a8,b4,b7,bad62,c,c4,c5,d6,d9,f3,f4,g5,g8,j4,j6,n,p,pluscut26,plusn65,q]
               ·rcases r9 with r9|r9
                ·linarith only[B,J,N,a4,b4,bad62,c,c4,c7,e2,f4,g5,g8,h1,j4,j6,n,p,pluscut26,plusn65,q,r9]
                ·rcases c5 with c5|c5
                 ·linarith only[F,N,a2,a3,a8,a9,b4,bad62,c,c4,c5,e2,f4,j4,j6,p,plusn64,r9]
                 ·linarith only[B,L,M,N,a4,a8,b4,bad62,c,c4,c5,d6,d9,e2,f3,f4,g5,g8,h1,j4,n,p,plusn65,q,r9]
              ·linarith only[B,I,L,N,U,rowX63,a3,a8,b4,bad62,c,c4,c9,d6,e2,f1,f4,g8,j6,plusaug31,plusn65,r,x]
              ·linarith only[F,I,L,M,N,U,a2,a3,a8,b2,b4,bad62,c,d6,f4,g5,g8,h1,n,plusaug23,plusn65,q,x]
             ·linarith only[B,M,N,a2,a8,b0,b4,bad62,c,c4,c9,f1,f4,g5,g8,j6,p,plusn65,r,x]
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·linarith only[L,U,b0,c,d6,plusaug31,plusaug42,plusaug89]
         ·linarith only[L,U,c,d6,plusaug20,plusaug31,plusaug42,plusaug89]
         ·linarith only[L,U,rowX63,a3,b0,bad62,c,d6,g8,j,p,plusaug20,plusaug31,plusaug42,plusn64,x]
  ·rcases m4 with m4|m4
   ·rcases j6 with j6|j6
    ·rcases c with c|c|c
     ·linarith only[F,M,Q,rowX63,b0,b8,bad62,c,d4,h1,j,j4,j6,plusn64,plusn65]
     ·linarith only[F,M,Q,rowX63,a1,b0,b8,bad62,c,d4,h1,j,j4,j6,plusn64,plusn65]
     ·rcases plusaug89 with plusaug89|plusaug89
      ·linarith only[F,Q,rowX63,b0,b8,bad62,c,d4,h1,j,j4,j6,p,plusaug89,plusn64,plusn65]
      ·rcases g8 with g8|g8
       ·linarith only[M,U,a3,b0,b4,b8,bad62,c,c9,g5,g8,h1,j,j6,plusaug89,plusn65,r,w,x]
       ·rcases d6 with d6|d6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,L,Q,U,rowX63,b0,b4,bad62,c,c9,d6,g8,j,j6,m4,plusaug31,plusn65,r,score61,x]
         ·linarith only[L,U,rowX63,a0,a3,b0,b4,bad62,c,c9,d6,e2,h1,j,j6,plusaug31,plusaug89,plusn65,r]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases c4 with c4|c4
          ·rcases C with C|C
           ·rcases A with A|A
            ·rcases pluscut28 with pluscut28|pluscut28
             ·linarith only[A,B,L,U,rowX63,a0,a4,b0,b4,bad62,c,c4,c7,d6,e2,h1,j,j4,p,plusaug31,pluscut28,plusn65,x]
             ·rcases a2 with a2|a2
              ·linarith only[A,B,C,L,M,U,a2,a4,a8,b0,b4,bad62,c,c7,c8,d6,g8,h1,j,j4,m4,n,plusaug31,pluscut28,plusn65,w]
              ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
               ·linarith only[A,U,a0,a2,a4,a8,b0,c4,c7,h1,m4,plusaug31,plusaug42]
               ·linarith only[A,a0,a2,a4,a8,c4,c7,h1,j6,m4,plusaug42]
               ·linarith only[A,B,a2,a4,a8,b0,bad62,c,c4,c7,j,j4,p,plusaug20,plusaug31,plusaug42,plusn64,plusn65,x]
            ·rcases r9 with r9|r9
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[A,B,C,J,L,U,a0,a4,bad62,c,c4,c7,c9,d6,g5,h1,j,j4,m4,plusaug31,plusaug42,plusn65,r,r9,x]
              ·linarith only[A,B,C,J,L,a4,bad62,c,c4,c7,c9,d0,d6,e2,g5,j,j6,n,p,plusaug42,plusn65,q,r,r9,score61,x]
              ·linarith only[B,C,J,a0,a4,bad62,c,c4,c7,c9,g5,h1,j,j4,j6,m4,plusaug31,plusaug42,plusn65,r,r9,x]
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[A,B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d6,h1,j4,j6,m4,plusadv12,plusaug31,plusaug42,plusn65,r,r9]
               ·linarith only[A,L,M,U,a3,b0,bad62,c,c9,d6,h1,j,j4,m4,plusadv12,plusaug31,plusn65,r,r9,x]
               ·linarith only[A,B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d6,h1,j,j4,m4,plusadv12,plusaug42,plusn65,r,r9,x]
               ·linarith only[A,B,C,J,U,a4,b0,bad62,c,c4,c7,c9,d1,h1,j4,m4,p,plusadv12,plusaug42,plusn64,plusn65,r,r9,x]
              ·linarith only[A,B,C,J,L,M,N,a4,bad62,c,c4,c7,c9,d0,d6,e2,j,m4,n,p,plusaug42,plusn65,q,r,r9,x]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d0,d6,j,j4,j6,p,plusadv12,plusaug42,plusn65,r,r9]
               ·linarith only[A,L,M,U,a3,b0,bad62,c,c9,d6,j,j4,m4,plusadv12,plusaug31,plusaug42,plusn65,r,r9,x]
               ·rcases plusp4 with plusp4|plusp4|plusp4|plusp4|plusp4|plusp4|plusp4|plusp4
                ·linarith only[A,B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d6,j,j4,m4,plusadv12,plusaug42,plusn65,plusp4,r,r9,x]
                ·linarith only[A,B,C,J,L,N,a4,b0,bad62,c,c4,c7,c9,d0,d6,j,j6,n,plusadv12,plusaug42,plusn65,plusp4,q,r,r9,x]
                ·linarith only[A,B,C,J,L,M,a4,b0,bad62,c,c4,c7,d0,d6,j,j4,old62,plusadv12,plusaug42,plusn65,plusp4,r9,x]
                ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                 ·linarith only[plusp4,plusparA2]
                 ·linarith only[A,B,C,J,K,L,M,N,a4,b0,bad62,c,c4,c7,d0,d6,g5,n,p,plusaug42,plusn65,plusparA2,q,r,x]
                 ·linarith only[A,B,C,J,L,M,a4,b0,bad62,c,c4,c7,d0,d6,g5,n,plusadv12,plusaug42,plusn65,plusp4,plusparA2,q,score61,x]
                ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                 ·linarith only[A,B,C,J,L,M,N,a4,b0,bad62,c,c4,c7,c9,d6,j,j4,m4,plusadv12,plusaug40,plusaug42,plusn65,r,r9,x]
                 ·linarith only[B,L,N,a4,b0,bad62,c,c4,c7,c9,d0,d6,h1,j,j4,m4,p,plusadv12,plusaug40,plusaug42,plusn65,r,r9,x]
                 ·linarith only[plusaug40,plusp4]
                ·linarith only[B,C,J,L,M,a4,b0,bad62,c,c4,c7,c9,d0,d6,g5,j,j4,j6,p,plusadv12,plusaug42,plusn65,plusp4,r,r9]
                ·rcases plusaug84 with plusaug84|plusaug84
                 ·linarith only[plusaug42,plusaug84,plusp4]
                 ·linarith only[A,B,C,J,K,L,M,N,a4,b0,bad62,c,c4,c7,d0,d6,j,j4,p,plusaug42,plusaug84,plusn65,r,x]
                ·linarith only[B,C,J,L,M,a4,b0,bad62,c,c4,c7,c9,d6,j,j4,j6,p,plusadv12,plusaug42,plusn65,plusp4,r,r9]
               ·linarith only[A,B,C,J,L,a4,b0,bad62,c,c4,c7,c9,d0,d1,d6,j4,j6,p,plusadv12,plusaug31,plusaug42,plusn65,r,r9,x]
           ·linarith only[B,C,L,M,N,U,b0,b4,bad62,c,c8,d6,e2,g5,g8,j,j4,n,p,plusn65,x]
          ·rcases C with C|C
           ·rcases a2 with a2|a2
            ·linarith only[B,C,L,M,N,U,a2,b0,b4,bad62,c,c8,d6,e2,g5,g8,j,j4,n,p,plusn65,x]
            ·rcases A with A|A
             ·rcases f1 with f1|f1
              ·rcases r9 with r9|r9
               ·linarith only[A,B,L,U,a0,a2,a3,a8,b4,bad62,c,c4,d6,g8,h1,j,j4,j6,m4,plusn65,r9,x]
               ·linarith only[A,B,C,J,L,U,a0,b4,bad62,c,c4,d6,f1,h1,j,j4,m4,p,plusn65,r9,w,x]
              ·linarith only[A,M,a0,a2,a8,b0,b2,bad62,c,c4,f1,j,j4,p,plusaug31,plusn65,w,x]
             ·rcases f1 with f1|f1
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[A,B,C,J,L,rowX63,b4,bad62,c,c4,c9,d0,d6,f1,g8,h1,j,j6,plusadv12,plusaug31,plusn65,r,x]
               ·linarith only[A,B,C,J,L,N,U,rowX63,a3,b4,bad62,c,c4,c9,d6,e2,f1,m4,plusadv12,plusaug31,plusn65,r,x]
               ·linarith only[B,C,J,L,N,b4,bad62,c,c4,d0,d6,e2,f1,g5,h1,j,m4,n,plusadv12,plusaug23,plusn65,q,x]
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[B,C,J,U,a0,b4,c4,d1,f1,g5,h1,m4,p,plusadv12,plusaug41]
                ·linarith only[A,B,C,J,U,b4,bad62,c,c4,d1,f1,h1,j4,j6,p,plusadv12,plusaug31,plusaug41,plusn65,w,x]
                ·rcases pluscut16 with pluscut16|pluscut16
                 ·linarith only[A,L,U,b4,d1,d6,h1,j6,m4,plusadv12,plusaug41,pluscut16]
                 ·rcases I with I|I|I
                  ·linarith only[A,B,C,I,J,L,a0,b4,bad62,c,c4,d1,d6,g5,h1,m4,n,p,plusadv12,plusaug41,pluscut16,q,x]
                  ·linarith only[I,U,d1,plusadv12,plusaug31]
                  ·linarith only[I,U,d1,plusadv12]
              ·rcases r9 with r9|r9
               ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                ·linarith only[A,B,C,J,L,a0,bad62,c,c4,d6,f1,g5,g8,h1,j,j4,m4,plusaug31,plusaug42,plusn65,r9,x]
                ·linarith only[A,B,L,M,a0,b4,bad62,c,c4,d6,e2,f1,g5,h1,j,m4,n,plusaug42,plusn65,q,r9,x]
                ·linarith only[B,C,J,a0,bad62,c,c4,f1,g5,g8,h1,j,j4,m4,plusaug31,plusaug42,plusn65,r9,x]
               ·rcases pluscut28 with pluscut28|pluscut28
                ·rcases plusintH with plusintH|plusintH
                 ·rcases plusaug84 with plusaug84|plusaug84
                  ·linarith only[A,B,C,J,L,M,N,b4,b7,bad62,c,c4,d6,d9,h1,j4,n,plusaug84,pluscut28,plusintH,plusn65,q,r9,w]
                  ·rcases pluscut16 with pluscut16|pluscut16
                   ·linarith only[B,C,J,L,N,U,b4,b7,bad62,c,c4,d6,f1,g5,h1,m4,n,plusaug84,pluscut16,pluscut28,plusintH,plusn65,q,w,x]
                   ·rcases I with I|I|I
                    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                     ·linarith only[B,C,J,L,M,b4,b7,bad62,c,c4,d6,h1,j,j4,m4,plusadv12,plusaug84,pluscut16,pluscut28,plusintH,plusn64,plusn65,w,x]
                     ·linarith only[L,M,a0,a3,b7,bad62,c,d6,d9,h1,j,j4,m4,plusadv12,plusaug31,plusaug84,pluscut16,pluscut28,plusintH,plusn65,x]
                     ·linarith only[B,C,I,J,L,M,N,b4,b7,bad62,c,c4,d6,g5,h1,j,m4,n,plusadv12,plusaug84,pluscut28,plusintH,q,r9,x]
                     ·linarith only[A,B,I,M,a0,a2,a8,b7,bad62,c,c4,f1,h1,j,n,p,plusadv12,pluscut16,pluscut28,plusintH,q,w,x]
                    ·linarith only[I,L,M,a0,a3,b7,bad62,c,d6,d9,h1,j,j4,m4,plusaug31,plusaug84,pluscut16,pluscut28,plusintH,plusn65,x]
                    ·linarith only[A,B,C,I,J,L,N,U,a4,b4,bad62,c,c4,d6,d9,g5,h1,j,m4,n,plusaug23,plusn65,q,x]
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[B,C,J,L,M,N,b0,b4,b7,bad62,c,c4,d6,d9,h1,j4,j6,m4,p,plusadv12,pluscut28,plusn65,r9,w]
                  ·linarith only[A,B,C,J,L,a3,b0,b4,bad62,c,c4,d6,d9,f1,j,j4,plusadv12,plusaug31,plusintH,plusn65,r9,x]
                  ·rcases pluscut16 with pluscut16|pluscut16
                   ·linarith only[B,C,J,L,N,b0,b4,bad62,c,c4,d6,d9,g5,n,p,plusadv12,pluscut16,plusintH,plusn65,q,r9,w,x]
                   ·rcases plusaug84 with plusaug84|plusaug84
                    ·linarith only[A,B,C,J,L,M,W,b4,b7,bad62,c,c4,d0,d6,h1,j,j4,plusadv12,plusaug84,pluscut16,pluscut28,plusn65,r9]
                    ·rcases c5 with c5|c5
                     ·linarith only[B,C,J,L,N,b4,b7,bad62,c,c4,c5,d6,d9,h1,j,m4,n,p,plusadv12,plusaug23,pluscut28,plusintH,plusn65,q]
                     ·linarith only[A,B,C,J,L,M,N,W,b4,b7,bad62,c,c4,c5,d6,d9,f3,h1,j,n,plusaug84,pluscut28,plusn65,q,w]
                  ·linarith only[Q,W,d1,d9,plusadv12,plusintH]
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[B,C,J,L,M,N,b0,b4,bad62,c,c4,d6,g8,h1,j4,j6,m4,p,plusadv12,plusn65,r9,w]
                 ·linarith only[A,B,C,J,L,M,U,a3,b0,bad62,c,c4,d6,h1,j,j4,m4,plusadv12,plusaug31,plusn65,r9,x]
                 ·rcases f4 with f4|f4
                  ·linarith only[a2,c4,e0,f4]
                  ·rcases pluscut16 with pluscut16|pluscut16
                   ·linarith only[B,C,J,L,M,N,a4,b0,b4,bad62,c,c4,c7,d6,f4,g5,n,p,plusadv12,pluscut16,pluscut28,plusn65,q,r9,w]
                   ·rcases I with I|I|I
                    ·rcases c5 with c5|c5
                     ·linarith only[A,B,C,I,J,L,M,N,b4,bad62,c,c4,c5,d6,h1,j,m4,n,p,plusadv12,plusn65,q]
                     ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                      ·linarith only[A,B,C,J,L,M,N,bad62,c,c4,c5,d6,f3,h1,j,m4,n,plusadv12,plusaug40,pluscut16,plusn65,q,r9]
                      ·linarith only[B,L,M,a2,a8,b4,bad62,c,c4,d0,d6,h1,j,j4,m4,plusadv12,plusaug31,plusaug40,pluscut16,plusn65,r9,x]
                      ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c4,c5,d0,d6,j,j4,p,plusaug40,pluscut16,plusn65,r9]
                    ·linarith only[A,B,C,I,J,L,M,b4,bad62,c,c4,d6,h1,j,j4,m4,plusadv12,plusaug31,pluscut16,plusn65,r9,x]
                    ·linarith only[A,B,C,I,J,L,M,N,U,a4,b4,bad62,c,c4,c7,d6,f4,j,m4,n,plusaug23,pluscut28,plusn65,q]
                 ·linarith only[A,B,C,J,U,a0,a4,b4,bad62,c,c4,c7,d1,f1,m4,n,p,plusadv12,plusaug23,pluscut28,plusn65,q,w,x]
           ·linarith only[B,C,L,M,N,U,b0,b4,bad62,c,c8,d6,e2,g5,g8,j,j4,n,p,plusn65,x]
         ·linarith only[L,U,rowX63,a0,a3,b0,b4,bad62,c,c9,d6,e2,h1,j,j6,plusaug31,plusaug89,plusn65,r]
    ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
     ·linarith only[U,b0,g5,j6,m4,plusaug42]
     ·linarith only[g5,j6,m4,plusaug20,plusaug42]
     ·rcases e1 with e1|e1
      ·linarith only[a0,b1,b9,e1,plusaug20,plusaug42]
      ·rcases f4 with f4|f4
       ·rcases g8 with g8|g8
        ·linarith only[J,a9,b0,d4,e1,f4,g5,g8,m4,w]
        ·rcases c with c|c|c
         ·linarith only[Q,rowX63,a3,b0,bad62,c,d4,g5,g8,j,j6,m4,p,plusaug42,score61]
         ·linarith only[J,Q,U,a1,a3,b0,b3,b4,bad62,c,c9,f4,g8,j,j6,m4,n,p,plusaug42,plusn65,q,r,x]
         ·rcases r9 with r9|r9
          ·linarith only[Q,a3,bad62,c,g5,g8,j,j6,m4,p,plusaug20,plusaug42,plusn64,r9,x]
          ·rcases d6 with d6|d6
           ·linarith only[L,N,Q,a3,b0,bad62,c,d6,g8,j,j6,m4,p,plusaug20,plusaug42,plusn64,r9]
           ·rcases a2 with a2|a2
            ·linarith only[Q,a2,a3,a8,b0,bad62,c,c8,f4,g5,g8,j,m4,n,p,plusaug20,plusaug42,plusn64,r9]
            ·rcases c4 with c4|c4
             ·rcases C with C|C
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[B,C,J,L,N,a4,b0,bad62,c,c4,c7,c9,d0,d6,g5,j4,j6,m4,p,plusadv12,plusaug42,plusn64,plusn65,r,r9]
               ·linarith only[J,L,U,a3,b0,b3,bad62,c,d6,f4,g8,j,m4,p,plusadv12,plusaug20,plusaug42,plusn64,r9]
               ·linarith only[B,C,J,K,L,N,a4,b0,bad62,c,c4,c7,d0,d6,e0,g5,j6,m4,n,plusadv12,plusaug42,plusn65,q,r,r9,x]
               ·linarith only[B,C,J,K,Q,U,a4,b0,bad62,c,c4,c7,e0,g5,j6,n,p,plusadv12,plusaug20,plusaug42,plusn65,q,r,r9,x]
              ·linarith only[B,C,N,a2,a8,b0,bad62,c,c8,e0,f4,g5,g8,j,j4,m4,n,p,plusaug42,plusn65,r9]
             ·linarith only[a2,c4,e0,f4]
       ·rcases g8 with g8|g8
        ·rcases c with c|c|c
         ·linarith only[Q,rowX63,a3,a8,b0,bad62,c,d4,e1,f4,g5,j,j4,j6,m4,n,plusaug42,plusn65,q]
         ·rcases plusintB with plusintB|plusintB
          ·linarith only[N,Q,U,rowX63,a1,a3,b0,b4,b8,bad62,c,c9,d4,g5,j,j6,m4,plusintB,r]
          ·linarith only[F,N,Q,U,rowX63,a1,a3,b4,b8,bad62,c,d4,g5,h1,m4,plusintB,plusn65,w]
         ·rcases plusintB with plusintB|plusintB
          ·linarith only[Q,U,rowX63,a3,b0,b4,b8,bad62,c,c9,d4,g5,g8,j,j6,m4,p,plusintB,r]
          ·linarith only[F,N,Q,U,rowX63,a3,b0,b4,bad62,c,g5,g8,j,p,plusintB,plusn65,x]
        ·rcases c with c|c|c
         ·linarith only[F,Q,W,a8,b0,b2,b7,bad62,c,c0,d4,e0,f4,g8,j,j6,m4,p,plusaug42,plusn64,plusn65,r,x]
         ·linarith only[N,Q,U,a1,a3,b0,b4,bad62,c,c9,g8,j,j6,m4,p,plusaug20,plusaug42,plusn65,r,x]
         ·rcases r9 with r9|r9
          ·linarith only[Q,a3,bad62,c,g5,g8,j,j6,m4,p,plusaug20,plusaug42,plusn64,r9,x]
          ·rcases C with C|C
           ·linarith only[B,C,J,N,U,a3,b0,b4,bad62,c,e0,f4,g5,j6,n,p,plusaug20,plusaug42,plusn65,q,r9,x]
           ·linarith only[B,C,N,U,a3,b0,b4,bad62,c,c8,e0,g5,g8,j4,j6,m4,n,p,plusn65,r9,w]
   ·rcases c with c|c|c
    ·linarith only[F,M,Q,rowX63,bad62,c,d4,j,j4,plusn64,plusn65,w]
    ·rcases pluscut28 with pluscut28|pluscut28
     ·rcases plusaug89 with plusaug89|plusaug89
      ·linarith only[F,M,Q,rowX63,bad62,d4,j,j4,plusaug89,plusn64,plusn65,w]
      ·rcases d6 with d6|d6
       ·rcases c5 with c5|c5
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[F,N,Q,a1,a3,a9,b3,b7,b8,bad62,c,c5,c9,d6,d9,e2,j4,plusaug31,pluscut28,plusn65,r,s3]
         ·rcases plusintB with plusintB|plusintB
          ·rcases g8 with g8|g8
           ·linarith only[N,Q,U,W,rowX63,a1,a3,b3,b7,bad62,c,c5,c9,d6,g8,h1,plusaug31,plusaug89,pluscut28,plusintB,r,s3]
           ·linarith only[N,U,W,a1,a3,b3,b7,bad62,c,d6,d9,e2,g8,h1,n,plusaug31,plusaug89,pluscut28,plusn65,q,s3,x]
          ·linarith only[F,N,Q,U,W,a1,a9,b3,b7,bad62,c,c5,d4,d6,h1,plusaug89,pluscut28,plusintB,plusn65,s3,w]
        ·rcases g8 with g8|g8
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[F,N,Q,W,a1,b1,b7,b8,bad62,c,c5,c9,d6,d9,e2,g8,j4,plusaug31,pluscut28,plusn65,r,s3]
          ·rcases plusintH with plusintH|plusintH
           ·rcases plusintB with plusintB|plusintB
            ·linarith only[N,Q,U,rowX63,a1,a3,b7,bad62,c,c9,d6,g8,h1,plusaug31,plusaug89,pluscut28,plusintB,plusintH,r,s3,x]
            ·linarith only[F,N,Q,U,rowX63,a1,a3,b7,bad62,c,d6,h1,plusaug31,pluscut28,plusintB,plusintH,plusn65,s3,w,x]
           ·linarith only[Q,W,a1,b1,b9,c,d6,d9,g8,plusaug31,plusaug89,plusintH,s3]
         ·linarith only[N,Q,W,a1,a3,b3,b7,bad62,c,c5,d6,d9,e2,f3,g8,h1,n,plusaug89,pluscut28,plusn65,q,s3,x]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases c5 with c5|c5
         ·linarith only[F,N,Q,a1,a3,a9,b3,b7,b8,bad62,c,c5,c9,d6,d9,e2,j4,plusaug31,pluscut28,plusn65,r,s3]
         ·rcases plusintH with plusintH|plusintH
          ·linarith only[F,N,Q,a1,a3,b1,b7,b8,bad62,c,c5,c9,e2,f3,h1,plusaug31,pluscut28,plusintH,plusn65,r]
          ·linarith only[F,N,Q,W,a1,b1,b8,bad62,c,c5,d6,d9,j4,plusaug31,plusintH,plusn64,plusn65,s3]
        ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
     ·rcases plusaug89 with plusaug89|plusaug89
      ·linarith only[F,M,N,Q,rowX63,a4,b1,b9,bad62,c7,d4,e0,j,j4,plusaug89,pluscut28,plusn64,plusn65]
      ·rcases d6 with d6|d6
       ·rcases e1 with e1|e1
        ·linarith only[Q,rowX63,a1,a3,b1,b8,b9,bad62,c,e1,e2,j,j4,plusaug20,plusaug89,plusn65]
        ·rcases r9 with r9|r9
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases f1 with f1|f1
           ·rcases g8 with g8|g8
            ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
             ·linarith only[F,N,Q,U,a1,b1,b8,b9,bad62,c,d6,e2,f1,g8,j4,plusaug41,plusn64,s3]
             ·linarith only[a4,b1,b9,c7,e0,e1,g8,plusaug31,plusaug41,pluscut28,r9]
             ·linarith only[F,N,Q,U,a1,b1,b9,bad62,c,d6,e1,f1,g8,j4,plusaug41,plusn64,plusn65,s3]
            ·linarith only[F,N,Q,U,a1,a4,b3,bad62,c,c7,d6,e0,e2,f1,g8,n,plusaug31,pluscut28,plusn64,q,s3,x]
           ·linarith only[K,M,N,Q,U,a1,a4,b1,b9,bad62,c,c7,d6,e0,e2,f1,plusaug31,pluscut28,plusn65,r,s3,x]
          ·rcases n3 with n3|n3
           ·rcases g8 with g8|g8
            ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
             ·linarith only[U,a1,a3,b1,b2,b3,b7,b9,c,d6,d9,g8,n3,plusaug31,plusaug41,plusaug89,s3]
             ·linarith only[N,Q,a1,a3,b1,b2,b3,b9,bad62,c,c0,d4,e0,e1,g8,n3,plusaug41,plusaug89,pluscut28,plusn65,r,r9]
             ·linarith only[Q,a3,b1,b2,b3,b7,b9,d6,d9,e1,g8,n3,plusaug31,plusaug41,s3]
            ·linarith only[N,Q,W,a1,a3,b2,b3,b7,bad62,c,d6,d9,e2,g8,n3,plusaug31,plusaug89,plusn64,s3,x]
           ·rcases g8 with g8|g8
            ·rcases f1 with f1|f1
             ·rcases plusintH with plusintH|plusintH
              ·linarith only[N,Q,U,a1,a3,b7,bad62,c,d6,e0,e1,g8,j4,n3,plusaug31,plusaug89,pluscut28,plusintH,plusn65,s3]
              ·linarith only[Q,W,a3,b1,b9,d6,d9,e1,f1,g8,plusaug31,plusintH,s3]
             ·linarith only[N,Q,a1,b1,b2,b3,b7,b9,bad62,c,c0,d6,d9,e0,e1,f1,g8,n3,plusaug31,plusaug89,pluscut28,plusn65,r,s3]
            ·rcases C with C|C
             ·linarith only[B,C,J,N,Q,U,a1,b3,b7,bad62,c,d6,d9,e2,g8,j4,n3,p,plusaug31,plusaug89,plusn65,s3,x]
             ·linarith only[B,C,N,Q,a1,b3,b7,bad62,c,c0,c8,d6,d9,e2,g8,n,n3,plusaug31,plusaug89,plusn64,plusn65,s3,x]
         ·rcases f1 with f1|f1
          ·linarith only[N,Q,U,a1,a3,b0,b4,bad62,c,d6,e2,f1,plusaug89,plusn64,r9,s3]
          ·rcases n3 with n3|n3
           ·linarith only[M,N,Q,a1,b0,b1,b2,b3,b7,b9,bad62,c,d4,d6,d9,e2,f1,j4,n3,plusn64,plusn65,r9,s3]
           ·linarith only[M,N,Q,U,a1,b0,b7,bad62,c,d6,d9,f1,j4,n3,plusaug89,plusn64,plusn65,r9,s3]
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases c5 with c5|c5
         ·linarith only[F,M,N,Q,a1,a9,b1,b3,b8,b9,bad62,c,c5,e2,j4,plusaug31,plusn64]
         ·rcases plusaug99 with plusaug99|plusaug99
          ·rcases g8 with g8|g8
           ·rcases f1 with f1|f1
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[F,N,Q,U,a1,b8,bad62,c,e2,f1,j4,plusaug31,plusaug42,plusaug99,plusn64]
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·linarith only[F,N,Q,U,a1,b8,bad62,c,e2,f1,j4,plusaug31,plusaug41,plusaug99,plusn64]
              ·linarith only[plusaug41,plusaug42]
              ·rcases e1 with e1|e1
               ·linarith only[F,N,Q,a1,a3,a4,b1,b8,b9,bad62,c,c7,e0,e1,e2,j4,plusaug31,pluscut28,plusn65]
               ·linarith only[F,N,Q,a1,b8,bad62,c,e1,f1,g8,j4,plusaug31,plusaug41,plusaug99,plusn64]
             ·linarith only[N,Q,a1,a3,b1,b8,bad62,c,c5,f1,plusaug31,plusaug42,plusaug99,plusn64]
            ·linarith only[M,N,Q,a1,b1,b8,bad62,c,c5,e2,f1,j4,plusaug31,plusaug99,plusn65]
           ·linarith only[M,N,Q,a1,a3,b8,bad62,c,c5,e2,f3,g8,plusaug31,plusaug99,plusn64]
          ·linarith only[M,N,Q,U,a1,a3,b1,b8,bad62,c,c5,d6,e2,plusaug99,plusn64,s3]
        ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[F,N,Q,rowX63,b0,bad62,c,d4,e0,j,j4,m4,p,plusaug89,plusn64,plusn65,x]
     ·rcases d6 with d6|d6
      ·rcases j6 with j6|j6
       ·linarith only[F,L,M,Q,b0,bad62,c,c9,d6,e2,h1,j,j4,j6,m4,plusaug89,plusn65,r,x]
       ·rcases g8 with g8|g8
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[N,Q,U,rowX63,a3,b4,b8,bad62,c,e0,g5,g8,j4,m4,plusaug20,plusaug89,plusn65,plusparA2]
         ·linarith only[F,K,N,Q,U,a3,b1,b4,b9,bad62,c,g5,g8,p,plusn64,plusn65,plusparA2,r,x]
         ·linarith only[F,K,U,rowX63,a3,b0,b4,bad62,c,g5,g8,p,plusaug89,plusn65,plusparA2,r,score61,x]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases r9 with r9|r9
          ·rcases c4 with c4|c4
           ·rcases C with C|C
            ·linarith only[B,C,F,J,K,L,M,N,Q,rowX63,a4,bad62,c,c4,c7,d6,e2,g8,plusaug31,plusn65,r,r9,x]
            ·linarith only[B,C,K,L,M,N,Q,rowX63,b0,bad62,c,c8,d6,e2,g8,n,p,plusaug31,plusn65,x]
           ·linarith only[B,F,L,N,Q,b0,bad62,c,c4,d6,e0,e2,g8,j6,m4,n,plusaug31,plusn65,q,r9,x]
          ·linarith only[F,L,M,N,Q,U,b0,b4,bad62,c,d6,e2,j4,plusaug31,plusn64,plusn65,r9]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[F,L,N,U,a3,b0,b2,b3,b7,bad62,c,c0,d6,d9,e2,g8,p,plusaug31,plusaug42,plusaug89,plusn65,r,x]
          ·linarith only[K,L,rowX63,a3,b3,bad62,c,d6,e2,g8,j,n,p,plusaug20,plusaug31,plusaug42,plusaug89,plusn65,q,r]
          ·linarith only[K,N,a3,b0,bad62,c,e0,g8,m4,p,plusaug31,plusaug42,plusaug89,plusn64,plusn65,r,score61,x]
      ·rcases g8 with g8|g8
       ·rcases plusaug31 with plusaug31|plusaug31
        ·linarith only[F,K,M,N,U,a3,b4,b8,bad62,c,g5,g8,p,plusaug31,plusn64,plusn65,r,x]
        ·linarith only[K,N,Q,U,rowX63,a3,b1,b9,bad62,c,d6,e0,e2,g5,g8,m4,plusaug31,plusaug89,plusn65,r,s3]
       ·rcases j6 with j6|j6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases C with C|C
          ·rcases f1 with f1|f1
           ·rcases c4 with c4|c4
            ·linarith only[B,C,J,a4,b0,bad62,c,c4,c7,e2,f1,j,j4,j6,m4,p,plusn64,plusn65,x]
            ·rcases I with I|I|I
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[B,C,F,J,L,b4,bad62,c,c4,d0,d6,e2,f1,h1,j,j6,m4,n,plusadv12,plusaug31,plusn65,q,x]
              ·linarith only[B,C,J,L,U,a3,b4,bad62,c,c4,d6,e0,e2,f1,j,j4,j6,m4,plusadv12,plusaug31,plusn65,x]
              ·linarith only[B,C,I,J,L,M,N,b4,bad62,c,c4,d6,e2,f1,g5,h1,j,j6,n,p,plusadv12,q,x]
              ·rcases pluscut26 with pluscut26|pluscut26
               ·rcases a2 with a2|a2
                ·linarith only[B,C,F,Q,U,a2,a8,b4,b8,bad62,c,c8,e2,f1,h1,j,j4,j6,m4,n,plusaug31,plusn65,q]
                ·rcases r9 with r9|r9
                 ·rcases pluscut16 with pluscut16|pluscut16
                  ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                   ·rcases c5 with c5|c5
                    ·linarith only[F,U,a2,a8,b2,bad62,c,c5,j,j4,p,plusaug42,pluscut16,plusn64,plusn65,r9]
                    ·linarith only[B,C,J,b7,b8,bad62,c,c5,d9,e2,f1,f3,g5,h1,j,j4,j6,m4,plusadv12,plusaug42,pluscut16,pluscut26,plusn65,r9]
                   ·rcases c5 with c5|c5
                    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                     ·linarith only[F,U,a2,a8,b2,bad62,c,c5,j,j4,p,plusaug41,pluscut16,plusn64,plusn65,r9]
                     ·linarith only[plusaug41,plusaug42]
                     ·linarith only[F,U,a2,a8,b2,b4,bad62,c,c5,d1,h1,j4,j6,p,plusadv12,plusaug41,pluscut16,plusn65,r9]
                    ·linarith only[B,C,F,J,b7,b8,bad62,c,c5,d1,d9,e2,f1,f3,g5,h1,j4,j6,m4,plusadv12,pluscut16,pluscut26,plusn65,r9]
                   ·linarith only[Q,a0,a3,b8,bad62,c,g5,h1,j,j6,plusaug42,plusn64,r9,x]
                  ·linarith only[B,C,I,J,Q,a0,b7,bad62,c,c4,d9,e2,f1,g5,j,n,p,plusadv12,pluscut16,pluscut26,q,r9,x]
                 ·rcases f4 with f4|f4
                  ·linarith only[a2,c4,e0,f4]
                  ·rcases pluscut16 with pluscut16|pluscut16
                   ·linarith only[B,C,I,J,U,a0,a4,b4,b7,bad62,c,c4,d1,d9,n,p,plusadv12,pluscut16,pluscut26,q,r9,w]
                   ·linarith only[B,C,I,J,M,a0,a4,b4,bad62,c,c4,d9,f4,g5,j,m4,n,p,plusadv12,pluscut16,q,r9,x]
               ·rcases r9 with r9|r9
                ·linarith only[B,C,F,J,a0,a4,bad62,c,c4,c7,e2,f1,g5,j,j4,j6,m4,p,pluscut26,plusn65,r9]
                ·rcases f4 with f4|f4
                 ·linarith only[B,I,J,U,a0,a4,b4,bad62,c,c4,c7,e0,f1,f4,g5,j,m4,n,p,plusadv12,pluscut26,plusn65,q,r9]
                 ·linarith only[B,C,I,J,M,U,a0,a4,b4,bad62,c,c4,c7,f4,j,m4,n,p,plusadv12,pluscut26,plusn65,q,r9]
             ·linarith only[B,C,I,J,L,U,a3,b4,bad62,c,c4,d6,e0,e2,f1,j,j4,j6,m4,plusaug31,plusn65,x]
             ·linarith only[B,C,I,J,L,M,U,a0,b4,bad62,c,c4,d6,e2,f1,g5,j,n,plusaug23,plusn65,q,x]
           ·rcases a2 with a2|a2
            ·linarith only[B,C,M,U,a2,b4,b8,bad62,c,c8,e2,g8,h1,j,j4,j6,m4,n,p,plusaug31,plusn65,x]
            ·rcases c4 with c4|c4
             ·rcases plusaug84 with plusaug84|plusaug84
              ·linarith only[B,C,J,M,a4,bad62,c,c4,c7,e2,f1,j,j4,j6,m4,p,plusaug84,plusn64,plusn65,x]
              ·linarith only[B,C,J,K,M,N,a4,b0,bad62,c,c4,c7,e0,e2,j,j4,m4,p,plusaug84,plusn65,r,x]
             ·rcases f4 with f4|f4
              ·linarith only[a2,c4,e0,f4]
              ·rcases r9 with r9|r9
               ·linarith only[M,a2,a8,b2,bad62,c,e2,f1,f4,g5,j,j6,m4,n,p,plusn65,q,r9,x]
               ·rcases plusaug84 with plusaug84|plusaug84
                ·linarith only[B,C,J,L,M,N,a4,b4,bad62,c,d6,d9,e2,f1,f4,j4,j6,m4,p,plusaug84,plusn65,r9,x]
                ·rcases c5 with c5|c5
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[B,C,J,L,M,N,b0,b3,b4,bad62,c,c4,d6,h1,j4,j6,p,plusadv12,plusaug84,plusn64,plusn65,x]
                  ·linarith only[B,C,J,L,M,U,a0,a3,b0,b3,bad62,c,c4,d6,j,j4,plusadv12,plusaug31,plusaug84,plusn65,x]
                  ·linarith only[B,C,J,L,M,N,b4,bad62,c,c5,d6,e2,f1,f4,j,m4,n,p,plusadv12,plusaug23,plusn65,q,x]
                  ·linarith only[B,C,J,M,Q,U,b4,bad62,c,c5,e2,f1,f4,j,m4,n,p,plusadv12,plusaug23,plusn65,q,x]
                 ·linarith only[B,C,J,L,M,N,U,b4,bad62,c,c4,c5,d6,e2,f3,f4,j4,m4,n,p,plusaug84,plusn65,q]
          ·linarith only[B,C,M,U,b4,b8,bad62,c,c8,e2,g8,h1,j,j4,j6,m4,n,p,plusaug31,plusn65,x]
         ·linarith only[L,U,a3,b0,bad62,c,d6,e2,j,j4,j6,m4,p,plusaug31,plusaug89,plusn64,plusn65,x]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases c4 with c4|c4
          ·rcases C with C|C
           ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
            ·rcases I with I|I|I
             ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
              ·linarith only[B,C,I,J,K,N,U,rowX63,a4,bad62,c,c4,c7,e0,e2,g5,j6,n,p,plusaug31,plusaug42,plusparA2,q,r]
              ·linarith only[B,C,I,J,K,M,N,a4,b0,bad62,c,c4,c7,e0,e2,g5,m4,n,p,plusparA2,q,r,x]
              ·linarith only[B,C,I,J,K,a4,b0,bad62,c,c4,c7,e0,e2,g8,j6,m4,n,p,plusaug31,plusparA2,q,r,x]
             ·linarith only[I,K,L,N,U,rowX63,a3,b0,b4,bad62,c,d6,e0,e2,j6,m4,plusaug31,plusn65,r,x]
             ·linarith only[B,C,I,J,K,L,M,N,U,rowX63,a4,b0,bad62,c,c4,c7,d6,e0,e2,j6,m4,n,plusn65,q,r,x]
            ·linarith only[B,C,J,N,a4,bad62,c,c4,c7,e0,e2,g5,j,m4,n,p,plusaug42,plusn65,q,score61,x]
            ·linarith only[B,C,J,K,M,N,a4,b0,bad62,c,c4,c7,e0,g5,j4,m4,p,plusaug31,plusaug42,plusn65,r,x]
           ·linarith only[B,C,L,M,N,U,b0,b4,bad62,c,c8,d6,e0,e2,g5,g8,j4,m4,n,p,plusn65,x]
          ·rcases C with C|C
           ·rcases I with I|I|I
            ·rcases c5 with c5|c5
             ·rcases f1 with f1|f1
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[B,C,J,L,N,U,b3,b4,bad62,c,c4,c5,d6,e2,f1,g8,j4,p,plusadv12,plusaug31,plusn65]
               ·linarith only[B,L,N,U,rowX63,a3,b4,bad62,c,c4,c5,d6,e0,e2,g8,j6,m4,n,plusadv12,plusaug31,plusn65,q]
               ·linarith only[B,C,F,J,L,N,b4,bad62,c,c4,c5,d6,e0,e2,j,j4,j6,p,plusadv12,plusn65]
               ·rcases f4 with f4|f4
                ·linarith only[B,I,J,Q,U,a9,b4,bad62,c,c4,e0,e2,f4,g5,j6,m4,n,p,plusadv12,plusn65,q,x]
                ·linarith only[B,C,I,Q,U,b4,b8,bad62,c,c5,e2,f4,j,j6,m4,n,p,plusadv12,plusaug20,q]
              ·linarith only[B,L,M,N,U,b3,b4,bad62,c,c4,c5,d6,e0,e2,f1,g8,j4,j6,p,plusaug31,plusn65]
             ·rcases f4 with f4|f4
              ·rcases a2 with a2|a2
               ·linarith only[B,I,K,M,N,rowX63,a2,a8,b0,bad62,c,c4,c8,e0,e2,f4,g5,g8,n,p,plusaug31]
               ·linarith only[a2,c4,e0,f4]
              ·linarith only[B,C,I,J,L,N,U,b4,bad62,c,c5,d6,e0,e2,f3,f4,g5,g8,j6,m4,n,p,plusn65,q]
            ·linarith only[B,I,L,N,U,rowX63,a3,b0,b4,bad62,c,c4,d6,e0,e2,g8,j6,n,plusaug31,plusn65,q,x]
            ·linarith only[B,C,F,I,J,L,M,N,U,b4,bad62,c,c4,d6,e0,e2,g5,g8,j6,n,plusn65,q,x]
           ·linarith only[B,C,L,M,N,U,b0,b4,bad62,c,c8,d6,e0,e2,g5,g8,j4,j6,n,p,plusn65,x]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[L,U,b0,c,d6,plusaug31,plusaug42,plusaug89]
          ·linarith only[L,U,c,d6,plusaug20,plusaug31,plusaug42,plusaug89]
          ·linarith only[L,N,U,a3,b0,bad62,c,d6,e0,g8,j,m4,p,plusaug31,plusaug42,plusaug89,plusn64,x]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66nr (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (pole4:e=1→i=0→a=1→h=4→m≤2):
 0≤161*k-26*l-188*s+42*a+86*d-42*(a%2)+568*i-68*b+68*yy+18*P-6*R+34*v:=by
 have old62:=row_r r pr
 simp only[grade] at old62
 have score61:=row_r61 r pr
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
 have old64:=r64nr r pr
 have old65:=r65nr r pr
 refine tree66nr (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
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
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tu;omega
 ·clear * - tw;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - r45;omega
 ·clear * - eu ex nb;omega
 ·clear * - eu ex na nb;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·clear * - score61;simp only[grade61] at score61;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r0 r29;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - old64;omega
 ·clear * - old65;omega
 ·clear * - pole4 r0 r7 r13;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
