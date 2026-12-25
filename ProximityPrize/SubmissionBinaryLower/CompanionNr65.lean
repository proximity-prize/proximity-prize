import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65nr {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0≤ i)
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
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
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
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (h1:0≤ rB)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (e1:0≤ -1-d∨0≤ d)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (j2:0≤ -k+xr+5*uu∨0≤ -2+k-xr-5*uu)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug29:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug56:0≤ -(yr)+(0)∨0≤ (yr)-(1))
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscut14:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluscut25:0≤ (-2)-(R+g)∨0≤ (R+g)-(-1))
 (pluscut4:0≤ (0)-(-yy+g-rA)∨0≤ (-yy+g-rA)-(2))
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z):
 0≤74*k-8*l-92*s+24*a+38*d+6*o-24*z+265*i-56*b+50*yy-3*R+25*v:=by
 by_contra! bad62
 rcases e9 with e9|e9
 ·rcases q4 with q4|q4
  ·rcases d6 with d6|d6
   ·rcases plusaug24 with plusaug24|plusaug24
    ·rcases e1 with e1|e1
     ·rcases A with A|A
      ·linarith only[A,a9,d4,e1,e2]
      ·rcases c with c|c|c
       ·linarith only[K,Q,a0,a3,b1,b9,bad62,c,d2,d4,e1,e2,e9,j,plusaug24,r]
       ·linarith only[Q,a0,a1,a3,b1,b8,b9,bad62,c,d2,d4,e1,e2,e9,j,plusaug24]
       ·linarith only[A,K,L,a0,a3,b1,b9,bad62,c,d0,d2,d4,d6,e1,e2,e9,j,p,plusaug24,r]
     ·rcases plusaug89 with plusaug89|plusaug89
      ·linarith only[M,Q,a3,bad62,d2,d4,e1,e9,j,plusaug24,plusaug89,q,q4,w]
      ·rcases g8 with g8|g8
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases c2 with c2|c2
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d6,e2,e9,plusaug24,plusaug31,q,q4,s3]
          ·rcases f4 with f4|f4
           ·linarith only[J,K,N,Q,a1,a3,b1,b3,b9,bad62,c,d2,e0,e1,e9,f4,p,plusaug24,plusaug31,plusaug89,r]
           ·rcases C with C|C
            ·rcases j2 with j2|j2
             ·rcases plusaug56 with plusaug56|plusaug56
              ·linarith only[B,C,J,N,Q,U,a1,b3,b7,bad62,c,c9,d6,d9,e1,f4,j2,p,plusaug24,plusaug31,plusaug56,plusaug89,r,s3]
              ·linarith only[B,C,J,N,Q,U,a1,b7,bad62,c,c0,d2,d6,d9,e1,e9,g8,p,plusaug24,plusaug31,plusaug56,plusaug89,r,s3]
             ·linarith only[M,Q,a4,b1,b9,c7,d4,f4,g8,h1,j2]
            ·rcases n3 with n3|n3
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·linarith only[C,U,a1,b1,b7,b9,c,c8,d6,d9,e9,g8,n3,plusaug31,plusaug41,plusaug89,q4,s3]
              ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
               ·linarith only[C,U,a1,b1,b7,b9,c,c8,d6,d9,e9,g8,n3,plusaug31,plusaug42,plusaug89,q4,s3]
               ·linarith only[plusaug41,plusaug42]
               ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d6,e1,e9,plusaug24,plusaug89,plusparA2,s3,w]
                ·linarith only[b1,b9,c2,plusaug20,plusaug42,plusparA2]
                ·linarith only[Q,U,a1,a3,b1,b9,bad62,c,c2,d2,d6,e9,plusaug24,plusaug31,plusaug42,plusaug89,plusparA2,s3]
              ·linarith only[C,Q,U,b1,b7,b9,c8,d6,d9,e1,e9,g8,n3,plusaug31,plusaug41,q4,s3]
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·linarith only[U,a1,b1,b7,b9,c,d6,d9,g8,n3,plusaug31,plusaug41,plusaug89,s3]
              ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
               ·linarith only[U,a1,b1,b7,b9,c,d6,d9,g8,n3,plusaug31,plusaug42,plusaug89,s3]
               ·linarith only[plusaug41,plusaug42]
               ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                ·linarith only[N,Q,a1,a3,b8,bad62,c,d2,d4,e1,e9,plusaug24,plusaug89,plusparA2,w]
                ·linarith only[N,U,W,a1,a3,b1,b7,b9,bad62,c,c2,d2,d6,e9,n3,plusaug24,plusaug31,plusaug42,plusparA2,s3]
                ·linarith only[Q,U,a1,a3,b1,b9,bad62,c,c2,d2,d6,e9,plusaug24,plusaug31,plusaug42,plusaug89,plusparA2,s3]
              ·linarith only[Q,b1,b7,b9,d6,d9,e1,g8,n3,plusaug31,plusaug41,s3]
         ·linarith only[M,Q,U,b1,b9,c2,d6,g8,s3,w]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases b4 with b4|b4
          ·linarith only[L,N,Q,a3,a9,b0,b1,b4,b9,bad62,c,d6,d7,e1,e9,g8,plusaug24,plusaug31,q,q4]
          ·linarith only[L,N,Q,U,a3,b1,b4,b9,bad62,c,d6,d7,e9,g8,j,plusaug24,plusaug31,q,q4,w]
         ·linarith only[L,N,a3,b0,bad62,c,d2,d6,e1,e9,g8,j,p,plusaug24,plusaug31,plusaug89,w]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d4,d6,d7,e2,e9,g8,plusaug24,q,q4,s3]
        ·rcases m4 with m4|m4
         ·linarith only[L,Q,a3,b0,bad62,c,c9,d2,d6,e1,e9,g8,h1,j,m4,p,plusaug24,q,q4,r]
         ·linarith only[L,N,Q,a3,b0,bad62,c,d6,d7,e0,e1,e2,e9,g8,m4,p,plusaug24,q,q4]
    ·rcases A with A|A
     ·rcases c4 with c4|c4
      ·rcases a2 with a2|a2
       ·rcases r7 with r7|r7
        ·rcases g8 with g8|g8
         ·rcases pluscut25 with pluscut25|pluscut25
          ·rcases plusaug31 with plusaug31|plusaug31
           ·linarith only[A,Q,U,a9,b1,b9,d6,g8,plusaug24,plusaug31,s3]
           ·linarith only[Q,U,b1,b3,b9,d6,g8,plusaug20,plusaug31,pluscut25,s3]
          ·rcases c with c|c|c
           ·linarith only[A,Q,a3,a9,bad62,c,d2,d4,e2,e9,g8,j,plusaug23,plusaug24]
           ·rcases e1 with e1|e1
            ·linarith only[A,a9,d4,e1,e2]
            ·rcases a5 with a5|a5|a5|a5|a5
             ·linarith only[A,N,Q,U,a1,a3,a5,a9,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3]
             ·linarith only[Q,a5,b8,d4,e1,g8,plusaug24,w]
             ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
              ·linarith only[a5,plusparA2]
              ·linarith only[A,Q,b1,b9,d4,g8,plusaug24,pluscut25,plusparA2]
              ·linarith only[A,Q,a1,a3,a5,b1,b9,bad62,c,d2,d4,e1,e9,plusaug23,plusaug24,pluscut25,plusparA2]
             ·linarith only[A,a5,e1,g8,plusaug24,pluscut25,w]
             ·linarith only[Q,a5,d4,e1,g8,plusaug24,w]
           ·rcases e1 with e1|e1
            ·linarith only[A,a9,d4,e1,e2]
            ·rcases a5 with a5|a5|a5|a5|a5
             ·linarith only[A,B,N,a2,a4,a5,a8,a9,b0,b8,bad62,c,c4,c7,c8,d2,e1,e9,g8,j,p,plusaug24,q4]
             ·linarith only[Q,a5,b8,d4,e1,g8,plusaug24,w]
             ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
              ·linarith only[a5,plusparA2]
              ·linarith only[A,Q,b1,b9,d4,g8,plusaug24,pluscut25,plusparA2]
              ·linarith only[A,B,a2,a4,a5,a8,b0,b1,b9,bad62,c,c4,c7,c8,d2,e1,e9,p,plusaug23,plusaug24,pluscut25,plusparA2,q4]
             ·linarith only[A,a5,e1,g8,plusaug24,pluscut25,w]
             ·linarith only[Q,a5,d4,e1,g8,plusaug24,w]
         ·linarith only[A,a2,a8,b0,c8,e9,g8,plusaug20,q4,r7]
        ·rcases c with c|c|c
         ·linarith only[A,K,Q,a0,a3,a9,bad62,c,d2,d4,e2,e9,j,plusaug23,plusaug24,r]
         ·rcases e1 with e1|e1
          ·linarith only[A,a9,d4,e1,e2]
          ·rcases plusaug89 with plusaug89|plusaug89
           ·linarith only[A,Q,a1,a3,a9,bad62,c,d2,d4,e1,e9,j,plusaug23,plusaug24,plusaug89]
           ·rcases g8 with g8|g8
            ·rcases plusaug29 with plusaug29|plusaug29
             ·rcases a5 with a5|a5|a5|a5|a5
              ·linarith only[A,N,Q,U,a1,a3,a5,a9,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3]
              ·linarith only[A,Q,a1,a5,a9,b8,c,g8,plusaug20,plusaug89]
              ·rcases n3 with n3|n3
               ·rcases pluscut25 with pluscut25|pluscut25
                ·linarith only[Q,U,W,a3,b1,b2,b3,b7,b9,d6,g8,n3,plusaug29,pluscut25,s3]
                ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                 ·linarith only[a5,plusparA2]
                 ·linarith only[A,Q,b1,b9,d4,g8,plusaug24,pluscut25,plusparA2]
                 ·linarith only[A,Q,a1,a3,a5,b1,b9,bad62,c,d2,d4,e1,e9,plusaug23,plusaug24,pluscut25,plusparA2]
               ·linarith only[U,W,a5,b1,b7,b9,d6,g8,n3,plusaug24,plusaug29,s3]
              ·linarith only[A,U,a5,a9,b1,b9,d6,g8,plusaug24,plusaug29,s3]
              ·linarith only[a1,a5,c,plusaug89]
             ·linarith only[A,N,Q,U,a1,a3,a9,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3]
            ·rcases C with C|C
             ·linarith only[A,B,C,N,Q,U,a1,a2,b8,bad62,c,c8,d4,d6,e2,e9,g8,plusaug23,plusaug24,q,q4,s3]
             ·linarith only[A,B,C,N,Q,U,a1,b8,bad62,c,c8,d4,d6,e2,e9,g8,plusaug23,plusaug24,q,q4,s3]
         ·linarith only[A,N,Q,a2,a3,a8,b8,bad62,c,c8,d7,e2,e9,j,p,plusaug23,plusaug24,q,q4,r7]
       ·rcases r7 with r7|r7
        ·rcases c with c|c|c
         ·linarith only[A,K,Q,a0,a3,a9,bad62,c,d2,d4,e2,e9,j,plusaug23,plusaug24,r]
         ·rcases e1 with e1|e1
          ·linarith only[A,a9,d4,e1,e2]
          ·rcases plusaug89 with plusaug89|plusaug89
           ·linarith only[A,Q,a1,a3,a9,bad62,c,d2,d4,e1,e9,j,plusaug23,plusaug24,plusaug89]
           ·rcases g8 with g8|g8
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[A,Q,U,a9,b1,b9,d6,g8,plusaug24,plusaug31,s3]
             ·rcases a5 with a5|a5|a5|a5|a5
              ·linarith only[A,N,Q,U,a1,a3,a5,a9,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3]
              ·linarith only[A,Q,a1,a5,a9,b8,c,g8,plusaug20,plusaug89]
              ·rcases pluscut25 with pluscut25|pluscut25
               ·linarith only[Q,U,b1,b3,b9,d6,g8,plusaug20,plusaug31,pluscut25,s3]
               ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                ·linarith only[a5,plusparA2]
                ·linarith only[A,Q,b1,b9,d4,g8,plusaug24,pluscut25,plusparA2]
                ·linarith only[A,Q,a1,a3,a5,b1,b9,bad62,c,d2,d4,e1,e9,plusaug23,plusaug24,pluscut25,plusparA2]
              ·linarith only[A,U,a5,a9,b1,b9,d6,g8,plusaug24,plusaug31,s3]
              ·linarith only[a1,a5,c,plusaug89]
            ·rcases b4 with b4|b4
             ·linarith only[N,Q,a1,a3,b0,b3,b4,bad62,c,d2,d4,e2,e9,g8,p,plusaug20,plusaug23,r7]
             ·linarith only[N,Q,U,a1,a3,b4,bad62,c,d2,d4,e9,g8,j,p,plusaug20,plusaug23,plusaug89,r7]
         ·rcases e1 with e1|e1
          ·linarith only[A,a9,d4,e1,e2]
          ·rcases plusaug89 with plusaug89|plusaug89
           ·linarith only[K,Q,a0,a3,bad62,d2,d4,e1,e9,j,plusaug23,plusaug24,plusaug89,r,w]
           ·rcases c1 with c1|c1|c1
            ·linarith only[A,B,L,N,Q,a2,a4,a8,b0,bad62,c,c1,c4,c7,d2,d6,e1,e9,j,p,plusaug24,q,q4]
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[U,plusaug24,plusaug42]
             ·linarith only[A,B,K,L,N,Q,a4,bad62,c,c4,c7,d2,d6,e1,e9,p,plusaug20,plusaug23,plusaug42,plusaug89,q,q4,r]
             ·rcases f4 with f4|f4
              ·rcases c2 with c2|c2
               ·rcases g8 with g8|g8
                ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                 ·linarith only[A,J,a9,d4,e0,f4,g8,p,plusaug24,plusparA2]
                 ·linarith only[b1,b9,c2,plusaug20,plusaug42,plusparA2]
                 ·linarith only[A,J,a2,a3,a9,b0,b2,bad62,c,d2,d4,e0,e1,e9,f4,g8,p,plusaug23,plusaug24,plusparA2]
                ·rcases m4 with m4|m4
                 ·linarith only[A,B,a2,a4,a8,b0,bad62,c,c1,c2,c4,c7,c9,g8,j,m4,p,plusaug20,plusaug23,plusaug42,r]
                 ·linarith only[A,B,K,N,a2,a4,a8,bad62,c,c2,c4,c7,e0,g8,m4,p,plusaug20,plusaug23,plusaug42,plusaug89,r]
               ·linarith only[B,J,L,N,Q,a3,a4,b0,b3,bad62,c,c2,c4,c7,d6,d7,e0,f4,p,plusaug20,plusaug23,q,q4,w]
              ·rcases pluscut25 with pluscut25|pluscut25
               ·linarith only[B,L,N,Q,U,a2,a4,a8,b0,b3,bad62,c,c4,c7,d2,d6,e9,p,plusaug20,plusaug23,plusaug42,pluscut25,s3]
               ·rcases j6 with j6|j6
                ·linarith only[A,B,L,Q,a2,a4,a8,b0,bad62,c,c1,c4,c7,d6,d7,h1,j,j6,plusaug23,plusaug24,plusaug42,pluscut25,q,q4]
                ·rcases a5 with a5|a5|a5|a5|a5
                 ·linarith only[A,B,N,Q,a3,a4,a5,a8,a9,b0,b8,bad62,c,c4,c7,d2,e9,f4,j,j6,p,plusaug42]
                 ·linarith only[a5,c1]
                 ·linarith only[A,B,N,Q,a3,a4,a5,a8,b0,bad62,c,c4,c7,d2,e9,f4,h1,p,plusaug23,plusaug24,plusaug42,pluscut25]
                 ·rcases m4 with m4|m4
                  ·linarith only[A,a5,a8,f4,j6,m4,pluscut25]
                  ·linarith only[A,B,L,N,Q,a4,a5,a8,bad62,c,c4,c7,d6,d7,e0,f4,j,m4,plusaug23,plusaug24,plusaug42,pluscut25,q,q4]
                 ·linarith only[A,Q,a3,a5,a8,bad62,c,c1,d4,d7,f4,h1,j,j6,p,plusaug20,plusaug23,plusaug42,q,q4]
            ·linarith only[A,B,L,N,a2,a4,a8,b0,bad62,c,c1,c4,c7,d2,d4,d6,e1,e9,j,plusaug23,plusaug24,q,q4]
        ·rcases c with c|c|c
         ·linarith only[A,K,Q,a0,a3,a9,bad62,c,d2,d4,e2,e9,j,plusaug23,plusaug24,r]
         ·rcases e1 with e1|e1
          ·linarith only[A,a9,d4,e1,e2]
          ·rcases plusaug89 with plusaug89|plusaug89
           ·linarith only[A,Q,a1,a3,a9,bad62,c,d2,d4,e1,e9,j,plusaug23,plusaug24,plusaug89]
           ·rcases g8 with g8|g8
            ·rcases plusaug29 with plusaug29|plusaug29
             ·rcases a5 with a5|a5|a5|a5|a5
              ·linarith only[A,N,Q,U,a1,a3,a5,a9,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3]
              ·linarith only[A,Q,a1,a5,a9,b8,c,g8,plusaug20,plusaug89]
              ·rcases n3 with n3|n3
               ·rcases pluscut25 with pluscut25|pluscut25
                ·linarith only[Q,U,W,a3,b1,b2,b3,b7,b9,d6,g8,n3,plusaug29,pluscut25,s3]
                ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                 ·linarith only[a5,plusparA2]
                 ·linarith only[A,Q,b1,b9,d4,g8,plusaug24,pluscut25,plusparA2]
                 ·linarith only[A,Q,a1,a3,a5,b1,b9,bad62,c,d2,d4,e1,e9,plusaug23,plusaug24,pluscut25,plusparA2]
               ·linarith only[U,W,a5,b1,b7,b9,d6,g8,n3,plusaug24,plusaug29,s3]
              ·linarith only[A,U,a5,a9,b1,b9,d6,g8,plusaug24,plusaug29,s3]
              ·linarith only[a1,a5,c,plusaug89]
             ·linarith only[A,N,Q,U,a1,a3,a9,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3]
            ·rcases C with C|C
             ·linarith only[B,C,J,N,Q,U,a1,b3,b8,bad62,c,d4,d6,e2,e9,g8,p,plusaug23,plusaug24,q,q4,s3]
             ·linarith only[A,B,C,N,Q,U,a1,b8,bad62,c,c8,d4,d6,e2,e9,g8,plusaug23,plusaug24,q,q4,s3]
         ·linarith only[L,N,Q,a3,b8,bad62,c,d6,d7,e2,e9,j,p,plusaug23,plusaug24,q,q4,r7]
      ·rcases a2 with a2|a2
       ·rcases r7 with r7|r7
        ·rcases g8 with g8|g8
         ·rcases n3 with n3|n3
          ·rcases plusaug89 with plusaug89|plusaug89
           ·linarith only[A,Q,a3,a9,bad62,d2,d4,e2,e9,g8,j,plusaug23,plusaug24,plusaug89]
           ·rcases a5 with a5|a5|a5|a5|a5
            ·rcases c with c|c|c
             ·linarith only[c,plusaug89]
             ·rcases e1 with e1|e1
              ·linarith only[A,a9,d4,e1,e2]
              ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[U,plusaug24,plusaug42]
              ·linarith only[A,L,N,Q,a3,a5,a9,bad62,c,d2,d6,e2,e9,g8,j,p,plusaug24,plusaug42]
              ·linarith only[A,N,a2,a3,a5,a8,a9,b0,b8,bad62,c,c8,d2,e9,g8,j,p,plusaug24,plusaug42,q4]
            ·linarith only[A,Q,a5,a9,b8,d4,g8,plusaug24]
            ·rcases pluscut25 with pluscut25|pluscut25
             ·rcases plusaug31 with plusaug31|plusaug31
              ·linarith only[A,Q,U,a9,b1,b9,d6,g8,plusaug24,plusaug31,s3]
              ·linarith only[U,W,b1,b3,b7,b9,c4,d6,g8,n3,plusaug24,plusaug31,pluscut25,s3]
             ·linarith only[A,W,a5,b1,b7,b9,c4,g8,n3,plusaug24,pluscut25]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[A,Q,U,a9,b1,b9,d6,g8,plusaug24,plusaug31,s3]
             ·linarith only[A,U,a5,a9,b1,b9,d6,g8,plusaug24,plusaug31,s3]
            ·linarith only[A,Q,a5,a9,d4,g8,plusaug24]
          ·rcases plusaug89 with plusaug89|plusaug89
           ·linarith only[A,Q,a3,a9,bad62,d2,d4,e2,e9,g8,j,plusaug23,plusaug24,plusaug89]
           ·rcases a5 with a5|a5|a5|a5|a5
            ·rcases c with c|c|c
             ·linarith only[c,plusaug89]
             ·rcases e1 with e1|e1
              ·linarith only[A,a9,d4,e1,e2]
              ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[U,plusaug24,plusaug42]
              ·linarith only[A,L,N,Q,a3,a5,a9,bad62,c,d2,d6,e2,e9,g8,j,p,plusaug24,plusaug42]
              ·linarith only[A,N,a2,a3,a5,a8,a9,b0,b8,bad62,c,c8,d2,e9,g8,j,p,plusaug24,plusaug42,q4]
            ·linarith only[A,Q,a5,a9,b8,d4,g8,plusaug24]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[A,Q,U,a9,b1,b9,d6,g8,plusaug24,plusaug31,s3]
             ·linarith only[U,W,a5,b1,b7,b9,d6,g8,n3,plusaug24,plusaug31,s3]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[A,Q,U,a9,b1,b9,d6,g8,plusaug24,plusaug31,s3]
             ·linarith only[A,U,a5,a9,b1,b9,d6,g8,plusaug24,plusaug31,s3]
            ·linarith only[A,Q,a5,a9,d4,g8,plusaug24]
         ·linarith only[A,a2,a8,b0,c8,e9,g8,plusaug20,q4,r7]
        ·rcases c with c|c|c
         ·linarith only[A,B,Q,a0,a3,a9,bad62,c,c4,d2,d4,e2,e9,j,plusaug23,plusaug24]
         ·rcases e1 with e1|e1
          ·linarith only[A,a9,d4,e1,e2]
          ·rcases plusaug89 with plusaug89|plusaug89
           ·linarith only[A,B,Q,a0,a3,a9,bad62,c4,d2,d4,e1,e9,j,plusaug23,plusaug24,plusaug89]
           ·rcases plusaug29 with plusaug29|plusaug29
            ·rcases a5 with a5|a5|a5|a5|a5
             ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
             ·linarith only[a1,a5,b8,c,plusaug20,plusaug29,plusaug89]
             ·rcases n3 with n3|n3<;>linarith only[A,B,N,U,W,a1,a3,a5,b7,bad62,c,c4,d2,d6,e1,e9,n3,plusaug23,plusaug24,plusaug29,s3]
             ·linarith only[A,N,U,a1,a3,a5,a9,b8,bad62,c,d2,d6,e1,e9,plusaug23,plusaug24,plusaug29,s3]
             ·linarith only[a1,a5,c,plusaug89]
            ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3,w]
         ·linarith only[A,N,Q,a2,a3,a8,b8,bad62,c,c8,d7,e2,e9,j,p,plusaug23,plusaug24,q,q4,r7]
       ·rcases c with c|c|c
        ·linarith only[A,B,Q,a0,a3,a9,bad62,c,c4,d2,d4,e2,e9,j,plusaug23,plusaug24]
        ·rcases e1 with e1|e1
         ·linarith only[A,a9,d4,e1,e2]
         ·rcases plusaug89 with plusaug89|plusaug89
          ·linarith only[A,B,Q,a0,a3,a9,bad62,c4,d2,d4,e1,e9,j,plusaug23,plusaug24,plusaug89]
          ·rcases plusaug29 with plusaug29|plusaug29
           ·rcases a5 with a5|a5|a5|a5|a5
            ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
            ·linarith only[a1,a5,b8,c,plusaug20,plusaug29,plusaug89]
            ·rcases n3 with n3|n3<;>linarith only[A,B,N,U,W,a1,a3,a5,b7,bad62,c,c4,d2,d6,e1,e9,n3,plusaug23,plusaug24,plusaug29,s3]
            ·linarith only[A,N,U,a1,a3,a5,a9,b8,bad62,c,d2,d6,e1,e9,plusaug23,plusaug24,plusaug29,s3]
            ·linarith only[a1,a5,c,plusaug89]
           ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3,w]
        ·rcases f4 with f4|f4
         ·linarith only[a2,c4,e0,f4]
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[U,plusaug24,plusaug42]
          ·linarith only[A,B,L,N,Q,a3,a9,bad62,c,c4,d2,d6,e2,e9,j,p,plusaug23,plusaug24,plusaug42]
          ·rcases j6 with j6|j6
           ·linarith only[A,B,L,Q,a0,a3,a9,b0,bad62,c,c4,d2,d6,e9,h1,j,j6,plusaug23,plusaug24,plusaug42]
           ·rcases plusaug29 with plusaug29|plusaug29
            ·rcases a5 with a5|a5|a5|a5|a5
             ·linarith only[A,a3,a5,a8,a9,b0,b8,bad62,c,c9,d2,e9,f4,j,j6,p,plusaug29,plusaug42,r]
             ·rcases c1 with c1|c1|c1
              ·linarith only[A,Q,a3,a5,a8,b0,b8,bad62,c,c1,d2,e9,f4,j,j6,p,plusaug20,plusaug29,plusaug42]
              ·linarith only[a5,c1]
              ·linarith only[A,L,a3,a5,a8,b8,bad62,c,c1,d2,d4,d6,e0,e9,f4,j,j6,plusaug20,plusaug23,plusaug42]
             ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
              ·linarith only[a5,plusparA2]
              ·linarith only[A,B,L,N,U,a8,b0,bad62,c,c4,c9,d2,d6,e9,f4,p,plusaug23,plusaug24,plusaug29,plusaug42,plusparA2,r,s3]
              ·linarith only[A,U,a2,a3,a5,a8,b0,bad62,c,c4,c9,d2,d6,e9,f4,p,plusaug23,plusaug24,plusaug29,plusaug42,plusparA2,r,s3]
             ·linarith only[A,L,N,U,a2,a3,a5,a8,b0,b2,bad62,c,d2,d6,e9,f4,j6,plusaug23,plusaug24,plusaug29,plusaug42,s3]
             ·linarith only[A,B,Q,a0,a3,a5,a8,bad62,c,c4,d4,d7,f4,j,j6,p,plusaug20,plusaug23,plusaug42,q,q4]
            ·linarith only[A,L,N,a2,a3,a8,b0,b2,b8,bad62,c,d2,d6,e9,f4,j,j6,p,plusaug24,plusaug29,plusaug42]
     ·rcases j2 with j2|j2
      ·rcases r7 with r7|r7
       ·rcases e1 with e1|e1
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·linarith only[U,plusaug24,plusaug42]
         ·rcases f4 with f4|f4
          ·linarith only[J,W,a9,b7,b8,e0,f4,j2,p]
          ·rcases c with c|c|c
           ·linarith only[Q,W,a0,a3,a8,b2,b7,bad62,c,c0,c9,d2,d4,e2,e9,f4,j,plusaug23,plusaug24,plusaug42,plusaug8,r,r7]
           ·rcases c1 with c1|c1|c1
            ·linarith only[Q,a1,a3,b1,b8,b9,bad62,c,c1,d2,d4,e1,e2,e9,j,plusaug24]
            ·linarith only[b1,b9,c1,e1,e2,plusaug20]
            ·linarith only[a1,a3,b1,b8,b9,bad62,c,c1,d2,d4,e1,e2,e9,j,plusaug23,plusaug24]
           ·linarith only[L,Q,W,a3,a8,b1,b2,b7,b9,bad62,c,c0,c9,d2,d6,e1,e2,e9,f4,j,p,plusaug23,plusaug24,plusaug42,r]
         ·linarith only[e1,plusaug42,plusaug8]
        ·rcases C with C|C
         ·rcases c with c|c|c
          ·linarith only[B,C,J,Q,W,a0,a3,b7,bad62,c,d2,d4,e1,e9,j,j2,p,plusaug23,plusaug24,w]
          ·rcases f4 with f4|f4
           ·linarith only[J,W,a9,b7,b8,e0,f4,j2,p]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[B,C,J,Q,a0,a3,bad62,c9,d2,d4,e1,e9,f4,j,p,plusaug23,plusaug24,plusaug89,r,w]
            ·rcases g8 with g8|g8
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·linarith only[U,plusaug24,plusaug41]
              ·rcases plusaug29 with plusaug29|plusaug29
               ·rcases m4 with m4|m4
                ·rcases a5 with a5|a5|a5|a5|a5
                 ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
                 ·linarith only[Q,a1,a5,b8,c,e1,g8,plusaug89,w]
                 ·linarith only[L,a5,b0,b1,b9,d6,h1,m4,plusaug20,plusaug29]
                 ·linarith only[L,N,U,a1,a3,a5,b0,bad62,c,c9,d6,e1,g8,m4,plusaug23,plusaug24,plusaug29,r,s3,w]
                 ·linarith only[a1,a5,c,plusaug89]
                ·rcases pluscut25 with pluscut25|pluscut25
                 ·linarith only[Q,U,b1,b3,b9,d6,g8,plusaug20,plusaug29,pluscut25,s3]
                 ·rcases plusaug56 with plusaug56|plusaug56
                  ·linarith only[B,C,J,N,Q,a1,bad62,c,c9,d4,e1,f4,g8,m4,p,plusaug23,plusaug24,plusaug41,plusaug56,pluscut25,r]
                  ·rcases n3 with n3|n3
                   ·linarith only[U,W,b7,b8,d6,e1,g8,n3,plusaug24,plusaug29,plusaug56,s3,w]
                   ·rcases a5 with a5|a5|a5|a5|a5
                    ·linarith only[B,C,J,N,Q,U,W,a1,a5,b7,bad62,c,c0,d2,d4,d6,e1,e9,f4,g8,m4,plusaug24,plusaug41,plusaug56,r,s3]
                    ·linarith only[Q,a1,a5,b8,c,e1,g8,plusaug89,w]
                    ·linarith only[B,C,J,N,U,W,a1,a5,b7,bad62,c,c0,d6,e1,f4,g8,m4,n3,plusaug23,plusaug24,plusaug29,plusaug41,plusaug56,r,s3]
                    ·linarith only[B,C,J,N,U,W,a1,a5,b7,bad62,c,c0,d2,d6,e1,e9,f4,g8,m4,plusaug23,plusaug24,plusaug29,plusaug41,plusaug56,r,s3]
                    ·linarith only[a1,a5,c,plusaug89]
               ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3,w]
              ·linarith only[Q,U,b1,b9,d6,e1,g8,plusaug24,plusaug41,s3]
             ·linarith only[B,C,J,N,Q,U,a1,b0,b3,b8,bad62,c,d4,d6,e2,e9,g8,p,plusaug23,q,q4,r7,s3]
          ·rcases f4 with f4|f4
           ·linarith only[J,W,a9,b7,b8,e0,f4,j2,p]
           ·rcases plusaug29 with plusaug29|plusaug29
            ·rcases a5 with a5|a5|a5|a5|a5
             ·linarith only[B,C,J,L,N,a3,a5,b0,bad62,c,c9,d2,d6,e1,e9,f4,j,p,plusaug24,plusaug29,r,w]
             ·rcases c1 with c1|c1|c1
              ·linarith only[A,B,C,J,L,a3,a5,bad62,c,c1,d0,d2,d4,d6,e1,e9,f4,h1,j,p,plusaug24,w]
              ·linarith only[a5,c1]
              ·linarith only[A,B,C,J,L,a3,a5,bad62,c,c1,d0,d2,d4,d6,e1,e9,f4,h1,j,plusaug23,plusaug24,w]
             ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
              ·linarith only[a5,plusparA2]
              ·linarith only[B,C,J,L,N,U,W,b0,b7,bad62,c,c0,c9,d6,e2,f4,p,plusaug23,plusaug24,plusaug29,plusparA2,r,s3]
              ·linarith only[B,C,J,L,U,a3,a5,b0,bad62,c,c9,d2,d6,e1,e9,f4,p,plusaug23,plusaug24,plusaug29,plusparA2,r,s3]
             ·linarith only[B,C,J,L,N,a3,a5,b0,bad62,c,c9,d2,d6,e1,e9,f4,j,plusaug23,plusaug24,plusaug29,r,w]
             ·rcases g8 with g8|g8
              ·linarith only[Q,a5,d4,e1,g8,plusaug24,w]
              ·rcases n3 with n3|n3<;>linarith only[A,B,C,J,L,W,a0,a5,b0,b7,bad62,c,d0,d6,e9,f4,g8,h1,j,n3,plusaug23,plusaug24,plusaug29,q,q4]
            ·rcases plusaug56 with plusaug56|plusaug56
             ·rcases g8 with g8|g8
              ·linarith only[L,N,a3,a8,b0,b2,b8,bad62,c,c9,d2,d6,e1,e9,f4,g8,p,plusaug24,plusaug29,plusaug56,r,w]
              ·linarith only[B,C,J,L,N,W,b0,b7,bad62,c,c0,d4,d6,e2,e9,f4,g8,h1,j,p,plusaug24,plusaug29,q,q4,r]
             ·linarith only[B,C,J,L,N,b0,b8,bad62,c,d2,d4,d6,e1,e9,j,p,plusaug24,plusaug29,plusaug56,w]
         ·rcases pluscut4 with pluscut4|pluscut4
          ·rcases a2 with a2|a2
           ·rcases c with c|c|c
            ·linarith only[B,C,Q,a3,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug23,plusaug24,w]
            ·rcases n3 with n3|n3
             ·rcases plusaug89 with plusaug89|plusaug89
              ·linarith only[B,C,Q,a3,bad62,c8,d2,d4,e1,e9,j,plusaug23,plusaug24,plusaug89,pluscut4,w]
              ·rcases g8 with g8|g8
               ·rcases plusaug29 with plusaug29|plusaug29
                ·rcases a5 with a5|a5|a5|a5|a5
                 ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
                 ·linarith only[Q,a1,a5,b8,c,e1,g8,plusaug89,w]
                 ·rcases pluscut25 with pluscut25|pluscut25
                  ·linarith only[Q,U,W,a3,b1,b2,b3,b7,b9,d6,g8,n3,plusaug29,pluscut25,s3]
                  ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                   ·linarith only[a5,plusparA2]
                   ·linarith only[W,a3,b1,b2,b7,b9,g8,n3,plusaug24,plusaug29,pluscut25,plusparA2]
                   ·linarith only[Q,W,a1,a3,a5,b1,b2,b7,b9,bad62,c,d2,e1,e9,n3,plusaug23,plusaug24,plusaug29,pluscut25,plusparA2]
                 ·linarith only[U,a5,b1,b9,d6,e1,g8,plusaug24,plusaug29,s3,w]
                 ·linarith only[a1,a5,c,plusaug89]
                ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3,w]
               ·linarith only[B,C,N,Q,U,W,a1,b7,b8,bad62,c,c8,d6,e2,e9,g8,n,n3,plusaug23,plusaug24,q,q4,s3]
             ·rcases plusaug89 with plusaug89|plusaug89
              ·linarith only[B,C,Q,a3,bad62,c8,d2,d4,e1,e9,j,plusaug23,plusaug24,plusaug89,pluscut4,w]
              ·rcases g8 with g8|g8
               ·rcases plusaug29 with plusaug29|plusaug29
                ·rcases a5 with a5|a5|a5|a5|a5
                 ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
                 ·linarith only[Q,a1,a5,b8,c,e1,g8,plusaug89,w]
                 ·linarith only[U,W,a5,b1,b7,b9,d6,g8,n3,plusaug24,plusaug29,s3]
                 ·linarith only[U,a5,b1,b9,d6,e1,g8,plusaug24,plusaug29,s3,w]
                 ·linarith only[a1,a5,c,plusaug89]
                ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3,w]
               ·linarith only[B,C,N,Q,U,a1,b0,b8,bad62,c,c8,d4,d6,e2,e9,g8,n,p,plusaug23,q,q4,r7,s3]
            ·rcases f4 with f4|f4
             ·linarith only[J,W,a9,b7,b8,e0,f4,j2,p]
             ·rcases plusaug89 with plusaug89|plusaug89
              ·linarith only[B,C,Q,a3,bad62,c8,d2,d4,e1,e9,j,n,plusaug23,plusaug24,plusaug89,w]
              ·rcases g8 with g8|g8
               ·rcases m4 with m4|m4
                ·rcases plusaug29 with plusaug29|plusaug29
                 ·rcases a5 with a5|a5|a5|a5|a5
                  ·linarith only[N,a3,a5,b0,b8,bad62,c,d2,e1,e9,g8,j,p,plusaug24,plusaug29,w]
                  ·linarith only[Q,a5,b8,d4,e1,g8,plusaug24,w]
                  ·linarith only[L,a5,b0,b1,b9,d6,h1,m4,plusaug20,plusaug29]
                  ·linarith only[U,a5,b1,b9,d6,e1,g8,plusaug24,plusaug29,s3,w]
                  ·linarith only[Q,a5,d4,e1,g8,plusaug24,w]
                 ·rcases plusaug31 with plusaug31|plusaug31
                  ·linarith only[B,C,L,N,b0,b1,b8,b9,bad62,c,c8,d2,d6,e1,e9,g8,n,plusaug24,plusaug29,plusaug31,w]
                  ·linarith only[N,U,a3,b0,bad62,c,c9,d2,d6,e1,e9,g8,m4,p,plusaug24,plusaug29,plusaug31,r,s3,w]
                ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                 ·linarith only[U,plusaug24,plusaug41]
                 ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                  ·linarith only[U,plusaug24,plusaug42]
                  ·linarith only[plusaug41,plusaug42]
                  ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                   ·linarith only[Q,b8,c,e0,g8,m4,p,plusaug24,plusaug41,plusaug89,plusparA2]
                   ·rcases plusaug29 with plusaug29|plusaug29
                    ·linarith only[N,U,W,a3,a8,b0,b1,b2,b7,b9,bad62,c,c0,c9,d6,f4,g8,p,plusaug23,plusaug24,plusaug29,plusaug42,plusparA2,r,s3]
                    ·linarith only[L,N,U,a3,b0,b1,b9,bad62,c,d2,d6,e9,g8,p,plusaug24,plusaug29,plusaug42,plusparA2,s3]
                   ·linarith only[B,C,Q,U,a3,b1,b9,bad62,c,c8,d2,d6,e0,e9,m4,n,p,plusaug23,plusaug24,plusaug41,plusaug42,plusparA2,s3]
                 ·linarith only[Q,U,b1,b9,d6,e1,g8,plusaug24,plusaug41,s3]
               ·rcases b4 with b4|b4
                ·linarith only[B,C,L,N,Q,W,a2,a8,b0,b4,b7,bad62,c,c0,c8,c9,d6,e9,f4,g8,n,p,plusaug23,plusaug24,q4]
                ·linarith only[B,C,L,N,Q,U,W,a2,a8,b0,b4,b7,bad62,c,c0,c8,d6,e9,g8,j,n,p,plusaug23,plusaug24,q4]
           ·rcases f4 with f4|f4
            ·linarith only[J,W,a2,a3,a9,b2,b7,e0,f4,j2,p]
            ·rcases n3 with n3|n3
             ·rcases g8 with g8|g8
              ·rcases b4 with b4|b4
               ·rcases plusaug89 with plusaug89|plusaug89
                ·linarith only[Q,a3,bad62,d2,d4,e1,e9,g8,j,plusaug23,plusaug24,plusaug89,w]
                ·rcases a5 with a5|a5|a5|a5|a5
                 ·rcases c with c|c|c
                  ·linarith only[c,plusaug89]
                  ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
                  ·linarith only[B,C,N,Q,a2,a5,a8,a9,b4,b8,bad62,c,c8,c9,d2,e1,e9,f4,p,plusaug24,pluscut4,w]
                 ·linarith only[Q,a5,b8,d4,e1,g8,plusaug24,w]
                 ·rcases plusaug29 with plusaug29|plusaug29
                  ·rcases c with c|c|c
                   ·linarith only[c,plusaug89]
                   ·rcases pluscut25 with pluscut25|pluscut25
                    ·linarith only[Q,U,W,a3,b1,b2,b3,b7,b9,d6,g8,n3,plusaug29,pluscut25,s3]
                    ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                     ·linarith only[a5,plusparA2]
                     ·linarith only[W,a3,b1,b2,b7,b9,g8,n3,plusaug24,plusaug29,pluscut25,plusparA2]
                     ·linarith only[Q,W,a1,a3,a5,b1,b2,b7,b9,bad62,c,d2,e1,e9,n3,plusaug23,plusaug24,plusaug29,pluscut25,plusparA2]
                   ·linarith only[N,U,W,a3,a5,a8,b0,b1,b2,b7,b9,bad62,c,c9,d6,e1,f4,g8,h1,n3,plusaug23,plusaug24,plusaug29,r,s3]
                  ·rcases c with c|c|c
                   ·linarith only[c,plusaug89]
                   ·linarith only[N,Q,U,a1,a3,a5,b1,b9,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3]
                   ·linarith only[L,N,U,W,a3,a5,a8,b0,b2,b4,b7,bad62,c,c9,d6,f4,n3,p,plusaug24,plusaug29,r,s3,w]
                 ·rcases plusaug29 with plusaug29|plusaug29
                  ·linarith only[U,a5,b1,b9,d6,e1,g8,plusaug24,plusaug29,s3,w]
                  ·rcases c with c|c|c
                   ·linarith only[c,plusaug89]
                   ·linarith only[N,U,a1,a3,a5,b8,bad62,c,d2,d6,e1,e9,g8,plusaug24,plusaug29,s3,w]
                   ·linarith only[L,N,U,a3,a5,a8,b4,b8,bad62,c,c9,d2,d6,e1,e9,f4,g8,plusaug24,plusaug29,r,s3,w]
                 ·linarith only[Q,a5,d4,e1,g8,plusaug24,w]
               ·rcases plusaug29 with plusaug29|plusaug29
                ·rcases c with c|c|c
                 ·linarith only[Q,a3,bad62,c,d2,d4,e1,e9,g8,j,plusaug23,plusaug24,w]
                 ·rcases pluscut25 with pluscut25|pluscut25
                  ·linarith only[Q,U,W,a3,b1,b2,b3,b7,b9,d6,g8,n3,plusaug29,pluscut25,s3]
                  ·rcases a5 with a5|a5|a5|a5|a5
                   ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
                   ·linarith only[Q,a5,b8,d4,e1,g8,plusaug24,w]
                   ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                    ·linarith only[a5,plusparA2]
                    ·linarith only[W,a3,b1,b2,b7,b9,g8,n3,plusaug24,plusaug29,pluscut25,plusparA2]
                    ·linarith only[Q,W,a1,a3,a5,b1,b2,b7,b9,bad62,c,d2,e1,e9,n3,plusaug23,plusaug24,plusaug29,pluscut25,plusparA2]
                   ·linarith only[U,a5,b1,b9,d6,e1,g8,plusaug24,plusaug29,s3,w]
                   ·linarith only[Q,a5,d4,e1,g8,plusaug24,w]
                 ·rcases a5 with a5|a5|a5|a5|a5
                  ·linarith only[N,U,a3,a5,b0,b4,bad62,c,d2,e1,e9,g8,j,p,plusaug24,plusaug29,w]
                  ·linarith only[Q,a5,b8,d4,e1,g8,plusaug24,w]
                  ·linarith only[N,U,W,a3,a5,a8,b0,b1,b2,b7,b9,bad62,c,c9,d6,e1,f4,g8,h1,n3,plusaug23,plusaug24,plusaug29,r,s3]
                  ·linarith only[U,a5,b1,b9,d6,e1,g8,plusaug24,plusaug29,s3,w]
                  ·linarith only[Q,a5,d4,e1,g8,plusaug24,w]
                ·rcases c with c|c|c
                 ·linarith only[Q,a3,bad62,c,d2,d4,e1,e9,g8,j,plusaug24,plusaug29,w]
                 ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3,w]
                 ·linarith only[L,N,U,W,a3,a8,b2,b4,b7,bad62,c,c9,d2,d6,e1,e9,f4,g8,n3,p,plusaug24,plusaug29,r,s3,w]
              ·rcases c with c|c|c
               ·linarith only[B,C,W,a0,b7,bad62,c,c0,c8,e1,e9,g8,j,n3,plusaug23,plusaug24,pluscut4,q,q4]
               ·linarith only[B,C,N,Q,U,W,a1,b7,b8,bad62,c,c8,d6,e2,e9,g8,n3,plusaug23,plusaug24,pluscut4,q,q4,s3]
               ·linarith only[A,B,C,L,N,Q,W,a2,a8,b0,b7,bad62,c,c8,d0,d6,e2,e9,g8,n,n3,plusaug23,plusaug24,q,q4]
             ·rcases g8 with g8|g8
              ·rcases plusaug89 with plusaug89|plusaug89
               ·linarith only[Q,a3,bad62,d2,d4,e1,e9,g8,j,plusaug23,plusaug24,plusaug89,w]
               ·rcases a5 with a5|a5|a5|a5|a5
                ·rcases c with c|c|c
                 ·linarith only[c,plusaug89]
                 ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
                 ·linarith only[B,C,L,N,Q,a5,b0,b8,bad62,c,c8,d2,d6,e1,e9,g8,n,p,plusaug24,w]
                ·linarith only[Q,a5,b8,d4,e1,g8,plusaug24,w]
                ·rcases plusaug29 with plusaug29|plusaug29
                 ·linarith only[U,W,a5,b1,b7,b9,d6,g8,n3,plusaug24,plusaug29,s3]
                 ·rcases c with c|c|c
                  ·linarith only[c,plusaug89]
                  ·linarith only[N,Q,U,W,a1,a3,a5,b1,b7,b9,bad62,c,d2,d6,e1,e9,n3,plusaug24,plusaug29,s3]
                  ·linarith only[L,N,U,W,a3,a5,b0,b1,b7,b9,bad62,c,d2,d6,e1,e9,n3,p,plusaug24,plusaug29,s3]
                ·rcases plusaug29 with plusaug29|plusaug29
                 ·linarith only[U,a5,b1,b9,d6,e1,g8,plusaug24,plusaug29,s3,w]
                 ·rcases c with c|c|c
                  ·linarith only[c,plusaug89]
                  ·linarith only[N,U,a1,a3,a5,b8,bad62,c,d2,d6,e1,e9,g8,plusaug24,plusaug29,s3,w]
                  ·linarith only[B,C,L,N,a3,a5,b0,b8,bad62,c,c8,d2,d6,e1,e9,g8,n,plusaug24,plusaug29,w]
                ·linarith only[Q,a5,d4,e1,g8,plusaug24,w]
              ·rcases c with c|c|c
               ·linarith only[B,C,Q,W,a0,b7,bad62,c,c8,d4,e2,e9,g8,j,n,n3,plusaug23,plusaug24,q,q4]
               ·linarith only[B,C,N,Q,U,a1,b0,b8,bad62,c,c8,d4,d6,e2,e9,g8,n,p,plusaug23,q,q4,r7,s3]
               ·rcases b4 with b4|b4
                ·linarith only[B,C,L,N,Q,W,a2,a8,b0,b4,b7,bad62,c,c8,c9,d6,e9,f4,g8,n3,p,plusaug23,plusaug24,q,q4]
                ·linarith only[B,C,L,N,Q,U,W,b0,b4,b7,bad62,c,c8,d6,e9,g8,j,n,n3,p,plusaug23,plusaug24,q,q4]
          ·rcases c with c|c|c
           ·linarith only[B,C,Q,a3,bad62,c,c8,d2,d4,e1,j,n,plusaug23,plusaug24,pluscut4,w]
           ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d4,d6,e1,n,plusaug23,plusaug24,pluscut4,s3,w]
           ·rcases a5 with a5|a5|a5|a5|a5
            ·linarith only[B,C,L,N,Q,a3,a5,b0,bad62,c,c8,d2,d6,e1,j,n,p,plusaug24,pluscut4,w]
            ·linarith only[A,B,C,L,a5,b8,bad62,c,c8,d0,d2,d4,d6,e1,j,n,p,plusaug23,plusaug24,pluscut4,w]
            ·linarith only[B,C,L,N,Q,a3,a5,b0,b1,b9,bad62,c,c8,d2,d6,e1,n,p,plusaug23,plusaug24,pluscut4]
            ·linarith only[B,C,L,N,Q,a3,a5,b0,b8,bad62,c,c8,d2,d6,e1,n,plusaug23,plusaug24,pluscut4,w]
            ·linarith only[B,C,L,Q,W,a5,b0,b7,bad62,c,c0,c8,d2,d6,e1,j,n,p,plusaug23,plusaug24,pluscut4,q4,w]
       ·rcases c with c|c|c
        ·linarith only[K,Q,a0,a3,b1,b9,bad62,c,d2,d4,e2,e9,j,plusaug23,plusaug24,r]
        ·rcases plusaug89 with plusaug89|plusaug89
         ·linarith only[K,Q,a0,a3,bad62,d2,d4,e2,e9,j,plusaug23,plusaug24,plusaug8,plusaug89,r]
         ·rcases e1 with e1|e1
          ·linarith only[Q,a1,a3,b1,b8,b9,bad62,c,d2,e1,e2,e9,j,plusaug20,plusaug23,plusaug89]
          ·rcases C with C|C
           ·rcases g8 with g8|g8
            ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
             ·linarith only[U,plusaug24,plusaug41]
             ·linarith only[B,C,J,N,Q,U,W,a1,a9,b3,b7,b8,bad62,c,c0,d6,e1,g8,plusaug23,plusaug24,plusaug41,r,r7,s3]
             ·linarith only[Q,U,b1,b9,d6,e1,g8,plusaug24,plusaug41,s3]
            ·linarith only[B,C,J,N,Q,U,a1,b3,b8,bad62,c,d4,d6,e2,e9,g8,p,plusaug23,plusaug24,q,q4,s3]
           ·rcases n3 with n3|n3
            ·rcases g8 with g8|g8
             ·rcases plusaug29 with plusaug29|plusaug29
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·rcases a5 with a5|a5|a5|a5|a5
                ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
                ·linarith only[Q,a1,a5,b8,c,e1,g8,plusaug89,w]
                ·linarith only[a5,plusparA2]
                ·linarith only[a5,b8,e1,g8,plusaug24,plusaug29,plusparA2,w]
                ·linarith only[a1,a5,c,plusaug89]
               ·linarith only[U,W,a3,b1,b2,b3,b7,b9,d6,g8,n3,plusaug24,plusaug29,plusparA2,s3]
               ·rcases a5 with a5|a5|a5|a5|a5
                ·linarith only[Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusparA2,s3,w]
                ·linarith only[Q,a1,a5,b8,c,e1,g8,plusaug89,w]
                ·rcases pluscut25 with pluscut25|pluscut25
                 ·linarith only[Q,U,W,a3,b1,b2,b3,b7,b9,d6,g8,n3,plusaug29,pluscut25,s3]
                 ·linarith only[Q,W,a1,a3,a5,b1,b2,b7,b9,bad62,c,d2,e1,e9,n3,plusaug23,plusaug24,plusaug29,pluscut25,plusparA2]
                ·linarith only[U,a1,a3,a5,b8,bad62,c,d2,d6,e1,e9,plusaug23,plusaug24,plusaug29,plusparA2,s3,w]
                ·linarith only[a1,a5,c,plusaug89]
              ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3,w]
             ·linarith only[B,C,N,Q,U,W,a1,b7,b8,bad62,c,c8,d6,e2,e9,g8,n,n3,plusaug23,plusaug24,q,q4,s3]
            ·rcases g8 with g8|g8
             ·rcases plusaug29 with plusaug29|plusaug29
              ·rcases a5 with a5|a5|a5|a5|a5
               ·linarith only[N,Q,U,a1,a3,a5,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,s3,w]
               ·linarith only[Q,a1,a5,b8,c,e1,g8,plusaug89,w]
               ·linarith only[U,W,a5,b1,b7,b9,d6,g8,n3,plusaug24,plusaug29,s3]
               ·linarith only[U,a5,b1,b9,d6,e1,g8,plusaug24,plusaug29,s3,w]
               ·linarith only[a1,a5,c,plusaug89]
              ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d4,d6,e1,e9,plusaug24,plusaug29,s3,w]
             ·linarith only[B,C,N,Q,U,a1,b8,bad62,c,c8,d4,d6,e2,e9,g8,n,plusaug23,plusaug24,q,q4,s3]
        ·linarith only[L,N,Q,a3,b8,bad62,c,d6,d7,e2,e9,j,p,plusaug23,plusaug24,q,q4,r7]
      ·rcases r7 with r7|r7
       ·rcases e1 with e1|e1
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·linarith only[U,plusaug24,plusaug42]
         ·rcases plusaug89 with plusaug89|plusaug89
          ·linarith only[K,Q,a0,a3,b1,b9,bad62,d2,d4,e2,e9,j,plusaug23,plusaug24,plusaug89,r]
          ·rcases c with c|c|c
           ·linarith only[c,plusaug89]
           ·linarith only[J,L,Q,a1,a3,a4,a9,b1,b9,bad62,c,c7,d2,d6,e1,e2,e9,j,j2,plusaug20,plusaug23,plusaug89]
           ·linarith only[K,L,Q,a3,b1,b9,bad62,c,d2,d6,e1,e2,e9,j,plusaug20,plusaug23,plusaug42,plusaug89,r]
         ·linarith only[e1,plusaug42,plusaug8]
        ·rcases c4 with c4|c4
         ·rcases C with C|C
          ·rcases a2 with a2|a2
           ·rcases g8 with g8|g8
            ·rcases f4 with f4|f4
             ·rcases c with c|c|c
              ·linarith only[Q,a3,bad62,c,d2,d4,e1,e9,g8,j,plusaug23,plusaug24,w]
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·linarith only[Q,a2,c8,d4,e0,e1,e9,f4,g8,plusparA2,q4,w]
               ·linarith only[J,b1,b3,b9,e0,f4,g8,p,plusaug20,plusparA2]
               ·linarith only[J,Q,a1,a3,a9,b1,b3,b9,bad62,c,d2,d4,e0,e1,e9,f4,p,plusaug23,plusaug24,plusparA2]
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·linarith only[Q,a2,c8,d4,e0,e1,e9,f4,g8,plusparA2,q4,w]
               ·linarith only[J,b1,b3,b9,e0,f4,g8,p,plusaug20,plusparA2]
               ·linarith only[B,Q,a2,a3,a4,a9,b0,bad62,c,c4,c7,c8,d2,e0,e1,e9,f4,g8,n,p,plusaug23,plusaug24,plusparA2,w]
             ·linarith only[Q,a4,b1,b9,c7,d4,f4,g8,h1,j2,plusaug24]
            ·rcases c with c|c|c
             ·linarith only[B,C,Q,W,a0,a2,b7,bad62,c,c0,c8,d4,e1,e9,g8,j,j2,n,plusaug23,plusaug24,q4]
             ·linarith only[B,C,J,K,N,W,a1,a2,b0,b3,b7,bad62,c,c0,c8,e2,e9,g8,j2,p,plusaug23,q4,r7]
             ·linarith only[B,C,K,L,N,Q,W,a2,a8,b0,b7,bad62,c,c0,c8,d6,e2,g8,j2,n,p,plusaug23,plusaug24]
           ·rcases pluscut14 with pluscut14|pluscut14
            ·rcases j6 with j6|j6
             ·rcases c with c|c|c
              ·linarith only[A,a0,a3,b0,bad62,c,c9,d0,d2,d4,e9,h1,j,j6,plusaug23,plusaug24,r,w]
              ·linarith only[A,J,L,a0,a1,a2,a3,a4,a9,b0,b2,bad62,c,c7,d0,d2,d6,e9,h1,j,j2,j6,plusaug23,plusaug24,w]
              ·linarith only[A,B,J,L,a0,a2,a4,b0,bad62,c,c4,c7,d0,d6,d7,h1,j,j2,j6,plusaug23,plusaug24,q,q4,w]
             ·rcases f4 with f4|f4
              ·rcases c with c|c|c
               ·linarith only[Q,a3,b0,bad62,c,d2,d4,e1,e9,j,plusaug23,plusaug24,pluscut14,w]
               ·rcases g8 with g8|g8
                ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                 ·linarith only[J,a9,d4,e0,e1,f4,g8,p,plusaug24,plusparA2,w]
                 ·linarith only[J,b1,b3,b9,e0,f4,g8,p,plusaug20,plusparA2]
                 ·linarith only[J,Q,a1,a3,a9,b1,b3,b9,bad62,c,d2,d4,e0,e1,e9,f4,p,plusaug23,plusaug24,plusparA2]
                ·linarith only[B,C,J,N,Q,a1,b3,bad62,c,d4,e0,e2,e9,f4,g8,j,p,plusaug23,plusaug24,q,q4]
               ·rcases g8 with g8|g8
                ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                 ·linarith only[J,a9,d4,e0,e1,f4,g8,p,plusaug24,plusparA2,w]
                 ·linarith only[J,b1,b3,b9,e0,f4,g8,p,plusaug20,plusparA2]
                 ·linarith only[J,Q,a2,a3,a4,a9,b0,bad62,c,c4,c7,d2,e0,e1,e9,f4,g8,p,plusaug23,plusaug24,plusparA2,w]
                ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                 ·linarith only[U,plusaug24,plusaug42]
                 ·linarith only[B,C,J,L,N,Q,a4,bad62,c,c4,c7,d2,d6,e2,e9,g8,p,plusaug20,plusaug23,plusaug42,pluscut14,r7]
                 ·rcases n3 with n3|n3
                  ·rcases plusaug29 with plusaug29|plusaug29
                   ·rcases m4 with m4|m4
                    ·linarith only[L,N,a3,b0,bad62,c,c9,d6,g8,h1,j6,m4,plusaug20,plusaug23,plusaug29,plusaug42,pluscut14,r]
                    ·linarith only[N,W,a2,a3,a8,b0,b2,b3,b7,bad62,c,d7,e0,g8,m4,n3,plusaug23,plusaug24,plusaug29,plusaug42,pluscut14,q,q4]
                   ·linarith only[B,C,J,L,N,W,a3,b0,b3,b7,bad62,c,d2,d6,e9,g8,n3,p,plusaug29,plusaug42,pluscut14,q,q4]
                  ·linarith only[a2,c4,e0,f4,n3]
              ·rcases c with c|c|c
               ·linarith only[B,C,J,Q,a4,bad62,c,c0,c7,d4,e2,f4,h1,j,j2,j6,p,plusaug23,plusaug24,pluscut14,r]
               ·linarith only[B,C,J,N,Q,U,a1,a4,bad62,c,c0,c7,d4,d6,e2,f4,h1,j2,p,plusaug23,plusaug24,r,s3]
               ·linarith only[B,C,J,L,N,Q,a4,b0,bad62,c,c0,c7,c9,d6,e2,f4,h1,j2,j6,plusaug23,plusaug24,r]
            ·rcases c with c|c|c
             ·linarith only[K,Q,a0,a3,bad62,c,d2,d4,e1,e9,j,plusaug23,plusaug24,r,w]
             ·linarith only[Q,a1,a3,bad62,c,d2,d4,e1,e9,j,p,plusaug23,plusaug24,pluscut14,r7,w]
             ·rcases n3 with n3|n3
              ·rcases plusaug29 with plusaug29|plusaug29
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[U,plusaug24,plusaug41]
                ·rcases j6 with j6|j6
                 ·linarith only[A,L,a0,a3,b0,bad62,c,c9,d0,d6,d7,h1,j,j6,plusaug23,plusaug24,plusaug29,pluscut14,q,q4,r]
                 ·rcases m4 with m4|m4
                  ·rcases c1 with c1|c1|c1
                   ·linarith only[A,K,L,a3,b0,bad62,c,c1,d0,d6,d7,e1,j,p,plusaug24,plusaug29,pluscut14,q,q4,r]
                   ·linarith only[W,a2,a3,a8,b0,b2,b7,bad62,c,c1,c9,e1,j,m4,n3,p,plusaug23,plusaug24,plusaug29,pluscut14,r,w]
                   ·linarith only[K,L,a3,b0,bad62,c,c1,c9,d4,d6,e1,j,j6,m4,plusaug23,pluscut14,r,w]
                  ·linarith only[N,W,a2,a3,a8,b2,b3,b7,bad62,c,c0,d7,e0,e1,m4,n3,plusaug23,plusaug24,plusaug29,plusaug41,pluscut14,q,q4,r]
                ·linarith only[C,J,L,N,W,a3,b0,b2,b3,b7,bad62,c,d6,d7,e1,n3,plusaug23,plusaug24,plusaug29,plusaug41,pluscut14,q,q4]
               ·linarith only[K,L,N,W,a2,a3,a8,b0,b2,b7,bad62,c,c0,d6,d7,e1,j,p,plusaug24,plusaug29,pluscut14,q,q4,r]
              ·linarith only[B,L,Q,W,a0,a2,a8,b7,bad62,c,c4,d6,e1,e9,j,j2,n,n3,plusaug23,plusaug24,pluscut14,q,q4]
          ·rcases a2 with a2|a2
           ·rcases g8 with g8|g8
            ·rcases f4 with f4|f4
             ·rcases c with c|c|c
              ·linarith only[Q,a3,bad62,c,d2,d4,e1,e9,g8,j,plusaug23,plusaug24,w]
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·linarith only[Q,a2,c8,d4,e0,e1,e9,f4,g8,plusparA2,q4,w]
               ·linarith only[J,b1,b3,b9,e0,f4,g8,p,plusaug20,plusparA2]
               ·linarith only[J,Q,a1,a3,a9,b1,b3,b9,bad62,c,d2,d4,e0,e1,e9,f4,p,plusaug23,plusaug24,plusparA2]
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·linarith only[Q,a2,c8,d4,e0,e1,e9,f4,g8,plusparA2,q4,w]
               ·linarith only[J,b1,b3,b9,e0,f4,g8,p,plusaug20,plusparA2]
               ·linarith only[B,C,a2,a3,a4,a9,b0,bad62,c,c4,c7,c8,d2,e0,e1,e9,f4,g8,n,p,plusaug23,plusaug24,plusparA2,w]
             ·linarith only[Q,a4,b1,b9,c7,d4,f4,g8,h1,j2,plusaug24]
            ·rcases c with c|c|c
             ·linarith only[B,C,Q,W,a0,a2,b7,bad62,c,c0,c8,d4,e1,e9,g8,j,j2,n,plusaug23,plusaug24,q4]
             ·linarith only[B,C,J,K,N,W,a1,a2,b0,b3,b7,bad62,c,c0,c8,e2,e9,g8,j2,p,plusaug23,q4,r7]
             ·linarith only[B,C,K,L,N,Q,W,a2,a8,b0,b7,bad62,c,c0,c8,d6,e2,g8,j2,n,p,plusaug23,plusaug24]
           ·rcases n3 with n3|n3
            ·rcases g8 with g8|g8
             ·rcases f4 with f4|f4
              ·rcases c with c|c|c
               ·linarith only[Q,a3,bad62,c,d2,d4,e1,e9,g8,j,plusaug23,plusaug24,w]
               ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                ·linarith only[C,Q,a2,c8,d4,e0,e1,e9,f4,g8,plusparA2,q4,w]
                ·linarith only[J,b1,b3,b9,e0,f4,g8,p,plusaug20,plusparA2]
                ·linarith only[J,Q,a1,a3,a9,b1,b3,b9,bad62,c,d2,d4,e0,e1,e9,f4,p,plusaug23,plusaug24,plusparA2]
               ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                ·linarith only[C,Q,a2,c8,d4,e0,e1,e9,f4,g8,plusparA2,q4,w]
                ·linarith only[J,b1,b3,b9,e0,f4,g8,p,plusaug20,plusparA2]
                ·linarith only[B,C,a2,a3,a4,a9,b0,bad62,c,c4,c7,c8,d2,e0,e1,e9,f4,g8,n,p,plusaug23,plusaug24,plusparA2,w]
              ·linarith only[C,a4,b1,b9,c7,c8,e9,f4,g8,h1,j2,n3,plusaug24,q4]
             ·rcases c with c|c|c
              ·linarith only[B,C,J,L,Q,W,a0,a2,b7,bad62,c,c0,c8,d6,e1,e9,g8,j,j2,n3,plusaug23,plusaug24,q4]
              ·linarith only[B,C,J,N,W,a1,a2,b0,b3,b7,bad62,c,c0,c8,d2,e2,e9,g8,j2,p,plusaug23,q4,r7]
              ·linarith only[B,C,L,N,Q,W,a2,a8,b0,b7,bad62,c,c0,c8,d6,e2,e9,g8,j2,n,p,plusaug23,plusaug24,q4]
            ·rcases c with c|c|c
             ·linarith only[B,J,L,Q,a2,a3,a9,bad62,c,c4,d2,d6,e1,e9,j,j2,n3,plusaug23,plusaug24,w]
             ·linarith only[B,J,K,N,Q,U,a1,a2,a4,bad62,c,c4,c7,d6,e2,j2,n3,p,plusaug23,plusaug24,r,s3]
             ·linarith only[B,C,K,L,N,Q,a2,a4,a8,b0,b1,b9,bad62,c,c4,c7,c8,d6,e2,j2,n,n3,plusaug23,plusaug24]
         ·rcases a2 with a2|a2
          ·rcases n3 with n3|n3
           ·rcases f4 with f4|f4
            ·linarith only[W,a2,b1,b3,b7,b9,c4,c8,e0,e9,f4,n,n3,q4]
            ·rcases c with c|c|c
             ·linarith only[B,a2,a3,a4,a9,bad62,c,c4,c7,c9,e1,e9,f4,h1,j,j2,n,n3,plusaug23,plusaug24,q4,r]
             ·linarith only[B,J,N,Q,U,a1,a4,bad62,c,c4,c7,c9,d6,e2,f4,h1,j2,n3,p,plusaug23,plusaug24,r,s3]
             ·linarith only[B,L,N,Q,a2,a4,a8,b0,bad62,c,c4,c7,c8,c9,d6,e1,e2,f4,h1,j2,n,n3,plusaug23,plusaug24]
           ·rcases f4 with f4|f4
            ·linarith only[W,a2,b1,b3,b7,b9,c8,e0,e9,f4,n,n3,q4]
            ·rcases c with c|c|c
             ·linarith only[N,Q,a2,a3,a4,a9,bad62,c,c7,c9,e1,e9,f4,h1,j,j2,n,n3,plusaug23,plusaug24,q4]
             ·linarith only[B,J,N,Q,U,a1,a4,bad62,c,c4,c7,c9,d6,e2,f4,h1,j2,n3,p,plusaug23,plusaug24,r,s3]
             ·linarith only[B,L,N,Q,a2,a4,a8,b0,bad62,c,c4,c7,c8,c9,d6,e1,e2,f4,h1,j2,n,n3,plusaug23,plusaug24]
          ·rcases c with c|c|c
           ·linarith only[B,J,Q,a0,a2,a4,bad62,c,c0,c4,c7,d4,e2,j,j2,p,plusaug23,plusaug24,r]
           ·linarith only[B,J,N,Q,U,a1,a2,a4,bad62,c,c0,c4,c7,d4,d6,e2,j2,p,plusaug23,plusaug24,r,s3]
           ·linarith only[A,B,J,L,N,Q,a2,a4,b0,bad62,c,c0,c4,c7,d0,d6,d7,e2,j,j2,plusaug23,plusaug24,q,q4,r]
       ·rcases c with c|c|c
        ·linarith only[K,Q,a0,a3,b1,b9,bad62,c,d2,d4,e2,e9,j,plusaug23,plusaug24,r]
        ·rcases plusaug89 with plusaug89|plusaug89
         ·linarith only[K,Q,a0,a3,b1,b9,bad62,d2,d4,e2,e9,j,plusaug23,plusaug24,plusaug89,r]
         ·rcases e1 with e1|e1
          ·linarith only[J,L,Q,a1,a3,a4,a9,b1,b9,bad62,c,c7,d2,d6,e1,e2,e9,j,j2,plusaug20,plusaug23,plusaug89]
          ·rcases g8 with g8|g8
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[U,plusaug24,plusaug41]
            ·linarith only[J,Q,a4,b1,b3,b9,c7,d4,g8,j2,plusaug24,plusaug41,r7]
            ·linarith only[Q,U,b1,b9,d6,e1,g8,plusaug24,plusaug41,s3]
           ·linarith only[J,N,Q,a1,a3,b2,b3,bad62,c,c0,d4,e2,e9,g8,j2,p,plusaug23,plusaug24,plusaug89,q,q4,r]
        ·linarith only[J,L,N,Q,a3,a4,b3,bad62,c,c7,d6,d7,e2,e9,j,j2,p,plusaug23,plusaug24,q,q4,r7]
   ·rcases plusaug24 with plusaug24|plusaug24
    ·rcases plusaug56 with plusaug56|plusaug56
     ·rcases a2 with a2|a2
      ·rcases r7 with r7|r7
       ·rcases n3 with n3|n3
        ·rcases j6 with j6|j6
         ·rcases g8 with g8|g8
          ·rcases e1 with e1|e1
           ·rcases b4 with b4|b4
            ·linarith only[a0,a9,b1,b4,b9,d4,e1,e2,g8,h1,j6]
            ·linarith only[U,a0,b1,b4,b9,d4,e1,e2,g8,h1,j6]
           ·rcases C with C|C
            ·linarith only[C,a2,b0,c8,d7,e1,h1,j6,plusaug56,q4,w]
            ·linarith only[C,b0,c8,d7,e1,h1,j6,plusaug56,q4,w]
          ·rcases c with c|c|c
           ·linarith only[M,Q,W,a0,a2,a3,a8,b0,b2,b7,bad62,c,c9,d7,e2,g8,j,j6,n3,plusaug24,q,q4,r,r7]
           ·linarith only[Q,a0,a1,a2,a3,a8,b0,b2,bad62,c,c8,d7,e2,e9,g8,h1,j,j6,plusaug24,plusaug56,q,q4,r7]
           ·rcases C with C|C<;>linarith only[B,C,N,W,a2,a8,b0,b1,b7,b9,bad62,c,c8,c9,d7,e2,g8,j,j6,n,n3,plusaug24,plusaug56,q4]
         ·rcases f4 with f4|f4
          ·rcases c with c|c|c
           ·linarith only[K,Q,a0,a2,a3,b1,b9,bad62,c,c8,d4,d7,e0,e2,e9,f4,j,plusaug24,q4]
           ·linarith only[J,K,N,Q,U,a1,a2,a3,a9,b1,b9,bad62,c,c8,d4,d6,e0,e2,e9,f4,p,plusaug24,q4,s3]
           ·linarith only[K,N,Q,U,a2,a3,a8,b0,b1,b9,bad62,c,c8,d4,d6,e0,e2,e9,f4,n,p,plusaug24,q4,s3]
          ·rcases C with C|C
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[C,Q,a0,a3,b1,b8,b9,bad62,c9,d4,e2,f4,j,j6,p,plusaug24,plusaug56,plusaug89,r,r7]
            ·rcases c with c|c|c
             ·linarith only[c,plusaug89]
             ·rcases plusaug31 with plusaug31|plusaug31
              ·linarith only[C,N,Q,U,a1,a2,a3,b1,b8,b9,bad62,c,c8,d2,d6,e2,e9,plusaug24,plusaug31,plusaug56,q4,s3]
              ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
             ·rcases plusaug31 with plusaug31|plusaug31
              ·linarith only[B,C,N,a2,a8,b0,b1,b9,bad62,c,c8,c9,d2,e2,e9,f4,n,p,plusaug24,plusaug31,plusaug56,q4]
              ·linarith only[C,L,U,W,b7,c,d6,f4,j6,n3,plusaug20,plusaug31,plusaug89,s3]
           ·rcases pluscut4 with pluscut4|pluscut4
            ·rcases plusaug89 with plusaug89|plusaug89
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[C,N,Q,U,a3,a8,b1,b2,b7,b9,bad62,c8,d2,d9,e2,e9,f4,j6,n3,plusaug24,plusaug42,plusaug56,plusaug89,q4,r7]
              ·linarith only[C,Q,a0,a3,a8,b1,b2,b9,bad62,c8,c9,d4,e2,e9,f4,j,p,plusaug24,plusaug42,plusaug56,plusaug89,pluscut4,r7]
              ·linarith only[Q,a3,a8,b1,b2,b9,bad62,d2,d4,e0,e9,f4,j,j6,n,p,plusaug24,plusaug42,plusaug56,plusaug89,q,r7]
             ·rcases c with c|c|c
              ·linarith only[c,plusaug89]
              ·rcases plusaug31 with plusaug31|plusaug31
               ·linarith only[C,N,Q,U,a1,a3,b1,b8,b9,bad62,c,c8,d2,d6,e2,e9,plusaug24,plusaug31,plusaug56,q4,s3]
               ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
              ·rcases plusaug31 with plusaug31|plusaug31
               ·linarith only[B,C,N,Q,a2,a8,b0,b1,b8,b9,bad62,c,c8,c9,e2,e9,f4,n,p,plusaug24,plusaug31,plusaug56,q4]
               ·linarith only[L,U,W,a3,a8,b0,b2,b7,bad62,c,c9,d6,e2,f4,j,j6,n3,plusaug24,plusaug31,plusaug56,plusaug89,r,s3]
            ·linarith only[C,Q,W,a3,b1,b2,b7,b9,c8,n,n3,plusaug20,plusaug56,plusaug8,pluscut4,q4]
        ·rcases e1 with e1|e1
         ·rcases A with A|A
          ·linarith only[A,a9,d4,e1,e2]
          ·rcases c with c|c|c
           ·linarith only[K,Q,a0,a3,b1,b9,bad62,c,d2,d4,e1,e2,e9,j,plusaug24,r]
           ·linarith only[Q,a0,a1,a3,b1,b8,b9,bad62,c,d2,d4,e1,e2,e9,j,plusaug24]
           ·linarith only[A,L,a0,a2,a3,a8,b1,b2,b9,bad62,c,c8,d0,d2,d6,e1,e2,e9,j,n,p,plusaug24,plusaug56,q]
         ·rcases plusaug89 with plusaug89|plusaug89
          ·linarith only[M,Q,a3,bad62,d2,d4,e1,e9,j,plusaug24,plusaug89,q,q4,w]
          ·rcases C with C|C
           ·rcases j6 with j6|j6
            ·linarith only[C,a2,b0,c8,d7,e1,h1,j6,plusaug56,q4,w]
            ·rcases f4 with f4|f4
             ·linarith only[Q,U,W,a2,a9,b1,b7,b9,c8,d6,e0,e9,f4,n,n3,plusaug20,q4,s3]
             ·rcases c with c|c|c
              ·linarith only[c,plusaug89]
              ·linarith only[B,C,J,N,Q,U,a1,a2,a3,b1,b9,bad62,c,c8,c9,d6,e1,e9,f4,p,plusaug24,plusaug56,q4,s3,w]
              ·linarith only[B,C,N,Q,a2,a8,b0,b1,b8,b9,bad62,c,c8,c9,e1,e9,f4,j6,n,p,plusaug24,plusaug56,q4]
           ·rcases j6 with j6|j6
            ·linarith only[C,b0,c8,d7,e1,h1,j6,plusaug56,q4,w]
            ·rcases f4 with f4|f4
             ·linarith only[Q,U,W,a2,a9,b1,b7,b9,c8,d6,e0,e9,f4,n,n3,plusaug20,q4,s3]
             ·rcases c with c|c|c
              ·linarith only[c,plusaug89]
              ·rcases plusaug31 with plusaug31|plusaug31
               ·linarith only[C,N,Q,U,a1,a3,b1,b8,b9,bad62,c,c8,d2,d6,e1,e9,plusaug24,plusaug31,plusaug56,q4,s3]
               ·linarith only[Q,U,a1,a3,bad62,c,d2,d6,e1,e9,j,plusaug24,plusaug31,plusaug89,s3,w]
              ·linarith only[C,N,Q,a3,a8,b0,b1,b2,b9,bad62,c,c8,c9,e1,e9,f4,j6,n,p,plusaug24,plusaug56,plusaug89,q4]
       ·rcases plusaug89 with plusaug89|plusaug89
        ·rcases e1 with e1|e1
         ·linarith only[K,Q,a0,a3,b1,b9,bad62,d2,d4,e1,e2,e9,j,plusaug24,plusaug89,r]
         ·linarith only[M,Q,a3,bad62,d2,d4,e1,e9,j,plusaug24,plusaug89,q,q4,w]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·linarith only[M,N,Q,a1,a3,b1,b2,b3,b8,b9,bad62,c,e2,e9,plusaug24,plusaug31,plusaug56,q,q4]
          ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
         ·linarith only[M,N,Q,a2,a3,a8,b1,b2,b9,bad62,c,c8,d7,e2,e9,j,p,plusaug24,plusaug56,q,q4,r7]
      ·rcases plusaug89 with plusaug89|plusaug89
       ·rcases e1 with e1|e1
        ·linarith only[K,Q,a0,a3,b1,b9,bad62,d2,d4,e1,e2,e9,j,plusaug24,plusaug89,r]
        ·linarith only[M,Q,a3,bad62,d2,d4,e1,e9,j,plusaug24,plusaug89,q,q4,w]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·linarith only[M,N,Q,a1,a3,b1,b2,b3,b8,b9,bad62,c,e2,e9,plusaug24,plusaug31,plusaug56,q,q4]
         ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
        ·rcases A with A|A
         ·rcases e1 with e1|e1
          ·linarith only[A,a9,d4,e1,e2]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases g8 with g8|g8
            ·linarith only[A,N,a2,a3,a8,a9,b0,b2,b8,bad62,c,d7,e1,e9,g8,p,plusaug24,plusaug31,q,q4]
            ·rcases b4 with b4|b4
             ·rcases c4 with c4|c4
              ·linarith only[A,B,N,a2,a4,a8,b0,b4,bad62,c,c4,c7,d7,e2,j,p,plusaug20,plusaug24,plusaug31,q,q4]
              ·linarith only[A,B,L,N,U,a2,a8,a9,b4,bad62,c,c4,d6,d7,e9,g8,j,p,plusaug24,q,q4,w]
             ·rcases c4 with c4|c4
              ·linarith only[A,B,L,N,U,a2,a4,a8,b0,b4,bad62,c,c4,c7,d6,d7,e2,j,p,plusaug20,plusaug24,plusaug31,q,q4]
              ·linarith only[A,B,L,U,a0,a2,a8,b4,bad62,c,c4,d6,d7,e9,g8,j,p,plusaug24,plusaug31,q,q4,w]
           ·linarith only[A,L,U,a3,a9,b0,bad62,c,d2,d6,e1,e9,j,p,plusaug24,plusaug31,plusaug89,q,q4]
         ·rcases j6 with j6|j6
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases e1 with e1|e1
            ·linarith only[A,L,a0,a3,b1,b8,b9,bad62,c,d0,d6,d7,e1,e2,h1,j,j6,plusaug24,q,q4]
            ·rcases C with C|C
             ·rcases b4 with b4|b4
              ·rcases g8 with g8|g8
               ·linarith only[M,a9,b1,b4,b8,b9,e1,g8,h1,j6,plusaug31,w]
               ·rcases c4 with c4|c4
                ·linarith only[A,B,C,J,L,N,a4,bad62,c,c4,c7,d0,d6,d7,g8,h1,j,j6,p,plusaug24,plusaug31,q,q4,w]
                ·linarith only[B,M,a2,a3,a8,a9,b4,bad62,c,c4,d7,e1,h1,j,j6,p,plusaug24,q,q4,w]
              ·rcases g8 with g8|g8
               ·linarith only[A,M,b1,b4,b8,b9,e1,g8,h1,j6,plusaug31,w]
               ·rcases c2 with c2|c2
                ·rcases c4 with c4|c4
                 ·linarith only[A,B,C,J,L,N,a4,bad62,c,c2,c4,c7,c9,d0,d6,d7,g8,h1,j,j6,p,plusaug24,plusaug31,q,q4,r]
                 ·rcases pluscut14 with pluscut14|pluscut14
                  ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                    ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c2,c4,d6,d7,g8,h1,j6,plusadv12,plusaug24,plusaug31,plusaug41,q,q4]
                    ·linarith only[A,B,C,J,L,N,U,a3,b0,bad62,c,c4,d6,d7,g8,j,plusadv12,plusaug24,plusaug31,plusaug41,q,q4]
                    ·linarith only[A,L,M,N,a3,b1,b4,b9,bad62,c,d6,d7,j,plusadv12,plusaug24,plusaug41,q,q4,w]
                    ·linarith only[A,M,Q,a3,b8,bad62,c,d7,e1,h1,j6,p,plusadv12,plusaug24,plusaug41,q,q4,w]
                   ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c2,c4,d0,d6,d7,g8,h1,j6,plusaug24,plusaug41,pluscut14,q,q4]
                   ·linarith only[A,B,C,J,L,M,a3,b4,bad62,c,c4,d6,d7,e1,h1,j,j6,p,plusaug24,plusaug41,q,q4]
                  ·linarith only[A,B,C,J,L,b1,b9,bad62,c,c4,d0,d6,d7,e1,j,p,plusaug24,pluscut14,q,q4,w]
                ·linarith only[A,L,N,a3,b4,bad62,c,c2,d0,d6,d7,h1,j,j6,p,plusaug24,q,q4,w]
             ·linarith only[A,B,C,L,b1,b9,bad62,c,c8,c9,d0,d6,d7,e1,e9,h1,j,j6,n,plusaug24,plusaug31,plusaug56,q4,w]
           ·linarith only[A,L,U,a0,a3,b0,bad62,c,d2,d6,e9,h1,j,j6,plusaug24,plusaug31,plusaug89,q,q4,w]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases C with C|C
            ·rcases f4 with f4|f4
             ·rcases c4 with c4|c4
              ·rcases g8 with g8|g8
               ·linarith only[a2,a4,b1,b9,c4,c7,e0,f4,g8,plusaug31]
               ·rcases m4 with m4|m4
                ·rcases pluscut4 with pluscut4|pluscut4
                 ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[A,B,C,J,K,L,N,a4,bad62,c,c4,c7,d0,d6,d7,e0,g8,j6,m4,plusadv12,plusaug24,plusaug31,plusparA2,q,q4,r]
                   ·linarith only[A,K,L,N,U,a3,bad62,c,d6,e0,e9,g8,j,j6,m4,plusadv12,plusaug24,plusaug31,q,q4,r]
                   ·linarith only[A,B,C,J,K,L,N,a4,b1,b9,bad62,c,c4,c7,d0,d6,d7,e0,g8,j6,m4,plusadv12,plusaug24,pluscut4,plusparA2,q,r]
                   ·linarith only[A,B,Q,U,a2,a4,a8,bad62,c,c4,c7,d7,e0,f4,p,plusadv12,plusaug20,plusaug24,plusaug31,pluscut4,plusparA2,q,q4,w]
                  ·linarith only[A,B,L,N,a2,a4,a8,b0,b1,b9,bad62,c,c4,c7,c9,d0,d6,d7,f4,j6,m4,p,plusaug24,pluscut4,plusparA2,q,r]
                  ·linarith only[A,B,J,L,a4,bad62,c,c4,c7,d0,d6,d7,e0,f4,g8,p,plusaug24,plusaug31,pluscut4,plusparA2,q,q4,w]
                 ·linarith only[A,B,C,J,L,N,a4,b1,b9,bad62,c,c4,c7,d0,d2,d6,e0,j,j6,m4,n,p,plusaug24,pluscut4,q,q4]
                ·linarith only[B,C,J,K,N,a4,bad62,c,c4,c7,d7,e0,e2,g8,j,m4,n,p,plusaug24,plusaug31,q,q4,r]
              ·linarith only[a2,c4,e0,f4]
             ·rcases m4 with m4|m4
              ·rcases pluscut25 with pluscut25|pluscut25
               ·rcases b4 with b4|b4
                ·linarith only[L,U,a8,a9,b1,b4,b9,d6,f4,h1,m4,plusaug20,pluscut25,w]
                ·linarith only[L,U,a9,b4,d6,h1,m4,plusaug20,pluscut25,w]
               ·rcases g8 with g8|g8
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[C,J,L,b1,b9,d0,d6,f4,g8,j6,m4,p,plusadv12,plusaug31,plusaug56,pluscut25]
                 ·linarith only[A,C,L,N,U,a3,b1,b9,bad62,c,d2,d6,e9,f4,g8,j6,m4,plusadv12,plusaug24,plusaug31,plusaug56,s3]
                 ·linarith only[A,C,L,N,a3,b1,b2,b9,bad62,c,d0,d2,d6,e9,f4,g8,j6,m4,plusadv12,plusaug24,plusaug31,plusaug56,pluscut25]
                 ·linarith only[A,C,Q,U,a3,a8,b1,b8,b9,bad62,c,d2,e9,f4,g8,j6,m4,n,p,plusadv12,plusaug24,plusaug56,q]
                ·rcases b4 with b4|b4
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[B,C,L,N,a8,b4,bad62,c,c9,d0,d6,f4,g8,h1,j6,m4,p,plusadv12,plusaug24,plusaug31,r,w]
                  ·linarith only[B,C,L,N,U,a8,b4,bad62,c,c9,d2,d6,e9,f4,g8,j,j6,m4,plusadv12,plusaug24,plusaug31,q,q4,r]
                  ·linarith only[B,C,L,N,a8,b1,b4,b9,bad62,c,d0,d6,f4,j6,m4,n,plusadv12,plusaug24,plusaug56,pluscut25,q,w]
                  ·linarith only[A,Q,U,a3,a8,a9,b1,b4,b9,bad62,c,f4,h1,j6,m4,n,p,plusadv12,plusaug24,q]
                 ·rcases pluscut4 with pluscut4|pluscut4
                  ·linarith only[B,C,L,N,U,a8,b4,bad62,c,d6,d7,f4,g8,j,j6,m4,p,plusaug20,plusaug24,pluscut4,q]
                  ·rcases e1 with e1|e1
                   ·linarith only[A,L,a3,a8,a9,b1,b8,b9,bad62,c,d0,d6,e1,e2,f4,j,j6,n,p,plusaug24,q]
                   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                    ·linarith only[A,B,C,J,L,N,b1,b4,b9,bad62,c,d0,d2,d6,e1,f4,j6,n,p,plusadv12,plusaug24,plusaug56,pluscut4]
                    ·linarith only[A,B,C,J,L,N,U,b7,bad62,c,c0,d2,d6,d9,f4,g8,j6,m4,n,plusadv12,plusaug24,plusaug31,plusaug56,pluscut4,q4,r]
                    ·linarith only[B,C,L,N,a8,b1,b4,b9,bad62,c,d0,d6,e1,f4,j6,m4,n,plusadv12,plusaug24,plusaug56,q,w]
                    ·linarith only[C,Q,U,a3,a8,b4,b8,bad62,c,e1,f4,j6,n,p,plusadv12,plusaug20,plusaug24,plusaug56,q,w]
              ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
               ·linarith only[C,N,Q,U,a3,b1,b8,b9,bad62,c,d7,e2,f4,j6,m4,p,plusaug24,plusaug42,plusaug56,q,q4]
               ·rcases r7 with r7|r7
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[B,C,J,L,N,a3,b1,b9,bad62,c,c9,d0,d2,d6,e2,e9,f4,p,plusadv12,plusaug24,plusaug31,plusaug42,r,r7]
                 ·linarith only[C,L,U,a3,a8,b1,b9,bad62,c,d2,d6,e2,e9,f4,j,j6,n,plusadv12,plusaug24,plusaug31,plusaug42,plusaug56,plusaug89,q]
                 ·linarith only[C,L,N,a3,b1,b8,b9,bad62,c,d0,d6,d7,e2,f4,j6,m4,p,plusadv12,plusaug24,plusaug56,q,q4]
                 ·linarith only[C,Q,U,a3,a8,b1,b8,b9,bad62,c,d7,e2,f4,j6,m4,n,p,plusadv12,plusaug24,plusaug56,q,q4]
                ·linarith only[M,N,Q,a3,b1,b8,b9,bad62,c,d7,e2,j,p,plusaug24,q,q4,r7]
               ·linarith only[C,N,Q,a3,a8,b1,b8,b9,bad62,c,d7,f4,j6,m4,n,p,plusaug24,plusaug42,plusaug56,q,q4]
            ·linarith only[B,C,N,a2,a8,b0,b1,b9,bad62,c,c8,d2,e2,e9,n,p,plusaug24,plusaug31,plusaug56,q,q4]
           ·rcases e1 with e1|e1
            ·linarith only[A,L,b1,b9,c,d6,e1,e2,plusaug20,plusaug31,plusaug89]
            ·linarith only[K,L,U,a3,b0,bad62,c,d2,d6,e0,e1,e9,j,j6,p,plusaug24,plusaug31,plusaug89,r,w]
     ·rcases b4 with b4|b4
      ·rcases r7 with r7|r7
       ·rcases a2 with a2|a2
        ·rcases plusaug89 with plusaug89|plusaug89
         ·rcases e1 with e1|e1
          ·linarith only[B,Q,a0,b1,b8,b9,bad62,d2,d4,e1,e2,e9,j,n,plusaug24,plusaug56,plusaug89,q]
          ·linarith only[B,M,Q,a2,a8,b4,b7,bad62,c0,d2,d4,d6,d9,e1,e9,j,p,plusaug24,plusaug56,plusaug89,q4,r7,s3,w]
         ·rcases e1 with e1|e1
          ·rcases c with c|c|c
           ·linarith only[c,plusaug89]
           ·linarith only[B,Q,W,a1,b1,b7,b8,b9,bad62,c,c0,e1,e2,j,n,plusaug20,plusaug24,plusaug56,plusaug89,q,r]
           ·linarith only[B,Q,a2,a8,a9,b1,b4,b8,b9,bad62,c,c8,d2,e1,e2,e9,j,n,p,plusaug24,plusaug56,plusaug89]
          ·rcases j6 with j6|j6
           ·linarith only[a2,a8,b0,b4,c8,d7,e1,h1,j6,q4,r7,w]
           ·rcases g8 with g8|g8
            ·rcases c with c|c|c
             ·linarith only[c,plusaug89]
             ·rcases plusaug31 with plusaug31|plusaug31
              ·linarith only[B,N,Q,U,a1,a2,a8,b1,b4,b8,b9,bad62,c,c8,d2,d6,e2,e9,p,plusaug24,plusaug31,plusaug56,q4,r7,s3]
              ·linarith only[Q,U,a1,a3,bad62,c,d2,d6,e1,e9,j,plusaug24,plusaug31,plusaug89,s3,w]
             ·rcases plusaug31 with plusaug31|plusaug31
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[B,N,a2,a8,b1,b4,b8,b9,bad62,c,c8,d2,e9,g8,p,plusadv12,plusaug24,plusaug31,plusaug41,plusaug56,q,q4,w]
                ·linarith only[B,L,N,U,a3,b1,b4,b9,bad62,c,d2,d6,e0,e1,e9,j6,plusadv12,plusaug24,plusaug31,plusaug56,q,q4,s3]
                ·linarith only[B,L,N,a2,a8,b1,b4,b8,b9,bad62,c,c8,d6,d7,e0,e9,j6,plusadv12,plusaug24,plusaug31,plusaug41,plusaug56,q,q4,r7]
                ·linarith only[B,Q,U,a2,a8,b1,b4,b8,b9,bad62,c,c8,d2,e0,e1,e9,j6,n,p,plusadv12,plusaug24,plusaug56,q,w]
               ·linarith only[B,N,Q,a2,a8,b1,b4,b8,b9,bad62,c,c8,d2,e9,p,plusaug24,plusaug31,plusaug41,plusaug56,q,q4,w]
               ·linarith only[B,N,Q,a2,a8,b1,b4,b8,b9,bad62,c,c8,d2,e1,e9,p,plusaug24,plusaug31,plusaug41,plusaug56,q4,r7]
              ·linarith only[B,L,U,b0,b4,bad62,c,d2,d6,e1,e9,j,p,plusaug24,plusaug31,plusaug56,plusaug89,s3,w]
            ·rcases c with c|c|c
             ·linarith only[c,plusaug89]
             ·linarith only[B,N,Q,U,a1,a2,a8,b4,bad62,c,c8,d2,d4,d6,e9,g8,j,p,plusaug20,plusaug24,plusaug56,q4,r7,s3]
             ·linarith only[B,N,W,a2,a8,b4,b7,bad62,c,c0,c8,d7,e0,e1,g8,j6,n,p,plusaug24,plusaug56,q,q4]
        ·rcases j6 with j6|j6
         ·rcases c with c|c|c
          ·linarith only[B,Q,a0,a2,a8,b1,b4,b8,b9,bad62,c,c9,d4,h1,j,j6,plusaug24,plusaug56,r,r7,w]
          ·linarith only[B,Q,a0,a1,a2,a8,b1,b4,b8,b9,bad62,c,c9,d4,h1,j,j6,plusaug24,plusaug56,r,r7,w]
          ·linarith only[B,M,Q,a0,a2,a8,b1,b4,b8,b9,bad62,c,h1,j,j6,n,plusaug24,plusaug56,q,w]
         ·rcases plusaug89 with plusaug89|plusaug89
          ·rcases e1 with e1|e1
           ·linarith only[B,Q,a0,b1,b8,b9,bad62,d2,d4,e1,e2,e9,j,n,plusaug24,plusaug56,plusaug89,q]
           ·linarith only[B,Q,b4,b7,b8,bad62,c0,d2,d4,d6,d9,e0,e1,e9,j,j6,p,plusaug24,plusaug56,plusaug89,r,r7,s3,w]
          ·rcases c with c|c|c
           ·linarith only[c,plusaug89]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[B,N,Q,U,a1,a2,a8,b1,b4,b8,b9,bad62,c,d2,d6,e2,e9,p,plusaug24,plusaug31,plusaug56,r7,s3]
            ·linarith only[U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·rcases c2 with c2|c2
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[B,L,N,a2,a8,b1,b4,b8,b9,bad62,c,c2,d6,e9,p,plusadv12,plusaug24,plusaug31,plusaug41,plusaug56,q,q4,r7]
               ·linarith only[B,L,N,U,a2,a8,b1,b4,b8,b9,bad62,c,d2,d6,e0,e2,e9,j,j6,plusadv12,plusaug24,plusaug31,plusaug56]
               ·linarith only[B,L,N,a2,a8,b1,b4,b8,b9,bad62,c,d6,d7,e0,j,j6,plusadv12,plusaug24,plusaug41,plusaug56,q,q4,r7]
               ·linarith only[B,Q,U,a2,a8,b1,b4,b8,b9,bad62,c,e0,j6,n,p,plusadv12,plusaug24,plusaug41,plusaug56,q,r7]
              ·linarith only[B,N,Q,a2,a8,b1,b4,b8,b9,bad62,c,c2,d2,e9,p,plusaug24,plusaug31,plusaug41,plusaug56,r7]
              ·linarith only[B,N,Q,a2,a8,b1,b4,b8,b9,bad62,c,j,n,p,plusaug24,plusaug41,plusaug56,q,r7]
             ·linarith only[B,N,Q,a2,a8,b1,b4,b8,b9,bad62,c,c2,d7,n,p,plusaug24,plusaug56,q,q4,w]
            ·linarith only[B,L,U,W,a2,a8,b4,b7,b8,bad62,c,c0,d6,j,p,plusaug24,plusaug31,plusaug56,plusaug89,r,s3,w]
       ·rcases e1 with e1|e1
        ·rcases c with c|c|c
         ·linarith only[B,Q,a0,b1,b8,b9,bad62,c,d2,d4,e1,e2,e9,j,n,plusaug24,plusaug56,q]
         ·linarith only[B,Q,W,a0,a1,b1,b7,b8,b9,bad62,c,c0,d4,e1,e2,j,n,plusaug24,plusaug56,q,r]
         ·linarith only[B,M,Q,b1,b8,b9,bad62,c,d7,e1,e2,j,n,p,plusaug24,plusaug56,q,q4,r7]
        ·rcases plusaug89 with plusaug89|plusaug89
         ·linarith only[B,M,Q,a0,a3,bad62,d2,d4,e1,e9,j,n,plusaug24,plusaug56,plusaug89,q,w]
         ·rcases c with c|c|c
          ·linarith only[c,plusaug89]
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases pluscut25 with pluscut25|pluscut25
            ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d6,e2,e9,plusaug24,plusaug31,plusaug56,pluscut25,q,q4,s3]
            ·linarith only[M,N,Q,a1,a3,b1,b8,b9,bad62,c,e2,e9,n,plusaug24,plusaug31,pluscut25,q,q4]
           ·linarith only[Q,U,a1,a3,bad62,c,d2,d6,e1,e9,j,plusaug24,plusaug31,plusaug89,s3,w]
          ·linarith only[M,N,Q,a3,b8,bad62,c,d7,e1,e2,j,p,plusaug24,q,q4,r7]
      ·rcases e1 with e1|e1
       ·rcases A with A|A
        ·linarith only[A,a9,d4,e1,e2]
        ·rcases c with c|c|c
         ·linarith only[B,Q,a0,b1,b8,b9,bad62,c,d2,d4,e1,e2,e9,j,n,plusaug24,plusaug56,q]
         ·linarith only[B,Q,W,a0,a1,b1,b7,b8,b9,bad62,c,c0,d4,e1,e2,j,n,plusaug24,plusaug56,q,r]
         ·linarith only[A,B,L,a0,a9,b1,b8,b9,bad62,c,d0,d6,e1,e2,j,n,p,plusaug24,plusaug56,q]
       ·rcases plusaug89 with plusaug89|plusaug89
        ·linarith only[B,M,Q,a0,a3,bad62,d2,d4,e1,e9,j,n,plusaug24,plusaug56,plusaug89,q,w]
        ·rcases g8 with g8|g8
         ·rcases r7 with r7|r7
          ·rcases c with c|c|c
           ·linarith only[c,plusaug89]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[B,N,Q,U,a1,a3,b1,b4,b8,b9,bad62,c,d2,e1,e9,n,p,plusaug24,plusaug31,plusaug56,q,r7]
            ·linarith only[Q,U,a1,a3,bad62,c,d2,d6,e1,e9,j,plusaug24,plusaug31,plusaug89,s3,w]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
             ·rcases j6 with j6|j6
              ·linarith only[M,U,b4,b8,e1,g8,h1,j6,plusaug31,w]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[B,M,N,b1,b4,b8,b9,bad62,c,d7,g8,n,p,plusadv12,plusaug24,plusaug31,plusaug41,plusaug56,q,q4,w]
               ·linarith only[L,N,U,a3,b1,b4,b9,bad62,c,d2,d6,e0,e1,e9,g8,j6,plusadv12,plusaug24,plusaug31,s3]
               ·linarith only[L,N,a3,b1,b4,b9,bad62,c,d6,e0,e1,e9,g8,j6,plusadv12,plusaug24,plusaug31,plusaug41,q,q4,r7]
               ·linarith only[B,Q,U,b1,b4,b8,b9,bad62,c,d2,e0,e1,e9,g8,j6,n,p,plusadv12,plusaug24,plusaug41,plusaug56,q]
             ·linarith only[M,U,b1,b4,b8,b9,g8,plusaug31,plusaug41,w]
             ·linarith only[B,L,N,U,b1,b4,b9,bad62,c,d2,d6,e1,e9,g8,n,p,plusaug24,plusaug31,plusaug41,plusaug56,q,r7]
            ·linarith only[U,b0,c,d6,e1,g8,p,plusaug31,plusaug89,s3,w]
          ·rcases c with c|c|c
           ·linarith only[c,plusaug89]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·rcases pluscut25 with pluscut25|pluscut25
             ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d6,e2,e9,plusaug24,plusaug31,plusaug56,pluscut25,q,q4,s3]
             ·linarith only[M,N,Q,a1,a3,b1,b8,b9,bad62,c,e2,e9,n,plusaug24,plusaug31,pluscut25,q,q4]
            ·linarith only[Q,U,a1,a3,bad62,c,d2,d6,e1,e9,j,plusaug24,plusaug31,plusaug89,s3,w]
           ·linarith only[M,N,Q,a3,b8,bad62,c,d7,e1,g8,j,p,plusaug24,plusaug89,q,q4,r7]
         ·rcases c with c|c|c
          ·linarith only[c,plusaug89]
          ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d6,d7,e2,e9,g8,j,plusaug24,q,q4,s3]
          ·rcases A with A|A
           ·linarith only[A,B,L,U,a9,b0,b4,bad62,c,d6,d7,e1,e9,g8,j,p,plusaug24,plusaug56,q,q4]
           ·rcases c2 with c2|c2
            ·rcases r7 with r7|r7
             ·rcases j6 with j6|j6
              ·rcases C with C|C
               ·rcases pluscut14 with pluscut14|pluscut14
                ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[A,B,C,J,L,M,N,bad62,c,c2,d6,d7,g8,h1,j6,plusadv12,plusaug24,plusaug41,plusaug56,pluscut14,q,q4,r7]
                  ·linarith only[A,B,C,J,L,b0,bad62,c,c2,d6,d7,g8,h1,j,j6,plusadv12,plusaug24,plusaug41,plusaug56,pluscut14,q,q4,r7]
                  ·linarith only[A,B,C,J,L,M,N,b1,b4,b9,bad62,c,d6,d7,j,plusadv12,plusaug24,plusaug41,plusaug56,q,q4,w]
                  ·linarith only[A,B,C,J,M,Q,b8,bad62,c,d7,e1,h1,j6,p,plusadv12,plusaug24,plusaug41,plusaug56,q,q4,w]
                 ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c2,d0,d6,d7,g8,h1,j6,plusaug24,plusaug41,plusaug56,pluscut14,q,q4]
                 ·linarith only[A,B,C,J,L,N,b4,bad62,c,d6,d7,e1,h1,j,j6,plusaug24,plusaug41,plusaug56,pluscut14,q,q4,r7]
                ·linarith only[A,B,C,J,L,M,bad62,c,d0,d6,d7,e1,j,n,p,plusaug24,plusaug56,pluscut14,q,q4,w]
               ·linarith only[A,B,C,L,N,b1,b4,b9,bad62,c,c8,d0,d6,d7,g8,h1,j,j6,n,p,plusaug24,q,q4,w]
              ·rcases a2 with a2|a2
               ·linarith only[A,B,L,N,U,a2,a8,b4,bad62,c,c8,d6,d7,e0,e1,g8,j,j6,n,p,plusaug24,plusaug56,q,q4]
               ·rcases pluscut4 with pluscut4|pluscut4
                ·linarith only[B,L,N,U,a2,a8,b4,bad62,c,d6,d7,e0,g8,j,j6,p,plusaug24,plusaug56,pluscut4,q,q4,r7]
                ·rcases C with C|C
                 ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                  ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                    ·linarith only[A,B,C,J,L,N,U,b7,bad62,c,c0,d2,d6,d9,e0,g8,j6,n,p,plusadv12,plusaug24,plusaug41,pluscut4,plusparA2,q4,r]
                    ·linarith only[A,B,C,J,L,U,b0,b4,b7,bad62,c,c0,d6,d9,e0,g8,j,j6,p,plusadv12,plusaug24,plusaug41,pluscut4,q4,r]
                    ·linarith only[B,L,N,b1,b8,b9,bad62,c,d6,d7,e0,e1,j6,n,plusadv12,plusaug24,plusaug41,plusaug56,plusparA2,q,q4,r7]
                    ·linarith only[B,Q,U,a2,a8,b8,bad62,c,d7,e0,e1,j6,n,p,plusadv12,plusaug24,plusaug41,plusaug56,plusparA2,q,q4]
                   ·linarith only[A,B,C,J,L,N,bad62,c,c2,d0,d2,d6,e0,g8,j6,n,p,plusaug24,plusaug41,plusaug56,pluscut4,plusparA2,q4]
                   ·linarith only[A,B,C,J,L,N,U,b4,bad62,c,d6,d7,e1,j,n,p,plusaug24,plusaug41,plusaug56,q,q4]
                  ·linarith only[A,B,C,J,L,N,U,b1,b4,b9,bad62,c,c2,d6,d7,n,p,plusaug24,plusaug56,plusparA2,q,q4]
                  ·linarith only[A,B,L,U,a2,a8,b4,b8,bad62,c,d6,e0,e1,j6,n,p,plusaug24,plusaug56,plusparA2,q,w]
                 ·linarith only[A,B,C,L,N,b1,b4,b9,bad62,c,c8,d0,d2,d6,e0,e1,g8,j6,n,p,plusaug24,plusaug56,pluscut4,q]
             ·linarith only[M,N,Q,a3,b8,bad62,c,d7,e1,e2,j,p,plusaug24,q,q4,r7]
            ·linarith only[A,B,L,N,U,a3,b4,bad62,c,c2,d6,d7,j,n,p,plusaug24,plusaug56,q,q4,w]
    ·rcases e1 with e1|e1
     ·rcases A with A|A
      ·linarith only[A,a9,d4,e1,e2]
      ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
       ·linarith only[U,plusaug24,plusaug42]
       ·rcases plusaug56 with plusaug56|plusaug56
        ·rcases j2 with j2|j2
         ·rcases C with C|C
          ·rcases n3 with n3|n3
           ·rcases g8 with g8|g8
            ·rcases pluscut14 with pluscut14|pluscut14
             ·rcases f4 with f4|f4
              ·linarith only[J,L,U,W,a9,b7,d6,e0,f4,j2,p,plusaug24]
              ·rcases plusaug29 with plusaug29|plusaug29
               ·linarith only[b1,b8,b9,e1,e2,plusaug20,plusaug29,plusaug42,pluscut14]
               ·rcases c with c|c|c
                ·linarith only[C,Q,U,a3,b8,bad62,c,c9,d6,e2,f4,j,plusaug24,plusaug29,plusaug42,plusaug56,pluscut14,r,s3]
                ·linarith only[C,Q,a1,a3,b1,b8,b9,bad62,c,c9,e1,e2,f4,j,plusaug20,plusaug29,plusaug42,plusaug56,pluscut14,r]
                ·linarith only[A,L,a3,a9,b1,b9,bad62,c,d0,d6,e1,e2,g8,j,n,p,plusaug24,plusaug29,plusaug42,q]
             ·rcases c with c|c|c
              ·linarith only[B,C,J,Q,W,a0,a3,b7,bad62,c,d2,d4,e2,e9,j,j2,p,plusaug23,plusaug24,plusaug8]
              ·rcases c1 with c1|c1|c1
               ·linarith only[Q,a1,a3,b1,b8,b9,bad62,c,c1,d2,d4,e1,e2,e9,j,plusaug24]
               ·linarith only[b1,b9,c1,e1,e2,plusaug20]
               ·linarith only[a1,a3,b1,b8,b9,bad62,c,c1,d2,d4,e1,e2,e9,j,plusaug23,plusaug24]
              ·linarith only[B,C,J,W,a0,b1,b7,b9,bad62,c,d2,e2,e9,g8,j,j2,n3,p,plusaug23,plusaug24,pluscut14]
            ·rcases c with c|c|c
             ·linarith only[B,C,W,a0,b7,bad62,c,e1,e2,e9,g8,j,j2,n,n3,plusaug23,plusaug24,q,q4]
             ·linarith only[B,C,W,a0,a1,b7,bad62,c,d2,e1,e2,e9,g8,j,j2,n,n3,plusaug20,plusaug23,q]
             ·rcases c1 with c1|c1|c1
              ·linarith only[A,L,W,a3,a8,a9,b1,b7,b9,bad62,c,c1,d0,d6,e1,e2,j,j2,n,p,plusaug24,q]
              ·linarith only[b1,b9,c1,e1,e2,plusaug20]
              ·linarith only[A,L,W,a3,a8,a9,b1,b7,b9,bad62,c,c1,d0,d6,e1,e2,j,j2,n,plusaug23,plusaug24,q]
           ·rcases g8 with g8|g8
            ·rcases pluscut14 with pluscut14|pluscut14
             ·rcases f4 with f4|f4
              ·linarith only[J,L,U,W,a9,b7,d6,e0,f4,j2,p,plusaug24]
              ·rcases plusaug29 with plusaug29|plusaug29
               ·linarith only[b1,b8,b9,e1,e2,plusaug20,plusaug29,plusaug42,pluscut14]
               ·rcases c with c|c|c
                ·linarith only[C,Q,U,a3,b8,bad62,c,c9,d6,e2,f4,j,plusaug24,plusaug29,plusaug42,plusaug56,pluscut14,r,s3]
                ·linarith only[C,Q,a1,a3,b1,b8,b9,bad62,c,c9,e1,e2,f4,j,plusaug20,plusaug29,plusaug42,plusaug56,pluscut14,r]
                ·linarith only[A,L,a3,a9,b1,b9,bad62,c,d0,d6,e1,e2,g8,j,n,p,plusaug24,plusaug29,plusaug42,q]
             ·rcases c with c|c|c
              ·linarith only[Q,W,a0,a3,b7,bad62,c,d2,d4,e2,e9,j,n3,plusaug23,plusaug24,plusaug8]
              ·rcases c1 with c1|c1|c1
               ·linarith only[Q,a1,a3,b1,b8,b9,bad62,c,c1,d2,d4,e1,e2,e9,j,plusaug24]
               ·linarith only[b1,b9,c1,e1,e2,plusaug20]
               ·linarith only[a1,a3,b1,b8,b9,bad62,c,c1,d2,d4,e1,e2,e9,j,plusaug23,plusaug24]
              ·linarith only[B,C,J,W,a0,b1,b7,b9,bad62,c,d2,e2,e9,g8,j,j2,n3,p,plusaug23,plusaug24,pluscut14]
            ·rcases c with c|c|c
             ·linarith only[B,C,W,a0,b7,bad62,c,e1,e2,e9,g8,j,j2,n,n3,plusaug23,plusaug24,q,q4]
             ·linarith only[B,C,W,a0,a1,b7,bad62,c,d2,e1,e2,e9,g8,j,j2,n,n3,plusaug23,q,q4]
             ·rcases c1 with c1|c1|c1
              ·linarith only[A,L,W,a3,a8,a9,b1,b7,b9,bad62,c,c1,d0,d6,e1,e2,j,j2,n,p,plusaug24,q]
              ·linarith only[b1,b9,c1,e1,e2,plusaug20]
              ·linarith only[A,L,W,a3,a8,a9,b1,b7,b9,bad62,c,c1,d0,d6,e1,e2,j,j2,n,plusaug23,plusaug24,q]
          ·rcases c with c|c|c
           ·linarith only[B,C,Q,a3,bad62,c,c8,d2,d4,e2,e9,j,n,plusaug23,plusaug24,plusaug8]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[B,C,Q,a3,bad62,c8,d2,d4,e2,e9,j,n,plusaug23,plusaug24,plusaug8,plusaug89]
            ·linarith only[C,a1,a9,b1,b8,b9,c,c8,e1,e2,n,plusaug20,plusaug56,plusaug89]
           ·rcases c1 with c1|c1|c1
            ·linarith only[B,C,L,U,W,a8,a9,b1,b7,b9,bad62,c,c1,c8,d2,d6,e1,e2,e9,j,j2,n,p,plusaug24,plusaug42,plusaug56]
            ·linarith only[b1,b9,c1,e1,e2,plusaug20]
            ·linarith only[B,C,L,U,W,a8,a9,b1,b7,b9,bad62,c,c1,c8,d2,d6,e1,e2,e9,j,j2,n,plusaug23,plusaug24,plusaug42,plusaug56]
         ·rcases c with c|c|c
          ·linarith only[K,Q,a0,a3,b1,b9,bad62,c,d2,d4,e2,e9,j,plusaug23,plusaug24,r]
          ·rcases c1 with c1|c1|c1
           ·linarith only[J,Q,a1,a3,a4,a9,b1,b9,bad62,c,c1,c7,d2,d4,e1,e2,e9,j,j2,p,plusaug24]
           ·linarith only[b1,b9,c1,e1,e2,plusaug20]
           ·linarith only[J,L,U,a1,a3,a4,a9,b1,b9,bad62,c,c1,c7,d2,d4,d6,e1,e2,e9,j,j2,plusaug23,plusaug24]
          ·rcases plusaug89 with plusaug89|plusaug89
           ·linarith only[K,Q,a0,a3,b1,b9,bad62,c,d2,e2,e9,j,p,plusaug23,plusaug24,plusaug42,plusaug89,r]
           ·rcases plusaug29 with plusaug29|plusaug29
            ·linarith only[L,U,c,d6,plusaug20,plusaug29,plusaug42,plusaug89]
            ·rcases c4 with c4|c4
             ·linarith only[A,B,K,L,U,a4,b1,b9,bad62,c,c4,c7,d2,d6,e1,e2,e9,j,n,p,plusaug24,plusaug29,plusaug42,q,r]
             ·linarith only[A,B,J,L,a4,a9,b1,b9,bad62,c,c4,c7,d0,d6,e1,e2,j,j2,n,p,plusaug24,plusaug29,q]
        ·rcases c with c|c|c
         ·linarith only[B,Q,W,a0,b1,b7,b8,b9,bad62,c,c0,d4,e2,j,n,plusaug23,plusaug24,plusaug56,q,r]
         ·rcases c1 with c1|c1|c1
          ·linarith only[Q,W,a1,a3,b1,b7,b8,b9,bad62,c,c0,c1,d4,e1,e2,j,plusaug24,plusaug56,r]
          ·linarith only[b1,b9,c1,e1,e2,plusaug20]
          ·linarith only[B,a1,b1,b8,b9,bad62,c,c1,d2,d4,e1,e2,e9,j,n,plusaug23,plusaug24,plusaug56,q]
         ·rcases c1 with c1|c1|c1
          ·linarith only[A,B,L,a9,b1,b8,b9,bad62,c,c1,d0,d6,e1,e2,j,n,p,plusaug24,plusaug56,q]
          ·linarith only[b1,b9,c1,e1,e2,plusaug20]
          ·linarith only[A,B,L,a9,b1,b8,b9,bad62,c,c1,d6,e1,e2,j,n,plusaug23,plusaug24,plusaug56,q]
       ·linarith only[e1,plusaug42,plusaug8]
     ·rcases C with C|C
      ·rcases c with c|c|c
       ·linarith only[K,Q,a0,a3,bad62,c,d2,d4,e1,e9,j,plusaug23,plusaug24,r,w]
       ·rcases plusaug89 with plusaug89|plusaug89
        ·linarith only[Q,a1,a3,bad62,c,d2,d4,e1,e9,j,plusaug23,plusaug24,plusaug89,w]
        ·rcases plusaug29 with plusaug29|plusaug29
         ·linarith only[U,a1,c,d6,plusaug20,plusaug29,plusaug89,s3]
         ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d6,e1,e9,j,plusaug24,plusaug29,s3,w]
       ·rcases j6 with j6|j6
        ·rcases plusaug29 with plusaug29|plusaug29
         ·linarith only[L,U,a0,a3,b0,bad62,c,c9,d2,d6,e1,e9,h1,j,j6,plusaug23,plusaug24,plusaug29,r,w]
         ·rcases A with A|A
          ·rcases b4 with b4|b4
           ·linarith only[A,L,U,a3,a9,b0,b4,bad62,c,d6,d7,e1,e2,h1,j,j6,p,plusaug24,plusaug29,q,q4]
           ·rcases c4 with c4|c4
            ·linarith only[A,B,L,U,a0,a4,a9,b0,b4,bad62,c,c4,c7,d6,d7,e1,h1,j,j6,p,plusaug24,plusaug29,q,q4]
            ·linarith only[A,B,L,U,a0,a9,b0,b4,bad62,c,c4,d6,d7,h1,j,j6,p,plusaug24,plusaug29,q,q4,w]
          ·linarith only[A,L,N,a3,b8,bad62,c,d0,d6,d7,h1,j,j6,p,plusaug24,plusaug29,q,q4,w]
        ·rcases a2 with a2|a2
         ·rcases b4 with b4|b4
          ·rcases c2 with c2|c2
           ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
            ·linarith only[U,plusaug24,plusaug42]
            ·linarith only[B,C,N,Q,a2,a8,b4,b8,bad62,c,c8,e1,j,n,p,plusaug23,plusaug24,plusaug42,q,w]
            ·rcases g8 with g8|g8
             ·rcases plusaug29 with plusaug29|plusaug29
              ·linarith only[Q,U,d6,e1,g8,plusaug24,plusaug29,s3,w]
              ·linarith only[B,C,L,N,U,a2,a3,a8,b0,b1,b4,b9,bad62,c,c8,d2,d6,e1,e9,n,p,plusaug24,plusaug29,w]
             ·linarith only[B,C,N,W,a2,a8,b4,b7,bad62,c,c0,c2,c8,g8,j,n,p,plusaug23,plusaug24,plusaug42,q]
           ·linarith only[B,C,N,Q,a2,a8,b0,b1,b4,b8,b9,bad62,c,c2,c8,d2,e9,n,p,plusaug23,plusaug24,w]
          ·rcases plusaug29 with plusaug29|plusaug29
           ·rcases g8 with g8|g8
            ·linarith only[Q,U,d6,e1,g8,plusaug24,plusaug29,s3,w]
            ·linarith only[B,C,J,L,U,W,a2,b0,b4,b7,bad62,c,c0,c8,d6,e0,e2,e9,g8,j,j6,p,plusaug23,plusaug24,plusaug29,q4]
           ·linarith only[B,C,L,N,U,a2,a8,b0,b4,bad62,c,c8,d2,d6,e1,e9,j,n,p,plusaug24,plusaug29,q,w]
         ·rcases g8 with g8|g8
          ·rcases plusaug29 with plusaug29|plusaug29
           ·linarith only[Q,U,d6,e1,g8,plusaug24,plusaug29,s3,w]
           ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
            ·linarith only[Q,U,b8,d6,e1,g8,plusaug24,plusparA2,s3,w]
            ·linarith only[L,N,U,a3,b0,b1,b8,b9,bad62,c,d2,d6,e1,e9,g8,p,plusaug24,plusaug29,plusparA2]
            ·linarith only[L,U,a3,b0,b1,b8,b9,bad62,c,d2,d6,e1,e9,g8,p,plusaug24,plusaug29,plusparA2,w]
          ·rcases f4 with f4|f4
           ·rcases c4 with c4|c4
            ·rcases plusaug29 with plusaug29|plusaug29
             ·rcases n3 with n3|n3
              ·rcases pluscut14 with pluscut14|pluscut14
               ·linarith only[B,C,J,L,U,W,b0,b3,b7,bad62,c,d6,e1,e9,g8,j,n3,plusaug23,plusaug24,plusaug29,pluscut14,q,q4]
               ·rcases c1 with c1|c1|c1
                ·linarith only[K,L,U,a3,b0,bad62,c,c1,d2,d6,e0,e1,e9,j,j6,p,plusaug29,pluscut14,q,q4,r]
                ·rcases m4 with m4|m4
                 ·linarith only[L,U,a3,b0,bad62,c,c1,c9,d6,e1,g8,j,m4,p,plusaug20,plusaug23,plusaug29,pluscut14,r]
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·linarith only[U,plusaug24,plusaug41]
                  ·linarith only[B,C,J,L,N,U,W,b3,b7,bad62,c,c0,d6,e0,e1,m4,n3,p,plusaug23,plusaug24,plusaug29,plusaug41,pluscut14,r]
                  ·linarith only[B,C,J,L,N,U,W,b3,b7,bad62,c,d6,d7,e0,e1,j,m4,n3,plusaug23,plusaug24,plusaug29,plusaug41,pluscut14,q,q4]
                ·linarith only[B,C,J,K,L,U,a4,b0,bad62,c,c1,c4,c7,d6,d7,e0,e1,j,j6,plusaug23,plusaug24,plusaug29,pluscut14,q,q4,r]
              ·linarith only[a2,c4,e0,f4,n3]
             ·rcases plusaug31 with plusaug31|plusaug31
              ·rcases A with A|A
               ·linarith only[A,B,L,N,U,a2,a4,a8,b0,bad62,c,c4,c7,d6,d7,e0,e2,f4,j,plusaug20,plusaug23,plusaug29,plusaug31,q,q4]
               ·rcases c2 with c2|c2
                ·rcases m4 with m4|m4
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[A,B,C,J,L,N,a4,bad62,c,c2,c4,c7,c9,d0,d6,f4,g8,m4,p,plusadv12,plusaug24,plusaug29,plusaug31,r]
                  ·linarith only[A,K,L,N,U,a3,bad62,c,d6,e0,e9,g8,j,j6,m4,plusadv12,plusaug23,plusaug31,q,q4,r]
                  ·linarith only[A,B,C,J,K,L,N,a4,bad62,c,c4,c7,d0,d6,e9,g8,j,plusadv12,plusaug24,plusaug29,plusaug31,q,q4,r,w]
                  ·linarith only[A,B,L,U,a2,a4,a8,bad62,c,c2,c4,c7,d6,d7,e0,f4,n,p,plusadv12,plusaug24,plusaug29,plusaug31,q,q4,w]
                 ·linarith only[B,C,J,L,N,U,a4,bad62,c,c4,c7,d6,e0,e1,e2,e9,f4,g8,m4,p,plusaug24,plusaug29,plusaug31,q,q4]
                ·linarith only[B,J,L,N,U,a2,a4,b0,bad62,c,c2,c4,c7,d6,d7,e0,f4,j,j6,p,plusaug20,plusaug29,q,q4,w]
              ·linarith only[K,L,U,a3,b0,bad62,c,d6,e0,e1,e9,g8,j,j6,p,plusaug24,plusaug29,plusaug31,q,q4,r]
            ·linarith only[a2,c4,e0,f4]
           ·rcases b4 with b4|b4
            ·rcases plusaug29 with plusaug29|plusaug29
             ·rcases n3 with n3|n3
              ·linarith only[B,C,J,L,U,W,a0,b3,b7,bad62,c,d6,e2,e9,f4,g8,h1,j,j6,n3,plusaug23,plusaug24,plusaug29,q,q4]
              ·linarith only[B,C,J,L,U,W,a0,b3,b4,b7,bad62,c,d6,e9,g8,j,n3,p,plusaug23,plusaug24,plusaug29,q,q4,w]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[B,C,L,N,U,a8,b4,bad62,c,c9,d6,e9,f4,g8,h1,j6,p,plusadv12,plusaug24,plusaug29,q,q4,r,w]
              ·linarith only[B,C,L,N,U,a8,b4,bad62,c,c9,d6,e9,f4,g8,h1,j,j6,p,plusadv12,plusaug24,plusaug29,q,q4,r]
              ·linarith only[L,N,a3,a8,a9,b1,b4,b9,bad62,c,d0,d6,e1,f4,h1,j6,n,plusadv12,plusaug24,plusaug29,q]
              ·linarith only[L,U,a3,a8,a9,b4,bad62,c,d6,e1,f4,h1,j6,n,p,plusadv12,plusaug24,plusaug29,q,w]
            ·rcases plusaug29 with plusaug29|plusaug29
             ·rcases n3 with n3|n3
              ·linarith only[B,C,J,L,U,W,a0,b3,b7,bad62,c,d6,e2,e9,f4,g8,h1,j,j6,n3,plusaug23,plusaug24,plusaug29,q,q4]
              ·linarith only[B,C,J,L,U,W,a0,b3,b4,b7,bad62,c,d6,e0,e9,g8,j,j6,n3,p,plusaug23,plusaug24,plusaug29,q,q4]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[B,C,J,L,N,U,W,b4,b7,bad62,c,c0,d6,e1,e9,f4,g8,j6,n,p,plusadv12,plusaug24,plusaug29,q,q4,r]
              ·linarith only[B,C,J,L,U,W,b0,b4,b7,bad62,c,c0,d6,e1,e2,e9,f4,g8,j,j6,p,plusadv12,plusaug29,q,q4,r]
              ·linarith only[B,C,L,N,U,a8,b4,b8,bad62,c,d6,e1,f4,j,j6,n,plusadv12,plusaug24,plusaug29,q,w]
              ·linarith only[B,C,L,U,a8,b4,b8,bad62,c,d6,e1,f4,j,j6,n,p,plusadv12,plusaug24,plusaug29,q,w]
      ·rcases c with c|c|c
       ·linarith only[B,C,Q,a3,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug23,plusaug24,w]
       ·rcases plusaug29 with plusaug29|plusaug29
        ·rcases g8 with g8|g8
         ·linarith only[Q,U,d6,e1,g8,plusaug24,plusaug29,s3,w]
         ·linarith only[B,C,Q,U,a1,bad62,c,c8,d6,e2,e9,g8,j,n,plusaug23,plusaug24,plusaug29,q,q4,s3]
        ·linarith only[N,Q,U,a1,a3,b8,bad62,c,d2,d6,e1,e9,j,plusaug24,plusaug29,s3,w]
       ·rcases a2 with a2|a2
        ·rcases b4 with b4|b4
         ·rcases c2 with c2|c2
          ·rcases g8 with g8|g8
           ·rcases plusaug29 with plusaug29|plusaug29
            ·linarith only[Q,U,d6,e1,g8,plusaug24,plusaug29,s3,w]
            ·linarith only[B,C,L,N,U,a2,a3,a8,b0,b1,b4,b9,bad62,c,c8,d2,d6,e1,e9,n,p,plusaug24,plusaug29,w]
           ·linarith only[B,C,N,W,a2,a8,b4,b7,bad62,c,c0,c2,c8,e2,e9,g8,n,p,plusaug23,plusaug24,q,q4]
          ·linarith only[B,C,N,Q,a2,a8,b0,b1,b4,b8,b9,bad62,c,c2,c8,d2,e9,n,p,plusaug23,plusaug24,w]
         ·rcases plusaug29 with plusaug29|plusaug29
          ·rcases g8 with g8|g8
           ·linarith only[Q,U,d6,e1,g8,plusaug24,plusaug29,s3,w]
           ·linarith only[B,C,L,U,W,a0,b0,b4,b7,bad62,c,c0,c8,d6,e1,e9,g8,j,n,p,plusaug23,plusaug24,plusaug29,q4]
          ·linarith only[B,C,L,N,U,a2,a8,b0,b4,bad62,c,c8,d2,d6,e1,e9,j,n,p,plusaug24,plusaug29,q,w]
        ·rcases b4 with b4|b4
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[U,plusaug24,plusaug42]
          ·linarith only[B,C,N,Q,a2,a8,b4,b8,bad62,c,c8,e1,j,n,p,plusaug23,plusaug24,plusaug42,q,w]
          ·rcases g8 with g8|g8
           ·rcases plusaug29 with plusaug29|plusaug29
            ·linarith only[Q,U,d6,e1,g8,plusaug24,plusaug29,s3,w]
            ·linarith only[B,C,L,N,U,a2,a8,a9,b0,b1,b4,b9,bad62,c,c8,d2,d6,e1,e9,n,p,plusaug24,plusaug29,w]
           ·linarith only[B,C,N,W,a2,a8,b0,b4,b7,bad62,c,c0,c8,e9,g8,n,p,plusaug23,plusaug24,plusaug42,q,q4]
         ·rcases plusaug29 with plusaug29|plusaug29
          ·rcases g8 with g8|g8
           ·linarith only[Q,U,d6,e1,g8,plusaug24,plusaug29,s3,w]
           ·linarith only[B,C,L,U,W,a0,b0,b4,b7,bad62,c,c0,c8,d6,e1,e9,g8,j,n,p,plusaug23,plusaug24,plusaug29,q4]
          ·linarith only[B,C,L,N,U,a2,a8,b0,b4,bad62,c,c8,d2,d6,e1,e9,j,n,p,plusaug24,plusaug29,q,w]
  ·rcases plusaug24 with plusaug24|plusaug24
   ·rcases pluscut4 with pluscut4|pluscut4
    ·rcases C with C|C
     ·rcases r7 with r7|r7
      ·rcases j6 with j6|j6
       ·rcases d6 with d6|d6
        ·rcases plusaug89 with plusaug89|plusaug89
         ·rcases e1 with e1|e1
          ·linarith only[Q,a0,a3,a9,b0,b1,b9,bad62,c9,d4,e1,e2,j,j6,plusaug24,plusaug89,pluscut4,q4,r]
          ·linarith only[M,Q,a0,a3,a9,b0,bad62,c9,d2,d4,e1,e9,j,j6,n,plusaug24,plusaug89,q4,r]
         ·rcases c with c|c|c
          ·linarith only[c,plusaug89]
          ·linarith only[B,C,J,L,M,Q,a1,a9,b0,b8,bad62,c,d2,d6,e2,e9,h1,j,j6,n,plusaug24,plusaug89,q4]
          ·rcases g8 with g8|g8
           ·linarith only[L,M,a9,b0,b8,c,d6,g8,h1,j6,p,plusaug89,pluscut4,q4]
           ·rcases c4 with c4|c4
            ·linarith only[B,C,J,L,M,Q,a4,b0,bad62,c,c4,c7,c9,d2,d6,e2,e9,g8,j,j6,plusaug24,plusaug89,r,r7]
            ·linarith only[B,C,J,L,Q,b0,bad62,c,c4,c9,d2,d6,e2,e9,g8,j,j6,plusaug24,plusaug89,pluscut4,q4,r,r7]
        ·rcases n3 with n3|n3
         ·rcases plusaug89 with plusaug89|plusaug89
          ·rcases e1 with e1|e1
           ·linarith only[Q,a0,a3,a9,b0,b1,b9,bad62,c9,d4,e1,e2,j,j6,plusaug24,plusaug89,pluscut4,q4,r]
           ·linarith only[M,Q,a0,a3,a9,b0,bad62,c9,d2,d4,e1,e9,j,j6,n,plusaug24,plusaug89,q4,r]
          ·rcases c with c|c|c
           ·linarith only[c,plusaug89]
           ·linarith only[M,Q,a1,a3,a9,b0,b8,bad62,c,d2,e2,e9,h1,j,j6,plusaug24,plusaug89,pluscut4,q4]
           ·rcases g8 with g8|g8
            ·linarith only[L,M,U,a9,b0,b8,c,d6,g8,h1,j6,p,plusaug89,pluscut4,q4]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·rcases b4 with b4|b4
              ·rcases a2 with a2|a2
               ·linarith only[B,C,N,a2,a8,b0,b4,bad62,c,c8,c9,d7,g8,h1,j6,n,plusaug24,plusaug31,pluscut4,r7,w]
               ·rcases c4 with c4|c4
                ·rcases f4 with f4|f4
                 ·rcases c2 with c2|c2
                  ·rcases A with A|A
                   ·linarith only[A,B,a0,a2,a4,a8,b0,bad62,c,c2,c4,c7,c9,d2,e2,e9,j,j6,plusaug24,plusaug31,r,r7]
                   ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                    ·linarith only[A,B,J,L,M,a2,a4,bad62,c,c2,c4,c7,c9,d6,f4,h1,j,j6,p,plusaug24,plusaug31,plusaug42,r,r7]
                    ·linarith only[B,M,a0,a2,a4,a8,bad62,c,c4,c7,c9,d7,e2,j,j6,p,plusaug24,plusaug42,pluscut4,q,q4,r,r7]
                    ·linarith only[A,B,L,M,a0,a2,a4,a8,bad62,c,c2,c4,c7,c9,d0,d6,j,j6,p,plusaug24,plusaug31,plusaug42,pluscut4,q4,r]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[L,b0,c2,d0,d6,h1,j6,plusadv12,r7,w]
                   ·linarith only[K,L,U,a0,a3,b0,bad62,c,c2,d2,d6,e9,j,plusadv12,plusaug24,plusaug31,r,r7,w]
                   ·linarith only[B,L,N,a2,a4,a8,b0,bad62,c,c2,c4,c7,c9,d0,d6,d7,j,j6,p,plusadv12,plusaug24,pluscut4,q,r,r7]
                   ·rcases A with A|A
                    ·linarith only[A,B,a0,a2,a4,a8,b0,bad62,c,c2,c4,c7,c9,d2,e2,e9,j,j6,p,plusaug24,r,r7]
                    ·linarith only[A,B,C,J,a0,a4,bad62,c,c2,c4,c7,c9,d1,d2,e9,j6,p,plusadv12,plusaug24,plusaug31,r,r7,w]
                 ·linarith only[B,a2,a4,a8,b4,bad62,c,c4,c7,d2,e9,f4,g8,h1,j,j6,plusaug24,plusaug31,pluscut4,q4,r7,w]
                ·linarith only[B,a0,a2,a3,a8,a9,b4,bad62,c,c4,d2,g8,h1,j,j6,n,plusaug24,pluscut4,q4,r7,w]
              ·rcases a2 with a2|a2
               ·linarith only[B,C,L,N,U,a2,a8,b0,b4,bad62,c,c8,d2,d6,g8,h1,j6,n,plusaug24,plusaug31,pluscut4,q4,r7,w]
               ·rcases pluscut14 with pluscut14|pluscut14
                ·rcases j2 with j2|j2
                 ·rcases A with A|A
                  ·rcases c2 with c2|c2
                   ·linarith only[A,L,U,a0,a3,a8,b4,b7,bad62,c,c2,d2,d6,d9,e9,g8,h1,j,j2,j6,plusaug24,plusaug31,r7]
                   ·linarith only[A,B,C,L,U,a0,a8,b4,b7,bad62,c,c2,d2,d6,d9,e9,j,j2,p,plusaug24,plusaug31,r7,w]
                  ·rcases c2 with c2|c2
                   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                    ·linarith only[A,B,C,L,a8,b4,b7,bad62,c,c2,c9,d6,d9,h1,j,j2,j6,plusadv12,plusaug24,plusaug31,pluscut14,pluscut4,q4,r,r7]
                    ·linarith only[A,B,C,J,L,N,U,b0,b7,bad62,c,c9,d2,d6,d9,e9,g8,j,j2,j6,plusadv12,plusaug24,plusaug31,r,r7]
                    ·linarith only[A,B,C,L,a8,b4,b7,bad62,c,c2,c9,d6,d9,h1,j,j2,j6,plusadv12,plusaug24,plusaug31,pluscut14,pluscut4,q4,r,r7]
                    ·linarith only[A,Q,a0,a8,a9,b7,c2,d1,d9,g8,h1,j2,j6,p,plusadv12,pluscut4,q4,r7]
                   ·rcases plusaug56 with plusaug56|plusaug56
                    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                     ·linarith only[L,b0,c2,d0,d6,h1,j6,plusadv12,r7,w]
                     ·linarith only[A,B,C,J,L,U,a3,b0,b7,bad62,c,c2,d2,d6,d9,e9,j,j2,plusadv12,plusaug24,plusaug31,r7,w]
                     ·linarith only[B,C,L,N,W,a8,b4,b7,bad62,c,c2,d0,d6,j,j2,n,plusadv12,plusaug24,plusaug56,q,r7,w]
                     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                      ·linarith only[C,L,U,b4,b7,c2,d6,d9,j2,p,plusaug41,plusaug56,r7,w]
                      ·linarith only[A,B,C,J,U,a0,b4,b7,bad62,c,c2,d1,d2,d9,e9,j2,p,plusadv12,plusaug24,plusaug41,r7,w]
                      ·linarith only[C,L,U,W,b4,b7,c2,d6,h1,j2,j6,p,plusaug41,plusaug56,pluscut14,r7]
                    ·linarith only[A,B,L,U,a2,a8,b0,b4,bad62,c,c2,d6,d7,j,n,p,plusaug24,plusaug56,pluscut4,q,r7,w]
                 ·rcases A with A|A
                  ·rcases c4 with c4|c4
                   ·linarith only[A,B,L,U,a2,a4,a8,b0,b4,bad62,c,c4,c7,d2,d6,e9,h1,j,j6,p,plusaug24,plusaug31,pluscut14,r7]
                   ·linarith only[A,a2,a4,a8,b0,c4,c7,j2,r7]
                  ·rcases c2 with c2|c2
                   ·rcases c4 with c4|c4
                    ·linarith only[A,B,L,N,a2,a4,a8,b4,bad62,c,c2,c4,c7,c9,d6,g8,h1,j,j6,plusaug24,pluscut14,pluscut4,q4,r,r7]
                    ·linarith only[A,B,L,a2,a4,a8,b4,bad62,c,c2,c4,c7,d2,d6,g8,h1,j,j2,j6,n,plusaug24,pluscut14,pluscut4,q4,r7]
                   ·rcases c4 with c4|c4
                    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                     ·linarith only[L,b0,c2,d0,d6,h1,j6,plusadv12,r7,w]
                     ·linarith only[L,U,a3,b0,bad62,c,c2,d2,d6,e9,j,plusadv12,plusaug24,plusaug31,pluscut14,r7,w]
                     ·linarith only[B,L,N,a2,a4,a8,b0,b4,bad62,c,c2,c4,c7,d0,d6,d7,n,plusadv12,plusaug24,pluscut14,pluscut4,q,r7,w]
                     ·linarith only[A,B,J,Q,U,a4,b0,bad62,c,c2,c4,c7,d2,e9,j2,n,p,plusadv12,plusaug24,pluscut14,q,r7,w]
                    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                     ·linarith only[L,b0,c2,d0,d6,h1,j6,plusadv12,r7,w]
                     ·linarith only[A,B,C,J,L,U,a3,b0,bad62,c,c2,c4,d2,d6,e9,j,plusadv12,plusaug24,plusaug31,r7,w]
                     ·linarith only[B,L,N,a2,a8,b0,b4,bad62,c,c2,c4,d0,d6,d7,j,plusadv12,plusaug24,pluscut14,pluscut4,q,r7,w]
                     ·linarith only[A,B,U,a2,a4,a8,b4,bad62,c,c2,c4,c7,d1,j2,n,p,plusadv12,plusaug24,q,r7,w]
                ·rcases c4 with c4|c4
                 ·rcases A with A|A
                  ·linarith only[A,B,a0,a2,a4,a8,b0,bad62,c,c4,c7,c9,d2,e2,e9,j,j6,p,plusaug24,plusaug31,r,r7]
                  ·rcases f4 with f4|f4
                   ·rcases c2 with c2|c2
                    ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                     ·linarith only[A,B,J,L,M,a2,a4,bad62,c,c2,c4,c7,c9,d6,f4,h1,j,j6,p,plusaug24,plusaug31,plusaug42,r,r7]
                     ·linarith only[B,M,a0,a2,a4,a8,bad62,c,c4,c7,c9,d7,e2,j,j6,p,plusaug24,plusaug42,pluscut4,q,q4,r,r7]
                     ·linarith only[A,B,L,M,a0,a2,a4,a8,bad62,c,c2,c4,c7,c9,d0,d6,j,j6,p,plusaug24,plusaug31,plusaug42,pluscut4,q4,r]
                    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                     ·linarith only[L,b0,c2,d0,d6,h1,j6,plusadv12,r7,w]
                     ·linarith only[A,K,L,U,a3,b0,bad62,c,c2,d2,d6,e9,j,plusadv12,plusaug24,plusaug31,r,r7,w]
                     ·linarith only[B,L,N,a2,a4,a8,b0,bad62,c,c2,c4,c7,c9,d0,d6,d7,j,j6,p,plusadv12,plusaug24,pluscut4,q,r,r7]
                     ·linarith only[A,B,C,J,a0,a4,bad62,c,c2,c4,c7,c9,d1,d2,e9,j6,p,plusadv12,plusaug24,plusaug31,r,r7,w]
                   ·linarith only[A,B,C,L,M,a0,a8,bad62,c,d0,d6,d7,f4,h1,j,p,plusaug24,plusaug31,pluscut14,pluscut4,q,q4,r7]
                 ·rcases A with A|A
                  ·linarith only[A,W,a0,a2,a8,b7,c4,h1,j6,n3,plusaug31,pluscut14,r7]
                  ·linarith only[A,B,L,M,a0,a2,a8,bad62,c,c4,d0,d6,d7,j,p,plusaug24,plusaug31,pluscut14,pluscut4,q,q4,r7]
             ·linarith only[L,U,a0,a3,b0,bad62,c,c9,d2,d6,e2,e9,g8,h1,j,j6,plusaug24,plusaug31,plusaug89,r]
         ·rcases plusaug31 with plusaug31|plusaug31
          ·rcases c4 with c4|c4
           ·rcases c with c|c|c
            ·linarith only[B,K,M,a0,a4,bad62,c,c4,c7,d2,e2,e9,j,n3,plusaug24,plusaug31,pluscut4,q4,r]
            ·linarith only[B,M,N,Q,a1,a4,a9,b0,b8,bad62,c,c4,c7,d2,e2,e9,h1,j6,plusaug24,plusaug31,pluscut4,q4]
            ·rcases g8 with g8|g8
             ·linarith only[M,a9,b0,b1,b8,b9,g8,h1,j6,plusaug31,pluscut4,q4]
             ·rcases a2 with a2|a2
              ·linarith only[B,C,Q,a2,a8,b0,b8,bad62,c,c8,d2,e2,e9,g8,h1,j,j6,plusaug24,plusaug31,pluscut4,q4,r7]
              ·rcases A with A|A
               ·linarith only[A,B,a0,a2,a4,a8,b0,bad62,c,c4,c7,d2,e2,e9,j,n3,p,plusaug24,plusaug31,r7]
               ·rcases pluscut14 with pluscut14|pluscut14
                ·rcases b4 with b4|b4
                 ·linarith only[B,N,a2,a4,a8,b4,bad62,c,c4,c7,c9,g8,h1,j6,n3,plusaug24,pluscut14,pluscut4,q4,r,r7,w]
                 ·rcases c2 with c2|c2
                  ·linarith only[A,B,L,a2,a4,a8,b4,bad62,c,c2,c4,c7,c9,d6,g8,h1,j,j6,n3,plusaug24,pluscut14,pluscut4,q4,r,r7]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[L,b0,c2,d0,d6,h1,j6,plusadv12,r7,w]
                   ·linarith only[L,U,a3,b0,bad62,c,c2,d2,d6,e9,j,plusadv12,plusaug24,plusaug31,pluscut14,r7,w]
                   ·linarith only[B,L,N,a2,a8,b0,b4,bad62,c,c2,c4,d0,d6,d7,n,n3,plusadv12,plusaug24,pluscut14,pluscut4,q,r7,w]
                   ·linarith only[A,B,C,J,a4,b0,bad62,c,c2,c4,c7,d2,e9,n,p,plusadv12,plusaug24,pluscut14,q,r7,w]
                ·linarith only[A,B,L,M,a0,a2,a8,bad62,c,c4,d0,d6,d7,j,n3,p,plusaug24,plusaug31,pluscut14,pluscut4,q,q4,r7]
           ·rcases a2 with a2|a2
            ·rcases c with c|c|c
             ·linarith only[B,M,Q,a0,a3,a9,bad62,c,c4,d2,e2,e9,j,n,plusaug24,plusaug31,q4]
             ·linarith only[B,C,M,N,Q,a1,a2,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j6,plusaug24,plusaug31,pluscut4,q4]
             ·linarith only[B,C,M,N,a2,a8,a9,b0,b8,bad62,c,c8,d2,e2,h1,j6,n,plusaug24,plusaug31,pluscut4,q4,r7]
            ·rcases c with c|c|c
             ·linarith only[B,M,Q,a0,a3,a9,bad62,c,c4,d2,e2,e9,j,plusaug24,plusaug31,pluscut4,q4]
             ·linarith only[M,N,Q,a1,a3,a9,b0,b8,bad62,c,d2,e2,e9,h1,j6,plusaug24,plusaug31,pluscut4,q4]
             ·rcases b4 with b4|b4
              ·linarith only[M,a2,a3,a8,a9,b2,b4,bad62,c,c4,d2,h1,j,j6,n,plusaug24,plusaug31,pluscut4,q4,r7,w]
              ·rcases A with A|A
               ·linarith only[A,U,a0,a2,a3,a8,a9,b2,b4,bad62,c,c4,d2,e9,j,p,plusaug24,plusaug31,r7,w]
               ·rcases pluscut14 with pluscut14|pluscut14
                ·rcases g8 with g8|g8
                 ·linarith only[M,N,U,a2,a3,a8,a9,b2,b4,b8,bad62,c,c9,g8,h1,j6,plusaug24,plusaug31,pluscut4,q4,r,w]
                 ·rcases c2 with c2|c2
                  ·linarith only[A,B,L,a0,a2,a8,b4,bad62,c,c2,c4,d2,d6,g8,h1,j,j6,n,plusaug24,pluscut14,pluscut4,q4,r7]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[L,b0,c2,d0,d6,h1,j6,plusadv12,r7,w]
                   ·linarith only[A,B,C,J,L,U,a3,b0,bad62,c,c2,c4,d2,d6,e9,j,plusadv12,plusaug24,plusaug31,r7,w]
                   ·linarith only[B,L,N,a2,a8,b0,b4,bad62,c,c2,c4,d0,d6,d7,j,plusadv12,plusaug24,pluscut14,pluscut4,q,r7,w]
                   ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                    ·linarith only[A,B,U,a2,a8,b0,b4,bad62,c,c2,c4,d1,d7,p,plusadv12,plusaug24,plusaug41,pluscut4,q,r7,w]
                    ·linarith only[A,B,C,J,U,b4,bad62,c,c2,c4,d1,d2,e9,n,p,plusadv12,plusaug24,plusaug41,q,r7,w]
                    ·linarith only[A,B,L,U,a2,a8,b4,bad62,c,c2,c4,d6,h1,j6,n,plusadv12,plusaug24,plusaug41,pluscut14,q,r7]
                ·linarith only[A,B,L,M,a0,a2,a8,bad62,c,c4,d0,d6,d7,j,p,plusaug24,plusaug31,pluscut14,pluscut4,q,q4,r7]
          ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
           ·rcases e1 with e1|e1
            ·linarith only[U,a0,b1,b9,e1,e2,plusaug42]
            ·rcases g8 with g8|g8
             ·rcases c with c|c|c
              ·linarith only[M,Q,a0,a3,a9,b0,bad62,c,c9,d2,d4,e1,e9,j,j6,plusaug24,pluscut4,q4,r]
              ·linarith only[M,Q,a1,a3,b0,b8,bad62,c,c9,d4,e1,h1,j,j6,p,plusaug24,r,r7]
              ·linarith only[M,a3,b0,b8,bad62,c,c9,d2,e1,e9,g8,j,j6,p,plusaug24,plusaug31,r,w]
             ·linarith only[L,U,a0,b0,b7,d6,d9,e1,g8,n3,plusaug31,plusaug42,r7,w]
           ·linarith only[L,U,W,a0,a9,b7,d6,h1,j6,n3,plusaug20,plusaug31,plusaug42,pluscut4,q4,r7]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[M,Q,a0,a3,a9,b0,bad62,c9,d2,d4,e9,j,j6,n,plusaug24,plusaug42,plusaug89,q4,r]
            ·rcases c with c|c|c
             ·linarith only[c,plusaug89]
             ·linarith only[U,a1,a3,b0,b8,bad62,c,c9,d6,h1,j,j6,plusaug24,plusaug31,plusaug42,plusaug89,r,s3]
             ·linarith only[L,U,a0,a3,a9,b0,bad62,c,c9,d2,d6,e9,h1,j,j6,n,plusaug24,plusaug31,plusaug42,plusaug89,q4,r]
       ·rcases n3 with n3|n3
        ·rcases plusaug89 with plusaug89|plusaug89
         ·rcases e1 with e1|e1
          ·linarith only[K,Q,a0,a3,a9,b1,b9,bad62,d4,e1,e2,j,plusaug24,plusaug89,pluscut4,q4,r]
          ·linarith only[K,M,Q,a3,b1,b9,bad62,d2,d4,e0,e1,e9,j,j6,p,plusaug24,plusaug89,r,r7]
         ·rcases c with c|c|c
          ·linarith only[c,plusaug89]
          ·rcases f4 with f4|f4
           ·linarith only[J,N,Q,a1,a3,a9,b1,b3,b9,bad62,c,d2,e0,e2,e9,f4,p,plusaug24,plusaug89,pluscut4,q4]
           ·linarith only[B,C,N,Q,a1,a8,b0,b3,b8,bad62,c,c9,d2,e2,e9,f4,j6,p,plusaug24,pluscut4,q4,r,r7]
          ·rcases g8 with g8|g8
           ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
            ·linarith only[M,a9,b1,b8,b9,c,e0,g8,j6,p,plusaug89,pluscut4,plusparA2,q4]
            ·linarith only[M,N,a3,a9,b0,b1,b8,b9,bad62,c,d2,e2,e9,g8,p,plusaug24,pluscut4,plusparA2,q4]
            ·linarith only[M,a3,a9,b0,b1,b8,b9,bad62,c,d2,e0,e2,e9,g8,j6,p,plusaug24,pluscut4,plusparA2,q4]
           ·rcases d6 with d6|d6
            ·rcases e1 with e1|e1
             ·linarith only[K,L,Q,a3,a9,b0,b1,b9,bad62,c,d6,e0,e1,e2,j,j6,p,plusaug24,pluscut4,q4,r]
             ·rcases plusaug31 with plusaug31|plusaug31
              ·linarith only[B,C,J,K,L,N,Q,a9,b0,bad62,c,d2,d6,e0,e1,e9,g8,j6,plusaug24,plusaug31,r,r7]
              ·linarith only[K,L,N,a3,b0,bad62,c,d2,d6,e1,e9,g8,j,p,plusaug24,plusaug31,plusaug89,r]
            ·rcases f4 with f4|f4
             ·rcases plusaug31 with plusaug31|plusaug31
              ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
               ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
                ·rcases e1 with e1|e1
                 ·linarith only[U,a0,b1,b9,e1,e2,plusaug42]
                 ·rcases c4 with c4|c4
                  ·linarith only[B,K,N,U,a4,bad62,c,c4,c7,e0,e1,g8,j6,p,plusaug24,plusaug31,plusaug42,pluscut4,plusparA2,q4,r,r7]
                  ·linarith only[B,L,N,U,a9,bad62,c,c4,d2,d6,e0,e1,g8,j6,n,p,plusaug24,plusaug42,pluscut4,plusparA2,q4,r7]
                ·rcases a2 with a2|a2
                 ·linarith only[B,C,K,N,a2,a8,b0,b7,bad62,c,c0,c8,d9,e0,e2,e9,f4,g8,p,plusaug24,plusaug42,pluscut4,q4,r7]
                 ·rcases c4 with c4|c4
                  ·linarith only[B,K,N,a2,a4,a8,b0,bad62,c,c4,c7,d7,e0,e2,f4,p,plusaug24,pluscut4,plusparA2,q,q4,r,r7]
                  ·linarith only[a2,c4,e0,f4]
                ·rcases c4 with c4|c4
                 ·linarith only[B,C,J,K,U,a4,b0,bad62,c,c4,c7,d2,e0,e2,e9,j6,n,p,plusaug24,plusaug31,plusaug42,plusparA2,q4,r]
                 ·rcases a2 with a2|a2
                  ·linarith only[B,K,a2,a8,b0,b7,bad62,c,c0,c4,c8,d7,d9,e0,e2,f4,g8,n,p,plusaug24,plusaug42,pluscut4,plusparA2,r7]
                  ·linarith only[a2,c4,e0,f4]
               ·rcases a2 with a2|a2
                ·linarith only[B,C,N,a2,a8,bad62,c,c8,d2,e0,e2,e9,f4,g8,p,plusaug24,plusaug31,plusaug42,pluscut4,q4,r7]
                ·rcases c4 with c4|c4
                 ·linarith only[B,K,a0,a2,a4,a8,bad62,c,c4,c7,d7,e2,j,p,plusaug24,plusaug31,plusaug42,pluscut4,q,q4,r,r7]
                 ·linarith only[a2,c4,e0,f4]
               ·rcases c2 with c2|c2
                ·rcases c4 with c4|c4
                 ·linarith only[B,K,L,N,U,a4,a9,b0,bad62,c,c2,c4,c7,d6,e0,j,j6,p,plusaug24,plusaug31,plusaug42,pluscut4,q4,r]
                 ·linarith only[B,L,N,U,a9,b1,b9,bad62,c,c2,c4,d2,d6,e0,g8,j6,n,p,plusaug24,plusaug42,pluscut4,q,q4]
                ·rcases c4 with c4|c4
                 ·linarith only[B,C,J,K,N,a4,b0,bad62,c,c2,c4,c7,d2,e0,e9,j6,n,p,plusaug20,plusaug24,plusaug42,q,r]
                 ·rcases a2 with a2|a2
                  ·linarith only[B,K,N,a2,a8,b0,bad62,c,c2,c4,c8,e0,f4,g8,n,p,plusaug24,plusaug31,r7,w]
                  ·linarith only[a2,c4,e0,f4]
              ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
               ·linarith only[L,U,b0,c,d6,plusaug31,plusaug42,plusaug89]
               ·linarith only[L,U,c,d6,plusaug20,plusaug31,plusaug42,plusaug89]
               ·linarith only[K,L,U,a3,a9,b0,bad62,c,d2,d6,e0,e9,g8,j,j6,n,p,plusaug24,plusaug31,plusaug42,q4,r]
             ·rcases b4 with b4|b4
              ·rcases j2 with j2|j2
               ·rcases c2 with c2|c2
                ·linarith only[Q,a3,a8,a9,bad62,c,c2,d2,e2,f4,g8,j,j6,n,p,plusaug24,pluscut4,q4,r7]
                ·rcases plusaug56 with plusaug56|plusaug56
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[B,C,L,N,a8,b4,b7,bad62,c,d2,d6,d9,e9,f4,g8,j2,j6,p,plusadv12,plusaug24,plusaug41,plusaug56,r7,w]
                   ·linarith only[C,L,U,b0,b7,d6,d9,f4,g8,j6,n3,plusadv12,plusaug41,r7]
                   ·linarith only[L,M,N,a3,a8,b4,b7,b8,bad62,c,c2,d6,d7,d9,f4,g8,j2,j6,n,plusadv12,plusaug24,plusaug41,pluscut4,q]
                   ·linarith only[M,Q,U,a3,a8,a9,b4,b7,bad62,c,c2,d7,d9,f4,g8,j2,j6,n,p,plusadv12,plusaug24,pluscut4,q]
                  ·linarith only[B,C,M,N,W,a8,b4,b7,bad62,c,d2,e9,f4,g8,h1,j2,j6,p,plusaug24,plusaug41,w]
                  ·linarith only[M,N,Q,a3,a8,a9,b4,bad62,c,c2,f4,h1,n,p,plusaug24,plusaug41,q,r7]
                 ·linarith only[B,M,N,a8,a9,b4,b8,bad62,c,c2,d7,f4,g8,h1,j6,n,p,plusaug24,plusaug56,pluscut4,q]
               ·linarith only[B,C,M,N,a4,a8,b4,bad62,c,c7,d7,f4,g8,h1,j2,j6,n,p,plusaug24,pluscut4,q,r7]
              ·linarith only[B,C,L,N,U,a8,b4,bad62,c,d2,d6,f4,h1,j,j6,n,p,plusaug24,q,q4,r7]
        ·rcases d6 with d6|d6
         ·rcases g8 with g8|g8
          ·rcases e1 with e1|e1
           ·linarith only[a9,b1,b9,d4,e0,e1,e2,g8,j6,p,pluscut4,q4,r7]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[K,M,Q,a3,b1,b9,bad62,d2,d4,e0,e1,e9,j,j6,p,plusaug24,plusaug89,r,r7]
            ·rcases c4 with c4|c4
             ·rcases c with c|c|c
              ·linarith only[c,plusaug89]
              ·linarith only[B,N,Q,a1,a4,a9,b0,b3,b8,bad62,c,c4,c7,d2,e1,n,p,plusaug24,plusaug89,pluscut4,q4,r7]
              ·linarith only[B,L,M,N,a4,a9,b0,bad62,c,c4,c7,d2,d6,e0,e1,e9,g8,j6,n,p,plusaug24,plusaug89,q4]
             ·rcases a2 with a2|a2
              ·rcases f4 with f4|f4
               ·rcases c with c|c|c
                ·linarith only[c,plusaug89]
                ·linarith only[B,J,N,a1,a2,b1,b3,b9,bad62,c,c4,c8,d2,e0,e1,e9,f4,g8,p,plusaug24,plusaug89,pluscut4]
                ·linarith only[a2,b0,b1,b3,b9,c,c8,e0,f4,g8,n,p,plusaug89,pluscut4,q4]
               ·rcases c with c|c|c
                ·linarith only[c,plusaug89]
                ·linarith only[B,C,N,Q,U,a1,a8,b0,b3,bad62,c,d2,d6,e1,f4,g8,j6,n,p,plusaug24,pluscut4,q4,r7,s3]
                ·linarith only[B,C,L,M,N,Q,a8,b0,b8,bad62,c,d2,d6,e2,e9,f4,g8,j6,p,plusaug24,pluscut4,q4]
              ·rcases f4 with f4|f4
               ·linarith only[a2,c4,e0,f4]
               ·rcases c with c|c|c
                ·linarith only[c,plusaug89]
                ·linarith only[B,C,N,Q,U,a1,a8,b0,b3,bad62,c,d2,d6,e1,e9,f4,g8,j6,p,plusaug24,pluscut4,q4,r7,s3]
                ·linarith only[B,C,L,M,N,Q,a8,b0,b8,bad62,c,d2,d6,e2,e9,f4,g8,j6,n,p,plusaug24,q4]
          ·rcases c with c|c|c
           ·linarith only[N,Q,W,a3,b0,b7,bad62,c,d2,e0,e2,e9,g8,j,j6,n3,p,plusaug24,r7]
           ·linarith only[B,C,J,N,Q,a1,b0,b3,b8,bad62,c,d2,d4,e2,e9,g8,j,p,plusaug24,r7]
           ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
            ·linarith only[B,C,J,L,N,Q,U,a9,b0,b7,bad62,c,d2,d6,d9,e0,e2,e9,g8,j6,n3,plusaug24,plusaug42,r7]
            ·linarith only[K,L,N,Q,W,a3,b7,bad62,c,d2,d6,e2,e9,g8,j,n3,plusaug24,plusaug42,r,r7]
            ·linarith only[B,C,J,K,L,N,Q,W,b0,b3,b7,bad62,c,d2,d6,e0,e9,g8,j6,n3,plusaug24,plusaug42,r,r7]
         ·rcases g8 with g8|g8
          ·rcases c4 with c4|c4
           ·rcases e1 with e1|e1
            ·linarith only[a9,b1,b9,d4,e0,e1,e2,g8,j6,p,pluscut4,q4,r7]
            ·rcases c with c|c|c
             ·linarith only[B,K,Q,a9,b7,bad62,c,c4,d2,d4,d6,d9,e0,e1,e9,j,j6,n3,p,plusaug24,pluscut4,q4,r,r7,s3]
             ·linarith only[B,N,a1,a4,b0,b3,bad62,c,c4,c7,d2,e0,e1,e9,g8,j6,n3,p,plusaug24,pluscut4,q4,r7]
             ·linarith only[B,N,a4,b0,b3,bad62,c,c4,c7,d2,e0,e1,e9,g8,j6,n,n3,p,plusaug24,q4,r7]
           ·rcases e1 with e1|e1
            ·linarith only[a9,b1,b9,d4,e0,e1,e2,g8,j6,p,pluscut4,q4,r7]
            ·rcases plusaug89 with plusaug89|plusaug89
             ·linarith only[B,K,Q,a9,b7,bad62,c4,d2,d4,d6,d9,e0,e1,e9,j,j6,n,n3,p,plusaug24,plusaug89,q4,r,r7,s3]
             ·rcases a2 with a2|a2
              ·rcases f4 with f4|f4
               ·rcases c with c|c|c
                ·linarith only[c,plusaug89]
                ·linarith only[B,J,N,a1,a2,b1,b3,b9,bad62,c,c4,c8,d2,e0,e1,e9,f4,g8,p,plusaug24,plusaug89,pluscut4]
                ·linarith only[a2,b0,b1,b3,b9,c,c8,e0,f4,g8,n,p,plusaug89,pluscut4,q4]
               ·rcases c with c|c|c
                ·linarith only[c,plusaug89]
                ·linarith only[B,C,N,Q,a1,b0,b3,b8,bad62,c,c9,d2,e1,f4,j6,n,p,plusaug24,pluscut4,q4,r,r7]
                ·linarith only[B,C,M,N,Q,a8,b0,b1,b8,b9,bad62,c,d2,e2,e9,f4,g8,j6,p,plusaug24,pluscut4,q4]
              ·rcases f4 with f4|f4
               ·linarith only[a2,c4,e0,f4]
               ·rcases c with c|c|c
                ·linarith only[c,plusaug89]
                ·linarith only[N,Q,a1,a3,a8,b0,b3,b8,bad62,c,d2,e1,e9,f4,j6,p,plusaug24,pluscut4,q4,r7]
                ·linarith only[B,C,M,N,Q,a8,b0,b1,b8,b9,bad62,c,d2,e2,e9,f4,g8,j6,n,p,plusaug24,q4]
          ·rcases c with c|c|c
           ·linarith only[N,Q,W,a3,b0,b7,bad62,c,d2,e0,e2,e9,g8,j,j6,n3,p,plusaug24,r7]
           ·linarith only[B,C,J,N,Q,U,a1,b0,b3,b8,bad62,c,d2,d6,e2,e9,g8,j,p,plusaug24,r7,s3]
           ·rcases plusaug31 with plusaug31|plusaug31
            ·rcases f4 with f4|f4
             ·rcases c4 with c4|c4
              ·rcases a2 with a2|a2
               ·linarith only[B,K,N,a2,a8,b0,bad62,c,c4,c8,e0,e2,f4,g8,n,n3,p,plusaug24,plusaug31,pluscut4,q4,r7]
               ·linarith only[a2,c4,e0,f4,n3]
              ·rcases a2 with a2|a2
               ·linarith only[B,K,N,a2,a8,b0,bad62,c,c4,c8,e0,e2,f4,g8,n,p,plusaug24,plusaug31,pluscut4,q4,r7]
               ·linarith only[a2,c4,e0,f4]
             ·rcases b4 with b4|b4
              ·rcases j2 with j2|j2
               ·rcases c2 with c2|c2
                ·linarith only[Q,a3,a8,a9,bad62,c,c2,d2,e2,f4,g8,j,j6,n,p,plusaug24,pluscut4,q4,r7]
                ·rcases plusaug56 with plusaug56|plusaug56
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[B,C,L,N,a8,b4,b7,bad62,c,d2,d6,d9,e9,f4,g8,j2,j6,p,plusadv12,plusaug24,plusaug41,plusaug56,r7,w]
                   ·linarith only[B,C,L,N,U,b0,b4,b7,bad62,c,c0,c2,d2,d6,d9,e9,f4,g8,j6,plusadv12,plusaug24,plusaug31,plusaug56,r,r7]
                   ·linarith only[L,M,N,a3,a8,b4,b7,b8,bad62,c,c2,d6,d7,d9,f4,g8,j2,j6,n,plusadv12,plusaug24,plusaug41,pluscut4,q]
                   ·linarith only[M,Q,U,a3,a8,a9,b4,b7,bad62,c,c2,d7,d9,f4,g8,j2,j6,n,p,plusadv12,plusaug24,pluscut4,q]
                  ·linarith only[B,C,M,N,W,a8,b4,b7,bad62,c,d2,e9,f4,g8,h1,j2,j6,p,plusaug24,plusaug41,w]
                  ·linarith only[M,N,Q,a3,a8,a9,b4,bad62,c,c2,f4,h1,n,p,plusaug24,plusaug41,q,r7]
                 ·linarith only[B,M,N,a8,a9,b4,b8,bad62,c,c2,d7,f4,g8,h1,j6,n,p,plusaug24,plusaug56,pluscut4,q]
               ·linarith only[B,C,M,N,a4,a8,b4,bad62,c,c7,d7,f4,g8,h1,j2,j6,n,p,plusaug24,pluscut4,q,r7]
              ·linarith only[B,C,L,N,U,a8,b4,bad62,c,d2,d6,f4,h1,j,j6,n,p,plusaug24,q,q4,r7]
            ·linarith only[B,C,J,L,U,W,b0,b3,b7,bad62,c,d2,d6,e0,e2,e9,g8,j,j6,n3,p,plusaug24,plusaug31,r7]
      ·rcases e1 with e1|e1
       ·rcases c with c|c|c
        ·linarith only[K,Q,a0,a3,a9,b1,b9,bad62,c,d4,e1,e2,j,plusaug24,pluscut4,q4,r]
        ·linarith only[K,Q,a0,a1,a3,a9,b1,b9,bad62,c,d4,e1,e2,j,plusaug24,pluscut4,q4,r]
        ·linarith only[K,M,Q,a0,a3,a9,bad62,c,d7,e1,e2,j,p,plusaug24,pluscut4,q,q4,r,r7]
       ·rcases c with c|c|c
        ·rcases g8 with g8|g8
         ·linarith only[M,Q,a3,bad62,c,d2,d4,e1,e9,g8,j,plusaug24,w]
         ·linarith only[B,C,J,K,M,Q,a0,b3,bad62,c,d2,d4,e1,e9,g8,j,p,plusaug24,r]
        ·rcases plusaug89 with plusaug89|plusaug89
         ·linarith only[M,Q,a1,a3,a9,bad62,c,d2,d4,e1,e9,j,plusaug24,plusaug89,pluscut4,q4]
         ·rcases f4 with f4|f4
          ·linarith only[B,C,J,M,N,Q,a1,a3,b1,b3,b9,bad62,c,d2,e0,e1,e9,f4,p,plusaug24,plusaug89]
          ·rcases d6 with d6|d6
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,s3]
            ·rcases n3 with n3|n3<;>linarith only[B,C,J,N,Q,a1,b3,b7,bad62,c,c9,d2,d6,d9,e2,f4,n,n3,p,plusaug24,plusaug31,plusaug89,pluscut4,q4,r,s3]
           ·rcases g8 with g8|g8
            ·rcases plusaug31 with plusaug31|plusaug31
             ·rcases plusaug56 with plusaug56|plusaug56
              ·linarith only[C,J,M,N,Q,a1,a3,b1,b3,b8,b9,bad62,c,d2,e2,e9,p,plusaug24,plusaug31,plusaug56]
              ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,n,plusaug24,plusaug31,plusaug56,q4,s3]
             ·linarith only[U,a1,b3,c,d6,g8,plusaug31,plusaug89,pluscut4,q4,s3]
            ·linarith only[B,C,J,M,N,Q,U,a1,b3,b8,bad62,c,d2,d6,e2,e9,g8,p,plusaug24,plusaug89,s3]
        ·rcases d6 with d6|d6
         ·linarith only[B,C,J,K,L,M,N,Q,b0,b3,bad62,c,d2,d6,e2,e9,j,p,plusaug24,r,r7]
         ·rcases b4 with b4|b4
          ·rcases c4 with c4|c4
           ·rcases m4 with m4|m4
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[B,C,J,L,M,a0,a4,b0,bad62,c,c4,c7,c9,d0,d2,d6,e2,e9,h1,j,m4,plusadv12,plusaug24,r,r7]
             ·linarith only[L,M,U,a0,a3,b0,bad62,c,c9,d2,d6,e2,e9,h1,j,m4,plusadv12,plusaug24,r,r7]
             ·rcases a2 with a2|a2
              ·linarith only[B,C,M,a0,a2,a8,b0,b3,b4,bad62,c,c8,d2,e9,h1,j,m4,n,plusaug24,r7,w]
              ·linarith only[B,L,M,a2,a4,a8,b0,bad62,c,c4,c7,c9,d0,d6,d7,e2,h1,j,m4,p,plusadv12,plusaug24,pluscut4,q,r,r7]
             ·rcases a2 with a2|a2
              ·linarith only[B,C,M,a0,a2,a8,b0,b3,b4,bad62,c,c8,d2,e9,h1,j,m4,n,plusaug24,r7,w]
              ·rcases A with A|A
               ·linarith only[A,a0,a2,a4,a8,b0,c4,c7,h1,m4,r7]
               ·linarith only[A,B,C,J,M,a0,a4,b0,bad62,c,c4,c7,c9,d1,d2,e9,m4,p,plusadv12,plusaug24,r,w]
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[B,C,J,L,M,N,b0,b3,b7,bad62,c,c0,d2,d6,d9,e2,e9,j,p,plusadv12,plusaug24,plusaug42,r,r7]
              ·linarith only[B,C,J,L,M,a0,b0,b3,b7,bad62,c,c0,d2,d6,d9,e2,e9,j,p,plusadv12,plusaug24,plusaug42,r,r7]
              ·linarith only[B,C,J,K,L,M,N,a4,b0,bad62,c,c4,c7,d2,d6,e0,e2,e9,j,m4,plusadv12,plusaug24,plusaug42,r]
              ·linarith only[B,C,J,K,M,Q,U,a4,b0,bad62,c,c4,c7,d2,e0,e2,e9,j,m4,p,plusadv12,plusaug24,r]
             ·linarith only[B,K,M,N,a4,bad62,c,c4,c7,d2,e0,e2,e9,j,m4,p,plusaug24,plusaug42,pluscut4,q,r,r7]
             ·linarith only[B,C,J,K,M,N,a4,b0,bad62,c,c4,c7,d2,e0,e9,j,m4,p,plusaug24,plusaug42,r]
           ·rcases c2 with c2|c2
            ·linarith only[B,M,Q,a0,a3,a9,bad62,c,c2,c4,e2,e9,j,p,plusaug24,pluscut4,q,r7]
            ·rcases f4 with f4|f4
             ·rcases a2 with a2|a2
              ·linarith only[B,M,N,Q,a2,a8,b0,b3,bad62,c,c2,c4,c8,d2,d4,e0,e9,f4,n,p,plusaug24,r7]
              ·linarith only[a2,c4,e0,f4]
             ·rcases j6 with j6|j6
              ·linarith only[B,M,a3,a8,a9,b4,bad62,c,c4,f4,h1,j,j6,n,p,plusaug24,q,r7,w]
              ·linarith only[M,N,Q,a3,a8,a9,b4,bad62,c,c2,e2,f4,j6,n,p,plusaug24,q,r7]
          ·rcases f4 with f4|f4
           ·rcases c2 with c2|c2
            ·linarith only[K,M,Q,a0,a3,a9,bad62,c,c2,d7,e2,e9,j,p,plusaug24,pluscut4,q,r,r7]
            ·rcases a2 with a2|a2
             ·linarith only[B,C,M,N,Q,a2,a8,b0,b3,bad62,c,c2,c8,d2,d4,e0,e9,f4,n,p,plusaug24,r7]
             ·rcases m4 with m4|m4
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[B,C,J,L,M,a0,b0,b3,bad62,c,c2,c9,d0,d2,d6,e9,h1,j,m4,plusadv12,plusaug24,r,r7]
               ·linarith only[L,M,U,a0,a3,b0,bad62,c,c2,c9,d2,d6,e9,h1,j,m4,plusadv12,plusaug24,r,r7]
               ·rcases c4 with c4|c4
                ·linarith only[B,L,M,a2,a4,a8,b0,bad62,c,c4,c7,c9,d0,d6,d7,e2,h1,j,m4,p,plusadv12,plusaug24,pluscut4,q,r,r7]
                ·linarith only[a2,c4,e0,f4]
               ·rcases c4 with c4|c4
                ·rcases A with A|A
                 ·linarith only[A,a0,a2,a4,a8,b0,c4,c7,h1,m4,r7]
                 ·linarith only[A,B,C,J,M,a0,a4,b0,bad62,c,c4,c7,c9,d1,d2,e9,m4,p,plusadv12,plusaug24,r,w]
                ·linarith only[a2,c4,e0,f4]
              ·rcases n3 with n3|n3
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[B,C,J,K,L,M,N,b0,b3,bad62,c,d0,d2,d6,e2,e9,j,p,plusadv12,plusaug24,r,r7]
                ·linarith only[B,C,J,L,M,a0,b0,b3,b7,bad62,c,c0,c2,d2,d6,d9,e9,j,n3,p,plusadv12,plusaug24,r,r7]
                ·rcases j6 with j6|j6
                 ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                  ·rcases c4 with c4|c4
                   ·linarith only[B,C,J,K,L,M,N,a4,b0,bad62,c,c4,c7,d2,d6,e0,e2,e9,j,m4,plusadv12,plusaug24,plusaug42,r]
                   ·linarith only[a2,c4,e0,f4]
                  ·rcases c4 with c4|c4
                   ·linarith only[B,L,M,a2,a4,a8,bad62,c,c4,c7,c9,d0,d6,d7,e2,h1,j,j6,p,plusadv12,plusaug24,plusaug42,pluscut4,q,r]
                   ·linarith only[a2,c4,e0,f4]
                  ·rcases c4 with c4|c4
                   ·linarith only[B,C,J,K,M,N,a4,b0,bad62,c,c4,c7,d2,e0,e9,j,m4,p,plusaug24,plusaug42,r]
                   ·linarith only[a2,c4,e0,f4]
                 ·rcases c4 with c4|c4
                  ·linarith only[B,C,J,K,M,N,a4,b3,bad62,c,c2,c4,c7,d2,e0,e2,e9,j6,p,plusaug24,r,r7]
                  ·linarith only[a2,c4,e0,f4]
                ·rcases c4 with c4|c4
                 ·linarith only[B,C,J,K,M,Q,U,a4,b0,bad62,c,c4,c7,d2,e0,e2,e9,j,m4,p,plusadv12,plusaug24,r]
                 ·linarith only[a2,c4,e0,f4]
               ·rcases c4 with c4|c4
                ·linarith only[a2,c4,e0,f4,n3]
                ·linarith only[a2,c4,e0,f4]
           ·rcases A with A|A
            ·linarith only[A,B,C,L,M,U,a0,a3,a8,b4,bad62,c,d2,d6,e2,e9,f4,h1,j,p,plusaug24,r7]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[B,C,J,L,M,N,b0,b4,bad62,c,d0,d2,d6,e2,e9,f4,h1,j,p,plusadv12,plusaug24,r7]
             ·linarith only[B,C,J,L,M,U,a0,b0,b3,bad62,c,d2,d6,e2,e9,f4,h1,j,p,plusadv12,plusaug24,r7]
             ·linarith only[B,C,L,M,N,a3,a8,b4,bad62,c,d6,e2,f4,h1,j,n,p,plusadv12,plusaug24,q,r7]
             ·rcases pluscut14 with pluscut14|pluscut14
              ·rcases m4 with m4|m4
               ·linarith only[M,U,b4,d1,h1,m4,plusadv12,pluscut14,r7,w]
               ·rcases c2 with c2|c2
                ·linarith only[M,Q,U,a3,a9,b8,bad62,c,c2,e2,n,p,plusadv12,plusaug24,pluscut14,q,r7]
                ·rcases plusaug56 with plusaug56|plusaug56
                 ·rcases j2 with j2|j2
                  ·rcases pluscut25 with pluscut25|pluscut25
                   ·linarith only[M,Q,U,a3,a8,a9,b4,b7,bad62,c,d9,j,j2,n,p,plusadv12,plusaug24,pluscut25,q,w]
                   ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                    ·linarith only[B,C,J,U,a0,b7,bad62,c,c2,d9,f4,j,j2,m4,n,p,plusaug24,plusaug41,plusaug56,pluscut25,q]
                    ·linarith only[B,C,J,Q,b3,b4,b7,bad62,c,c2,d2,d9,e9,f4,j2,m4,p,plusadv12,plusaug24,plusaug41,plusaug56,pluscut14,r7]
                    ·linarith only[B,C,J,Q,U,b4,b7,bad62,c,c2,d9,j2,n,p,plusadv12,plusaug24,plusaug41,plusaug56,pluscut14,pluscut25,q]
                  ·linarith only[B,C,M,Q,U,a4,a8,b4,bad62,c,c2,c7,f4,h1,j2,m4,n,p,plusadv12,plusaug24,pluscut14,q]
                 ·linarith only[B,M,U,a0,a8,b4,b8,bad62,c,c2,f4,j,m4,n,p,plusadv12,plusaug24,plusaug56,q,r7]
              ·linarith only[A,B,C,M,U,a0,a8,b4,bad62,c,e2,f4,h1,j,n,p,plusadv12,plusaug24,pluscut14,q]
     ·rcases d6 with d6|d6
      ·rcases a2 with a2|a2
       ·rcases plusaug56 with plusaug56|plusaug56
        ·rcases n3 with n3|n3
         ·rcases c with c|c|c
          ·rcases e1 with e1|e1
           ·linarith only[B,C,K,Q,a0,a9,b1,b9,bad62,c,d4,e1,e2,j,n,plusaug24,pluscut4,q4,r]
           ·linarith only[B,C,M,Q,a3,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,w]
          ·rcases e1 with e1|e1
           ·linarith only[B,C,K,Q,a0,a1,a9,b1,b9,bad62,c,d4,e1,e2,j,n,plusaug24,pluscut4,q4,r]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[M,Q,a1,a3,a9,bad62,c,d2,d4,e1,e9,j,plusaug24,plusaug89,pluscut4,q4]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,s3]
             ·rcases g8 with g8|g8
              ·linarith only[Q,a1,a3,b1,b2,b3,b7,b9,c,d6,d9,g8,n3,plusaug31,plusaug89,pluscut4,q4,s3]
              ·linarith only[B,C,M,N,Q,a1,b3,b7,bad62,c,c8,d2,d4,d6,d9,e2,e9,g8,n3,plusaug24,plusaug56,pluscut4,s3]
          ·rcases e1 with e1|e1
           ·linarith only[B,C,K,Q,a0,a2,a8,a9,b0,b1,b9,bad62,c,c8,d4,e1,e2,e9,j,plusaug24,pluscut4,q4]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[B,C,M,Q,a3,b0,bad62,c,c8,d2,e1,e9,j,p,plusaug24,plusaug89,pluscut4,w]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[B,C,L,M,N,Q,a3,a9,b0,b8,bad62,c,c8,d2,d6,e1,e9,n,plusaug24,plusaug31,q4]
             ·linarith only[C,L,N,a2,a3,a8,b0,b2,bad62,c,c8,d2,d6,e1,e9,n,p,plusaug24,plusaug31,plusaug56,plusaug89,q4]
         ·rcases m4 with m4|m4
          ·rcases A with A|A
           ·rcases plusaug89 with plusaug89|plusaug89
            ·rcases e1 with e1|e1
             ·linarith only[A,a9,d4,e1,e2]
             ·linarith only[B,C,M,Q,a0,a3,b0,bad62,c9,d2,d4,e1,e9,j,m4,p,plusaug24,plusaug89,pluscut4,w]
            ·rcases c with c|c|c
             ·linarith only[c,plusaug89]
             ·linarith only[A,B,C,N,a1,a2,a8,a9,b0,b8,bad62,c,c8,d2,e2,h1,m4,n,plusaug24,plusaug56,plusaug89,pluscut4,q4]
             ·linarith only[A,B,C,a2,a8,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j,m4,plusaug24,plusaug56,plusaug89,pluscut4,q4]
           ·rcases f4 with f4|f4
            ·linarith only[A,a2,a8,b0,b1,b9,c8,d0,d4,f4,m4,n,w]
            ·rcases c with c|c|c
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[A,M,Q,a0,a3,a9,b8,bad62,c,c9,d2,d4,e9,j,m4,p,plusaug24,plusaug42,pluscut4,q4,r]
              ·linarith only[B,C,L,M,Q,a0,a2,a8,a9,bad62,c,c9,d6,e2,f4,h1,j,m4,n,plusaug24,plusaug42,pluscut4,q4]
              ·linarith only[M,Q,a0,a3,a8,a9,b0,bad62,c,c9,d2,d4,e9,f4,j,m4,n,plusaug24,plusaug42,q4,r]
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[A,M,Q,a1,a3,a9,b0,b8,bad62,c,c9,d4,h1,j,m4,p,plusaug24,plusaug42,pluscut4,q4,r]
              ·linarith only[A,B,C,L,M,Q,a0,a1,a9,bad62,c,c8,c9,d0,d6,h1,j,m4,n,plusaug24,plusaug42,plusaug56,pluscut4,q4]
              ·linarith only[M,Q,a1,a3,a9,b0,b8,bad62,c,c9,d4,h1,j,m4,p,plusaug24,plusaug42,pluscut4,q4,r]
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[A,B,C,M,a2,a3,a8,b0,b8,bad62,c,c8,c9,h1,j,m4,n,p,plusaug24,plusaug42,plusaug56,pluscut4,q4]
              ·linarith only[A,B,C,L,M,Q,a0,a2,a8,a9,bad62,c,c9,d0,d6,h1,j,m4,n,plusaug24,plusaug42,plusaug56,pluscut4,q4]
              ·linarith only[B,C,M,Q,a2,a8,a9,b0,b8,bad62,c,c8,c9,d2,j,m4,n,p,plusaug24,plusaug42,pluscut4,q4]
          ·rcases f4 with f4|f4
           ·rcases e1 with e1|e1
            ·rcases c with c|c|c
             ·linarith only[B,C,K,W,a0,a9,b1,b7,b9,bad62,c,d4,e1,e2,j,n,n3,plusaug24,pluscut4,q4,r]
             ·linarith only[B,C,K,Q,a0,a1,a9,b1,b9,bad62,c,d4,e1,e2,j,n,plusaug24,pluscut4,q4,r]
             ·linarith only[B,C,K,Q,a0,a2,a8,a9,b1,b9,bad62,c,c8,d4,e0,e1,e2,j,m4,n,plusaug24,pluscut4,q4]
            ·rcases c with c|c|c
             ·linarith only[B,C,M,Q,a3,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,w]
             ·linarith only[J,M,N,Q,a1,a3,a9,b1,b3,b9,bad62,c,d2,d4,e0,e1,e9,f4,p,plusaug24]
             ·linarith only[B,C,M,N,a2,a3,a8,a9,b0,b1,b9,bad62,c,c8,d2,e0,e1,e9,f4,m4,n,p,plusaug24]
           ·rcases e1 with e1|e1
            ·rcases c with c|c|c
             ·linarith only[B,C,K,W,a0,a9,b1,b7,b9,bad62,c,d4,e1,e2,j,n,n3,plusaug24,pluscut4,q4,r]
             ·linarith only[B,C,K,Q,a0,a1,a9,b1,b9,bad62,c,d4,e1,e2,j,n,plusaug24,pluscut4,q4,r]
             ·linarith only[L,M,a0,a3,a8,a9,bad62,c,c9,d4,d6,e1,e2,f4,h1,j,m4,plusaug24,pluscut4,q4,r]
            ·rcases c with c|c|c
             ·linarith only[B,C,M,Q,a3,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,w]
             ·rcases plusaug89 with plusaug89|plusaug89
              ·linarith only[M,Q,a1,a3,a9,bad62,c,d2,d4,e1,e9,j,plusaug24,plusaug89,pluscut4,q4]
              ·rcases plusaug31 with plusaug31|plusaug31
               ·linarith only[M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,s3]
               ·rcases g8 with g8|g8
                ·linarith only[Q,a1,b1,b3,b7,b9,c,d6,d9,g8,n3,plusaug31,plusaug89,pluscut4,q4,s3]
                ·linarith only[B,C,M,N,Q,a1,b3,b7,bad62,c,c8,d2,d4,d6,d9,e2,e9,g8,n3,plusaug24,plusaug56,pluscut4,s3]
             ·linarith only[C,M,N,Q,a3,a8,b0,b2,bad62,c,c8,d2,e1,e2,e9,f4,m4,n,p,plusaug24,plusaug56,q4]
        ·rcases A with A|A
         ·rcases m4 with m4|m4
          ·rcases plusaug89 with plusaug89|plusaug89
           ·rcases e1 with e1|e1
            ·linarith only[A,a9,d4,e1,e2]
            ·linarith only[A,B,M,Q,a0,b0,b8,bad62,d2,d4,e1,e9,h1,j,m4,p,plusaug24,plusaug56,plusaug89]
           ·rcases c with c|c|c
            ·linarith only[c,plusaug89]
            ·linarith only[A,B,Q,a1,a2,a8,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j,m4,plusaug24,plusaug56,plusaug89,pluscut4,q4]
            ·linarith only[A,B,Q,a2,a8,a9,b0,b8,bad62,c,c8,d2,e2,h1,j,m4,n,plusaug24,plusaug56,plusaug89,pluscut4,q4]
          ·rcases pluscut14 with pluscut14|pluscut14
           ·rcases c with c|c|c
            ·rcases e1 with e1|e1
             ·linarith only[A,a9,d4,e1,e2]
             ·linarith only[A,B,M,Q,a0,b8,bad62,c,d2,d4,e1,e2,e9,j,plusaug24,plusaug56]
            ·rcases e1 with e1|e1
             ·linarith only[A,a9,d4,e1,e2]
             ·rcases j6 with j6|j6
              ·linarith only[A,B,M,Q,a1,b0,b8,bad62,c,d2,d4,e1,e2,e9,h1,j,j6,plusaug24,plusaug56]
              ·rcases plusaug89 with plusaug89|plusaug89
               ·linarith only[A,B,M,Q,b8,bad62,d2,d4,e0,e1,e2,e9,j,j6,plusaug24,plusaug56,plusaug89,pluscut14]
               ·rcases plusaug31 with plusaug31|plusaug31
                ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,plusaug56,pluscut4,q4,s3]
                ·linarith only[B,N,Q,U,a1,b7,bad62,c,c0,d2,d6,d9,e2,e9,plusaug24,plusaug31,plusaug56,plusaug89,pluscut4,q4,r,s3]
            ·rcases plusaug89 with plusaug89|plusaug89
             ·linarith only[B,M,Q,b0,b3,b8,bad62,c,d2,e0,e2,e9,j,m4,p,plusaug24,plusaug56,plusaug89,pluscut4,q4]
             ·rcases plusaug31 with plusaug31|plusaug31
              ·linarith only[A,B,L,M,N,Q,a2,a8,a9,b0,b8,bad62,c,c8,d2,d6,e2,e9,plusaug24,plusaug31,plusaug56,pluscut4]
              ·linarith only[B,L,N,a2,a8,b0,b8,bad62,c,c8,d2,d6,e2,e9,j,p,plusaug24,plusaug31,plusaug56,plusaug89,pluscut4,q4]
           ·rcases c with c|c|c
            ·rcases e1 with e1|e1
             ·linarith only[A,a9,d4,e1,e2]
             ·linarith only[A,B,M,Q,a0,b8,bad62,c,d2,d4,e1,e2,e9,j,plusaug24,plusaug56]
            ·rcases e1 with e1|e1
             ·linarith only[A,a9,d4,e1,e2]
             ·rcases plusaug89 with plusaug89|plusaug89
              ·linarith only[A,B,M,Q,a0,b8,bad62,d2,d4,e1,e2,e9,j,plusaug24,plusaug56,plusaug89]
              ·rcases plusaug31 with plusaug31|plusaug31
               ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,n,plusaug24,plusaug31,plusaug56,q4,s3]
               ·linarith only[B,N,Q,U,a1,b7,bad62,c,c0,d2,d6,d9,e2,e9,n,plusaug24,plusaug31,plusaug56,plusaug89,q4,r,s3]
            ·linarith only[A,B,K,M,Q,a0,a2,a8,bad62,c,c8,d2,d4,e2,e9,j,p,plusaug24,plusaug56,pluscut14,pluscut4]
         ·rcases m4 with m4|m4
          ·rcases plusaug89 with plusaug89|plusaug89
           ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
            ·linarith only[A,B,M,Q,a0,b8,bad62,c9,d2,d4,e9,h1,j,m4,n,p,plusaug24,plusaug42,plusaug56,plusaug89,q4,r]
            ·linarith only[B,L,M,Q,a0,a2,a8,a9,b1,b9,bad62,c9,d6,e2,h1,j,m4,n,plusaug24,plusaug42,plusaug56,plusaug89,pluscut4,q4]
            ·linarith only[B,M,Q,a0,a9,b8,bad62,d2,d4,e9,j,n,plusaug24,plusaug42,plusaug56,plusaug89,q4]
           ·rcases c with c|c|c
            ·linarith only[c,plusaug89]
            ·linarith only[A,B,M,N,Q,a1,a2,a8,a9,b0,b8,bad62,c,c8,d0,d2,e9,h1,m4,plusaug24,plusaug56,plusaug89,pluscut4,q4]
            ·linarith only[A,B,C,L,M,Q,a2,a8,b0,b8,bad62,c,c8,d0,d2,d6,h1,j,m4,n,plusaug24,plusaug89,pluscut4,q4]
          ·rcases pluscut14 with pluscut14|pluscut14
           ·rcases c with c|c|c
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[A,B,M,Q,b3,b8,bad62,c,d2,d4,e2,e9,j,n,plusaug24,plusaug42,plusaug56,pluscut14,q4]
             ·linarith only[B,M,N,Q,U,b7,b8,bad62,c,c0,d2,d6,d9,e2,e9,n,plusaug24,plusaug42,plusaug56,pluscut14,q4,r,s3]
             ·linarith only[B,M,Q,a0,a9,b8,bad62,c,d2,d4,e9,j,n,plusaug24,plusaug42,plusaug56,q4]
            ·rcases e1 with e1|e1
             ·linarith only[A,B,a1,a9,b1,b9,bad62,c,d0,d2,d4,d6,e1,e2,e9,j,plusaug24,plusaug56,pluscut14,pluscut4,q4,s3]
             ·rcases j6 with j6|j6
              ·linarith only[B,C,M,Q,a1,b0,b8,bad62,c,c8,d2,d4,e1,e9,h1,j,j6,n,plusaug24,plusaug56,q4]
              ·rcases plusaug89 with plusaug89|plusaug89
               ·linarith only[B,C,M,Q,b8,bad62,c8,d2,d4,e0,e1,e9,j,j6,n,plusaug24,plusaug56,plusaug89,pluscut14,q4]
               ·rcases plusaug31 with plusaug31|plusaug31
                ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,plusaug56,pluscut4,q4,s3]
                ·linarith only[B,N,Q,U,a1,b7,bad62,c,c0,d2,d6,d9,e2,e9,plusaug24,plusaug31,plusaug56,plusaug89,pluscut4,q4,r,s3]
            ·rcases r7 with r7|r7
             ·rcases f4 with f4|f4
              ·linarith only[B,J,M,N,a2,a9,b1,b3,b9,bad62,c,c8,d2,d4,e0,e2,e9,f4,m4,n,p,plusaug24,plusaug56]
              ·linarith only[B,N,Q,a2,a8,b0,b8,bad62,c,c8,d2,e2,f4,j,m4,n,p,plusaug24,plusaug56,pluscut4,q4,r7]
             ·linarith only[B,C,L,M,N,Q,b0,b8,bad62,c,c8,d2,d6,e2,e9,j,p,plusaug24,pluscut4,r7]
           ·rcases e1 with e1|e1
            ·rcases c with c|c|c
             ·linarith only[B,Q,W,a0,a9,b1,b7,b9,bad62,c,c0,d4,e1,e2,j,plusaug24,plusaug56,pluscut4,q4,r]
             ·linarith only[B,K,M,Q,a0,a1,a9,bad62,c,d4,e1,e2,j,plusaug24,plusaug56,pluscut4,q4,r]
             ·linarith only[B,K,M,a0,a2,a8,a9,bad62,c,c8,d4,e0,e1,e2,j,m4,n,p,plusaug24,plusaug56,pluscut4,q4]
            ·rcases c with c|c|c
             ·linarith only[B,C,M,Q,a0,b8,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,plusaug56,q4]
             ·rcases plusaug89 with plusaug89|plusaug89
              ·linarith only[B,C,M,Q,a1,b8,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,plusaug56,plusaug89,q4]
              ·rcases plusaug31 with plusaug31|plusaug31
               ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,plusaug56,pluscut4,q4,s3]
               ·linarith only[B,N,Q,U,a1,b7,bad62,c,c0,d2,d6,d9,e2,e9,plusaug24,plusaug31,plusaug56,plusaug89,pluscut4,q4,r,s3]
             ·linarith only[B,C,M,a2,a8,bad62,c,c8,d2,e0,e1,e2,e9,j,m4,n,p,plusaug24,plusaug56,pluscut14,q]
       ·rcases plusaug56 with plusaug56|plusaug56
        ·rcases n3 with n3|n3
         ·rcases c with c|c|c
          ·rcases e1 with e1|e1
           ·linarith only[B,C,K,Q,a0,a9,b1,b9,bad62,c,d4,e1,e2,j,n,plusaug24,pluscut4,q4,r]
           ·linarith only[B,C,M,Q,a3,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,w]
          ·rcases e1 with e1|e1
           ·linarith only[B,C,K,Q,a0,a1,a9,b1,b9,bad62,c,d4,e1,e2,j,n,plusaug24,pluscut4,q4,r]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[M,Q,a1,a3,a9,bad62,c,d2,d4,e1,e9,j,plusaug24,plusaug89,pluscut4,q4]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,s3]
             ·rcases g8 with g8|g8
              ·linarith only[Q,a1,a3,b1,b2,b3,b7,b9,c,d6,d9,g8,n3,plusaug31,plusaug89,pluscut4,q4,s3]
              ·linarith only[B,C,M,N,Q,a1,b3,b7,bad62,c,c8,d2,d4,d6,d9,e2,e9,g8,n3,plusaug24,plusaug56,pluscut4,s3]
          ·rcases e1 with e1|e1
           ·linarith only[B,C,K,Q,a0,a2,a8,a9,b0,b1,b9,bad62,c,c8,d4,e1,e2,e9,j,plusaug24,pluscut4,q4]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[B,C,M,Q,a3,b0,bad62,c,c8,d2,e1,e9,j,p,plusaug24,plusaug89,pluscut4,w]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[B,C,L,M,N,Q,a3,a9,b0,b8,bad62,c,c8,d2,d6,e1,e9,n,plusaug24,plusaug31,q4]
             ·linarith only[C,L,N,a2,a3,a8,b0,b2,bad62,c,c8,d2,d6,e1,e9,n,p,plusaug24,plusaug31,plusaug56,plusaug89,q4]
         ·rcases m4 with m4|m4
          ·rcases plusaug89 with plusaug89|plusaug89
           ·rcases e1 with e1|e1
            ·linarith only[B,C,W,a0,a2,a8,a9,b0,b1,b7,b9,bad62,c8,c9,d4,e1,e2,e9,j,m4,n3,plusaug24,plusaug89,pluscut4,q4]
            ·linarith only[B,C,M,Q,a0,a3,b0,bad62,c9,d2,d4,e1,e9,j,m4,p,plusaug24,plusaug89,pluscut4,w]
           ·rcases c with c|c|c
            ·linarith only[c,plusaug89]
            ·linarith only[B,C,L,M,N,a1,a9,b0,b8,bad62,c,c8,c9,d6,e2,e9,h1,m4,plusaug24,plusaug56,plusaug89,pluscut4,q4]
            ·linarith only[B,C,M,a2,a8,a9,b0,b8,bad62,c,c8,c9,e2,e9,h1,j,m4,plusaug24,plusaug56,plusaug89,pluscut4,q4]
          ·rcases e1 with e1|e1
           ·rcases c with c|c|c
            ·linarith only[B,C,K,W,a0,a9,b1,b7,b9,bad62,c,d4,e1,e2,j,n,n3,plusaug24,pluscut4,q4,r]
            ·linarith only[B,C,K,Q,a0,a1,a9,b1,b9,bad62,c,d4,e1,e2,j,n,plusaug24,pluscut4,q4,r]
            ·linarith only[B,C,K,Q,a0,a2,a8,a9,b1,b9,bad62,c,c8,d4,e0,e1,e2,e9,j,m4,plusaug24,pluscut4,q4]
           ·rcases c with c|c|c
            ·linarith only[B,C,M,Q,a3,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,w]
            ·rcases plusaug89 with plusaug89|plusaug89
             ·linarith only[M,Q,a1,a3,a9,bad62,c,d2,d4,e1,e9,j,plusaug24,plusaug89,pluscut4,q4]
             ·rcases g8 with g8|g8
              ·rcases plusaug31 with plusaug31|plusaug31
               ·linarith only[M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,s3]
               ·linarith only[Q,a1,b1,b3,b7,b9,c,d6,d9,g8,n3,plusaug31,plusaug89,pluscut4,q4,s3]
              ·linarith only[B,C,M,N,Q,a1,b3,b7,bad62,c,c8,d2,d4,d6,d9,e2,e9,g8,n,n3,plusaug24,plusaug56,s3]
            ·rcases f4 with f4|f4
             ·linarith only[B,C,M,N,a2,a3,a8,a9,b0,b1,b9,bad62,c,c8,d2,e0,e1,e9,f4,m4,n,p,plusaug24]
             ·linarith only[C,M,N,Q,a3,a8,b0,b2,bad62,c,c8,d2,e1,e2,e9,f4,m4,n,p,plusaug24,plusaug56,q4]
        ·rcases m4 with m4|m4
         ·rcases c with c|c|c
          ·linarith only[B,M,Q,a0,a2,a8,b0,b8,bad62,c,d2,e2,h1,j,m4,n,p,plusaug24,plusaug56,pluscut4,q4]
          ·linarith only[B,M,Q,a0,a1,a2,a8,b0,b8,bad62,c,d2,e2,h1,j,m4,n,p,plusaug24,plusaug56,pluscut4,q4]
          ·rcases g8 with g8|g8
           ·linarith only[B,M,Q,a0,a2,a8,b0,b8,bad62,c,d2,e2,e9,g8,h1,j,m4,plusaug24,plusaug56,pluscut4,q4]
           ·linarith only[B,C,L,Q,a0,a2,a8,b0,bad62,c,c8,d6,d7,e2,e9,g8,h1,j,m4,plusaug24,pluscut4,q,q4]
         ·rcases pluscut14 with pluscut14|pluscut14
          ·rcases A with A|A
           ·rcases c with c|c|c
            ·rcases e1 with e1|e1
             ·linarith only[A,a9,d4,e1,e2]
             ·linarith only[A,B,M,Q,a0,b8,bad62,c,d2,d4,e1,e2,e9,j,plusaug24,plusaug56]
            ·rcases e1 with e1|e1
             ·linarith only[A,a9,d4,e1,e2]
             ·rcases j6 with j6|j6
              ·linarith only[A,B,M,Q,a1,b0,b8,bad62,c,d2,d4,e1,e2,e9,h1,j,j6,plusaug24,plusaug56]
              ·rcases plusaug89 with plusaug89|plusaug89
               ·linarith only[A,B,M,Q,b8,bad62,d2,d4,e0,e1,e2,e9,j,j6,plusaug24,plusaug56,plusaug89,pluscut14]
               ·rcases plusaug31 with plusaug31|plusaug31
                ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,plusaug56,pluscut4,q4,s3]
                ·linarith only[B,N,Q,U,a1,b7,bad62,c,c0,d2,d6,d9,e2,e9,plusaug24,plusaug31,plusaug56,plusaug89,pluscut4,q4,r,s3]
            ·linarith only[A,B,C,M,N,Q,a2,a8,b0,b8,bad62,c,c8,d2,e2,e9,j,p,plusaug24,plusaug56,pluscut4]
           ·rcases c with c|c|c
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[A,B,M,Q,b3,b8,bad62,c,d2,d4,e2,e9,j,n,plusaug24,plusaug42,plusaug56,pluscut14,q4]
             ·linarith only[B,M,N,Q,U,b7,b8,bad62,c,c0,d2,d6,d9,e2,e9,n,plusaug24,plusaug42,plusaug56,pluscut14,q4,r,s3]
             ·linarith only[B,M,Q,a0,a9,b8,bad62,c,d2,d4,e9,j,n,plusaug24,plusaug42,plusaug56,q4]
            ·rcases j6 with j6|j6
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[A,B,C,M,Q,a1,b0,b8,bad62,c,c8,d2,d4,e9,h1,j,j6,n,plusaug24,plusaug42,plusaug56,q4]
              ·linarith only[B,M,Q,a1,a9,b8,bad62,c,d2,e2,e9,h1,j,j6,n,plusaug24,plusaug42,plusaug56,pluscut14,q4]
              ·linarith only[B,M,Q,a1,b0,b8,bad62,c,c9,d2,d4,e9,h1,j,j6,n,plusaug24,plusaug42,plusaug56,q4,r]
             ·rcases plusaug89 with plusaug89|plusaug89
              ·linarith only[B,M,Q,b3,b8,bad62,d2,d4,e0,e2,e9,j,j6,plusaug24,plusaug56,plusaug89,pluscut14,pluscut4,q4]
              ·rcases plusaug31 with plusaug31|plusaug31
               ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,n,plusaug24,plusaug31,plusaug56,q4,s3]
               ·linarith only[B,N,Q,U,a1,b7,bad62,c,c0,d2,d6,d9,e2,e9,n,plusaug24,plusaug31,plusaug56,plusaug89,q4,r,s3]
            ·rcases g8 with g8|g8
             ·linarith only[B,M,N,Q,U,a2,a8,b0,b8,bad62,c,d2,d4,d6,e2,e9,g8,plusaug24,plusaug56,pluscut4,q4,s3]
             ·linarith only[B,C,L,M,N,Q,b0,bad62,c,c8,d2,d6,e2,e9,g8,j,p,plusaug24,pluscut14,pluscut4]
          ·rcases e1 with e1|e1
           ·rcases c with c|c|c
            ·linarith only[B,Q,W,a0,a9,b1,b7,b9,bad62,c,c0,d4,e1,e2,j,plusaug24,plusaug56,pluscut4,q4,r]
            ·linarith only[B,K,M,Q,a0,a1,a9,bad62,c,d4,e1,e2,j,plusaug24,plusaug56,pluscut4,q4,r]
            ·linarith only[B,M,Q,a0,a2,a8,b8,bad62,c,d2,d4,e1,e2,e9,j,plusaug24,plusaug56,pluscut14,pluscut4,q4]
           ·rcases c with c|c|c
            ·linarith only[B,C,M,Q,a0,b8,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,plusaug56,q4]
            ·rcases plusaug89 with plusaug89|plusaug89
             ·linarith only[B,C,M,Q,a1,b8,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,plusaug56,plusaug89,q4]
             ·rcases plusaug31 with plusaug31|plusaug31
              ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,plusaug56,pluscut4,q4,s3]
              ·linarith only[B,N,Q,U,a1,b7,bad62,c,c0,d2,d6,d9,e2,e9,plusaug24,plusaug31,plusaug56,plusaug89,pluscut4,q4,r,s3]
            ·linarith only[B,C,M,a2,a8,bad62,c,c8,d2,e0,e1,e2,e9,j,m4,n,p,plusaug24,plusaug56,pluscut14,q]
      ·rcases a2 with a2|a2
       ·rcases m4 with m4|m4
        ·rcases plusaug56 with plusaug56|plusaug56
         ·rcases A with A|A
          ·rcases plusaug89 with plusaug89|plusaug89
           ·rcases e1 with e1|e1
            ·linarith only[A,a9,d4,e1,e2]
            ·linarith only[A,B,C,M,Q,a0,a3,a9,b0,bad62,c9,d2,d4,e1,e9,j,m4,p,plusaug24,plusaug89,pluscut4]
           ·rcases c with c|c|c
            ·linarith only[c,plusaug89]
            ·linarith only[A,B,C,N,a1,a2,a8,a9,b0,b8,bad62,c,c8,d2,e2,h1,m4,n,plusaug24,plusaug56,plusaug89,pluscut4,q4]
            ·linarith only[A,B,C,a2,a8,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j,m4,plusaug24,plusaug56,plusaug89,pluscut4,q4]
          ·rcases e1 with e1|e1
           ·rcases c with c|c|c
            ·linarith only[A,B,C,a0,a2,a8,a9,b1,b9,bad62,c,c8,c9,d0,d4,e1,e2,h1,j,m4,n,plusaug24,pluscut4,q4]
            ·linarith only[A,B,C,L,M,a0,a1,a2,a8,a9,bad62,c,c9,d0,d4,d6,e1,e2,j,m4,n,p,plusaug24,pluscut4,q4]
            ·linarith only[A,B,C,L,a0,a2,a8,a9,b1,b9,bad62,c,c8,c9,d0,d4,d6,e1,e2,j,m4,n,plusaug24,pluscut4,q4]
           ·rcases c with c|c|c
            ·linarith only[B,C,M,Q,a0,a3,b0,bad62,c,c9,d2,d4,e1,e9,j,m4,p,plusaug24,pluscut4,w]
            ·linarith only[M,Q,a1,a3,a9,b0,b8,bad62,c,c9,d4,e1,h1,j,m4,p,plusaug24,pluscut4,q4,r]
            ·linarith only[B,C,M,Q,a2,a8,b0,b8,bad62,c,c8,c9,d2,e1,j,m4,n,p,plusaug24,plusaug56,pluscut4,q4]
         ·rcases A with A|A
          ·rcases plusaug89 with plusaug89|plusaug89
           ·rcases e1 with e1|e1
            ·linarith only[A,a9,d4,e1,e2]
            ·linarith only[A,B,M,Q,a0,b0,b8,bad62,d2,d4,e1,e9,h1,j,m4,p,plusaug24,plusaug56,plusaug89]
           ·rcases c with c|c|c
            ·linarith only[c,plusaug89]
            ·linarith only[A,B,Q,a1,a2,a8,a9,b0,b8,bad62,c,c8,d2,e2,e9,h1,j,m4,plusaug24,plusaug56,plusaug89,pluscut4,q4]
            ·linarith only[A,B,Q,a2,a8,a9,b0,b8,bad62,c,c8,d2,e2,h1,j,m4,n,plusaug24,plusaug56,plusaug89,pluscut4,q4]
          ·rcases c with c|c|c
           ·linarith only[A,B,M,Q,a0,b0,bad62,c,c9,d2,d4,d6,h1,j,m4,n,p,plusaug24,plusaug56,q4,r,s3]
           ·linarith only[A,B,M,Q,a1,a2,a8,b0,b8,bad62,c,c9,d2,d6,h1,j,m4,n,p,plusaug24,plusaug56,pluscut4,q4,r,s3]
           ·linarith only[A,B,M,Q,a0,a2,a8,b0,b8,bad62,c,c8,d0,d2,d6,e9,h1,j,m4,plusaug24,plusaug56,pluscut4,q4,s3]
        ·rcases plusaug56 with plusaug56|plusaug56
         ·rcases c with c|c|c
          ·rcases e1 with e1|e1
           ·linarith only[B,C,K,Q,a0,a9,b1,b9,bad62,c,d4,e1,e2,j,n,plusaug24,pluscut4,q4,r]
           ·linarith only[B,C,M,Q,a3,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,w]
          ·rcases e1 with e1|e1
           ·linarith only[B,C,K,Q,a0,a1,a9,b1,b9,bad62,c,d4,e1,e2,e9,j,plusaug24,pluscut4,q4,r]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[M,Q,a1,a3,a9,bad62,c,d2,d4,e1,e9,j,plusaug24,plusaug89,pluscut4,q4]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[M,N,Q,a1,a3,b1,b2,b3,b8,b9,bad62,c,d2,e2,e9,plusaug24,plusaug31,plusaug56]
             ·linarith only[B,C,N,Q,U,a1,b3,bad62,c,c8,d2,d6,e2,n,plusaug24,plusaug31,plusaug56,plusaug89,pluscut4,q4,s3]
          ·rcases r7 with r7|r7
           ·rcases plusaug31 with plusaug31|plusaug31
            ·linarith only[B,C,M,N,Q,a2,a8,b0,b8,bad62,c,c8,d2,e2,e9,p,plusaug24,plusaug31,plusaug56,pluscut4,q4]
            ·rcases e1 with e1|e1
             ·linarith only[B,C,K,Q,a2,a8,a9,b1,b9,bad62,c,c8,d4,e0,e1,e2,e9,j,m4,plusaug24,pluscut4,q4,r7]
             ·linarith only[N,a2,a3,a8,b0,bad62,c,c8,d2,e0,e1,e9,m4,n,p,plusaug24,plusaug31,q4,r7]
           ·linarith only[B,C,M,N,Q,b3,bad62,c,c8,d2,d4,e2,e9,j,p,plusaug24,plusaug56,pluscut4,r7]
         ·rcases e1 with e1|e1
          ·rcases c with c|c|c
           ·linarith only[B,Q,W,a0,a9,b1,b7,b9,bad62,c,c0,d4,e1,e2,j,plusaug24,plusaug56,pluscut4,q4,r]
           ·linarith only[B,K,M,Q,a0,a1,a9,bad62,c,d4,e1,e2,j,plusaug24,plusaug56,pluscut4,q4,r]
           ·linarith only[B,K,L,M,a0,a2,a8,a9,b7,bad62,c,c0,d4,d6,d9,e0,e1,e2,e9,j,m4,p,plusaug24,plusaug56,pluscut4,q4]
          ·rcases c with c|c|c
           ·linarith only[B,C,M,Q,a0,b8,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,plusaug56,q4]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[B,C,M,Q,a1,b8,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,plusaug56,plusaug89,q4]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,plusaug56,pluscut4,q4,s3]
             ·linarith only[B,C,Q,U,a1,b3,bad62,c,c8,d2,d6,e2,e9,j,plusaug24,plusaug31,plusaug89,pluscut4,q4,s3]
           ·rcases r7 with r7|r7
            ·linarith only[B,M,N,Q,a2,a8,b0,b8,bad62,c,c8,d2,e0,e1,m4,n,p,plusaug24,plusaug56,pluscut4,q4,r7]
            ·linarith only[B,C,M,N,Q,a2,a8,b0,b8,bad62,c,c8,d2,e2,e9,j,n,p,plusaug24,q,r7]
       ·rcases m4 with m4|m4
        ·rcases plusaug56 with plusaug56|plusaug56
         ·rcases plusaug89 with plusaug89|plusaug89
          ·rcases e1 with e1|e1
           ·linarith only[B,C,Q,a0,a2,a8,a9,b0,b1,b9,bad62,c8,c9,d4,e1,e2,j,m4,n,plusaug24,plusaug89,pluscut4,q4]
           ·linarith only[B,C,M,Q,a0,a3,b0,bad62,c9,d2,d4,e1,e9,j,m4,n,p,plusaug24,plusaug89,w]
          ·rcases c with c|c|c
           ·linarith only[c,plusaug89]
           ·linarith only[B,C,M,N,a1,a2,a8,a9,b0,b8,bad62,c,c8,c9,e2,e9,h1,m4,plusaug24,plusaug56,plusaug89,pluscut4,q4]
           ·linarith only[B,C,M,a2,a8,a9,b0,b8,bad62,c,c8,c9,e2,e9,h1,j,m4,plusaug24,plusaug56,plusaug89,pluscut4,q4]
         ·rcases c with c|c|c
          ·linarith only[B,M,Q,a0,a2,a8,b0,b8,bad62,c,d2,e2,h1,j,m4,n,p,plusaug24,plusaug56,pluscut4,q4]
          ·linarith only[B,M,Q,a0,a1,a2,a8,b0,b8,bad62,c,d2,e2,h1,j,m4,n,p,plusaug24,plusaug56,pluscut4,q4]
          ·rcases g8 with g8|g8
           ·linarith only[B,M,Q,a0,a2,a8,b0,b8,bad62,c,d2,e2,e9,g8,h1,j,m4,plusaug24,plusaug56,pluscut4,q4]
           ·linarith only[B,C,Q,a0,a2,a8,b0,b8,bad62,c,c8,d7,e2,e9,g8,h1,j,m4,plusaug24,pluscut4,q,q4]
        ·rcases plusaug56 with plusaug56|plusaug56
         ·rcases c with c|c|c
          ·rcases e1 with e1|e1
           ·linarith only[B,C,K,Q,a0,a9,b1,b9,bad62,c,d4,e1,e2,j,n,plusaug24,pluscut4,q4,r]
           ·linarith only[B,C,M,Q,a3,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,w]
          ·rcases e1 with e1|e1
           ·linarith only[B,C,K,Q,a0,a1,a9,b1,b9,bad62,c,d4,e1,e2,e9,j,plusaug24,pluscut4,q4,r]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[M,Q,a1,a3,a9,bad62,c,d2,d4,e1,e9,j,plusaug24,plusaug89,pluscut4,q4]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[M,N,Q,a1,a3,b1,b2,b3,b8,b9,bad62,c,d2,e2,e9,plusaug24,plusaug31,plusaug56]
             ·linarith only[B,C,N,Q,U,a1,b3,bad62,c,c8,d2,d6,e2,n,plusaug24,plusaug31,plusaug56,plusaug89,pluscut4,q4,s3]
          ·rcases r7 with r7|r7
           ·rcases e1 with e1|e1
            ·linarith only[B,C,K,Q,a2,a8,a9,b1,b9,bad62,c,c8,d4,e0,e1,e2,e9,j,m4,plusaug24,pluscut4,q4,r7]
            ·rcases f4 with f4|f4
             ·linarith only[B,C,M,N,a2,a3,a8,a9,b0,b1,b9,bad62,c,c8,d2,e0,e1,e9,f4,m4,n,p,plusaug24]
             ·linarith only[C,M,N,Q,a3,a8,b0,b2,bad62,c,c8,d2,e2,e9,f4,m4,n,p,plusaug24,plusaug56,q4,r7]
           ·linarith only[B,C,M,N,Q,b3,bad62,c,c8,d2,d4,e2,e9,j,p,plusaug24,plusaug56,pluscut4,r7]
         ·rcases e1 with e1|e1
          ·rcases c with c|c|c
           ·linarith only[B,Q,W,a0,a9,b1,b7,b9,bad62,c,c0,d4,e1,e2,j,plusaug24,plusaug56,pluscut4,q4,r]
           ·linarith only[B,K,M,Q,a0,a1,a9,bad62,c,d4,e1,e2,j,plusaug24,plusaug56,pluscut4,q4,r]
           ·linarith only[B,M,a0,a2,a8,a9,b8,bad62,c,d2,d4,e0,e1,e2,e9,j,m4,plusaug24,plusaug56,pluscut4,q4]
          ·rcases c with c|c|c
           ·linarith only[B,C,M,Q,a0,b8,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,plusaug56,q4]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[B,C,M,Q,a1,b8,bad62,c,c8,d2,d4,e1,e9,j,n,plusaug24,plusaug56,plusaug89,q4]
            ·rcases plusaug31 with plusaug31|plusaug31
             ·linarith only[B,M,N,Q,U,a1,b1,b8,b9,bad62,c,d2,d6,e2,e9,plusaug24,plusaug31,plusaug56,pluscut4,q4,s3]
             ·linarith only[B,C,Q,U,a1,b3,bad62,c,c8,d2,d6,e2,e9,j,plusaug24,plusaug31,plusaug89,pluscut4,q4,s3]
           ·rcases r7 with r7|r7
            ·linarith only[B,C,N,Q,a2,a8,b0,b8,bad62,c,c8,d2,e2,j,n,p,plusaug24,plusaug56,pluscut4,q4,r7]
            ·linarith only[B,C,M,N,Q,a2,a8,b0,b8,bad62,c,c8,d2,e2,e9,j,n,p,plusaug24,q,r7]
    ·rcases plusaug89 with plusaug89|plusaug89
     ·linarith only[K,M,Q,a0,a3,b1,b9,bad62,d2,d4,e2,j,n,plusaug24,plusaug89,pluscut4,r]
     ·rcases e1 with e1|e1
      ·rcases A with A|A
       ·linarith only[A,a9,d4,e1,e2]
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[U,a0,b1,b9,e1,e2,plusaug42]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[Q,a1,a3,a9,b1,b8,b9,bad62,c,d2,d4,e1,e2,j,n,plusaug24,plusaug89,q4]
         ·rcases d6 with d6|d6
          ·linarith only[K,L,N,Q,a3,b1,b9,bad62,c,d2,d6,e2,j,n,p,plusaug24,plusaug42,plusaug89,pluscut4,r]
          ·rcases c4 with c4|c4
           ·linarith only[A,B,K,L,a0,a4,b1,b9,bad62,c,c4,c7,d0,d2,d6,e1,e2,j,n,p,plusaug24,plusaug42,pluscut4,q4,r]
           ·linarith only[A,B,L,a0,a3,a9,b1,b9,bad62,c,c4,d0,d2,d6,e1,e2,j,n,p,plusaug24,q4]
        ·linarith only[e1,plusaug42,plusaug8]
      ·rcases c with c|c|c
       ·linarith only[c,plusaug89]
       ·rcases d6 with d6|d6
        ·linarith only[M,N,Q,U,a1,a3,b1,b9,bad62,c,d2,d4,d6,e1,n,plusaug24,plusaug89,pluscut4,s3]
        ·linarith only[M,N,Q,U,a1,a3,b1,b8,b9,bad62,c,d2,d6,e1,n,plusaug24,plusaug89,pluscut4,s3]
       ·rcases d6 with d6|d6
        ·linarith only[K,L,M,N,Q,a3,b0,b1,b9,bad62,c,d2,d6,e1,j,n,p,plusaug24,pluscut4,r]
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases g8 with g8|g8
          ·rcases b4 with b4|b4
           ·linarith only[M,N,Q,a3,a9,b1,b4,b9,bad62,c,d2,g8,j,n,p,plusaug24,plusaug31,pluscut4,w]
           ·linarith only[M,Q,U,a3,b1,b4,b9,bad62,c,d2,e1,g8,j,n,p,plusaug24,plusaug31,pluscut4,w]
          ·rcases C with C|C
           ·rcases b4 with b4|b4
            ·rcases A with A|A
             ·rcases c4 with c4|c4
              ·rcases a2 with a2|a2
               ·linarith only[A,B,C,M,N,a2,a8,b0,b4,bad62,c,c8,d2,e2,g8,n,p,plusaug24,plusaug31,pluscut4]
               ·linarith only[A,B,K,M,a0,a2,a4,a8,b0,bad62,c,c4,c7,d2,e2,j,n,p,plusaug24,plusaug31,pluscut4,r]
              ·rcases a2 with a2|a2
               ·linarith only[A,B,C,M,N,a2,a8,b0,b4,bad62,c,c4,c8,d2,g8,n,p,plusaug24,plusaug31,pluscut4]
               ·linarith only[A,B,M,N,a2,a3,a8,a9,b4,bad62,c,c4,d2,g8,j,n,p,plusaug24,pluscut4,w]
             ·rcases c4 with c4|c4
              ·linarith only[A,B,C,J,K,L,M,N,a4,b0,bad62,c,c4,c7,d0,d2,d6,j,n,p,plusaug24,pluscut4,r,w]
              ·rcases a2 with a2|a2
               ·linarith only[B,M,N,a2,a8,b0,b4,bad62,c,c4,c8,d2,g8,n,p,plusaug24,plusaug31,pluscut4,q4,w]
               ·rcases f4 with f4|f4
                ·linarith only[a2,c4,e0,f4]
                ·rcases j2 with j2|j2
                 ·rcases j6 with j6|j6
                  ·rcases r7 with r7|r7
                   ·linarith only[B,M,a2,a3,a8,a9,b4,bad62,c,c4,d2,h1,j,j6,n,p,plusaug24,q4,r7,w]
                   ·linarith only[B,M,a2,a3,a8,a9,b4,bad62,c,c4,h1,j,j6,n,p,plusaug24,q,r7,w]
                  ·rcases r7 with r7|r7
                   ·rcases c2 with c2|c2
                    ·linarith only[B,M,N,a3,a8,a9,b4,bad62,c,c2,c4,d2,e2,f4,j6,n,p,plusaug24,q4,r7]
                    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                      ·linarith only[B,C,L,M,N,a8,b4,b7,bad62,c,c2,d2,d6,d9,f4,g8,j2,j6,n,p,plusadv12,plusaug24,plusaug41,pluscut4,w]
                      ·linarith only[B,C,L,N,U,a8,b4,b7,bad62,c,c0,c2,d2,d6,d9,e0,f4,g8,j6,n,plusadv12,plusaug24,plusaug31,pluscut4,r,r7]
                      ·linarith only[L,M,N,a3,a8,b4,b7,b8,bad62,c,c2,d2,d6,d9,f4,j2,j6,n,plusadv12,plusaug24,plusaug41,q,q4]
                      ·linarith only[M,Q,U,a3,a8,a9,b4,b7,bad62,c,c2,d2,d9,f4,j2,j6,n,p,plusadv12,plusaug24,q,q4]
                     ·linarith only[B,M,N,W,a8,b1,b4,b7,b9,bad62,c,c4,d2,f4,g8,j2,j6,n,p,plusaug24,plusaug41,pluscut4,w]
                     ·linarith only[B,M,N,a3,a8,a9,b4,bad62,c,c2,c4,f4,h1,n,p,plusaug24,plusaug41,q,r7]
                   ·linarith only[M,N,Q,a3,a8,a9,b4,b8,bad62,c,e2,f4,j6,n,p,plusaug24,q,r7]
                 ·linarith only[B,M,N,a4,a8,b4,bad62,c,c4,c7,d2,f4,h1,j,j2,n,p,plusaug24,q,q4,w]
            ·rcases A with A|A
             ·rcases c4 with c4|c4
              ·rcases a2 with a2|a2
               ·linarith only[A,B,C,L,M,N,U,a2,a8,b4,b8,bad62,c,c8,d2,d6,g8,n,p,plusaug24,plusaug31,pluscut4,w]
               ·linarith only[A,B,K,M,a0,a2,a4,a8,b0,bad62,c,c4,c7,d2,e2,j,n,p,plusaug24,plusaug31,pluscut4,r]
              ·rcases a2 with a2|a2
               ·linarith only[A,B,C,L,M,N,U,a2,a8,b4,b8,bad62,c,c8,d2,d6,g8,n,p,plusaug24,plusaug31,pluscut4,w]
               ·linarith only[A,B,L,M,U,a0,a2,a8,b4,bad62,c,c4,d2,d6,g8,j,n,p,plusaug24,plusaug31,pluscut4,w]
             ·rcases c4 with c4|c4
              ·linarith only[A,B,C,J,K,L,M,N,a4,b0,bad62,c,c4,c7,d0,d2,d6,j,n,p,plusaug24,pluscut4,r,w]
              ·rcases j6 with j6|j6
               ·rcases pluscut14 with pluscut14|pluscut14
                ·rcases c2 with c2|c2
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·rcases r7 with r7|r7
                   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                    ·linarith only[A,B,C,J,L,M,N,bad62,c,c2,c4,d2,d6,g8,h1,j6,n,plusadv12,plusaug24,plusaug41,pluscut14,pluscut4,r7]
                    ·linarith only[A,B,C,J,L,N,U,b0,bad62,c,c4,d2,d6,g8,j,n,plusadv12,plusaug24,plusaug31,pluscut14,pluscut4,r7]
                    ·linarith only[A,B,L,M,N,a9,b4,bad62,c,c2,c4,d2,d6,h1,j6,n,plusadv12,plusaug24,plusaug41,q4,r7]
                    ·linarith only[A,B,U,a3,a9,bad62,c,c2,c4,d1,d2,h1,j6,n,p,plusadv12,plusaug24,plusaug41,q4,r7]
                   ·linarith only[B,C,J,M,Q,a9,b8,bad62,c,c2,e2,h1,j,j6,n,plusaug24,pluscut14,q,r7]
                  ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c2,c4,d2,d6,g8,h1,j6,n,plusaug24,plusaug41,pluscut14,pluscut4,q4]
                  ·rcases r7 with r7|r7
                   ·linarith only[A,B,L,N,a9,b4,bad62,c,c4,d6,e1,h1,j,j6,n,plusaug24,plusaug41,pluscut14,q,r7]
                   ·linarith only[B,C,J,M,Q,a9,b8,bad62,c,c2,e2,h1,j,j6,n,plusaug24,pluscut14,q,r7]
                 ·rcases r7 with r7|r7
                  ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                    ·linarith only[L,b0,c2,d6,h1,j6,plusadv12,plusaug41,r7,w]
                    ·linarith only[A,B,C,J,L,U,a3,b0,bad62,c,c2,c4,d2,d6,j,n,plusadv12,plusaug24,plusaug31,pluscut4,r7,w]
                    ·linarith only[A,B,L,M,N,a9,b4,bad62,c,c2,c4,d6,n,plusadv12,plusaug24,plusaug41,q,r7,w]
                    ·linarith only[A,B,U,a9,b4,bad62,c,c2,c4,d1,n,p,plusadv12,plusaug24,plusaug41,q,r7,w]
                   ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c2,c4,d2,d6,n,p,plusaug24,plusaug41,pluscut14,pluscut4,q,w]
                   ·linarith only[A,B,L,N,U,a9,b4,bad62,c,c2,c4,d6,h1,j6,n,plusaug24,plusaug41,pluscut14,q,r7]
                  ·rcases j2 with j2|j2
                   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                    ·linarith only[B,C,J,L,M,N,b4,b7,bad62,c,c2,d2,d6,d9,e2,j2,n,p,plusadv12,plusaug24,plusaug31,pluscut14,pluscut4,r7]
                    ·linarith only[A,B,C,J,L,M,U,a3,b0,b7,bad62,c,c2,d2,d6,d9,j,j2,n,plusadv12,plusaug24,plusaug31,pluscut4,r7]
                    ·linarith only[B,L,M,N,a8,b4,b7,bad62,c,c4,d6,d9,h1,j,j2,j6,n,p,plusadv12,plusaug24,q,r7,w]
                    ·rcases m4 with m4|m4
                     ·linarith only[M,U,b4,d1,h1,m4,plusadv12,pluscut14,r7,w]
                     ·rcases f4 with f4|f4
                      ·linarith only[W,a0,b4,b7,d1,d9,e0,f4,j2,j6,plusadv12,w]
                      ·rcases plusaug56 with plusaug56|plusaug56
                       ·rcases pluscut25 with pluscut25|pluscut25
                        ·linarith only[M,Q,U,a3,a8,a9,b4,b7,bad62,c,d9,j,j2,n,p,plusadv12,plusaug24,pluscut25,q,w]
                        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                         ·linarith only[B,C,J,U,a0,b7,bad62,c,c2,d9,f4,j,j2,m4,n,p,plusaug24,plusaug41,plusaug56,pluscut25,q]
                         ·linarith only[B,C,J,M,Q,U,b4,b7,bad62,c,c2,d2,d9,f4,j,j2,m4,n,p,plusadv12,plusaug24,plusaug41,plusaug56,pluscut4]
                         ·linarith only[C,J,U,b4,b7,c2,d1,d9,h1,j2,j6,p,plusadv12,plusaug41,plusaug56,pluscut14,pluscut25]
                       ·linarith only[B,M,U,a0,a8,b4,b8,bad62,c,c2,f4,j,m4,n,p,plusadv12,plusaug24,plusaug56,q,r7]
                   ·rcases a2 with a2|a2
                    ·linarith only[B,C,M,N,a2,a4,a8,b0,bad62,c,c2,c7,c8,d2,e2,h1,j2,j6,n,plusaug24,plusaug31,pluscut4,r7]
                    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                     ·linarith only[B,C,J,L,M,N,b0,b4,bad62,c,c4,d2,d6,e2,n,p,plusadv12,plusaug24,plusaug31,pluscut14,pluscut4,r7]
                     ·linarith only[L,M,U,a3,b0,bad62,c,c2,d2,d6,j,n,plusadv12,plusaug24,plusaug31,pluscut14,pluscut4,r7]
                     ·linarith only[B,L,M,N,a2,a8,b4,bad62,c,c4,d6,h1,j,j6,n,p,plusadv12,plusaug24,q,r7]
                     ·linarith only[B,M,Q,U,a2,a4,a8,b4,bad62,c,c4,c7,j2,n,p,plusadv12,plusaug24,pluscut14,q,r7,w]
                ·rcases r7 with r7|r7
                 ·rcases a2 with a2|a2
                  ·linarith only[A,B,C,L,M,N,a2,a8,bad62,c,c8,d0,d2,d6,j,n,p,plusaug24,plusaug31,pluscut14,q4,r7]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[A,B,C,J,L,M,N,bad62,c,c4,d0,d2,d6,j,n,p,plusadv12,plusaug24,pluscut14,pluscut4,q4]
                   ·linarith only[A,B,C,J,L,N,b0,b7,bad62,c,c0,c4,d2,d6,d9,g8,j,n,plusadv12,plusaug24,plusaug31,pluscut14,pluscut4,r,r7]
                   ·linarith only[A,B,L,M,a2,a8,bad62,c,c4,d0,d6,e1,j,n,p,plusadv12,plusaug24,pluscut14,q,r7]
                   ·linarith only[A,B,a0,a2,a8,bad62,c,c4,d2,j,n,p,plusadv12,plusaug24,pluscut14,q,q4,r7,w]
                 ·rcases m4 with m4|m4
                  ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                   ·rcases a2 with a2|a2
                    ·linarith only[A,B,C,L,M,a2,a8,b0,b4,bad62,c,c8,d2,d6,h1,j,m4,n,p,plusaug24,plusaug41,pluscut4,q,r7]
                    ·linarith only[A,B,L,M,a0,a2,a8,b4,bad62,c,c4,d6,h1,j,m4,n,p,plusaug24,plusaug41,pluscut14,q]
                   ·linarith only[A,B,C,J,L,M,N,b4,bad62,c,c4,d2,d6,j,n,p,plusaug24,plusaug41,pluscut4,q,r7,w]
                   ·rcases a2 with a2|a2
                    ·linarith only[A,B,C,L,M,a2,a8,b0,b4,bad62,c,c8,d2,d6,e2,h1,j,m4,n,p,plusaug24,pluscut4,q,r7]
                    ·linarith only[A,B,L,M,a0,a2,a8,b4,bad62,c,c4,d6,h1,j,m4,n,p,plusaug24,plusaug41,q,r7]
                  ·rcases a2 with a2|a2
                   ·linarith only[B,C,M,a2,a8,b0,bad62,c,c8,d2,e2,j,n,p,plusaug24,pluscut14,pluscut4,q,r7]
                   ·linarith only[B,L,M,U,a0,a2,a8,b4,bad62,c,c4,d6,e0,e2,j,m4,n,p,plusaug24,pluscut14,q]
               ·rcases f4 with f4|f4
                ·rcases a2 with a2|a2
                 ·linarith only[B,M,N,a2,a8,b0,b1,b9,bad62,c,c4,c8,d2,e0,e1,f4,g8,n,p,plusaug24,plusaug31,pluscut4]
                 ·linarith only[a2,c4,e0,f4]
                ·rcases r7 with r7|r7
                 ·linarith only[B,C,L,N,U,a8,b4,bad62,c,c4,d2,d6,f4,j,j6,n,p,plusaug24,q,q4,r7]
                 ·linarith only[B,C,M,N,Q,U,a8,b4,b8,bad62,c,e2,f4,j,j6,n,p,plusaug24,q,r7]
           ·rcases a2 with a2|a2<;>linarith only[B,C,M,N,Q,a2,a8,b0,b8,bad62,c,c8,d2,e2,g8,j,n,p,plusaug24,pluscut4,q4]
         ·linarith only[K,L,U,a0,a3,b0,bad62,c,d2,d6,e1,j,n,p,plusaug24,plusaug31,plusaug89,pluscut4,r,w]
   ·rcases j6 with j6|j6
    ·rcases d6 with d6|d6
     ·rcases c with c|c|c
      ·linarith only[Q,a0,a3,a9,b0,bad62,c,c9,d2,e2,e9,h1,j,j6,n,plusaug23,plusaug24,q4,r]
      ·linarith only[Q,a0,a1,a3,b0,b3,b8,bad62,c,d2,e2,h1,j,j6,n,plusaug23,plusaug24,q4]
      ·rcases plusaug29 with plusaug29|plusaug29<;>linarith only[L,a0,a3,a9,b0,bad62,c,c9,d2,d6,e2,e9,h1,j,j6,n,plusaug23,plusaug24,plusaug29,q4,r]
     ·rcases c with c|c|c
      ·linarith only[Q,a0,a3,a9,b0,bad62,c,c9,d2,e2,e9,h1,j,j6,n,plusaug23,plusaug24,q4,r]
      ·linarith only[Q,a0,a1,a3,b0,b3,b8,bad62,c,d2,e2,h1,j,j6,n,plusaug23,plusaug24,q4]
      ·rcases c4 with c4|c4
       ·rcases n3 with n3|n3
        ·rcases a2 with a2|a2
         ·rcases b4 with b4|b4
          ·linarith only[B,a0,a2,a3,a4,a8,a9,b0,b1,b4,b9,bad62,c,c4,c7,c8,d2,h1,j,j6,n,plusaug23,plusaug24,q4,w]
          ·linarith only[Q,U,W,a0,a2,a3,a8,b0,b2,b4,b7,bad62,c,c8,d2,h1,j,j6,n,n3,p,plusaug23,plusaug24,plusaug8,q4]
         ·rcases C with C|C
          ·rcases plusaug29 with plusaug29|plusaug29
           ·linarith only[B,C,J,L,U,a0,a4,b0,bad62,c,c4,c7,c9,d2,d6,e2,e9,h1,j,j6,n,plusaug23,plusaug24,plusaug29,q4,r]
           ·rcases A with A|A
            ·linarith only[A,B,L,U,a0,a2,a4,a8,b0,bad62,c,c4,c7,c9,d2,d6,e2,e9,h1,j,j6,p,plusaug24,plusaug29,r]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[A,B,C,J,L,a0,a4,b0,bad62,c,c4,c7,c9,d0,d2,d6,e9,h1,j,j6,n,plusadv12,plusaug24,plusaug29,q4,r]
             ·linarith only[A,L,U,a0,a3,b0,bad62,c,c9,d2,d6,e9,h1,j,j6,plusadv12,plusaug24,plusaug29,r,w]
             ·linarith only[A,B,C,J,L,N,a4,b0,bad62,c,c4,c7,c9,d0,d2,d6,e9,j,j6,n,plusadv12,plusaug24,plusaug29,q,r]
             ·linarith only[A,B,C,J,K,L,U,a4,b0,bad62,c,c4,c7,d2,d6,e9,j,p,plusadv12,plusaug24,plusaug29,r,w]
          ·linarith only[B,C,Q,a0,a2,a4,a8,b0,b8,bad62,c,c4,c7,c8,d2,e2,h1,j,j6,n,p,plusaug23,plusaug24,q4]
        ·rcases plusaug29 with plusaug29|plusaug29
         ·linarith only[B,L,U,a0,a4,b0,b3,bad62,c,c4,c7,d2,d6,e2,e9,h1,j,j6,n,n3,plusaug23,plusaug24,plusaug29,q4]
         ·rcases a2 with a2|a2
          ·linarith only[L,N,U,a2,a3,a8,b0,b8,bad62,c,c8,d2,d6,e2,h1,j,j6,n,p,plusaug24,plusaug29,q4]
          ·rcases A with A|A
           ·linarith only[A,B,L,U,a0,a2,a4,a8,b0,bad62,c,c4,c7,d2,d6,e2,e9,h1,j,j6,n3,p,plusaug24,plusaug29]
           ·linarith only[A,B,L,N,U,a4,b0,bad62,c,c4,c7,d2,d6,e2,e9,h1,j,j6,n,n3,p,plusaug24,plusaug29,q]
       ·rcases a2 with a2|a2
        ·rcases b4 with b4|b4
         ·linarith only[B,L,U,a0,a2,a8,a9,b0,b4,bad62,c,c4,c8,d2,d6,h1,j,j6,n,plusaug23,plusaug24,plusaug8,q4,w]
         ·linarith only[Q,U,a0,a2,a3,a8,b0,b4,bad62,c,c8,d2,e2,h1,j,j6,n,p,plusaug23,plusaug24,q4]
        ·rcases b4 with b4|b4
         ·linarith only[B,L,U,a0,a2,a8,a9,b4,bad62,c,c4,d2,d6,h1,j,j6,n,plusaug23,plusaug24,q,q4,w]
         ·rcases A with A|A
          ·rcases c1 with c1|c1|c1
           ·linarith only[A,B,L,U,a0,a2,a8,b0,b4,bad62,c,c1,c4,d2,d6,e9,h1,j,j6,p,plusaug24,w]
           ·linarith only[A,B,L,U,a2,a8,b0,b4,bad62,c,c1,c4,d2,d6,e9,h1,j,j6,p,plusaug23,plusaug24,w]
           ·linarith only[A,B,L,U,a0,a2,a8,b0,b4,bad62,c,c1,c4,d2,d6,e9,j,n,plusaug23,plusaug24,q4,w]
          ·rcases plusaug29 with plusaug29|plusaug29
           ·linarith only[A,B,L,a0,a3,b0,bad62,c,c4,d2,d6,e9,h1,j,j6,n,plusaug23,plusaug24,plusaug29,q4,w]
           ·linarith only[A,B,L,U,a0,a2,a8,b4,bad62,c,c4,d6,h1,j,j6,n,p,plusaug24,plusaug29,q,w]
    ·rcases e1 with e1|e1
     ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
      ·linarith only[U,plusaug24,plusaug42]
      ·rcases plusaug89 with plusaug89|plusaug89
       ·linarith only[K,Q,a0,a3,a9,bad62,d2,d4,e1,e2,j,n,plusaug23,plusaug24,plusaug89,q4,r]
       ·rcases c with c|c|c
        ·linarith only[c,plusaug89]
        ·linarith only[Q,a1,a3,a9,b1,b8,b9,bad62,c,d2,e1,e2,j,n,plusaug20,plusaug23,plusaug89,q4]
        ·rcases g8 with g8|g8
         ·linarith only[Q,a0,a3,a9,b1,b8,b9,bad62,c,d2,e2,g8,j,n,p,plusaug23,plusaug24,plusaug42,q4]
         ·rcases d6 with d6|d6
          ·linarith only[K,L,Q,a3,b1,b9,bad62,c,d6,e1,e2,g8,j,plusaug23,plusaug24,plusaug42,plusaug89,r]
          ·rcases plusaug29 with plusaug29|plusaug29
           ·linarith only[L,U,c,d6,plusaug20,plusaug29,plusaug42,plusaug89]
           ·rcases c4 with c4|c4
            ·linarith only[B,K,L,U,a4,a9,b1,b9,bad62,c,c4,c7,d2,d6,e0,e1,e2,j,j6,n,p,plusaug20,plusaug29,plusaug42,q4,r]
            ·linarith only[B,L,U,a3,a9,b1,b9,bad62,c,c4,d2,d6,e0,e1,e2,j,j6,n,p,plusaug20,plusaug29,q4]
      ·linarith only[e1,plusaug42,plusaug8]
     ·rcases plusaug89 with plusaug89|plusaug89
      ·linarith only[K,Q,a0,a3,a9,bad62,d2,d4,e1,e9,j,n,plusaug23,plusaug24,plusaug89,q4,r]
      ·rcases g8 with g8|g8
       ·rcases f4 with f4|f4
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[J,N,Q,a1,a3,b1,b3,b9,bad62,c,d2,d4,e0,e1,f4,g8,n,p,plusaug23,plusaug24,q4]
         ·linarith only[J,N,a3,a9,b0,b1,b8,b9,bad62,c,d2,e0,e1,f4,g8,n,p,plusaug23,plusaug24,q4,w]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·rcases d6 with d6|d6
          ·linarith only[N,Q,U,a1,a3,b3,b8,bad62,c,d2,d4,d6,e1,g8,n,plusaug23,plusaug24,q4,s3]
          ·linarith only[N,Q,U,a1,a3,a9,b8,bad62,c,d2,d6,e1,g8,j,n,plusaug23,plusaug24,q4,s3]
         ·rcases plusaug29 with plusaug29|plusaug29
          ·linarith only[N,Q,a3,a8,a9,b0,b8,bad62,c,d2,e1,f4,g8,j6,n,p,plusaug23,plusaug24,plusaug29,q4]
          ·linarith only[N,a3,a8,b0,b1,b8,b9,bad62,c,d2,e1,f4,g8,h1,j6,n,p,plusaug23,plusaug24,plusaug29,q4]
       ·rcases m4 with m4|m4
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·linarith only[N,Q,a1,a3,b0,b8,bad62,c,d2,e2,e9,g8,j,j6,m4,p,plusaug20,plusaug23]
         ·rcases a2 with a2|a2
          ·linarith only[N,Q,a2,a3,a8,b0,b8,bad62,c,c8,d2,e0,e2,g8,j6,m4,n,p,plusaug23,plusaug24,q4]
          ·rcases c4 with c4|c4
           ·rcases n3 with n3|n3
            ·rcases c1 with c1|c1|c1
             ·rcases A with A|A
              ·linarith only[A,B,K,a2,a4,a8,b0,bad62,c,c1,c4,c7,d2,e0,e1,e9,j,j6,m4,p,plusaug20,r]
              ·rcases d6 with d6|d6
               ·linarith only[A,L,Q,a3,b0,bad62,c,c1,c9,d0,d2,d6,e1,e9,g8,j,j6,m4,p,r]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[A,B,L,N,a2,a4,a8,b0,bad62,c,c1,c4,c7,c9,d0,d2,d6,j,j6,m4,n,p,plusadv12,plusaug24,q4,r]
                ·linarith only[A,L,a3,b0,bad62,c,c1,c9,d0,d2,d6,e9,g8,j,j6,m4,p,plusadv12,plusaug24,r]
                ·linarith only[A,B,K,L,N,a2,a4,a8,b0,bad62,c,c1,c4,c7,d0,d2,d6,e0,j,j6,m4,n,plusadv12,plusaug24,q4,r]
                ·linarith only[A,B,K,Q,U,a3,a4,b0,bad62,c,c1,c4,c7,d2,e0,e9,j6,m4,n,p,plusadv12,plusaug20,q4,r]
             ·rcases plusaug29 with plusaug29|plusaug29
              ·linarith only[W,a2,a3,a8,b0,b2,b7,bad62,c,c1,c9,e1,g8,j,j6,m4,n3,p,plusaug23,plusaug24,plusaug29,r]
              ·rcases d6 with d6|d6
               ·linarith only[B,L,a3,a4,b0,bad62,c,c1,c4,c7,c9,d2,d6,e1,g8,j,j6,m4,n,p,plusaug20,plusaug29,q4,r]
               ·rcases A with A|A
                ·linarith only[A,B,L,U,a2,a4,a8,b0,bad62,c,c1,c4,c7,c9,d6,e1,g8,j,j6,m4,p,plusaug20,plusaug29,r]
                ·rcases plusaug31 with plusaug31|plusaug31
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[A,B,L,N,a2,a4,a8,b0,bad62,c,c4,c7,c9,d0,d2,d6,j6,m4,n,p,plusadv12,plusaug24,plusaug29,plusaug31,q4,r]
                  ·linarith only[A,B,K,L,N,U,a4,b0,bad62,c,c4,c7,d2,d6,e0,e9,j,j6,m4,n,plusadv12,plusaug23,plusaug31,q4,r]
                  ·linarith only[A,B,K,L,N,a2,a4,a8,b0,bad62,c,c4,c7,d0,d2,d6,e0,j6,m4,n,plusadv12,plusaug24,plusaug29,plusaug31,q4,r]
                  ·linarith only[A,B,K,L,U,a4,b0,bad62,c,c4,c7,d2,d6,e0,e9,j6,m4,n,p,plusadv12,plusaug24,plusaug29,plusaug31,q,r]
                 ·linarith only[L,U,a3,b0,bad62,c,c1,c9,d6,e1,g8,j,j6,m4,p,plusaug20,plusaug29,plusaug31,r]
             ·rcases d6 with d6|d6
              ·linarith only[B,L,a2,a4,a8,b0,bad62,c,c1,c4,c7,c9,d2,d4,d6,e1,g8,j,j6,m4,n,plusaug20,plusaug23,q4,r]
              ·linarith only[B,K,L,N,U,a2,a4,a8,b0,bad62,c,c1,c4,c7,d2,d6,e0,e1,e2,j6,m4,n,plusaug20,plusaug23,q4,r]
            ·rcases f4 with f4|f4
             ·linarith only[a2,c4,e0,f4,n3]
             ·rcases b4 with b4|b4
              ·linarith only[B,N,a4,a8,b4,bad62,c,c4,c7,d2,f4,g8,h1,j6,m4,n,n3,p,plusaug20,plusaug23,q4,w]
              ·rcases d6 with d6|d6
               ·linarith only[B,L,N,Q,U,W,a8,b0,b4,b7,bad62,c,c4,d2,d6,f4,g8,j,j6,m4,n,n3,plusaug23,q4,w]
               ·rcases C with C|C
                ·linarith only[B,C,L,N,U,a8,b4,bad62,c,d2,d6,f4,j,j6,m4,n,p,plusaug20,plusaug23,q4]
                ·linarith only[B,C,L,N,U,W,a2,a8,b0,b4,b7,bad62,c,c8,d2,d6,g8,j,j6,m4,n,n3,p,plusaug23,plusaug24,q4]
           ·rcases f4 with f4|f4
            ·linarith only[a2,c4,e0,f4]
            ·rcases b4 with b4|b4
             ·linarith only[B,N,a3,a8,a9,b4,bad62,c,c4,d2,f4,h1,j6,m4,n,p,plusaug23,plusaug24,q4,w]
             ·rcases d6 with d6|d6
              ·linarith only[B,L,N,Q,a8,b0,bad62,c,c4,d2,d6,e1,f4,g8,j,j6,m4,n,p,plusaug20,plusaug23,q4]
              ·rcases C with C|C
               ·linarith only[B,C,L,N,U,a8,b4,bad62,c,d2,d6,f4,j,j6,m4,n,p,plusaug20,plusaug23,q4]
               ·linarith only[B,C,L,N,U,a2,a8,b0,b4,bad62,c,c8,d2,d6,e1,g8,j,j6,m4,n,p,plusaug23,plusaug24,q4]
        ·rcases c with c|c|c
         ·linarith only[c,plusaug89]
         ·rcases c2 with c2|c2
          ·linarith only[Q,a1,a3,bad62,c,c2,d2,e2,e9,g8,j,plusaug20,plusaug23,plusaug89]
          ·rcases d6 with d6|d6
           ·linarith only[N,Q,U,a1,a3,b8,bad62,c,c2,d2,d4,d6,e9,g8,plusaug23,plusaug24,s3]
           ·linarith only[N,Q,U,a1,a3,b8,bad62,c,c2,d2,d6,e9,g8,j,plusaug23,plusaug24,s3]
         ·rcases d6 with d6|d6
          ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
           ·linarith only[U,plusaug24,plusaug42]
           ·linarith only[K,L,N,Q,a3,bad62,c,d2,d6,e1,e9,g8,p,plusaug23,plusaug24,plusaug42,plusaug89,r]
           ·rcases plusaug29 with plusaug29|plusaug29
            ·rcases c2 with c2|c2
             ·linarith only[K,L,N,a3,bad62,c,c2,d6,e0,g8,m4,p,plusaug20,plusaug23,plusaug29,plusaug42,plusaug89,r]
             ·rcases n3 with n3|n3
              ·linarith only[L,N,W,a3,b0,b2,b3,b7,bad62,c,c0,c2,d2,d6,e9,j,n3,plusaug23,plusaug24,plusaug29,r,w]
              ·linarith only[L,N,W,a3,b0,b7,bad62,c,c2,d2,d6,e9,j,n3,p,plusaug23,plusaug24,plusaug29,w]
            ·linarith only[K,L,N,a3,b0,bad62,c,d2,d4,d6,e0,e9,g8,m4,p,plusaug24,plusaug29,plusaug42,r]
          ·rcases c4 with c4|c4
           ·rcases f4 with f4|f4
            ·rcases a2 with a2|a2
             ·linarith only[N,Q,W,a2,a3,a8,b0,b2,b7,bad62,c,c0,c8,d2,e0,e1,e2,f4,g8,n,p,plusaug23,plusaug24,q4]
             ·rcases plusaug29 with plusaug29|plusaug29
              ·rcases n3 with n3|n3
               ·linarith only[L,N,U,W,a3,b2,b3,b7,bad62,c,c0,d2,d6,e0,e1,e9,g8,m4,n3,plusaug23,plusaug24,plusaug29,plusaug89,r]
               ·linarith only[a2,c4,e0,f4,n3]
              ·rcases C with C|C
               ·linarith only[B,C,J,K,L,N,U,a4,b3,bad62,c,c4,c7,d2,d6,e0,e2,e9,j,j6,m4,p,plusaug24,plusaug29,r]
               ·linarith only[B,C,L,N,U,W,a2,a8,b0,b7,bad62,c,c0,c8,d2,d6,e0,e1,e9,f4,g8,m4,n,plusaug24,plusaug29,q4]
            ·rcases c2 with c2|c2
             ·linarith only[B,N,Q,a3,a4,a8,bad62,c,c2,c4,c7,d2,e0,e2,f4,g8,j,m4,n,p,plusaug23,plusaug24,q4]
             ·rcases C with C|C
              ·rcases plusaug29 with plusaug29|plusaug29
               ·linarith only[B,C,J,L,U,b0,b3,bad62,c,c2,d2,d6,e9,f4,j,m4,p,plusaug23,plusaug24,plusaug29,w]
               ·linarith only[B,C,J,L,N,U,a4,b3,bad62,c,c2,c4,c7,d2,d6,e0,e2,e9,f4,j,m4,p,plusaug24,plusaug29]
              ·rcases b4 with b4|b4
               ·linarith only[B,C,N,a4,a8,b3,b4,bad62,c,c2,c4,c7,c8,d2,e9,f4,g8,m4,n,p,plusaug23,plusaug24,w]
               ·linarith only[B,C,L,N,U,b0,b4,bad62,c,c2,c8,d2,d6,e0,e9,j,m4,n,p,plusaug23,plusaug24,w]
           ·rcases a2 with a2|a2
            ·rcases C with C|C<;>linarith only[B,C,N,Q,U,a2,a8,b0,b8,bad62,c,c8,d2,d6,e2,g8,j,n,p,plusaug23,plusaug24,q4,s3]
            ·rcases f4 with f4|f4
             ·linarith only[a2,c4,e0,f4]
             ·rcases C with C|C
              ·rcases plusaug29 with plusaug29|plusaug29
               ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
                ·linarith only[U,plusaug24,plusaug42]
                ·linarith only[L,U,c,d6,plusaug20,plusaug29,plusaug42,plusaug89]
                ·linarith only[B,C,J,L,U,b0,bad62,c,d2,d6,e9,f4,g8,j,m4,n,p,plusaug23,plusaug24,plusaug29,plusaug42,q4]
               ·rcases b4 with b4|b4
                ·linarith only[B,L,N,U,a8,a9,b4,bad62,c,c4,d2,d6,f4,h1,j,j6,n,p,plusaug24,plusaug29,q,q4]
                ·linarith only[B,L,N,U,a8,b4,bad62,c,c4,d2,d6,f4,h1,j,j6,n,p,plusaug24,plusaug29,q,q4]
              ·linarith only[B,C,N,Q,U,a2,a8,b0,b8,bad62,c,c8,d2,d6,e2,g8,j,n,p,plusaug23,plusaug24,q4,s3]
 ·linarith only[b3,d7,e9,n]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65nr (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v):
 0≤74*k-8*l-92*s+24*a+38*d+6*o-24*(a%2)+265*i-56*b+50*yy-3*R+25*v:=by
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
 refine tree65nr (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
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
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r0 r11 r3 r40 r9;omega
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
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - eu ex na nb;omega
 ·clear * - nb r32;omega
 ·clear * - eu ex nb;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r11;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
