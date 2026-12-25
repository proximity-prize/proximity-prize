import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67QaFlat {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d5:0≤ -H+e)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (F:0≤ k+3*i+T)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (g7:0≤ -a+o-2*R+T+2*g-uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (x:0≤ 1+w)
 (a1:0≤ 1+w+yr∨0≤ 1+w+yr-zz)
 (c2:0≤ 1-rA)
 (h4:0≤ rB)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (rowX63:0≤ -d∨0≤ -1+d)
 (e9:0≤ -uu-rB-rC∨0≤ -2+uu+rB+rC)
 (a8:0≤ -4-k-2*o-2*T+2*rB∨0≤ k+2*o+2*T-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusaug77:0≤ -(m)+(0)∨0≤ (m)-(1))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut1:0≤ (-4)-(3*R+T)∨0≤ (3*R+T)-(0))
 (pluscut3:0≤ (0)-(R+4*H-1*T)∨0≤ (R+4*H-1*T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusv1:0≤ v-g+yy+rA):
 0≤3*k+1*o+9*i-4*b+2*yy+3*T+1*v+1*w:=by
 by_contra! bad62
 rcases e5 with e5|e5
 ·rcases pluscut1 with pluscut1|pluscut1
  ·rcases A with A|A
   ·linarith only[A,F,a0,a2,c0,c6,e5,h,plusaug26,pluscut1,r]
   ·rcases plusparA with plusparA|plusparA|plusparA
    ·linarith only[F,a2,c0,c6,e5,plusaug26,pluscut1,plusparA,r]
    ·rcases b1 with b1|b1
     ·linarith only[A,M,a2,a4,a9,b1,b9,c5,c6,e5,h,plusaug26,plusparA,r]
     ·rcases C with C|C<;>linarith only[C,I,S,a2,a4,b1,c5,c6,e5,plusaug26,plusparA,r]
    ·linarith only[a2,e5,h0,plusaug26,plusparA,r]
  ·rcases b1 with b1|b1
   ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
    ·linarith only[I,a2,c6,e5,h0,plusaug2,r]
    ·rcases A with A|A
     ·linarith only[A,d6,h,plusaug2,plusaug26]
     ·rcases pluscut3 with pluscut3|pluscut3
      ·rcases P with P|P
       ·linarith only[A,P,a2,a4,b1,b9,bad62,c6,d3,d6,e5,f0,h0,old62,plusaug29,pluscut1,pluscut3,plusv1,q,r]
       ·linarith only[P,a2,a4,b1,b9,bad62,c2,c6,d6,e5,f0,h0,old62,plusaug29,pluscut1,pluscut3,plusv1,r]
      ·rcases P with P|P
       ·linarith only[A,F,P,a2,a4,b1,b9,bad62,c5,c6,d3,d6,e5,f0,h0,old62,plusaug29,pluscut3,plusv1,q,r]
       ·linarith only[F,P,a2,a4,b1,b9,bad62,c2,c5,c6,d6,e5,f0,h0,old62,plusaug29,pluscut3,plusv1,r]
    ·linarith only[a2,a4,a9,b1,b9,c5,c6,e5,plusaug14,plusaug2,plusaug26,r]
   ·linarith only[a0,a2,a4,b1,bad62,c2,c5,c6,d6,e5,f0,h,h0,plusaug29,pluscut1,plusv1,q,r,x]
 ·rcases pluscut1 with pluscut1|pluscut1
  ·rcases C with C|C
   ·rcases e9 with e9|e9
    ·rcases A with A|A
     ·linarith only[A,C,W,a0,b0,bad62,c2,e9,f0,g8,h,h4,plusaug26,plusaug29,plusaug32,pluscut1,plusv1,q,r]
     ·rcases a8 with a8|a8
      ·rcases P with P|P
       ·rcases e1 with e1|e1
        ·rcases plusaug30 with plusaug30|plusaug30
         ·linarith only[A,C,F,P,W,b0,bad62,c5,e1,e9,g8,h,old62,plusaug26,plusaug30,plusaug32,pluscut1,plusv1,q,r,x]
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[I,plusaug2,plusaug30]
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug29,plusone62]
            ·linarith only[A,F,P,W,b0,bad62,e1,e9,f,g8,h,old62,plusaug2,plusaug26,pluscut1,pluscut3,plusone62,plusv1,q]
            ·rcases b1 with b1|b1
             ·linarith only[M,a4,a8,a9,b0,b1,b9,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62,r]
             ·linarith only[F,M,a4,a8,b0,b1,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62]
            ·linarith only[b0,c0,e9,f,f0,g8,h4,plusaug26,pluscut1,pluscut3,plusone62]
            ·linarith only[M,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62]
            ·linarith only[h0,plusaug26,plusone62,r]
            ·linarith only[f,pluscut1,pluscut3,plusone62]
           ·linarith only[F,a0,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut1,pluscut3]
          ·rcases a1 with a1|a1
           ·linarith only[C,F,W,a0,a1,b0,bad62,c2,c5,e1,e9,g8,h,j,plusaug29,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,q,r]
           ·linarith only[C,D,F,a0,a1,bad62,c2,c5,e1,h,j,plusaug29,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,q,r]
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·linarith only[plusaug29,plusone62]
         ·linarith only[A,F,M,P,W,b0,bad62,e1,e9,g8,h,plusaug26,pluscut1,plusone62,plusv1,q,x]
         ·rcases f5 with f5|f5
          ·rcases plusaug30 with plusaug30|plusaug30
           ·linarith only[A,F,bad62,f5,h,plusaug26,plusaug30,plusone62,plusv1,q,x]
           ·rcases pluscut3 with pluscut3|pluscut3
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[I,plusaug2,plusaug30]
             ·rcases b1 with b1|b1
              ·linarith only[M,a4,a8,a9,b0,b1,b9,c5,e1,e9,g8,h,plusaug2,plusaug26,plusone62,q,r]
              ·linarith only[F,M,a4,a8,b0,b1,c5,e1,e9,g8,h,plusaug2,plusaug26,plusone62,q]
             ·linarith only[F,a0,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut1,pluscut3]
            ·linarith only[F,W,a0,b0,bad62,c2,c5,e1,e9,g8,h,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q]
          ·rcases plusaug30 with plusaug30|plusaug30
           ·linarith only[A,F,M,P,W,b0,bad62,e1,e9,g8,h,plusaug26,plusaug30,pluscut1,plusv1,q,x]
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[I,plusaug2,plusaug30]
            ·rcases b1 with b1|b1
             ·linarith only[M,a4,a8,a9,b0,b1,b9,c5,e1,e9,g8,h,plusaug2,plusaug26,plusone62,q,r]
             ·linarith only[F,M,a4,a8,b0,b1,c5,e1,e9,g8,h,plusaug2,plusaug26,plusone62,q]
            ·rcases pluscut3 with pluscut3|pluscut3
             ·linarith only[F,a0,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut1,pluscut3]
             ·linarith only[c2,c5,e1,f5,plusaug30,pluscut3]
         ·linarith only[A,b0,c0,d3,e1,e9,f0,g8,h4,plusaug26,pluscut1,plusone62,q]
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[A,F,I,a8,b0,b4,e1,e9,g8,h,plusaug2,q]
           ·linarith only[a8,b0,e1,e9,g8,h,plusaug2,plusaug26,plusone62,q]
           ·linarith only[a0,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62]
          ·linarith only[F,W,a0,a8,b0,bad62,c2,c5,e1,e9,g8,h,plusaug29,pluscut1,pluscut3,plusv1,q]
         ·linarith only[h0,plusaug26,plusone62,r]
         ·linarith only[F,W,a0,b0,bad62,c2,e1,e9,g8,h,plusaug26,plusaug29,pluscut1,plusone62,plusv1,q]
       ·rcases e1 with e1|e1
        ·rcases plusaug30 with plusaug30|plusaug30
         ·linarith only[A,C,F,P,a8,b0,b4,bad62,c2,c5,e1,e9,f0,g8,h,old62,plusaug30,plusaug32,pluscut1,plusv1]
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[I,plusaug2,plusaug30]
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug29,plusone62]
            ·linarith only[C,F,I,P,S,W,a8,b0,bad62,c2,e1,e9,g8,h,h0,old62,plusaug2,pluscut1,pluscut3,plusone62,plusv1,r]
            ·rcases b1 with b1|b1
             ·linarith only[M,a4,a8,a9,b0,b1,b9,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62,r]
             ·linarith only[F,M,a4,a8,b0,b1,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62]
            ·linarith only[b0,c0,e9,f,f0,g8,h4,plusaug26,pluscut1,pluscut3,plusone62]
            ·linarith only[M,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62]
            ·linarith only[h0,plusaug26,plusone62,r]
            ·linarith only[f,pluscut1,pluscut3,plusone62]
           ·linarith only[F,a0,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut1,pluscut3]
          ·linarith only[C,F,P,bad62,c2,c5,e1,old62,plusaug29,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,r,x]
        ·linarith only[M,P,a0,a8,b0,c2,e1,e9,g8,h,h0,plusaug26,r]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[F,M,W,a0,a8,b0,bad62,c2,e9,g8,h,plusaug30,pluscut1,plusv1,q,vb65]
       ·rcases P with P|P
        ·rcases rowX63 with rowX63|rowX63
         ·linarith only[P,W,rowX63,a0,a8,bad62,h0,h4,plusaug29,plusaug30,plusv1,q,r]
         ·rcases b1 with b1|b1
          ·rcases pluscut3 with pluscut3|pluscut3
           ·rcases J with J|J
            ·linarith only[F,J,M,P,W,a4,a8,b1,b9,bad62,c5,h4,plusaug29,plusaug30,plusv1,q]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug29,plusboost63]
             ·linarith only[C,F,I,J,M,P,S,W,rowX63,a4,a8,b1,b9,bad62,h,h4,plusaug30,plusboost63,pluscut3,plusv1,q,r]
             ·linarith only[C,I,J,M,P,S,W,rowX63,a4,a8,b1,b9,bad62,c5,d3,h,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,q]
             ·linarith only[C,F,I,J,M,P,S,W,a0,a4,a8,b1,b9,bad62,h,h4,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,q]
           ·linarith only[F,P,W,a8,bad62,c5,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[F,P,W,a8,bad62,h0,plusaug30,plusboost63,plusv1,q,r]
           ·linarith only[C,I,M,P,S,W,a4,a8,b0,b1,bad62,c5,e9,g8,h4,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q]
           ·linarith only[C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q]
        ·rcases rowX63 with rowX63|rowX63
         ·linarith only[M,P,W,rowX63,a0,a8,bad62,c2,h0,h4,plusaug29,plusaug30,plusv1,r]
         ·rcases b1 with b1|b1
          ·rcases pluscut3 with pluscut3|pluscut3
           ·rcases J with J|J
            ·linarith only[F,J,M,P,W,a4,a8,b1,b9,bad62,c2,c5,h4,plusaug29,plusaug30,plusv1]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug29,plusboost63]
             ·linarith only[C,F,I,J,M,P,S,W,rowX63,a4,a8,b1,b9,bad62,c2,h,h4,plusaug30,plusboost63,pluscut3,plusv1,r]
             ·linarith only[C,I,J,M,P,S,W,rowX63,a4,a8,b1,b9,bad62,c2,c5,d3,h,plusaug29,plusaug30,plusboost63,pluscut3,plusv1]
             ·linarith only[C,F,I,J,M,P,S,W,a0,a4,a8,b1,b9,bad62,c2,h,h4,plusaug29,plusaug30,plusboost63,pluscut3,plusv1]
           ·linarith only[F,M,P,W,a8,bad62,c2,c5,plusaug29,plusaug30,pluscut1,pluscut3,plusv1]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[F,M,P,W,a8,bad62,c2,h0,plusaug30,plusboost63,plusv1,r]
           ·linarith only[C,I,M,P,S,W,a4,a8,b0,b1,bad62,c2,c5,e9,g8,h4,plusaug29,plusaug30,plusaug32,plusboost63,plusv1]
           ·linarith only[C,I,M,P,S,W,a4,a8,b1,bad62,c2,c5,plusaug29,plusaug30,plusaug32,plusboost63,plusv1]
    ·rcases P with P|P
     ·rcases a6 with a6|a6
      ·rcases A with A|A
       ·rcases pluscut3 with pluscut3|pluscut3
        ·linarith only[A,P,a0,a6,b0,bad62,c0,e5,f,f0,f1,g8,h,h2,plusaug29,pluscut3,plusv1,r,x]
        ·linarith only[A,C,a0,bad62,c2,c5,d6,f0,h,plusaug29,plusaug32,pluscut1,pluscut3,plusv1,q,r,x]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[A,C,F,P,a6,b0,b4,bad62,e5,e9,f1,h,h2,plusaug30,plusaug32,plusv1,q,r,x]
        ·rcases plusaug77 with plusaug77|plusaug77
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases b1 with b1|b1
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[I,plusaug2,plusaug30]
            ·rcases rowX63 with rowX63|rowX63
             ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
              ·linarith only[I,plusaug0,plusaug30]
              ·linarith only[C,I,P,S,rowX63,a6,b4,bad62,e5,e9,f1,g7,h,h2,plusaug0,plusaug2,plusaug26,plusaug29,plusaug77,pluscut1,plusv1,x]
              ·linarith only[plusaug0,plusaug2]
             ·linarith only[C,I,M,P,S,rowX63,a2,a4,a6,a9,b1,b4,b9,bad62,d3,e9,f1,plusaug29,plusaug30,plusaug77,pluscut3,plusv1,q,x]
            ·linarith only[A,C,P,a4,a6,a9,b0,b1,b9,bad62,c0,f,f1,h,plusaug2,plusaug29,plusaug32,plusaug77,pluscut3,plusv1,x]
           ·rcases a8 with a8|a8
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[I,plusaug2,plusaug30]
             ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
              ·linarith only[I,plusaug0,plusaug30]
              ·rcases rowX63 with rowX63|rowX63
               ·linarith only[C,I,P,S,rowX63,a6,b4,bad62,e5,e9,f1,g7,h,h2,plusaug0,plusaug2,plusaug26,plusaug29,plusaug77,pluscut1,plusv1,x]
               ·linarith only[C,F,I,S,rowX63,a4,a8,b1,b4,d3,plusaug26,plusaug32,plusaug77,pluscut3]
              ·linarith only[plusaug0,plusaug2]
             ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
              ·linarith only[plusaug29,plusone62]
              ·linarith only[A,F,P,a6,b0,bad62,c0,e5,f,f1,g8,h,h2,plusaug2,plusaug77,pluscut3,plusone62,plusv1,x]
              ·linarith only[A,C,I,P,S,a4,a6,b0,b1,bad62,f,f1,h,plusaug2,plusaug29,plusaug30,plusaug77,pluscut3,plusone62,plusv1,x]
              ·linarith only[C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62]
              ·linarith only[A,C,I,P,S,a4,a6,b0,b1,bad62,f,f1,h,plusaug2,plusaug29,plusaug30,plusaug77,pluscut3,plusone62,plusv1,x]
              ·linarith only[h0,plusaug26,plusone62,r]
              ·linarith only[A,C,a2,a4,b1,b4,bad62,c2,e9,g7,h,plusaug26,plusaug29,plusaug32,plusaug77,pluscut1,pluscut3,plusone62,plusv1,q,x]
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·linarith only[plusaug29,plusone62]
             ·linarith only[F,P,W,a8,bad62,h0,plusaug30,plusone62,plusv1,q,r]
             ·linarith only[C,I,M,P,S,W,a4,a6,a8,b0,b1,bad62,f1,plusaug29,plusaug30,plusaug77,pluscut3,plusone62,plusv1,q]
             ·linarith only[C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62]
             ·linarith only[C,I,P,S,W,a4,a8,b1,bad62,f,plusaug29,plusaug30,plusaug77,pluscut3,plusone62,plusv1,q]
             ·linarith only[h0,plusaug26,plusone62,r]
             ·linarith only[C,P,W,a4,a8,b1,bad62,plusaug26,plusaug29,plusaug32,plusaug77,pluscut1,pluscut3,plusone62,plusv1,q]
          ·linarith only[C,F,a2,a6,b4,bad62,c2,c5,e9,f1,plusaug29,plusaug30,plusaug32,plusaug77,pluscut1,pluscut3,plusv1,x]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[A,C,F,P,bad62,h,plusaug32,plusaug77,plusboost63,plusv1,q,r,x]
          ·linarith only[plusaug77,plusboost63]
          ·rcases pluscut3 with pluscut3|pluscut3
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[I,plusaug2,plusaug30]
            ·rcases rowX63 with rowX63|rowX63
             ·linarith only[P,rowX63,bad62,c0,f,h,plusaug2,plusaug29,plusaug77,plusboost63,pluscut3,plusv1,q,x]
             ·rcases a8 with a8|a8
              ·linarith only[C,I,S,rowX63,a8,b4,d3,f,h,plusaug26,plusboost63,pluscut3]
              ·rcases b1 with b1|b1
               ·linarith only[C,F,I,P,S,W,a2,a4,a8,b1,b9,bad62,e9,f,g7,old62,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,q,x]
               ·linarith only[C,I,P,S,W,a4,a8,b1,bad62,f,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,q]
            ·linarith only[C,F,I,P,S,a0,a6,b0,bad62,f,f1,h,plusaug2,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,x]
           ·linarith only[C,F,a2,a6,b4,bad62,c2,c5,e9,f1,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,x]
      ·rcases plusaug77 with plusaug77|plusaug77
       ·rcases A with A|A
        ·linarith only[A,C,a0,c0,h,plusaug26,plusaug32,plusaug77,pluscut1]
        ·rcases a8 with a8|a8
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases plusaug30 with plusaug30|plusaug30
           ·linarith only[F,P,a6,b9,bad62,c0,e5,f,f1,g8,h2,old62,plusaug30,plusaug77,pluscut3,plusv1,x]
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·linarith only[I,plusaug0,plusaug30]
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[I,plusaug2,plusaug30]
             ·rcases rowX63 with rowX63|rowX63
              ·linarith only[C,I,P,S,rowX63,b4,bad62,e5,e9,g7,h,h2,plusaug0,plusaug2,plusaug26,plusaug29,plusaug77,pluscut1,plusv1,q,x]
              ·linarith only[C,F,I,S,rowX63,a2,a8,b4,d3,e9,g7,plusaug0,plusaug26,plusaug32,plusaug77]
             ·linarith only[plusaug0,plusaug2]
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[I,plusaug2,plusaug30]
             ·linarith only[plusaug0,plusaug2]
             ·rcases b1 with b1|b1
              ·linarith only[A,C,I,P,S,a4,a6,a9,b1,b9,bad62,f1,h,plusaug0,plusaug2,plusaug29,plusaug30,plusaug77,pluscut3,plusv1,x]
              ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
               ·linarith only[plusaug29,plusone62]
               ·linarith only[A,F,bad62,c2,plusaug0,plusaug2,plusone62,plusv1,q,x]
               ·linarith only[A,C,I,S,a4,a8,b1,b4,f,plusaug0,plusaug26,plusaug77,pluscut3,plusone62]
               ·linarith only[C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62]
               ·linarith only[A,C,I,S,a4,a8,b1,b4,f,plusaug0,plusaug26,plusaug77,pluscut3,plusone62]
               ·linarith only[h0,plusaug26,plusone62,r]
               ·linarith only[A,C,a2,a4,b1,b4,bad62,c2,e9,g7,plusaug0,plusaug26,plusaug29,plusaug32,plusaug77,pluscut1,pluscut3,plusone62,plusv1,q,x]
          ·linarith only[A,C,F,a0,a8,b4,c5,h,plusaug32,plusaug77,pluscut1,pluscut3]
         ·rcases plusaug30 with plusaug30|plusaug30
          ·linarith only[F,P,W,a6,a8,a9,b9,bad62,f1,plusaug30,plusaug77,pluscut1,plusv1,q,x]
          ·rcases rowX63 with rowX63|rowX63
           ·linarith only[P,W,rowX63,a0,a8,bad62,h0,h4,plusaug29,plusaug30,plusv1,q,r]
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·linarith only[I,plusaug0,plusaug30]
            ·rcases b1 with b1|b1
             ·linarith only[C,I,M,P,S,W,rowX63,a2,a4,a8,a9,b1,b9,bad62,c5,d3,e9,g7,plusaug29,plusaug30,plusaug32,plusaug77,plusv1,q]
             ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
              ·linarith only[plusaug29,plusone62]
              ·linarith only[F,P,W,a8,bad62,h0,plusaug30,plusone62,plusv1,q,r]
              ·linarith only[C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1,q]
              ·linarith only[C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62]
              ·linarith only[C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1,q]
              ·linarith only[h0,plusaug26,plusone62,r]
              ·linarith only[C,P,a2,a4,b1,b4,bad62,c5,e9,g7,plusaug0,plusaug29,plusaug32,plusaug77,pluscut1,plusone62,plusv1,q,x]
            ·rcases b1 with b1|b1
             ·linarith only[C,I,M,P,S,W,rowX63,a2,a4,a8,a9,b1,b9,bad62,c5,e9,g7,plusaug0,plusaug29,plusaug30,plusaug32,plusaug77,plusv1,q]
             ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
              ·linarith only[plusaug29,plusone62]
              ·linarith only[F,P,W,a8,bad62,h0,plusaug30,plusone62,plusv1,q,r]
              ·linarith only[C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1,q]
              ·linarith only[C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62]
              ·linarith only[C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1,q]
              ·linarith only[h0,plusaug26,plusone62,r]
              ·linarith only[C,a2,a4,a8,b1,bad62,c2,c5,e9,g7,plusaug29,plusaug30,plusaug32,plusaug77,pluscut1,plusone62,plusv1,q,x]
       ·rcases a8 with a8|a8
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases pluscut3 with pluscut3|pluscut3
          ·linarith only[F,P,a6,b9,bad62,c0,f,f1,old62,plusaug30,plusaug77,pluscut3,plusv1,r,x]
          ·linarith only[C,P,a0,a2,a8,b4,bad62,c2,c5,e9,g7,h,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,q,r,x]
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases A with A|A
           ·linarith only[A,P,a0,bad62,c0,e5,f,g8,h,h2,plusaug29,pluscut3,plusv1,q,r,x]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug29,plusboost63]
            ·linarith only[F,P,a6,b9,bad62,c0,f,f1,old62,plusaug77,plusboost63,pluscut3,plusv1,r,x]
            ·linarith only[plusaug77,plusboost63]
            ·rcases rowX63 with rowX63|rowX63
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·linarith only[I,plusaug2,plusaug30]
              ·linarith only[P,rowX63,bad62,c0,f,h,plusaug2,plusaug29,plusaug77,plusboost63,pluscut3,plusv1,q,x]
              ·rcases J with J|J
               ·linarith only[C,I,J,P,S,rowX63,a0,a6,b9,bad62,f,f1,h,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,x]
               ·linarith only[A,C,I,J,P,S,a6,b9,bad62,c0,f,f1,h,plusaug2,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,x]
             ·linarith only[C,I,S,rowX63,a8,b4,d3,f,h,plusaug26,plusboost63,pluscut3]
          ·linarith only[C,F,a0,a2,b4,bad62,c2,c5,e9,g7,h,plusaug29,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,q,r,x]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·linarith only[F,P,W,a8,bad62,plusaug30,plusaug77,plusv1,q,r,vb65]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[F,P,W,a8,bad62,plusaug30,plusaug77,plusboost63,plusv1,q,r]
          ·linarith only[plusaug77,plusboost63]
          ·rcases b1 with b1|b1
           ·linarith only[C,F,I,M,P,S,W,a2,a4,a8,a9,b1,b9,bad62,c5,e9,g7,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q]
           ·linarith only[C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q]
     ·rcases plusaug77 with plusaug77|plusaug77
      ·rcases A with A|A
       ·linarith only[A,C,a0,c0,h,plusaug26,plusaug32,plusaug77,pluscut1]
       ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
        ·rcases b1 with b1|b1
         ·linarith only[C,I,P,S,a2,a4,a9,b1,b4,b9,bad62,c2,d5,e9,g7,plusaug0,plusaug29,plusaug32,plusaug77,pluscut1,plusv1,x]
         ·linarith only[C,I,P,S,a2,a4,b1,b4,bad62,c2,d5,e9,g7,plusaug0,plusaug29,plusaug32,plusaug77,pluscut1,plusv1,x]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·rcases plusaug30 with plusaug30|plusaug30
          ·linarith only[C,F,I,M,P,S,a0,a2,b4,bad62,c2,e9,g7,h,plusaug2,plusaug30,plusaug77,pluscut1,plusv1,x]
          ·linarith only[I,plusaug2,plusaug30]
         ·rcases rowX63 with rowX63|rowX63
          ·linarith only[C,I,P,S,rowX63,b4,bad62,c2,e5,e9,g7,h,h2,plusaug0,plusaug2,plusaug26,plusaug29,plusaug77,pluscut1,plusv1,x]
          ·rcases a8 with a8|a8
           ·linarith only[C,F,I,S,rowX63,a2,a8,b4,d3,e9,g7,plusaug0,plusaug26,plusaug32,plusaug77]
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug29,plusone62]
            ·linarith only[F,M,P,rowX63,bad62,c2,d3,plusone62,plusv1,x]
            ·rcases plusaug30 with plusaug30|plusaug30
             ·linarith only[F,M,P,rowX63,bad62,c2,d3,plusaug30,plusv1,x]
             ·rcases b1 with b1|b1
              ·linarith only[C,I,M,P,S,W,a2,a4,a8,a9,b1,b9,bad62,c2,c5,e9,g7,plusaug29,plusaug30,plusaug77,plusone62,plusv1]
              ·linarith only[C,I,M,P,S,W,a4,a8,b1,bad62,c2,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1]
            ·linarith only[C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62]
            ·rcases plusaug30 with plusaug30|plusaug30
             ·linarith only[F,M,P,rowX63,bad62,c2,d3,plusaug30,plusv1,x]
             ·rcases b1 with b1|b1
              ·linarith only[C,I,M,P,S,W,rowX63,a2,a4,a8,a9,b1,b9,bad62,c2,c5,d3,e9,g7,plusaug29,plusaug30,plusaug32,plusaug77,plusv1]
              ·linarith only[C,I,M,P,S,W,a4,a8,b1,bad62,c2,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1]
            ·linarith only[h0,plusaug26,plusone62,r]
            ·linarith only[C,F,P,a2,b4,bad62,c2,e9,g7,plusaug26,plusaug29,plusaug32,plusaug77,pluscut1,plusone62,plusv1,x]
         ·linarith only[plusaug0,plusaug2]
        ·rcases a8 with a8|a8
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug29,plusone62]
           ·linarith only[A,F,M,P,bad62,c2,plusaug0,plusone62,plusv1,x]
           ·rcases b1 with b1|b1
            ·linarith only[A,C,I,M,S,a2,a4,a8,a9,b1,b4,b9,e9,f,g7,plusaug0,plusaug26,plusaug77,pluscut3]
            ·linarith only[A,C,I,S,a4,a8,b1,b4,f,plusaug0,plusaug26,plusaug77,pluscut3,plusone62]
           ·linarith only[C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62]
           ·rcases b1 with b1|b1
            ·linarith only[A,C,I,S,a2,a4,a8,a9,b1,b4,b9,e9,f,g7,plusaug0,plusaug26,plusaug77,pluscut3,plusone62]
            ·linarith only[A,C,I,S,a4,a8,b1,b4,f,plusaug0,plusaug26,plusaug77,pluscut3,plusone62]
           ·linarith only[h0,plusaug26,plusone62,r]
           ·linarith only[f,pluscut1,pluscut3,plusone62]
          ·linarith only[A,C,F,a0,a8,b4,c5,h,plusaug32,plusaug77,pluscut1,pluscut3]
         ·rcases plusqrr with plusqrr|plusqrr
          ·rcases plusaug30 with plusaug30|plusaug30
           ·linarith only[C,F,I,M,P,S,W,a0,a2,a8,bad62,c2,e9,g7,h,plusaug30,plusaug77,pluscut1,plusv1,x]
           ·rcases b1 with b1|b1
            ·linarith only[C,I,M,P,S,W,a2,a4,a8,a9,b1,b9,bad62,c2,c5,e9,g7,h4,plusaug0,plusaug29,plusaug30,plusaug77,plusqrr,plusv1]
            ·linarith only[C,F,I,P,S,W,a4,a8,b1,bad62,c2,c5,h4,plusaug0,plusaug29,plusaug30,plusaug32,plusaug77,plusqrr,plusv1]
          ·rcases rowX63 with rowX63|rowX63
           ·rcases plusaug30 with plusaug30|plusaug30
            ·linarith only[C,F,I,M,P,S,W,a0,a2,a8,bad62,c2,e9,g7,h,plusaug30,plusaug77,pluscut1,plusv1,x]
            ·linarith only[I,P,W,rowX63,a0,a2,a8,bad62,c2,e9,g7,h0,h4,plusaug29,plusaug30,plusqrr,plusv1,r]
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·rcases b1 with b1|b1
             ·linarith only[C,M,P,S,rowX63,a2,a4,a9,b1,b4,b9,bad62,c2,d5,e9,g7,plusaug0,plusaug2,plusaug29,plusaug32,plusaug77,plusv1,x]
             ·linarith only[C,I,M,P,S,rowX63,a4,b1,bad62,c2,d5,plusaug0,plusaug2,plusaug29,plusaug32,plusaug77,pluscut1,plusv1,x]
            ·linarith only[plusaug0,plusaug2]
            ·linarith only[F,P,rowX63,bad62,c2,plusaug0,plusaug2,plusaug29,plusv1,x]
      ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
       ·linarith only[plusaug29,plusboost63]
       ·linarith only[F,P,bad62,c2,f0,plusaug77,plusboost63,plusv1,x]
       ·linarith only[plusaug77,plusboost63]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[C,P,S,a2,b4,bad62,c2,d5,e9,f,g7,plusaug30,plusaug32,plusaug77,plusboost63,plusv1,x]
        ·rcases pluscut3 with pluscut3|pluscut3
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[I,plusaug2,plusaug30]
          ·rcases rowX63 with rowX63|rowX63
           ·linarith only[P,rowX63,bad62,c0,c2,f,f0,h,plusaug2,plusaug29,plusaug77,plusboost63,pluscut3,plusv1,x]
           ·rcases a8 with a8|a8
            ·linarith only[C,I,S,rowX63,a8,b4,d3,f,h,plusaug26,plusboost63,pluscut3]
            ·rcases b1 with b1|b1
             ·linarith only[C,I,M,P,S,W,a2,a4,a8,b1,b9,bad62,c2,e9,f,g7,old62,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,x]
             ·linarith only[C,I,M,P,S,W,a4,a8,b1,bad62,c2,f,plusaug29,plusaug30,plusboost63,pluscut3,plusv1]
          ·linarith only[C,F,I,P,S,a0,bad62,c2,f,h,plusaug2,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,x]
         ·linarith only[C,F,P,a2,b4,bad62,c2,c5,e9,g7,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,x]
   ·rcases plusaug77 with plusaug77|plusaug77
    ·linarith only[C,I,S,plusaug26,plusaug32,plusaug77,pluscut1]
    ·rcases pluscut3 with pluscut3|pluscut3
     ·rcases A with A|A
      ·linarith only[A,a0,bad62,c0,c2,e5,f,f0,g8,h,h2,plusaug29,pluscut3,plusv1,q,r,x]
      ·rcases P with P|P
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[A,F,P,bad62,c0,f,h,plusaug30,plusaug77,pluscut3,plusv1,q,r,x]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug29,plusboost63]
         ·linarith only[A,C,I,P,S,bad62,c0,f,h,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,q,r,x]
         ·linarith only[plusaug77,plusboost63]
         ·linarith only[A,C,I,P,S,bad62,c0,f,h,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,q,x]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[F,P,bad62,c2,f0,plusaug30,plusaug77,plusv1,x]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug29,plusboost63]
         ·linarith only[C,I,P,S,bad62,c2,f,f0,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,r,x]
         ·linarith only[plusaug77,plusboost63]
         ·linarith only[C,I,P,S,bad62,c2,f,f0,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,x]
     ·rcases e9 with e9|e9
      ·rcases a8 with a8|a8
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases P with P|P
         ·rcases A with A|A
          ·rcases f5 with f5|f5
           ·linarith only[F,bad62,f5,plusaug14,plusaug30,plusv1,q,x]
           ·rcases e1 with e1|e1
            ·linarith only[A,F,W,a0,b0,bad62,c2,c5,d6,e1,e9,f5,g8,h,old62,plusaug30,pluscut1,pluscut3,plusv1]
            ·linarith only[A,a0,a8,b0,c0,c5,e1,e9,g8,h,h4,pluscut1,pluscut3,q,r]
          ·rcases e1 with e1|e1
           ·rcases a1 with a1|a1
            ·linarith only[A,F,P,W,a1,b0,bad62,d3,e1,e9,g8,j,plusaug30,plusv1,q]
            ·linarith only[A,D,F,P,W,a1,a9,b0,bad62,c5,d3,e1,e9,f0,g8,h,j,plusaug30,pluscut1,pluscut3,plusv1,q]
           ·linarith only[A,F,a8,b0,b4,bad62,c2,c5,e1,e9,g8,h,plusaug30,pluscut1,pluscut3,plusv1,q,x]
         ·linarith only[C,F,P,a0,a8,b0,b4,bad62,c2,c5,d5,e9,f0,g8,h,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,x]
        ·rcases f5 with f5|f5
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[F,bad62,f5,plusaug14,plusboost63,plusv1,q,x]
          ·linarith only[plusaug77,plusboost63]
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·linarith only[C,I,a0,bad62,c5,f5,h,plusadv12,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,q,x]
           ·linarith only[plusadv12,plusaug77]
           ·linarith only[C,I,a0,bad62,f5,h,h2,plusadv12,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q,x]
           ·linarith only[I,c6,plusadv12,plusboost63]
         ·rcases a1 with a1|a1
          ·rcases e1 with e1|e1
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug29,plusboost63]
            ·linarith only[F,W,a1,b0,bad62,c2,c5,d6,e1,e9,f5,g8,j,old62,plusaug30,plusboost63,pluscut3,plusv1]
            ·linarith only[plusaug77,plusboost63]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[C,a1,bad62,c2,c5,e1,f5,j,plusadv12,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1]
             ·linarith only[plusadv12,plusaug77]
             ·rcases A with A|A
              ·linarith only[A,C,W,a0,a1,b0,bad62,c2,c5,e1,e9,f0,f5,g8,g9,h,h2,j,plusadv12,plusaug29,plusaug30,plusaug32,pluscut3,plusv1]
              ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
               ·linarith only[I,plusaug0,plusaug30]
               ·linarith only[C,I,W,a1,a9,b0,bad62,c2,c5,e1,e9,g8,h2,j,plusadv12,plusaug0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q]
               ·linarith only[A,C,I,W,a1,a9,b0,bad62,c2,c5,e1,e9,g8,h2,j,plusadv12,plusaug0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q]
             ·linarith only[I,c6,plusadv12,plusboost63]
           ·linarith only[c2,c5,e1,f5,plusaug30,pluscut3]
          ·rcases e1 with e1|e1
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug29,plusboost63]
            ·linarith only[D,F,a1,a9,bad62,c2,c5,e1,f0,f5,j,plusaug30,plusboost63,pluscut1,pluscut3,plusv1]
            ·linarith only[plusaug77,plusboost63]
            ·linarith only[C,D,I,a1,a9,bad62,c2,c5,e1,f5,j,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1]
           ·linarith only[c2,c5,e1,f5,plusaug30,pluscut3]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[C,F,M,S,W,a8,bad62,c2,d5,plusaug30,pluscut1,pluscut3,plusv1,q,r,vb65]
        ·rcases P with P|P
         ·linarith only[F,P,W,a8,bad62,c5,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q]
         ·linarith only[F,M,P,W,a8,bad62,c2,c5,plusaug29,plusaug30,pluscut1,pluscut3,plusv1]
      ·rcases a8 with a8|a8
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases P with P|P
         ·rcases A with A|A
          ·rcases f5 with f5|f5
           ·linarith only[F,bad62,f5,plusaug14,plusaug30,plusv1,q,x]
           ·linarith only[A,C,F,I,a0,a2,b4,bad62,c2,c5,d6,e9,f0,f5,g7,h,plusaug30,plusaug32,pluscut3,plusv1,x]
          ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
           ·linarith only[A,F,I,a2,b4,bad62,c0,c2,d5,d6,e9,f0,g7,h,plusaug0,plusaug30,pluscut3,plusv1,q,x]
           ·linarith only[C,F,P,a8,b4,bad62,c5,d5,e5,e9,f0,g7,h2,plusaug0,plusaug30,plusaug32,pluscut3,plusv1,q,x]
           ·linarith only[A,F,P,bad62,plusaug0,plusaug30,plusv1,q,x]
         ·linarith only[C,F,P,a0,a8,b4,bad62,c0,c2,c5,d5,f0,h,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,x]
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[C,F,a0,a2,b4,bad62,c2,c5,e9,g7,g9,h,plusadv12,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,q,x]
          ·linarith only[plusaug77,plusboost63]
          ·linarith only[C,I,a0,a2,b4,bad62,c2,c5,e9,g7,h,plusadv12,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,q,x]
         ·linarith only[plusadv12,plusaug77]
         ·rcases A with A|A
          ·linarith only[A,C,a0,a2,b4,bad62,c2,c5,e9,f0,g7,g9,h,h2,plusadv12,plusaug29,plusaug30,plusaug32,pluscut3,plusv1,q,x]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[A,C,F,a2,b4,bad62,c2,c5,e9,f0,g7,g9,h,h2,plusadv12,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,x]
           ·linarith only[plusaug77,plusboost63]
           ·rcases f5 with f5|f5
            ·linarith only[A,C,I,bad62,f5,h,h2,plusadv12,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q,x]
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·linarith only[I,plusaug0,plusaug30]
             ·linarith only[C,I,a2,b4,bad62,c2,c5,e9,f0,g7,h2,plusadv12,plusaug0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,x]
             ·rcases plusqrr with plusqrr|plusqrr
              ·linarith only[A,C,I,a2,b4,bad62,c2,c5,e9,f5,g7,plusaug0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusqrr,plusv1,x]
              ·linarith only[A,C,I,a2,b4,bad62,c2,c5,e9,f5,g7,h2,plusadv12,plusaug0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusqrr,plusv1,x]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·rcases f5 with f5|f5
           ·linarith only[F,bad62,f5,plusaug14,plusboost63,plusv1,q,x]
           ·linarith only[C,F,I,a2,b4,bad62,c2,c5,d6,e9,f0,f5,g7,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,x]
          ·linarith only[plusaug77,plusboost63]
          ·linarith only[I,c6,plusadv12,plusboost63]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[C,F,M,S,W,a8,bad62,c2,d5,plusaug30,pluscut1,pluscut3,plusv1,q,r,vb65]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug29,plusboost63]
         ·linarith only[F,M,W,a8,bad62,c2,c5,plusaug30,plusboost63,pluscut1,pluscut3,plusv1,q]
         ·linarith only[plusaug77,plusboost63]
         ·linarith only[C,I,M,W,a8,bad62,c2,c5,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,q]
  ·rcases pluscut3 with pluscut3|pluscut3
   ·rcases A with A|A
    ·linarith only[A,a0,bad62,c2,d6,e5,f,f0,g8,h,h0,h2,plusaug29,pluscut1,pluscut3,plusv1,q,x]
    ·rcases P with P|P
     ·rcases b1 with b1|b1
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[A,P,a4,b1,b9,bad62,c0,f,f0,h,h0,old62,plusaug30,pluscut1,pluscut3,plusv1,q,vb65,x]
       ·linarith only[A,P,a4,b1,b9,bad62,d3,e5,f,f0,g8,h0,h2,old62,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,x]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases a8 with a8|a8
        ·linarith only[A,P,a4,a8,b1,b4,bad62,d6,e5,g8,h,h2,plusaug30,pluscut1,pluscut3,plusv1,q,x]
        ·linarith only[F,P,W,a8,bad62,h0,plusaug30,plusv1,q,r,vb65]
       ·linarith only[A,P,a4,b1,bad62,c5,e5,g8,h,h2,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,x]
     ·rcases e9 with e9|e9
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[A,F,M,P,W,b0,bad62,c2,e9,f,g8,h,h0,plusaug30,pluscut3,plusv1,r,x]
       ·rcases b1 with b1|b1
        ·linarith only[P,W,a4,b0,b1,b9,bad62,c2,e5,e9,f,f0,g8,h0,h2,old62,plusaug29,plusaug30,pluscut1,pluscut3,plusv1]
        ·linarith only[P,W,a4,b0,b1,bad62,c2,e5,e9,f0,g8,h0,h2,plusaug29,plusaug30,pluscut1,pluscut3,plusv1]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[F,P,b4,bad62,c2,e5,e9,g7,h0,h2,plusaug30,pluscut1,plusv1,r,vb65,x]
       ·linarith only[P,b4,bad62,c2,e5,e9,f,g7,h0,h2,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,r,x]
   ·rcases a1 with a1|a1
    ·rcases e1 with e1|e1
     ·rcases a8 with a8|a8
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases A with A|A
        ·linarith only[A,F,a0,a1,bad62,c2,d6,e1,e5,g8,h,h2,j,plusaug30,pluscut1,plusv1,q,x]
        ·rcases e9 with e9|e9
         ·linarith only[A,F,a1,a8,b0,b4,bad62,c2,c5,d3,e1,e5,e9,g8,h2,j,plusaug30,pluscut1,pluscut3,plusv1,q]
         ·linarith only[A,F,a8,b4,bad62,c2,c5,d3,e5,e9,g7,h2,plusaug30,pluscut1,pluscut3,plusv1,q,x]
       ·rcases b1 with b1|b1
        ·rcases J with J|J
         ·linarith only[J,a1,a4,b1,b9,bad62,c2,c5,e1,e5,g8,h2,plusaug14,plusaug29,plusaug30,pluscut3,plusv1,q]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[F,a0,a1,a4,b1,bad62,c2,c5,e1,e5,g8,h,h2,j,plusaug30,plusboost63,pluscut1,pluscut3,plusv1,q]
          ·linarith only[F,J,a0,a1,a4,b1,bad62,c2,c5,e1,e5,g8,h,h2,j,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,q]
          ·linarith only[J,a1,a4,b1,bad62,c2,c5,d6,e1,j,plusaug14,plusaug29,plusaug30,plusboost63,pluscut1,pluscut3,plusv1,q]
        ·linarith only[a1,a4,b1,bad62,c2,c5,d6,e1,j,plusaug14,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,x]
      ·rcases P with P|P
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[F,P,W,a8,bad62,h0,plusaug30,plusv1,q,r,vb65]
        ·rcases b1 with b1|b1
         ·linarith only[F,P,a1,a4,a8,b1,bad62,c5,e5,g8,h2,h4,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q]
         ·linarith only[P,W,a4,a8,b1,bad62,c5,d6,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[F,M,P,W,a8,bad62,c2,h0,plusaug30,plusv1,r,vb65]
        ·linarith only[F,P,a1,bad62,c2,c5,e1,e5,g8,h2,j,plusaug29,plusaug30,pluscut1,pluscut3,plusv1]
     ·rcases P with P|P
      ·rcases a8 with a8|a8
       ·rcases b1 with b1|b1
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases A with A|A
          ·linarith only[A,F,a0,a1,a4,b1,bad62,c2,c5,d6,e1,e5,g8,h,h2,plusaug30,pluscut1,plusv1,q]
          ·linarith only[A,F,a8,b4,bad62,c2,c5,d3,e1,plusaug30,pluscut1,pluscut3,plusv1,q,x]
         ·linarith only[a1,a4,b1,b9,bad62,c2,c5,d6,e1,old62,plusaug14,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases A with A|A
          ·linarith only[A,a0,a4,b1,bad62,c2,c5,d6,e1,h,plusaug30,pluscut1,pluscut3,plusv1,q,x]
          ·linarith only[A,F,a8,b4,bad62,c2,c5,d3,e1,plusaug30,pluscut1,pluscut3,plusv1,q,x]
         ·linarith only[a0,a4,b1,bad62,c2,c5,d6,e1,h,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,x]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[F,P,W,a8,bad62,h0,plusaug30,plusv1,q,r,vb65]
        ·linarith only[F,W,a8,bad62,c2,c5,e1,h0,plusaug29,plusaug30,pluscut3,plusv1,q,r]
      ·linarith only[P,c2,d5,e1,g9,pluscut3]
    ·rcases e1 with e1|e1
     ·rcases a8 with a8|a8
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases A with A|A
        ·linarith only[A,D,F,a0,a1,bad62,c2,d6,e1,e5,g8,h,h2,j,plusaug30,pluscut1,plusv1,q]
        ·linarith only[A,D,F,a1,a8,b4,bad62,c2,c5,d3,e1,j,plusaug30,pluscut1,pluscut3,plusv1,q]
       ·rcases b1 with b1|b1
        ·rcases C with C|C
         ·rcases P with P|P
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[C,D,a0,a1,a4,b1,b9,bad62,c2,c5,e1,e5,g8,h,h2,old62,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,r]
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[I,plusaug2,plusaug30]
            ·linarith only[C,P,a4,a9,b1,b9,bad62,c5,e1,e5,g8,h,h2,old62,plusaug2,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q]
            ·linarith only[C,D,a0,a1,a4,a9,b1,b9,bad62,c2,c5,e5,g8,h,h2,plusaug2,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q]
           ·linarith only[C,D,P,a0,a1,a4,a9,b1,bad62,c5,e1,h,h0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q]
          ·linarith only[D,F,P,a1,a9,bad62,c2,c5,e1,e5,f0,g8,h2,j,old62,plusaug29,plusaug30,pluscut3,plusv1]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[D,F,a0,a1,bad62,c2,c5,e1,e5,g8,h,h2,j,plusaug30,plusboost63,pluscut1,pluscut3,plusv1,q]
          ·rcases P with P|P
           ·linarith only[C,D,I,P,a0,a1,a4,b1,b9,bad62,c5,e1,e5,g8,h,h2,old62,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q]
           ·linarith only[D,F,P,a1,a9,bad62,c2,c5,e1,e5,f0,g8,h2,j,old62,plusaug29,plusaug30,pluscut3,plusv1]
          ·linarith only[C,D,I,a1,bad62,c2,c5,e1,j,plusaug14,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q]
        ·linarith only[D,a1,a4,b1,bad62,c2,c5,d6,e1,j,plusaug14,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases P with P|P
        ·linarith only[F,P,W,a8,bad62,h0,plusaug30,plusv1,q,r,vb65]
        ·linarith only[F,M,P,W,a8,bad62,c2,h0,plusaug30,plusv1,r,vb65]
       ·linarith only[D,F,a1,a8,bad62,c2,c5,e1,h0,h4,j,plusaug29,plusaug30,pluscut3,plusv1,q,r]
     ·rcases P with P|P
      ·rcases a8 with a8|a8
       ·rcases b1 with b1|b1
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases A with A|A
          ·linarith only[A,D,a0,a1,a4,b1,bad62,c2,c5,d6,e1,e5,g8,h,h2,plusaug30,pluscut1,plusv1,q]
          ·linarith only[A,D,F,a1,a4,a8,b1,b4,bad62,c2,c5,d3,e1,plusaug30,pluscut1,pluscut3,plusv1,q]
         ·linarith only[D,a1,a4,b1,b9,bad62,c2,c5,d6,e1,old62,plusaug14,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases A with A|A
          ·linarith only[A,a0,a4,b1,bad62,c2,c5,d6,e1,h,plusaug30,pluscut1,pluscut3,plusv1,q,x]
          ·linarith only[A,F,a8,b4,bad62,c2,c5,d3,e1,plusaug30,pluscut1,pluscut3,plusv1,q,x]
         ·linarith only[a0,a4,b1,bad62,c2,c5,d6,e1,h,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,x]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[F,P,W,a8,bad62,h0,plusaug30,plusv1,q,r,vb65]
        ·linarith only[F,W,a8,bad62,c2,c5,e1,h0,plusaug29,plusaug30,pluscut3,plusv1,q,r]
      ·linarith only[P,c2,d5,e1,g9,pluscut3]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67QaFlat (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v)
 (rootLoc:(R-T)%4=0):
 0≤3*k+1*o+9*i-4*b+2*yy+3*T+1*v+1*w:=by
 have old62:=row_c r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine tree67QaFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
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
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tv;omega
 ·clear * - la;omega
 ·clear * - nb;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r24;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
