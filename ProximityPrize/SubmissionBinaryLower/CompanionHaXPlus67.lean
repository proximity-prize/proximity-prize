import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67bhaX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (h1:0≤ -d+o-z+i)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (A:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (a5:0≤ -a+o-2*R+T+2*g-uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (c7:0≤ uu-zz∨0≤ -yr+uu)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (h9:0≤ 2-rB)
 (c6:0≤ 2*w+rB)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:0≤ 2*w+yr+rE∨0≤ 2*w+yr-zz+rA)
 (g8:0≤ 2-rF)
 (m2:0≤ -a∨0≤ -1+a)
 (b6:0≤ -1-d∨0≤ d)
 (r5:0≤ -xr+rE∨0≤ -4+xr-rE)
 (n5:0≤ -v∨0≤ -1+v)
 (h7:0≤ -yy∨0≤ -1+yy)
 (q9:0≤ -k-2*a∨0≤ -4+k+2*a)
 (m1:0≤ 3-d∨0≤ -4+d)
 (h4:0≤ -4*R∨0≤ -4+4*R)
 (d7:0≤ -d∨0≤ -1+d)
 (c3:0≤ -rA∨0≤ -2+rA)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (j9:0≤ -1-w∨0≤ w)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k7:0≤ 1-d∨0≤ -2+d)
 (r1:0≤ -4-R+T-uu+rB-rE∨0≤ R-T+uu-rB+rE)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (s9:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (score62:0≤ 12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w)
 (plusaug123:0≤ -(R-T)+(4)∨0≤ (R-T)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0≤3*k-5*s+3*a+6*d-1*o-4*z+15*i-3*b+5*yy-1*R+7*H+2*v+2*w:=by
 by_contra! bad62
 rcases r with r|r
 ·rcases c1 with c1|c1
  ·rcases n with n|n
   ·rcases c7 with c7|c7
    ·rcases Xh with Xh|Xh|Xh
     ·rcases f4 with f4|f4
      ·linarith only[B,E,I,J,M,S,Xh,a3,b9,bad62,c2,d5,e4,f4,h1,j,n,p,plusprev,r,score61]
      ·linarith only[B,C,E,I,J,M,S,Xh,b9,bad62,d5,e4,f4,h1,j,n,p,plusprev]
     ·linarith only[B,C,E,I,J,S,Xh,b0,b9,bad62,c0,c1,d5,e4,h1,n,p,plusprev]
     ·linarith only[B,C,E,F,I,J,S,Xh,a5,b0,b9,bad62,c0,c1,c7,d5,e4,h1,n,p,plusprev]
    ·rcases Xh with Xh|Xh|Xh
     ·rcases f4 with f4|f4
      ·linarith only[B,E,I,J,M,S,Xh,a3,b9,bad62,c2,d5,e4,f4,h1,j,n,p,plusprev,r,score61]
      ·linarith only[B,C,E,I,J,M,S,Xh,b9,bad62,d5,e4,f4,h1,j,n,p,plusprev]
     ·linarith only[B,C,E,I,J,S,Xh,b0,b9,bad62,c0,c1,d5,e4,h1,n,p,plusprev]
     ·linarith only[B,C,E,I,J,S,Xh,a3,a5,b0,b9,bad62,c2,c7,e4,h1,j,n,old62,plusprev,r,score62]
   ·rcases c7 with c7|c7
    ·rcases r1 with r1|r1
     ·rcases Xh with Xh|Xh|Xh
      ·rcases f4 with f4|f4
       ·linarith only[B,G,I,M,Q,V,Xh,a2,bad62,c2,d5,e4,f4,h1,h9,j,n,p,plusprev,r,r1,t]
       ·linarith only[E,M,Q,Xh,bad62,c4,d5,e4,f4,g8,h1,h9,j,j3,p,plush2,plusprev,r,r1,t]
      ·linarith only[B,C,E,Q,V,Xh,a2,b0,bad62,c4,d5,e4,g8,h1,h9,j3,n,p,plush2,plusprev,r,r1,t]
      ·linarith only[B,C,E,F,V,Xh,a2,b0,bad62,c7,d5,e4,g8,h1,h9,j3,n,p,plush2,plusprev,r,r1,t]
     ·rcases B8 with B8|B8
      ·rcases f4 with f4|f4
       ·rcases h4 with h4|h4
        ·rcases j5 with j5|j5
         ·rcases w8 with w8|w8
          ·linarith only[B,B8,a2,a3,b0,bad62,c0,d5,e4,e5,g7,h,h4,j5,p,plusaug26,q,r,score61,t,w8]
          ·linarith only[B,B8,V,a2,a3,a6,b0,bad62,c0,c2,f4,h4,j5,p,plusaug29,plusprev,r,t,w8]
         ·linarith only[B,I,V,b0,b9,bad62,c0,c1,g7,h1,h4,j5,p,plusaug29,plusprev,t]
        ·rcases Xh with Xh|Xh|Xh
         ·rcases b6 with b6|b6
          ·linarith only[B,I,M,V,Xh,a2,a3,b5,b6,bad62,c2,d5,e4,f4,h4,n,p,plusprev,r,score61,t]
          ·linarith only[B,B8,I,M,V,Xh,a2,a3,b6,bad62,c2,d3,f4,h1,h4,plusprev,r,s2,score61,t]
         ·linarith only[B,B8,I,M,V,Xh,a2,a3,b5,bad62,c2,d5,e4,f4,h4,j,p,plusprev,q,r,t]
         ·linarith only[B,B8,F,I,M,V,Xh,a2,a3,a5,b5,bad62,c2,c7,d5,e4,f4,h4,j,p,plusprev,q,r,t]
       ·rcases j5 with j5|j5
        ·linarith only[B8,a3,f4,j5]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,I,M,V,Xh,a2,b9,bad62,f4,g7,h1,j,j5,p,plusprev,t]
         ·linarith only[B,I,M,V,Xh,a2,b0,b9,bad62,f4,g7,h1,j5,p,plusprev,t]
         ·linarith only[B,F,I,L,V,Xh,a2,a5,b9,bad62,c0,c1,c7,h1,j5,p,plusaug29,plusprev,s2,t]
      ·rcases q9 with q9|q9
       ·rcases c3 with c3|c3
        ·rcases P with P|P
         ·linarith only[B,B8,I,M,P,V,a5,b5,b9,bad62,c1,c3,c6,j,j2,n,plusprev,q9,r1,t]
         ·rcases j9 with j9|j9
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,B8,C,I,P,V,Xh,a5,b5,bad62,c0,c1,c3,c6,e4,j9,n,p,plusprev,r1,t]
           ·linarith only[B,B8,C,I,P,V,Xh,a5,b0,bad62,c0,c1,c3,c6,e4,j9,n,p,plusaug29,r1,t]
           ·linarith only[B,B8,F,I,L,P,V,Xh,a5,bad62,c0,c1,c3,c6,c7,j9,n,p,plusaug29,q9,r1,t]
          ·linarith only[B,B8,E,I,M,P,V,a5,a6,b5,bad62,c3,c6,d5,e4,j9,n,p,plusprev,q9,r1]
        ·rcases n5 with n5|n5
         ·rcases h7 with h7|h7
          ·rcases P with P|P
           ·rcases plusaug30 with plusaug30|plusaug30
            ·rcases h4 with h4|h4
             ·rcases d7 with d7|d7
              ·linarith only[B,I,P,b5,bad62,c2,c3,c4,d7,g8,h4,h7,j,n,n5,plush2,plusprev,q,q9,score61]
              ·linarith only[B,B8,I,M,P,V,b9,bad62,d7,h4,j2,j3,n,plusaug30,plusprev,q9,t]
             ·linarith only[B8,I,M,a6,b5,b9,bad62,c4,g8,h4,j,j3,n,n5,p,plush2,plusprev,q9,r,t]
            ·linarith only[P,plusaug30]
           ·rcases w8 with w8|w8
            ·linarith only[B,B8,I,a6,b5,bad62,c0,c1,c3,c4,h,h7,n,n5,plusaug26,plusaug29,plush1,q9,r,score61,w8]
            ·rcases b6 with b6|b6
             ·linarith only[B8,b6,c2,c4,g8,h7,n,n5,p,plush1,plush2,w8]
             ·rcases Xh with Xh|Xh|Xh
              ·linarith only[B,B8,C,I,M,P,V,Xh,b6,b9,bad62,c2,c3,c4,e4,g8,j3,n,p,plusaug29,plush2,q,t]
              ·rcases j9 with j9|j9
               ·rcases m2 with m2|m2
                ·linarith only[B,C,I,P,V,Xh,b6,b9,bad62,c0,c1,e4,m2,n,p,plusaug29,t]
                ·rcases d7 with d7|d7
                 ·linarith only[B8,M,N,bad62,c2,c3,c4,d7,g8,h7,j3,j9,m2,n,n5,p,plusaug26,plusaug29,plush2,q,q9,score61]
                 ·linarith only[B,C,I,P,V,Xh,b0,b9,bad62,c0,c1,d7,e4,n,p,plusaug29,t]
               ·linarith only[B,B8,I,M,P,V,Xh,a6,b6,bad62,j3,j9,n,p,plusprev,q9,t]
              ·linarith only[B,F,I,L,P,V,Xh,a5,b6,b9,bad62,c0,c1,c3,c7,n,p,plusaug29,q9,t]
          ·linarith only[B,B8,I,M,V,a2,b5,b9,bad62,g7,h7,j3,n,p,plusaug29,plusprev,q9]
         ·rcases P with P|P
          ·linarith only[B,B8,I,M,P,a2,b5,b9,bad62,g7,j,j3,n,n5,plusprev,q9,t]
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,B8,C,I,M,P,Xh,a2,b9,bad62,e4,j3,n,n5,p,plusaug14,plusaug29,t]
           ·rcases b6 with b6|b6
            ·rcases w8 with w8|w8
             ·linarith only[B,B8,I,Xh,b5,bad62,c0,c1,c3,g7,h,n,plusaug14,plusaug26,plusaug29,q,r,score61,t,w8]
             ·linarith only[B,B8,I,M,P,Xh,a2,b6,b9,bad62,c2,c4,g7,g8,j3,n,p,plusaug29,plush2,t,w8]
            ·linarith only[B,I,P,Xh,b0,b6,b9,bad62,g7,n5,p,plusaug29,t]
           ·linarith only[B,F,I,L,P,Xh,a2,a5,b9,bad62,c0,c1,c3,c7,n,n5,p,plusaug29,q9,t]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B,B8,M,V,Xh,b0,b9,bad62,c4,d3,g8,h1,j,n,p,plush2,plusprev,q9,r,t]
        ·rcases n5 with n5|n5
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[B,V,Xh,b0,b9,bad62,c0,c1,d3,g7,h1,n,plusaug24,plusprev,q9,t]
          ·rcases P with P|P
           ·linarith only[B,B8,M,P,V,Xh,b0,b9,bad62,c4,g8,h1,j,n,plusaug24,plush2,plusprev,q9,r,t]
           ·linarith only[B,B8,P,Xh,a6,b0,b9,bad62,c0,c1,c4,n,n5,p,plusaug29,plush1,q9,t]
         ·linarith only[B,Xh,b0,b9,bad62,c0,c1,g7,h1,j,n5,p,plusprev,q9,t]
        ·linarith only[B,B8,F,L,V,Xh,a5,b0,b9,bad62,c0,c1,c6,c7,h1,j,n,p,plusprev,q9,r1,t]
    ·rcases r1 with r1|r1
     ·rcases Xh with Xh|Xh|Xh
      ·rcases f4 with f4|f4
       ·linarith only[B,G,I,M,Q,V,Xh,a2,bad62,c2,d5,e4,f4,h1,h9,j,n,p,plusprev,r,r1,t]
       ·linarith only[E,M,Q,Xh,bad62,c4,d5,e4,f4,g8,h1,h9,j,j3,p,plush2,plusprev,r,r1,t]
      ·linarith only[B,C,E,Q,V,Xh,a2,b0,bad62,c4,d5,e4,g8,h1,h9,j3,n,p,plush2,plusprev,r,r1,t]
      ·linarith only[B,C,G,I,V,Xh,a5,b0,bad62,c2,c7,d5,e4,h1,h9,j,n,p,plusprev,r,r1,t]
     ·rcases B8 with B8|B8
      ·rcases f4 with f4|f4
       ·rcases h4 with h4|h4
        ·rcases j5 with j5|j5
         ·rcases w8 with w8|w8
          ·linarith only[B,B8,a2,a3,b0,bad62,c0,d5,e4,e5,g7,h,h4,j5,p,plusaug26,q,r,score61,t,w8]
          ·linarith only[B,B8,V,a2,a3,a6,b0,bad62,c0,c2,f4,h4,j5,p,plusaug29,plusprev,r,t,w8]
         ·linarith only[B,I,V,b0,b9,bad62,c0,c1,g7,h1,h4,j5,p,plusaug29,plusprev,t]
        ·rcases w8 with w8|w8
         ·rcases d4 with d4|d4
          ·rcases P with P|P
           ·linarith only[B,I,P,a2,a3,b5,bad62,c0,d4,d5,e4,g7,h,h4,j,plusprev,r,score61,t,w8]
           ·rcases Xh with Xh|Xh|Xh
            ·linarith only[B,I,M,P,V,Xh,a2,a3,b5,bad62,c2,d5,e4,f4,h4,n,p,plusaug29,r,score61,t]
            ·linarith only[B8,I,M,P,V,Xh,a2,a3,b5,bad62,c2,d5,e4,f4,h4,p,plusprev,q,r,score61,t]
            ·linarith only[B,I,L,P,Xh,a2,a3,a5,bad62,c0,c2,c7,d4,h4,old62,p,plusaug29,plusprev,r,t,w8]
          ·linarith only[b5,d4,h,h4,w8]
         ·rcases q9 with q9|q9
          ·linarith only[B8,I,M,N,V,a2,a3,a6,b5,b9,bad62,c2,f4,p,plusprev,q9,r,t,w8]
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B8,M,V,Xh,a3,bad62,c2,d3,f4,h1,h4,j,p,plusprev,q9,r,t,w8]
           ·linarith only[B8,M,V,Xh,a3,bad62,c2,d3,f4,h1,h4,j,p,plusprev,q9,r,t,w8]
           ·rcases b6 with b6|b6
            ·linarith only[B,I,J,L,Xh,a2,a3,a5,b6,b9,bad62,c2,c7,h4,p,plusprev,q9,r,t,w8]
            ·rcases c3 with c3|c3
             ·rcases k7 with k7|k7
              ·linarith only[B,I,L,V,Xh,a3,a5,b0,bad62,c2,c3,c7,h4,j,k7,p,plusprev,q9,r,t,w8]
              ·rcases plusaug123 with plusaug123|plusaug123
               ·linarith only[B,B8,I,L,V,Xh,a3,a5,b0,bad62,c0,c7,d3,f4,h4,k7,plusaug123,plusprev,r,s2,t]
               ·linarith only[B,B8,I,L,V,Xh,a3,a5,b0,bad62,c0,c1,c2,c7,g0,j,p,plusaug123,plusprev,r,t,w8]
             ·linarith only[B,B8,I,L,V,Xh,a3,a5,b0,b6,bad62,c0,c3,c7,p,plusprev,r,t]
       ·rcases j5 with j5|j5
        ·linarith only[B8,a3,f4,j5]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,I,M,V,Xh,a2,b9,bad62,f4,g7,h1,j,j5,p,plusprev,t]
         ·linarith only[B,I,M,V,Xh,a2,b0,b9,bad62,f4,g7,h1,j5,p,plusprev,t]
         ·linarith only[B,I,L,V,Xh,a2,a3,a5,b0,bad62,c0,c1,c7,j5,p,plusaug26,plusprev,r,s2,t]
      ·rcases q9 with q9|q9
       ·rcases c3 with c3|c3
        ·rcases P with P|P
         ·linarith only[B,B8,I,M,P,V,a5,b5,b9,bad62,c1,c3,c6,j,j2,n,plusprev,q9,r1,t]
         ·rcases j9 with j9|j9
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,B8,C,I,P,V,Xh,a5,b5,bad62,c0,c1,c3,c6,e4,j9,n,p,plusprev,r1,t]
           ·linarith only[B,B8,C,I,P,V,Xh,a5,b0,bad62,c0,c1,c3,c6,e4,j9,n,p,plusaug29,r1,t]
           ·linarith only[B,B8,E,I,L,P,V,Xh,a5,bad62,c0,c1,c6,c7,j9,n,p,plusaug29,q9,r,r1,t]
          ·linarith only[B,B8,E,I,M,P,V,a5,a6,b5,bad62,c3,c6,d5,e4,j9,n,p,plusprev,q9,r1]
        ·rcases n5 with n5|n5
         ·rcases h7 with h7|h7
          ·rcases P with P|P
           ·rcases plusaug30 with plusaug30|plusaug30
            ·rcases h4 with h4|h4
             ·rcases d7 with d7|d7
              ·linarith only[B,I,P,b5,bad62,c2,c3,c4,d7,g8,h4,h7,j,n,n5,plush2,plusprev,q,q9,score61]
              ·linarith only[B,B8,I,M,P,V,b9,bad62,d7,h4,j2,j3,n,plusaug30,plusprev,q9,t]
             ·linarith only[B8,I,M,a6,b5,b9,bad62,c4,g8,h4,j,j3,n,n5,p,plush2,plusprev,q9,r,t]
            ·linarith only[P,plusaug30]
           ·rcases w8 with w8|w8
            ·linarith only[B,B8,I,a6,b5,bad62,c0,c1,c3,c4,h,h7,n,n5,plusaug26,plusaug29,plush1,q9,r,score61,w8]
            ·rcases b6 with b6|b6
             ·linarith only[B8,b6,c2,c4,g8,h7,n,n5,p,plush1,plush2,w8]
             ·rcases Xh with Xh|Xh|Xh
              ·linarith only[B,B8,C,I,M,P,V,Xh,b6,b9,bad62,c2,c3,c4,e4,g8,j3,n,p,plusaug29,plush2,q,t]
              ·rcases j9 with j9|j9
               ·rcases m2 with m2|m2
                ·linarith only[B,C,I,P,V,Xh,b6,b9,bad62,c0,c1,e4,m2,n,p,plusaug29,t]
                ·rcases d7 with d7|d7
                 ·linarith only[B8,M,N,bad62,c2,c3,c4,d7,g8,h7,j3,j9,m2,n,n5,p,plusaug26,plusaug29,plush2,q,q9,score61]
                 ·linarith only[B,C,I,P,V,Xh,b0,b9,bad62,c0,c1,d7,e4,n,p,plusaug29,t]
               ·linarith only[B,B8,I,M,P,V,Xh,a6,b6,bad62,j3,j9,n,p,plusprev,q9,t]
              ·linarith only[B,B8,I,L,M,P,V,Xh,a5,b6,b9,bad62,c2,c3,c7,n,p,plusaug29,q9,r,t,w8]
          ·linarith only[B,B8,I,M,V,a2,b5,b9,bad62,g7,h7,j3,n,p,plusaug29,plusprev,q9]
         ·rcases P with P|P
          ·linarith only[B,B8,I,M,P,a2,b5,b9,bad62,g7,j,j3,n,n5,plusprev,q9,t]
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,B8,C,I,M,P,Xh,a2,b9,bad62,e4,j3,n,n5,p,plusaug14,plusaug29,t]
           ·rcases b6 with b6|b6
            ·rcases w8 with w8|w8
             ·linarith only[B,B8,I,Xh,b5,bad62,c0,c1,c3,g7,h,n,plusaug14,plusaug26,plusaug29,q,r,score61,t,w8]
             ·linarith only[B,B8,I,M,P,Xh,a2,b6,b9,bad62,c2,c4,g7,g8,j3,n,p,plusaug29,plush2,t,w8]
            ·linarith only[B,I,P,Xh,b0,b6,b9,bad62,g7,n5,p,plusaug29,t]
           ·linarith only[B,B8,I,L,P,Xh,a2,a5,bad62,c0,c1,c3,c7,n,n5,p,plusaug29,plusprev,q9,r,t]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B,B8,M,V,Xh,b0,b9,bad62,c4,d3,g8,h1,j,n,p,plush2,plusprev,q9,r,t]
        ·rcases n5 with n5|n5
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[B,V,Xh,b0,b9,bad62,c0,c1,d3,g7,h1,n,plusaug24,plusprev,q9,t]
          ·rcases P with P|P
           ·linarith only[B,B8,M,P,V,Xh,b0,b9,bad62,c4,g8,h1,j,n,plusaug24,plush2,plusprev,q9,r,t]
           ·linarith only[B,B8,P,Xh,a6,b0,b9,bad62,c0,c1,c4,n,n5,p,plusaug29,plush1,q9,t]
         ·linarith only[B,Xh,b0,b9,bad62,c0,c1,g7,h1,j,n5,p,plusprev,q9,t]
        ·linarith only[B,B8,I,L,V,Xh,a5,b0,bad62,c0,c1,c2,c7,g0,j,n,old62,p,plusprev,q9,r,t]
  ·rcases f4 with f4|f4
   ·rcases c7 with c7|c7
    ·rcases n with n|n
     ·rcases Xh with Xh|Xh|Xh
      ·linarith only[B,E,I,J,M,S,Xh,a3,b9,bad62,c2,d5,e4,f4,h1,j,n,p,plusprev,r,score61]
      ·linarith only[E,J,M,S,Xh,a2,b0,b9,bad62,c1,c2,d5,e4,f4,h1,n,p,plusprev,q,score61]
      ·linarith only[B,E,F,J,M,S,Xh,a5,b0,b9,bad62,c1,c2,c7,d5,e4,f4,h1,n,old62,p,plusprev,q]
     ·rcases Xh with Xh|Xh|Xh
      ·rcases w8 with w8|w8
       ·rcases j5 with j5|j5
        ·rcases c3 with c3|c3
         ·rcases B8 with B8|B8
          ·linarith only[B,B8,I,M,V,Xh,a2,a3,b5,bad62,c2,c3,d5,e4,f4,j,j5,plusprev,r,score61,w8]
          ·linarith only[B,B8,G,I,M,V,Xh,bad62,c1,c2,c3,d5,e4,e5,j,n,plusprev,r,score61,t,w8]
         ·linarith only[Xh,b5,c3,n,plusaug14,q,t,w8]
        ·linarith only[Xh,b5,j5,plusaug14,q,s2,t,w8]
       ·linarith only[M,V,Xh,a3,b9,bad62,c2,f4,h1,j,n,p,plusprev,r,t,w8]
      ·rcases b6 with b6|b6
       ·linarith only[B,I,M,V,Xh,a2,b5,b6,b9,bad62,c1,c2,d5,e4,f4,n,p,plusaug29,score61,t]
       ·rcases B8 with B8|B8
        ·linarith only[B,B8,M,V,Xh,a2,a3,b0,b6,b9,bad62,c1,c2,f4,g7,h1,plusprev,q,s2,t]
        ·linarith only[B,B8,E,G,M,V,Xh,b6,bad62,c1,c2,d5,e5,h1,n,plusaug29,plusprev,q,r,t]
      ·rcases b6 with b6|b6
       ·linarith only[B,F,I,M,V,Xh,a2,a5,b5,b6,b9,bad62,c1,c2,c7,d5,e4,f4,n,p,plusaug29,score61,t]
       ·rcases B8 with B8|B8
        ·linarith only[B,B8,F,L,M,V,Xh,a2,a3,a5,b6,b9,bad62,c1,c2,c7,f4,h1,plusaug29,plusprev,q,s2,t]
        ·linarith only[B,B8,E,F,G,M,V,Xh,a5,b6,bad62,c1,c2,c7,d5,e5,h1,n,plusaug29,plusprev,q,r,t]
    ·rcases n with n|n
     ·rcases Xh with Xh|Xh|Xh
      ·linarith only[B,E,I,J,M,S,Xh,a3,b9,bad62,c2,d5,e4,f4,h1,j,n,p,plusprev,r,score61]
      ·linarith only[E,J,M,S,Xh,a2,b0,b9,bad62,c1,c2,d5,e4,f4,h1,n,p,plusprev,q,score61]
      ·linarith only[B,E,I,M,S,Xh,a3,a5,b0,b9,bad62,c2,c7,f4,h1,j,n,old62,plusprev,r,score61,score62]
     ·rcases r5 with r5|r5
      ·rcases Xh with Xh|Xh|Xh
       ·rcases w8 with w8|w8
        ·rcases j5 with j5|j5
         ·rcases c3 with c3|c3
          ·rcases B8 with B8|B8
           ·linarith only[B,B8,I,M,V,Xh,a2,a3,b5,bad62,c2,c3,d5,e4,f4,j,j5,plusprev,r,score61,w8]
           ·linarith only[B,B8,G,I,M,V,Xh,bad62,c1,c2,c3,d5,e4,e5,j,n,plusprev,r,score61,t,w8]
          ·linarith only[Xh,b5,c3,n,plusaug14,q,t,w8]
         ·linarith only[Xh,b5,j5,plusaug14,q,s2,t,w8]
        ·linarith only[M,V,Xh,a3,b9,bad62,c2,f4,h1,j,n,p,plusprev,r,t,w8]
       ·rcases b6 with b6|b6
        ·linarith only[B,I,M,V,Xh,a2,b5,b6,b9,bad62,c1,c2,d5,e4,f4,n,p,plusaug29,score61,t]
        ·rcases B8 with B8|B8
         ·linarith only[B,B8,M,V,Xh,a2,a3,b0,b6,b9,bad62,c1,c2,f4,g7,h1,plusprev,q,s2,t]
         ·linarith only[B,B8,E,G,M,V,Xh,b6,bad62,c1,c2,d5,e5,h1,n,plusaug29,plusprev,q,r,t]
       ·rcases B8 with B8|B8
        ·rcases j5 with j5|j5
         ·rcases w8 with w8|w8
          ·rcases h4 with h4|h4
           ·linarith only[B,B8,Xh,a2,a3,b0,bad62,c0,d5,e4,e5,g7,h,h4,j5,old62,p,plusaug26,q,r,t,w8]
           ·linarith only[B,B8,I,L,V,Xh,a2,a3,a5,b5,bad62,c0,c2,c7,h4,j5,old62,p,plusprev,r,t,w8]
          ·rcases h4 with h4|h4
           ·linarith only[B,B8,L,V,Xh,a3,a5,b0,bad62,c2,c7,f4,h4,j,j5,p,plusprev,r,s2,t,w8]
           ·rcases c3 with c3|c3
            ·rcases P with P|P
             ·linarith only[B,B8,I,M,P,V,Xh,a3,a5,b0,bad62,c3,c7,f4,h4,j,j5,plusprev,r,score62,t]
             ·linarith only[B,B8,I,M,P,V,Xh,a3,a5,b0,bad62,c2,c3,c7,f4,g0,h4,p,plusaug29,r,t,w8]
            ·linarith only[B,B8,I,L,V,Xh,a3,a5,b0,bad62,c0,c2,c3,c7,f4,h1,h4,p,plusprev,r,t,w8]
         ·linarith only[B,I,L,V,Xh,a2,a3,a5,b0,bad62,c0,c7,j5,p,plusaug26,plusprev,r,r5,s2,t]
        ·rcases q9 with q9|q9
         ·rcases c3 with c3|c3
          ·linarith only[B,B8,I,M,Xh,a5,b5,bad62,c1,c2,c3,c7,d5,e5,g0,n,p,plusaug29,plusprev,q9,r,score61,t]
          ·linarith only[B,B8,I,L,M,Xh,b5,bad62,c1,c2,c3,c4,n,old62,p,plusaug14,plusaug26,plusaug29,plush1,q9,r,t]
         ·rcases b6 with b6|b6
          ·linarith only[B,B8,I,S,Xh,a2,a3,a5,b6,bad62,c0,c2,c4,c7,old62,p,plusaug29,plush1,plusprev,q9,r,r5,t]
          ·rcases h7 with h7|h7
           ·rcases w8 with w8|w8
            ·rcases plusaug24 with plusaug24|plusaug24
             ·rcases plusaug30 with plusaug30|plusaug30
              ·rcases d7 with d7|d7
               ·linarith only[B,I,L,Xh,a3,a5,bad62,c0,c2,c7,d3,d7,h1,plusaug24,plusaug30,q9,r,r5,score61,score62,t]
               ·rcases n5 with n5|n5
                ·linarith only[B,I,Xh,a3,a5,b9,bad62,c0,c2,c7,d3,h7,n5,plusaug24,plusaug30,q9,r,r5,score61,score62]
                ·rcases d4 with d4|d4
                 ·linarith only[B,c0,d4,h,q9,w8]
                 ·linarith only[B,I,L,Xh,a3,a5,b9,bad62,c0,c2,c7,d3,d4,d7,g0,n5,plusaug24,plusaug30,r5,t,w8]
              ·linarith only[B,I,L,Xh,a3,a5,b0,b9,bad62,c0,c2,c7,plusaug24,plusaug29,plusaug30,q9,r,r5,score61,score62,t]
             ·rcases d4 with d4|d4
              ·linarith only[B,c0,d4,h,q9,w8]
              ·rcases W with W|W
               ·rcases c3 with c3|c3
                ·linarith only[B8,W,b6,c3,d4,h,h7,plusaug24,r5,w8]
                ·rcases plusaug123 with plusaug123|plusaug123
                 ·linarith only[Xh,b6,c1,c2,c3,n,plusaug123,plusaug24,q,t,w8]
                 ·linarith only[B,B8,I,J,L,S,W,Xh,a3,a5,b5,b9,bad62,c0,c7,d4,h,h7,plusaug123,plusaug29,r5,w8]
               ·rcases c3 with c3|c3
                ·linarith only[B,B8,I,M,V,W,Xh,a5,b5,bad62,c3,c7,d4,e5,h,h7,j,plusaug24,plusprev,q9,r,r5,w8,x]
                ·rcases plusaug123 with plusaug123|plusaug123
                 ·linarith only[Xh,b6,c1,c2,c3,n,plusaug123,plusaug24,q,t,w8]
                 ·linarith only[B,B8,I,L,S,Xh,a3,a5,b5,bad62,c0,c7,d4,h,p,plusaug123,plusaug29,r,r5,score61,t,w8]
            ·rcases j9 with j9|j9
             ·rcases plusaug30 with plusaug30|plusaug30
              ·rcases d7 with d7|d7
               ·linarith only[B,B8,J,L,M,V,Xh,a5,b0,bad62,c1,c2,c7,d3,d7,j9,n,p,plusaug30,r,t,w8]
               ·rcases plusaug24 with plusaug24|plusaug24
                ·linarith only[B,B8,I,L,M,Xh,a5,b0,b9,bad62,c1,c2,c7,d3,g0,n,plusaug24,plusaug30,r,score62,t,w8]
                ·rcases c3 with c3|c3
                 ·rcases W with W|W
                  ·linarith only[B,B8,M,V,W,Xh,a3,a5,b0,bad62,c3,c7,d7,h7,j,j9,plusaug24,plusprev,r,r5,score62]
                  ·rcases h4 with h4|h4
                   ·linarith only[B8,M,V,W,Xh,a5,b0,bad62,c1,c2,c3,c7,e5,h4,h7,j,j9,plusaug24,plusprev,r,r5,x]
                   ·linarith only[B,B8,I,M,V,Xh,a3,a5,bad62,c2,c3,c7,d3,g0,h4,n,p,plusaug30,plusprev,r,t]
                 ·rcases plusaug123 with plusaug123|plusaug123
                  ·linarith only[B,B8,L,M,V,Xh,b0,bad62,c1,c2,c3,d3,d7,j9,n,plusaug123,plusaug24,plusaug30,q,r,t]
                  ·linarith only[B,I,L,V,Xh,a3,a5,b0,bad62,c0,c3,c7,d3,j9,n,p,plusaug123,plusaug30,r,r5,t]
              ·linarith only[B,B8,I,L,M,V,Xh,a5,b0,b9,bad62,c2,c7,g0,n,p,plusaug29,plusaug30,r,t,w8]
             ·rcases d4 with d4|d4
              ·linarith only[B,B8,I,L,M,V,Xh,a5,b0,bad62,c2,c7,d4,g0,j,j9,n,p,plusprev,r,t,w8]
              ·linarith only[B,I,L,V,Xh,a5,b0,bad62,c2,c7,d4,g0,j,j9,n,p,plusprev,q9,t,w8]
           ·linarith only[B,I,L,V,Xh,a3,a5,b0,b6,bad62,c0,c7,h7,n,p,plusprev,r,r5,s2]
      ·rcases Xh with Xh|Xh|Xh
       ·linarith only[B,I,M,Xh,a2,b5,bad62,c1,c2,c4,d3,d5,e5,j,j3,plush1,plusprev,q,r,r5,t]
       ·linarith only[B,M,Xh,a2,b0,bad62,c1,c2,c4,d5,e5,g7,h1,j3,p,plush1,plusprev,q,r,r5,t]
       ·rcases W with W|W
        ·rcases j5 with j5|j5
         ·rcases plusaug123 with plusaug123|plusaug123
          ·linarith only[B,I,M,W,Xh,b0,bad62,c1,c2,c4,d5,e5,g7,h1,p,plusaug123,plush1,plusprev,q,r,r5,t]
          ·rcases d4 with d4|d4
           ·linarith only[c1,d4,j3,r5]
           ·rcases h7 with h7|h7
            ·rcases plusaug30 with plusaug30|plusaug30
             ·linarith only[B,I,L,M,S,W,Xh,a5,b0,bad62,c7,d3,d4,h7,j5,plusaug123,plusaug30,plusprev,r,r5,score62]
             ·linarith only[B,I,L,M,S,W,Xh,a5,b0,bad62,c2,c7,d4,h7,j5,old62,plusaug123,plusaug29,plusaug30,r,r5,score62]
            ·linarith only[B,I,L,V,W,Xh,a3,a5,b0,bad62,c0,c4,c7,d4,h7,j,n,p,plusaug123,plush1,plusprev,r]
         ·linarith only[B,I,L,V,W,Xh,a3,a5,b0,bad62,c0,c4,c7,j5,p,plush1,plusprev,r,s2,t]
        ·rcases b6 with b6|b6
         ·linarith only[B,I,L,Xh,a2,a3,a5,b5,b6,b9,bad62,c0,c4,c7,g7,p,plusaug29,plush1,r,r5,t]
         ·rcases plusaug123 with plusaug123|plusaug123
          ·linarith only[B,I,M,W,Xh,b6,bad62,c1,c2,c4,d5,e5,g7,h1,j,plusaug123,plush1,plusprev,q,r,r5,t,x]
          ·rcases j5 with j5|j5
           ·rcases c3 with c3|c3
            ·linarith only[B,I,M,V,W,Xh,a3,a5,b0,b9,bad62,c2,c3,c7,d3,e5,g0,g5,j5,plusaug123,plusprev,r,r5,x]
            ·rcases d4 with d4|d4
             ·linarith only[c1,d4,j3,r5]
             ·rcases A with A|A
              ·rcases j9 with j9|j9
               ·rcases plusaug30 with plusaug30|plusaug30
                ·rcases h7 with h7|h7
                 ·rcases u8 with u8|u8
                  ·rcases h4 with h4|h4
                   ·rcases m1 with m1|m1
                    ·linarith only[A,B,I,L,M,S,Xh,b5,bad62,c1,c2,c4,e5,h7,j5,m1,old62,p,plusaug30,q,r,r5,u8]
                    ·rcases plusaug24 with plusaug24|plusaug24
                     ·linarith only[A,B,I,L,M,Xh,a5,b5,b9,bad62,c2,c3,c7,d3,e5,h4,n,plusaug24,plusaug30,r,r5,score62,t]
                     ·rcases s9 with s9|s9
                      ·rcases l0 with l0|l0
                       ·linarith only[B,L,V,Xh,a3,b0,b9,bad62,c0,c1,c2,c3,c4,h4,j5,l0,old62,p,plusaug30,q,s9,t]
                       ·rcases w8 with w8|w8
                        ·linarith only[A,B,I,M,S,Xh,a5,b9,bad62,c1,c2,c7,d3,e5,g0,l0,n,old62,p,plusaug30,r,t,w8]
                        ·linarith only[B,I,J,M,V,Xh,a5,b0,b9,bad62,c1,c2,c7,d3,g0,l0,n,p,plusaug30,r,t,w8]
                      ·linarith only[B,F,J,L,M,V,Xh,a5,b0,bad62,c7,d3,d4,j5,j9,m1,plusaug24,plusaug30,r,r5,s9,t]
                   ·linarith only[B,I,L,V,Xh,a3,a5,b5,bad62,c3,c7,d3,d4,h4,n,p,plusaug30,r,t]
                  ·linarith only[A,F,I,J,M,S,Xh,a5,b0,bad62,c1,c2,c7,d3,e5,j5,j9,p,plusprev,r,r5,score62,t,u8]
                 ·linarith only[A,B,I,L,V,Xh,a3,a5,b0,b9,bad62,c2,c3,c7,e5,h7,n,p,plusprev,r]
                ·linarith only[A,B,I,L,M,Xh,a5,b0,b9,bad62,c1,c2,c3,c7,e5,n,old62,p,plusaug29,plusaug30,r,r5,t]
               ·linarith only[B,I,J,L,S,Xh,a5,b0,bad62,c2,c4,c7,d4,j,j5,j9,old62,plush1,plusprev,r5,score62,t]
              ·rcases h7 with h7|h7
               ·rcases l0 with l0|l0
                ·rcases k7 with k7|k7
                 ·rcases m2 with m2|m2
                  ·rcases P with P|P
                   ·linarith only[B,P,S,a3,a5,b5,bad62,c0,c2,c7,d4,h7,j,j5,k7,l0,p,plusaug123,plusprev,q,r]
                   ·linarith only[B,I,L,P,S,Xh,a3,a5,b9,bad62,c0,c2,c7,j5,l0,m2,p,plusaug123,plusaug29,r,score61,t]
                  ·linarith only[B,L,S,a3,a5,c0,c7,d4,h7,j5,k7,l0,m2,p,plusaug123,plusaug26]
                 ·rcases u8 with u8|u8
                  ·rcases h4 with h4|h4
                   ·rcases plusaug30 with plusaug30|plusaug30
                    ·rcases plusaug24 with plusaug24|plusaug24
                     ·linarith only[B,I,L,Xh,a3,a5,b5,b9,bad62,c0,c3,c4,c7,d3,j5,l0,plusaug24,plusaug30,r,score62,t,u8]
                     ·rcases m1 with m1|m1
                      ·linarith only[A,B,C,I,Xh,a3,b5,b9,bad62,c0,c1,c2,c3,c4,h7,j5,l0,m1,old62,p,plusaug30,q,u8]
                      ·rcases s9 with s9|s9
                       ·linarith only[A,B,C,I,L,V,Xh,a3,b0,b9,bad62,c0,c3,c4,h4,j5,l0,p,plusaug30,s9,t]
                       ·rcases j9 with j9|j9
                        ·linarith only[B,F,J,L,M,V,Xh,a5,b0,bad62,c7,d3,d4,j5,j9,m1,plusaug24,plusaug30,r,r5,s9,t]
                        ·linarith only[B,F,I,L,Xh,a5,bad62,c7,d4,j5,j9,m1,p,plusaug30,plusprev,s9,score62,t]
                    ·linarith only[B,I,L,Xh,a3,a5,b0,b9,bad62,c0,c2,c3,c4,c7,j5,l0,old62,p,plusaug29,plusaug30,r,t,u8]
                   ·linarith only[B,I,L,V,Xh,a3,a5,b5,bad62,c3,c7,d3,d4,h4,l0,p,plusprev,r,r5,t]
                  ·rcases plusaug30 with plusaug30|plusaug30
                   ·linarith only[B,F,I,L,M,S,Xh,a5,b0,bad62,c7,d3,d4,j5,k7,plusaug30,plusprev,r,r5,score62,t,u8]
                   ·linarith only[B,F,I,L,M,S,Xh,a5,b0,bad62,c2,c7,d4,j5,k7,old62,plusaug29,plusaug30,r,r5,score62,t,u8]
                ·linarith only[A,B,I,J,M,S,W,Xh,a5,b0,bad62,c4,c7,d3,d4,g5,h7,l0,n,plush1,plusprev,r,score62,x]
               ·rcases u8 with u8|u8
                ·rcases m2 with m2|m2
                 ·linarith only[B,I,J,L,Xh,a3,a5,b9,bad62,c0,c2,c4,c7,d3,h7,m2,old62,plush1,plusprev,r,u8]
                 ·rcases plusaug24 with plusaug24|plusaug24
                  ·linarith only[B,I,L,Xh,a3,a5,a6,b9,bad62,c0,c3,c4,c7,d4,h7,m2,n,plusaug24,plusaug29,plush1,plusprev,score62]
                  ·rcases P with P|P
                   ·linarith only[B,I,J,P,Xh,a5,b0,b9,bad62,c7,d4,h7,j,plusaug24,plusprev]
                   ·linarith only[A,B,I,L,P,W,Xh,a3,a5,b0,b9,bad62,c0,c2,c4,c7,d4,h7,old62,p,plusaug29,plush1,u8,x]
                ·linarith only[B,I,L,V,Xh,a3,a5,b0,bad62,c0,c3,c7,d4,h7,n,p,plusaug29,plush1,plusprev,r,u8]
           ·rcases A with A|A
            ·linarith only[A,B,I,L,V,Xh,a3,a5,b0,b9,bad62,c2,c7,e5,j5,p,plusprev,r,s2,t]
            ·rcases B8 with B8|B8
             ·linarith only[B,B8,I,L,V,Xh,a3,a5,b0,b9,bad62,c0,c4,c7,j5,p,plusaug29,plush1,plusprev,r,s2,t]
             ·rcases P with P|P
              ·rcases c3 with c3|c3
               ·linarith only[A,B,B8,I,L,M,V,W,Xh,a3,a5,b0,bad62,c2,c3,c4,c7,d3,g0,g5,j5,plush1,plusprev,r,x]
               ·rcases plusaug30 with plusaug30|plusaug30
                ·rcases l0 with l0|l0
                 ·rcases d4 with d4|d4
                  ·linarith only[B8,c1,d4,j3,j5]
                  ·linarith only[B,I,L,V,Xh,a3,a5,b0,bad62,c0,c3,c4,c7,d3,d4,j5,l0,p,plusaug30,plush1,r,t]
                 ·linarith only[A,B,I,J,L,M,S,W,Xh,a3,a5,b0,bad62,c2,c4,c7,d3,g0,j5,l0,p,plusaug30,plush1,r,x]
                ·linarith only[P,plusaug30]
              ·linarith only[B,I,L,P,V,Xh,a3,a5,b0,b9,bad62,c0,c2,c4,c7,g0,j5,p,plusaug29,plush1,r,t]
   ·rcases n with n|n
    ·rcases c7 with c7|c7
     ·rcases Xh with Xh|Xh|Xh
      ·linarith only[B,E,I,J,M,S,Xh,b9,bad62,c1,c2,d5,e4,f4,h1,j,n,p,plusprev,score61]
      ·linarith only[E,J,M,S,Xh,a2,b0,b9,bad62,c1,c2,d5,e4,f4,h1,n,p,plusprev,q,score61]
      ·linarith only[B,E,F,J,M,S,Xh,a5,b0,b9,bad62,c1,c2,c7,d5,e4,f4,h1,n,old62,p,plusprev,q]
     ·rcases Xh with Xh|Xh|Xh
      ·linarith only[B,E,I,J,M,S,Xh,b9,bad62,c1,c2,d5,e4,f4,h1,j,n,p,plusprev,score61]
      ·linarith only[E,J,M,S,Xh,a2,b0,b9,bad62,c1,c2,d5,e4,f4,h1,n,p,plusprev,q,score61]
      ·linarith only[B,E,I,M,S,Xh,a3,a5,b0,b9,bad62,c2,c7,f4,h1,j,n,old62,plusprev,r,score61,score62]
    ·rcases c7 with c7|c7
     ·rcases r1 with r1|r1
      ·rcases Xh with Xh|Xh|Xh
       ·linarith only[E,M,Q,Xh,bad62,c1,c4,d5,e4,f4,h1,h9,j,j3,p,plush1,plusprev,r,r1,t]
       ·linarith only[E,M,Q,Xh,a2,b0,bad62,c1,c4,d5,e4,f4,g7,h1,h9,j3,p,plush1,plusprev,r,r1,t]
       ·linarith only[E,F,M,Q,Xh,a2,b0,bad62,c1,c7,d5,e4,f4,g7,h1,h9,j3,p,plush1,plusprev,r,r1,t]
      ·rcases j5 with j5|j5
       ·rcases B8 with B8|B8
        ·linarith only[B8,a3,f4,j5]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,B8,I,M,Xh,a2,a5,bad62,c1,c2,c4,c6,d5,e4,j,n,p,plush1,plusprev,q,r,r1,score61,t]
         ·rcases q9 with q9|q9
          ·linarith only[B,B8,I,M,Xh,a2,a6,bad62,c1,c2,c4,d5,e5,n,p,plusaug26,plush1,plusprev,q9,r,score61,t]
          ·linarith only[B,B8,G,M,Xh,b0,bad62,c1,c2,c4,d5,e5,h1,n,p,plush1,plusprev,q,q9,r,score61,t]
         ·rcases q9 with q9|q9
          ·linarith only[B,B8,F,I,M,Xh,a2,a5,a6,bad62,c1,c2,c7,d5,e5,n,old62,p,plusaug26,plush1,plusprev,q9,r,t]
          ·linarith only[B,B8,F,M,Xh,a2,a5,b0,bad62,c1,c2,c7,d5,e5,h1,n,old62,p,plush1,plusprev,q,q9,r,t]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[I,M,V,Xh,a2,b5,b9,bad62,c1,c2,d3,f4,j,j5,p,plusprev,q,s2,t]
        ·linarith only[I,M,V,Xh,a2,b0,b9,bad62,c1,c2,f4,g7,h1,j5,p,plusprev,q,s2,t]
        ·linarith only[B,F,I,L,V,Xh,a2,a5,b9,bad62,c1,c2,c7,h1,j5,p,plusaug29,plusprev,q,s2,t]
     ·rcases r1 with r1|r1
      ·rcases Xh with Xh|Xh|Xh
       ·linarith only[E,M,Q,Xh,bad62,c1,c4,d5,e4,f4,h1,h9,j,j3,p,plush1,plusprev,r,r1,t]
       ·linarith only[E,M,Q,Xh,a2,b0,bad62,c1,c4,d5,e4,f4,g7,h1,h9,j3,p,plush1,plusprev,r,r1,t]
       ·linarith only[E,M,Q,Xh,a2,b0,bad62,c2,c4,c7,d5,e4,e5,f4,g7,h1,h9,j3,p,plush1,plusprev,r,r1,t]
      ·rcases h7 with h7|h7
       ·rcases j5 with j5|j5
        ·rcases r5 with r5|r5
         ·rcases B8 with B8|B8
          ·linarith only[B8,a3,f4,j5]
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,B8,I,M,Xh,a2,a5,bad62,c1,c2,c4,c6,d5,e4,j,n,p,plush1,plusprev,q,r,r1,score61,t]
           ·rcases q9 with q9|q9
            ·linarith only[B,B8,I,M,Xh,a2,a6,bad62,c1,c2,c4,d5,e5,n,p,plusaug26,plush1,plusprev,q9,r,score61,t]
            ·linarith only[B,B8,G,M,Xh,b0,bad62,c1,c2,c4,d5,e5,h1,n,p,plush1,plusprev,q,q9,r,score61,t]
           ·rcases q9 with q9|q9
            ·rcases c3 with c3|c3
             ·linarith only[B,B8,I,M,Xh,a5,b5,bad62,c1,c2,c3,c7,d5,e5,g0,n,p,plusaug29,plusprev,q9,r,score61,t]
             ·linarith only[B,B8,I,L,M,Xh,b5,bad62,c1,c2,c3,c4,n,old62,p,plusaug14,plusaug26,plusaug29,plush1,q9,r,t]
            ·rcases b6 with b6|b6
             ·linarith only[B,B8,I,S,Xh,a2,a3,a5,b6,bad62,c0,c2,c4,c7,old62,p,plusaug29,plush1,plusprev,q9,r,r5,t]
             ·rcases n5 with n5|n5
              ·rcases plusaug30 with plusaug30|plusaug30
               ·rcases plusaug24 with plusaug24|plusaug24
                ·linarith only[B,I,Xh,a3,a5,b9,bad62,c0,c2,c7,d3,h7,n5,plusaug24,plusaug30,q9,r,r5,score61,score62]
                ·rcases w8 with w8|w8
                 ·rcases d4 with d4|d4
                  ·linarith only[B,c0,d4,h,q9,w8]
                  ·rcases P with P|P
                   ·rcases c3 with c3|c3
                    ·linarith only[B,I,P,V,Xh,a3,a5,b6,b9,bad62,c0,c3,c7,d4,h,j,n,plusaug24,plusprev,r5,t,w8]
                    ·linarith only[B,P,a3,b5,b6,c0,c3,d0,d4,h,j,n,n5,plusaug24,plusprev,q,r5,t,w8]
                   ·linarith only[B,I,P,Xh,a5,b0,b6,b9,bad62,c2,c7,d4,n5,old62,p,plusaug30,q9,w8]
                 ·rcases plusaug123 with plusaug123|plusaug123
                  ·rcases j9 with j9|j9
                   ·rcases c3 with c3|c3
                    ·rcases W with W|W
                     ·linarith only[B,B8,M,V,W,Xh,a5,b0,b6,b9,bad62,c1,c2,c3,c6,c7,j,n,plusprev,r,r1,score62,w8]
                     ·linarith only[B8,M,V,W,Xh,a5,b0,bad62,c1,c2,c3,c7,d3,e5,h7,j,j9,n,plusaug123,plusaug24,plusprev,r,w8,x]
                    ·linarith only[B,B8,L,M,V,Xh,a5,b0,bad62,c1,c2,c3,c7,d3,j9,n,p,plusaug123,plusaug30,r,t,w8]
                   ·linarith only[B,B8,I,L,M,V,Xh,a5,b0,bad62,c2,c7,g0,j,j9,n,p,plusaug123,plusprev,r,t,w8]
                  ·rcases h4 with h4|h4
                   ·linarith only[B,L,V,Xh,a3,a5,b0,bad62,c0,c2,c7,h4,j2,n,old62,p,plusaug123,plusaug30,plusprev,r,r5,t]
                   ·rcases c3 with c3|c3
                    ·linarith only[B,B8,I,M,V,Xh,a3,a5,bad62,c2,c3,c7,d3,g0,h4,n,p,plusaug30,plusprev,r,t]
                    ·rcases d4 with d4|d4
                     ·linarith only[B,B8,I,L,V,Xh,a5,b0,bad62,c0,c1,c3,c7,d4,n,p,plusaug123,plusaug30,plusprev,r,t]
                     ·linarith only[B,I,L,V,Xh,a5,b9,bad62,c2,c3,c7,d3,d4,h4,n,p,plusaug30,t,w8]
               ·rcases W with W|W
                ·rcases c3 with c3|c3
                 ·linarith only[B,B8,M,V,W,Xh,a5,a6,b0,bad62,c2,c3,c7,d5,e5,h7,plusaug29,plusaug30,plusprev,q9,r,r5]
                 ·rcases plusaug123 with plusaug123|plusaug123
                  ·linarith only[B,I,L,V,Xh,b0,b6,b9,bad62,c1,c2,c3,n,plusaug123,plusaug29,plusaug30,q,t]
                  ·linarith only[B,I,L,V,Xh,a3,a5,b0,bad62,c0,c2,c3,c7,n,old62,p,plusaug123,plusaug29,plusaug30,r,r5,t]
                ·rcases c3 with c3|c3
                 ·linarith only[B,B8,I,M,V,W,Xh,a5,b0,bad62,c1,c2,c3,c7,e5,h7,j2,p,plusaug29,plusaug30,q9,r,r5,x]
                 ·rcases plusaug123 with plusaug123|plusaug123
                  ·linarith only[B,I,L,V,Xh,b0,b6,b9,bad62,c1,c2,c3,n,plusaug123,plusaug29,plusaug30,q,t]
                  ·linarith only[B,I,L,V,Xh,a3,a5,b0,bad62,c0,c2,c3,c7,n,old62,p,plusaug123,plusaug29,plusaug30,r,r5,t]
              ·rcases w8 with w8|w8
               ·rcases plusaug24 with plusaug24|plusaug24
                ·rcases d4 with d4|d4
                 ·linarith only[B,c0,d4,h,q9,w8]
                 ·rcases d7 with d7|d7
                  ·linarith only[B,I,L,Xh,a3,a5,b9,bad62,c0,c7,d4,d7,h1,n5,plusaug24,plusaug29,plusprev,q9,r5,t]
                  ·rcases plusaug30 with plusaug30|plusaug30
                   ·linarith only[B,I,L,Xh,a3,a5,b9,bad62,c0,c2,c7,d3,d4,d7,g0,n5,plusaug24,plusaug30,r5,t,w8]
                   ·linarith only[B,I,L,Xh,a3,a5,b0,b9,bad62,c0,c2,c7,d4,g0,n5,plusaug24,plusaug29,plusaug30,q9,r5,t]
                ·rcases P with P|P
                 ·linarith only[B,I,L,P,Xh,a3,a5,b5,b6,bad62,c0,c7,h,j,n5,plusaug24,plusprev,r,r5,t,w8]
                 ·rcases d4 with d4|d4
                  ·linarith only[B,c0,d4,h,q9,w8]
                  ·rcases c3 with c3|c3
                   ·linarith only[B,B8,I,P,Xh,a3,a5,b0,b9,bad62,c0,c2,c3,c7,d4,g0,n5,p,plusaug29,q9,r5,t]
                   ·linarith only[B,I,L,P,Xh,a3,a5,b6,b9,bad62,c0,c3,c7,d4,h,n,n5,p,plusaug29,r5,t,w8]
               ·rcases plusaug123 with plusaug123|plusaug123
                ·linarith only[B,B8,L,M,Xh,a5,b0,b9,bad62,c1,c2,c7,j,n,n5,plusaug123,plusprev,r,t,w8]
                ·linarith only[B,I,L,Xh,a3,a5,b0,bad62,c0,c2,c7,g0,j,n5,p,plusaug123,plusprev,r,r5,t,w8]
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,I,M,Xh,a2,b5,bad62,c1,c2,c4,d3,d5,e5,j,j3,plush1,plusprev,q,r,r5,t]
          ·linarith only[B,M,Xh,a2,b0,bad62,c1,c2,c4,d5,e5,g7,h1,j3,p,plush1,plusprev,q,r,r5,t]
          ·rcases W with W|W
           ·rcases plusaug123 with plusaug123|plusaug123
            ·linarith only[B,I,M,W,Xh,b0,bad62,c1,c2,c4,d5,e5,g7,h1,p,plusaug123,plush1,plusprev,q,r,r5,t]
            ·rcases d4 with d4|d4
             ·linarith only[c1,d4,j3,r5]
             ·rcases plusaug30 with plusaug30|plusaug30
              ·linarith only[B,I,L,M,S,W,Xh,a5,b0,bad62,c7,d3,d4,h7,j5,plusaug123,plusaug30,plusprev,r,r5,score62]
              ·linarith only[B,I,L,M,S,W,Xh,a5,b0,bad62,c2,c7,d4,h7,j5,old62,plusaug123,plusaug29,plusaug30,r,r5,score62]
           ·rcases plusaug123 with plusaug123|plusaug123
            ·linarith only[B,I,M,W,Xh,bad62,c1,c2,c4,d5,e5,g7,h1,j,p,plusaug123,plush1,plusprev,q,r,r5,t,x]
            ·rcases d4 with d4|d4
             ·linarith only[c1,d4,j3,r5]
             ·rcases A with A|A
              ·rcases j9 with j9|j9
               ·rcases plusaug30 with plusaug30|plusaug30
                ·rcases u8 with u8|u8
                 ·rcases P with P|P
                  ·rcases m1 with m1|m1
                   ·linarith only[A,P,Xh,b5,c1,c2,c4,e5,h7,m1,p,q,u8]
                   ·rcases c3 with c3|c3
                    ·linarith only[B,I,M,V,W,Xh,a5,b0,bad62,c1,c2,c3,c7,d3,e5,g0,h7,j5,j9,plusaug30,plusprev,r,r5,x]
                    ·rcases plusaug24 with plusaug24|plusaug24
                     ·linarith only[A,B,I,L,M,Xh,a3,a5,b5,b9,bad62,c2,c3,c7,d3,e5,n,plusaug24,plusaug30,r,r5,score62,t]
                     ·rcases s9 with s9|s9
                      ·rcases l0 with l0|l0
                       ·linarith only[B,I,L,V,Xh,a3,a5,b0,b9,bad62,c0,c3,c4,c7,d3,l0,p,plusaug30,r,s9,t]
                       ·rcases w8 with w8|w8
                        ·linarith only[A,B,I,M,S,Xh,a5,b9,bad62,c1,c2,c7,d3,e5,g0,l0,n,old62,p,plusaug30,r,t,w8]
                        ·linarith only[B,I,J,M,V,Xh,a5,b0,b9,bad62,c1,c2,c7,d3,g0,l0,n,p,plusaug30,r,t,w8]
                      ·linarith only[B,F,J,L,M,V,Xh,a5,b0,bad62,c7,d3,d4,j5,j9,m1,plusaug24,plusaug30,r,r5,s9,t]
                  ·linarith only[A,B,I,L,M,P,Xh,a5,b0,b9,bad62,c1,c2,c7,e5,g0,old62,p,plusaug30,r,r5,t]
                 ·linarith only[A,F,I,J,M,S,Xh,a5,b0,bad62,c1,c2,c7,d3,e5,j5,j9,p,plusprev,r,r5,score62,t,u8]
                ·linarith only[A,B,I,L,M,Xh,a5,b0,b9,bad62,c1,c2,c7,e5,g0,old62,p,plusaug29,plusaug30,r,r5,t]
               ·linarith only[B,I,J,L,S,Xh,a5,b0,bad62,c2,c4,c7,d4,j,j5,j9,old62,plush1,plusprev,r5,score62,t]
              ·rcases l0 with l0|l0
               ·rcases j9 with j9|j9
                ·rcases k7 with k7|k7
                 ·rcases P with P|P
                  ·linarith only[B,P,S,a3,a5,b5,bad62,c0,c2,c7,d4,h7,j,j5,k7,l0,p,plusaug123,plusprev,q,r]
                  ·rcases m2 with m2|m2
                   ·linarith only[B,I,L,P,S,Xh,a3,a5,b9,bad62,c0,c2,c7,d4,j5,l0,m2,p,plusaug123,plusaug29,score61,t]
                   ·linarith only[B,L,S,a3,a5,c0,c7,d4,h7,j5,k7,l0,m2,p,plusaug123,plusaug26]
                 ·rcases c3 with c3|c3
                  ·linarith only[A,I,M,V,W,Xh,a5,b0,bad62,c3,c7,d3,d4,g5,h7,j5,j9,plusaug123,plusprev,r,r5,score62,x]
                  ·rcases u8 with u8|u8
                   ·rcases h4 with h4|h4
                    ·rcases w8 with w8|w8
                     ·rcases plusaug30 with plusaug30|plusaug30
                      ·rcases m1 with m1|m1
                       ·linarith only[A,B,C,I,Xh,a3,b5,b9,bad62,c0,c1,c2,c3,c4,h7,j5,l0,m1,old62,p,plusaug30,q,u8]
                       ·linarith only[B,I,L,Xh,a3,a5,b9,bad62,c0,c2,c3,c7,d3,d4,h4,j5,l0,m1,old62,plusaug30,t,w8]
                      ·linarith only[B,I,L,Xh,a3,a5,b0,b9,bad62,c0,c2,c3,c4,c7,d4,j5,l0,old62,p,plusaug29,plusaug30,t,u8]
                     ·rcases plusaug30 with plusaug30|plusaug30
                      ·rcases s9 with s9|s9
                       ·linarith only[A,B,C,I,L,V,Xh,a3,b0,b9,bad62,c0,c3,c4,h4,j5,l0,p,plusaug30,s9,t]
                       ·linarith only[B,F,J,L,M,V,Xh,a5,b0,bad62,c1,c2,c7,d3,j9,l0,p,plusaug30,r,r5,s9,t,w8]
                      ·linarith only[B,I,L,V,Xh,a3,a5,b0,b9,bad62,c2,c3,c7,l0,p,plusaug29,plusaug30,r,r5,t,w8]
                    ·linarith only[B,I,L,V,Xh,a3,a5,b5,bad62,c3,c7,d3,d4,h4,l0,p,plusprev,r,r5,t]
                   ·rcases plusaug30 with plusaug30|plusaug30
                    ·linarith only[B,F,I,L,M,S,Xh,a5,b0,bad62,c7,d3,d4,j5,j9,k7,plusaug30,r,r5,score62,t,u8]
                    ·linarith only[B,F,I,L,M,S,Xh,a5,b0,bad62,c7,d4,j5,j9,k7,plusaug29,plusaug30,r,r5,score62,t,u8]
                ·linarith only[B,I,J,L,S,Xh,a5,b0,bad62,c2,c4,c7,d4,j,j5,j9,old62,plush1,plusprev,r5,score62,t]
               ·linarith only[A,B,I,J,M,S,W,Xh,a5,b0,bad62,c4,c7,d3,d4,g5,h7,l0,n,plush1,plusprev,r,score62,x]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[I,M,V,Xh,a2,b5,b9,bad62,c1,c2,d3,f4,j,j5,p,plusprev,q,s2,t]
         ·linarith only[I,M,V,Xh,a2,b0,b9,bad62,c1,c2,f4,g7,h1,j5,p,plusprev,q,s2,t]
         ·rcases A with A|A
          ·linarith only[A,B,I,L,V,Xh,a3,a5,b0,b9,bad62,c2,c7,e5,j5,p,plusprev,r,s2,t]
          ·rcases B8 with B8|B8
           ·linarith only[B,B8,I,L,V,Xh,a3,a5,b0,b9,bad62,c0,c4,c7,j5,p,plusaug29,plush1,plusprev,r,s2,t]
           ·rcases P with P|P
            ·rcases W with W|W
             ·linarith only[B,B8,I,L,S,W,Xh,a3,a5,b0,bad62,c0,c4,c7,d3,h7,j,j5,plush1,plusprev,r,score62]
             ·rcases c3 with c3|c3
              ·linarith only[A,B,B8,I,M,V,W,Xh,a3,a5,b0,bad62,c2,c3,c4,c7,d3,g0,g5,h7,j5,plush1,plusprev,r,x]
              ·rcases d4 with d4|d4
               ·linarith only[B8,c1,d4,j3,j5]
               ·rcases plusaug30 with plusaug30|plusaug30
                ·rcases l0 with l0|l0
                 ·linarith only[B,I,L,V,Xh,a3,a5,b0,bad62,c0,c3,c4,c7,d3,d4,j5,l0,p,plusaug30,plush1,r,t]
                 ·linarith only[A,B,I,J,M,S,W,Xh,a5,b0,bad62,c4,c7,d3,d4,h7,j2,j5,l0,plusaug30,plush1,plusprev,r,x]
                ·linarith only[P,plusaug30]
            ·linarith only[B,I,L,P,V,Xh,a3,a5,b0,b9,bad62,c0,c2,c4,c7,g0,j5,p,plusaug29,plush1,r,t]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B,I,M,V,Xh,a2,b9,bad62,c1,c2,f4,g7,h7,j,n,p,plusprev,q,s2]
        ·linarith only[C,I,M,V,Xh,a2,b0,b9,bad62,c1,c2,e4,f4,h1,h7,n,p,plusprev,q,s2]
        ·rcases r5 with r5|r5
         ·linarith only[B,I,L,V,Xh,a2,a3,a5,b0,b9,bad62,c0,c7,g7,h7,n,p,plusprev,r,r5,s2]
         ·rcases b6 with b6|b6
          ·linarith only[B,I,L,Xh,a2,a3,a5,b6,b9,bad62,c0,c4,c7,g7,h7,p,plusaug29,plush1,plusprev,r,r5]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[B,I,L,V,Xh,a3,a5,a6,b0,b9,bad62,c0,c4,c7,h7,j2,n,plusaug24,plush1,plusprev,r,score62]
           ·rcases P with P|P
            ·linarith only[B,I,J,P,Xh,a3,a5,b0,b9,bad62,c7,h7,j,plusaug24,plusprev,r]
            ·linarith only[B,I,L,P,Xh,a3,a5,b0,b6,b9,bad62,c0,c2,c4,c7,g0,h7,p,plusaug29,plush1,r,score61]
 ·rcases c1 with c1|c1
  ·rcases c7 with c7|c7
   ·rcases f4 with f4|f4
    ·rcases l0 with l0|l0
     ·rcases c3 with c3|c3
      ·rcases B8 with B8|B8
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B,F,I,M,V,Xh,a2,bad62,c2,c3,d5,e4,f4,h1,j,p,plusprev,q,r,t]
        ·linarith only[B,B8,F,I,M,V,Xh,a2,a3,b0,bad62,c2,f4,g7,h1,p,plusprev,q,r,s2,t]
        ·linarith only[B,B8,F,I,L,M,V,Xh,a2,a3,a5,b0,bad62,c2,c7,f4,h1,old62,p,plusprev,r,s2,t]
       ·rcases q9 with q9|q9
        ·linarith only[B,B8,F,I,M,a6,b5,bad62,c1,c3,d5,e4,f4,j,j3,p,plush1,plusprev,q9,r,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,B8,E,F,M,V,Xh,bad62,c1,c3,d5,e4,f4,h1,j,p,plush1,plusprev,q9,r]
         ·linarith only[B,B8,E,F,V,Xh,b0,bad62,c0,c1,c3,f4,h1,j,j2,p,plush1,plusprev,q9,r]
         ·linarith only[B,B8,E,F,V,Xh,a5,b0,bad62,c0,c1,c3,c7,f4,h1,j2,p,plush1,plusprev,q9,r,score62]
      ·rcases n with n|n
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B,E,F,G,I,J,M,S,Xh,bad62,c2,d5,e4,f4,h1,j,n,p,plusprev,r]
        ·linarith only[E,F,G,J,M,S,Xh,a2,a3,b0,bad62,c2,d5,e4,f4,h1,l0,n,p,plusprev,q,r]
        ·linarith only[E,F,G,J,M,S,Xh,a2,a3,a5,b0,bad62,c2,c7,d5,e4,f4,h1,l0,n,p,plusprev,q,r]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[F,I,M,V,Xh,a2,b5,bad62,c2,c3,d3,f4,j,n,p,plusprev,q,r,t]
        ·linarith only[F,G,I,M,N,V,Xh,a2,bad62,c1,c2,c3,f4,h1,n,p,plusprev,q,r,t]
        ·linarith only[F,I,L,M,V,Xh,a2,a5,b0,bad62,c1,c2,c3,c7,f4,h1,n,p,plusprev,q,r,t]
     ·rcases n with n|n
      ·rcases Xh with Xh|Xh|Xh
       ·linarith only[B,E,F,G,I,J,M,S,Xh,bad62,c2,d5,e4,f4,h1,j,n,p,plusprev,r]
       ·linarith only[B,E,J,M,S,Xh,b0,b9,bad62,c1,c2,d5,e4,f4,h1,n,p,plusprev,q,score61]
       ·linarith only[B,E,F,J,M,S,Xh,a2,a5,b0,bad62,c1,c2,c7,d5,e4,f4,h1,n,old62,p,plusprev,r]
      ·linarith only[c1,j3,l0,n]
    ·rcases n with n|n
     ·rcases Xh with Xh|Xh|Xh
      ·linarith only[B,C,E,I,J,M,S,Xh,b9,bad62,d5,e4,f4,h1,j,n,p,plusprev]
      ·linarith only[B,C,E,I,J,S,Xh,b0,b9,bad62,c0,c1,d5,e4,h1,n,p,plusprev]
      ·linarith only[B,C,E,F,I,J,S,Xh,a5,b0,b9,bad62,c0,c1,c7,d5,e4,h1,n,p,plusprev]
     ·rcases B8 with B8|B8
      ·rcases j5 with j5|j5
       ·linarith only[B8,a3,f4,j5]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B,I,M,V,Xh,a2,b9,bad62,f4,g7,h1,j,j5,p,plusprev,t]
        ·linarith only[B,I,M,V,Xh,a2,b0,b9,bad62,f4,g7,h1,j5,p,plusprev,t]
        ·linarith only[B,F,I,L,V,Xh,a2,a5,b9,bad62,c0,c1,c7,h1,j5,p,plusaug29,plusprev,s2,t]
      ·rcases u8 with u8|u8
       ·rcases c3 with c3|c3
        ·rcases r1 with r1|r1
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[E,M,Q,Xh,b9,bad62,c4,d5,e4,f4,h1,h9,j,j3,p,plush1,plusprev,r1,t]
          ·linarith only[E,M,Q,Xh,a2,b0,b9,bad62,c4,d5,e4,f4,g7,h1,h9,j3,p,plush1,plusprev,r1,t]
          ·linarith only[B,C,E,Q,V,Xh,b0,b9,bad62,c0,c1,c4,d5,e4,h1,h9,j3,n,p,plusprev,r1,s2,u8]
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,B8,C,I,V,Xh,a5,bad62,c1,c3,c6,e4,j,n,plusprev,r1,t]
          ·rcases h7 with h7|h7
           ·rcases q9 with q9|q9
            ·rcases W with W|W
             ·linarith only[B,B8,I,M,V,W,Xh,a5,a6,bad62,c1,c3,c6,d5,e4,h7,j,n,plusprev,q9,r1]
             ·linarith only[B,B8,C,E,I,V,W,Xh,a5,bad62,c0,c1,c3,c6,e4,j,j2,n,plusprev,q9,r1,x]
            ·linarith only[B,B8,V,Xh,a5,b0,b9,bad62,c0,c1,c3,c6,d3,g7,j,n,plusprev,q9,r1,t]
           ·linarith only[B,C,I,V,Xh,a2,b0,b9,bad62,c0,c1,e4,h1,h7,n,p,plusprev]
          ·linarith only[B,E,I,L,V,Xh,a5,b0,b9,bad62,c0,c1,c4,c7,n,p,plusaug29,plusprev,t,u8]
        ·rcases n5 with n5|n5
         ·rcases h7 with h7|h7
          ·rcases b6 with b6|b6
           ·linarith only[B,B8,I,a6,b5,b6,bad62,c0,c1,c2,c3,c4,g8,h7,n,n5,p,plusaug26,plush1,plush2,plusprev,score61]
           ·rcases Xh with Xh|Xh|Xh
            ·rcases h4 with h4|h4
             ·rcases q9 with q9|q9
              ·rcases plusaug30 with plusaug30|plusaug30
               ·rcases plusaug24 with plusaug24|plusaug24
                ·linarith only[B,I,M,Xh,b9,bad62,c2,c3,c4,d3,f4,g8,h4,h7,n,n5,plusaug24,plusaug30,plush2,q9,score61]
                ·linarith only[B,I,M,Xh,b5,b6,b9,bad62,c2,c3,c4,f4,g8,j,n,n5,plusaug24,plush2,plusprev,q,t]
               ·linarith only[B,C,I,M,Xh,b5,b6,b9,bad62,c2,c3,c4,e4,f4,g8,n,p,plusaug29,plusaug30,plush2,q,t]
              ·linarith only[B,M,V,Xh,b9,bad62,c2,c3,c4,d3,f4,g8,h1,n,p,plush2,plusprev,q,q9,t]
             ·linarith only[B8,I,M,Xh,b5,b9,bad62,c4,d3,f4,h4,j,n,plush1,plusprev,t]
            ·rcases h4 with h4|h4
             ·rcases q9 with q9|q9
              ·rcases plusaug30 with plusaug30|plusaug30
               ·rcases P with P|P
                ·rcases d7 with d7|d7
                 ·linarith only[B,I,P,b5,bad62,c2,c3,c4,d7,g8,h4,h7,j,n,n5,plush2,plusprev,q,q9,score61]
                 ·linarith only[B,C,I,V,Xh,b9,bad62,c0,c1,d3,d7,e4,n,plusaug30,plusprev,q9,t]
                ·linarith only[B,I,M,P,Xh,b0,b6,b9,bad62,c2,c3,c4,f4,g8,n,n5,p,plusaug30,plush2,q9,score61]
               ·rcases m2 with m2|m2
                ·linarith only[B,C,I,V,Xh,b6,b9,bad62,c0,c1,e4,m2,n,p,plusaug29,plusaug30,t]
                ·rcases j9 with j9|j9
                 ·rcases d7 with d7|d7
                  ·linarith only[M,N,bad62,c2,c3,c4,d7,f4,g8,h7,j9,m2,n,n5,p,plusaug26,plusaug29,plush2,q,q9,score61]
                  ·linarith only[B,C,I,V,Xh,b0,b9,bad62,c0,c1,d7,e4,n,p,plusaug29,plusaug30,t]
                 ·linarith only[B,I,M,V,a6,b6,bad62,f4,j9,m2,n,p,plusaug30,plusprev,q9,t]
              ·rcases plusaug24 with plusaug24|plusaug24
               ·linarith only[B,V,Xh,b0,b9,bad62,c0,c1,d3,g7,h1,n,plusaug24,plusprev,q9,t]
               ·rcases P with P|P
                ·linarith only[B,M,P,V,Xh,b9,bad62,f4,h1,j,n,plusaug24,plusprev,q9,t]
                ·linarith only[B,P,V,Xh,a6,b0,b6,b9,bad62,c0,c1,n,p,plusaug29,q9,t]
             ·linarith only[B8,I,M,V,Xh,a6,b5,b6,b9,bad62,c4,d3,f4,h4,n,plush1,plusprev,t]
            ·linarith only[B,I,L,V,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,n,p,plusaug29,plusprev,t,u8]
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,I,M,V,Xh,a2,b9,bad62,f4,g7,h1,h7,j,n,p,plusprev]
           ·linarith only[B,C,I,V,Xh,a2,b0,b9,bad62,c0,c1,e4,h1,h7,n,p,plusprev]
           ·linarith only[B,I,L,V,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,h7,n,p,plusaug29,plusprev,u8]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,I,M,Xh,a2,b9,bad62,d3,f4,g7,h1,n5,plusaug24,plusprev,t]
           ·linarith only[B,I,M,Xh,a2,b9,bad62,f4,g7,h1,n5,plusaug24,plusaug29,plusprev,t]
           ·linarith only[B,I,L,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,n,n5,plusaug24,plusaug29,plusprev,t,u8]
          ·rcases P with P|P
           ·rcases Xh with Xh|Xh|Xh
            ·linarith only[B,I,M,P,Xh,a2,b9,bad62,f4,h1,j,n5,plusaug24,plusprev,t]
            ·linarith only[B,I,M,P,Xh,a2,b9,bad62,f4,h1,j,n5,plusaug24,plusprev,t]
            ·linarith only[B,I,L,P,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,n,n5,p,plusprev,t,u8]
           ·rcases Xh with Xh|Xh|Xh
            ·linarith only[B,C,I,M,P,Xh,a2,b9,bad62,e4,f4,n5,p,plusaug14,plusaug29,t]
            ·rcases w8 with w8|w8
             ·linarith only[B,F,I,Xh,b5,bad62,c0,c1,c3,g7,h,n,plusaug14,plusaug26,plusaug29,q,r,score61,t,w8]
             ·rcases b6 with b6|b6
              ·linarith only[B,I,M,P,Xh,a2,b6,b9,bad62,c2,c4,f4,g7,g8,p,plusaug29,plush2,t,w8]
              ·linarith only[B,I,P,Xh,b0,b6,b9,bad62,g7,n5,p,plusaug29,t]
            ·linarith only[B,I,L,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,n,n5,p,plusaug29,plusprev,t,u8]
       ·rcases c3 with c3|c3
        ·rcases r1 with r1|r1
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[E,M,Q,Xh,b9,bad62,c4,d5,e4,f4,h1,h9,j,j3,p,plush1,plusprev,r1,t]
          ·linarith only[E,M,Q,Xh,a2,b0,b9,bad62,c4,d5,e4,f4,g7,h1,h9,j3,p,plush1,plusprev,r1,t]
          ·linarith only[E,F,M,Q,Xh,a2,b0,b9,bad62,c7,d5,e4,f4,g7,h1,h9,j3,p,plush1,plusprev,r1,t]
         ·rcases q9 with q9|q9
          ·rcases b6 with b6|b6
           ·linarith only[B,B8,I,V,a5,a6,b5,b6,bad62,c1,c3,c6,j2,n,p,plusaug26,plusprev,q9,r1]
           ·rcases P with P|P
            ·linarith only[B,B8,E,I,M,P,V,a5,b5,b9,bad62,c1,c3,c6,j,j2,n,plusprev,q9,r1]
            ·rcases j9 with j9|j9
             ·rcases Xh with Xh|Xh|Xh
              ·linarith only[B,B8,C,I,P,V,Xh,a5,b6,bad62,c1,c3,c6,e4,n,p,plusaug29,r1,t]
              ·linarith only[B,B8,C,I,P,V,Xh,a5,b0,bad62,c0,c1,c3,c6,e4,j9,n,p,plusaug29,r1,t]
              ·linarith only[B,B8,F,I,L,P,V,Xh,a5,bad62,c0,c1,c3,c6,c7,j9,n,p,plusaug29,q9,r1,t]
             ·linarith only[B,E,I,M,P,V,a6,b5,b6,bad62,c3,f4,j9,p,plusprev,q9,t]
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,B8,V,Xh,a5,b0,bad62,c1,c3,c6,d3,j,n,plusprev,q9,r1,t]
           ·linarith only[B,B8,F,V,Xh,a5,b0,b9,bad62,c0,c1,c3,c6,j,j2,n,plusprev,q9,r1,score62,t,u8]
           ·linarith only[B,B8,E,F,L,V,Xh,a5,b0,bad62,c0,c1,c3,c6,c7,j,n,plusprev,q9,r1]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases P with P|P
          ·rcases n5 with n5|n5
           ·rcases h4 with h4|h4
            ·rcases h7 with h7|h7
             ·rcases q9 with q9|q9
              ·linarith only[B,I,L,P,b5,bad62,c2,c3,c4,g8,h4,h7,n,n5,plusaug30,plush2,plusprev,q9,score61,score62,u8]
              ·rcases Xh with Xh|Xh|Xh
               ·linarith only[B,M,V,Xh,b9,bad62,c2,c3,c4,d3,f4,g8,h1,n,p,plush2,plusprev,q,q9,t]
               ·rcases plusaug24 with plusaug24|plusaug24
                ·linarith only[B,F,M,Xh,a2,b9,bad62,c3,d3,f4,g7,h1,n,plusaug24,plusaug30,q9,score62,t,u8]
                ·linarith only[B,M,P,V,Xh,b9,bad62,f4,h1,j,n,plusaug24,plusprev,q9,t]
               ·linarith only[B,B8,I,L,V,Xh,a5,b9,bad62,c0,c1,c3,c7,d3,h1,n,p,plusaug30,plush1,q9,t]
             ·linarith only[B,P,V,b0,b9,bad62,c0,c1,g7,h1,h4,h7,j,n,p,plusprev]
            ·rcases Xh with Xh|Xh|Xh
             ·linarith only[B8,I,M,Xh,b5,b9,bad62,c4,d3,f4,h4,j,n,plush1,plusprev,t]
             ·linarith only[B8,I,M,Xh,b5,b9,bad62,c4,d3,f4,h4,j,n,plush1,plusprev,t]
             ·linarith only[B8,F,I,M,Xh,a5,b5,b9,bad62,c7,d3,f4,h4,j,n,plush1,plusprev,t]
           ·rcases b6 with b6|b6
            ·linarith only[P,a2,b5,b6,p]
            ·rcases Xh with Xh|Xh|Xh
             ·linarith only[B,F,I,L,M,Xh,b6,b9,bad62,c3,d3,f4,g7,h1,n,n5,plusaug30,t,u8]
             ·linarith only[B,F,L,M,Xh,b6,b9,bad62,c3,d3,f4,h1,n,n5,plusaug30,plusprev,t,u8]
             ·linarith only[B,F,I,L,Xh,a5,b6,b9,bad62,c0,c1,c3,c7,h1,n,n5,p,plusaug30,plusprev,t]
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,C,I,M,P,Xh,a2,b9,bad62,c2,c3,c4,e4,f4,g8,n,p,plusaug14,plusaug30,plush2,score61,t]
           ·linarith only[B,B8,I,P,Xh,b0,b9,bad62,c0,c1,c2,c3,c4,g7,g8,n,p,plusaug30,plush1,plush2,score61,t]
           ·linarith only[B,B8,I,L,P,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,n,p,plusaug30,plush1,t]
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,B8,C,I,Xh,b5,b9,bad62,c2,c3,c4,e4,g8,n,p,plusaug14,plusaug29,plusaug30,plush1,plush2,score61,t]
          ·rcases q9 with q9|q9
           ·rcases b6 with b6|b6
            ·rcases w8 with w8|w8
             ·linarith only[B,F,I,Xh,b5,bad62,c0,c1,c3,g7,h,n,plusaug14,plusaug26,plusaug29,q,r,score61,t,w8]
             ·linarith only[B,I,M,Xh,a2,b6,b9,bad62,c2,c4,f4,g7,g8,p,plusaug29,plusaug30,plush2,t,w8]
            ·linarith only[B,F,I,L,M,Xh,b6,b9,bad62,c3,f4,g7,n,plusaug29,plusaug30,q9,score62,t,u8]
           ·linarith only[B,B8,Xh,a6,b0,b9,bad62,c0,c1,c4,g7,n,p,plusaug29,plusaug30,plush1,q9,t]
          ·linarith only[B,B8,I,L,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,n,p,plusaug29,plusaug30,plush1,t]
   ·rcases f4 with f4|f4
    ·rcases l0 with l0|l0
     ·rcases c3 with c3|c3
      ·rcases B8 with B8|B8
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B,F,I,M,V,Xh,a2,bad62,c2,c3,d5,e4,f4,h1,j,p,plusprev,q,r,t]
        ·linarith only[B,B8,F,I,M,V,Xh,a2,a3,b0,bad62,c2,f4,g7,h1,p,plusprev,q,r,s2,t]
        ·linarith only[B,F,I,M,V,Xh,a2,a5,b0,bad62,c2,c3,c7,d5,e4,f4,h1,old62,p,plusprev,r,t]
       ·rcases q9 with q9|q9
        ·linarith only[B,B8,F,I,M,a6,b5,bad62,c1,c3,d5,e4,f4,j,j3,p,plush1,plusprev,q9,r,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,B8,E,F,M,V,Xh,bad62,c1,c3,d5,e4,f4,h1,j,p,plush1,plusprev,q9,r]
         ·linarith only[B,B8,E,F,V,Xh,b0,bad62,c0,c1,c3,f4,h1,j,j2,p,plush1,plusprev,q9,r]
         ·linarith only[B,B8,E,F,G,Xh,a5,b0,bad62,c0,c1,c2,c3,c7,d5,e5,g7,h1,j,p,plush1,plusprev,q9,r]
      ·rcases n with n|n
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B,E,F,G,I,J,M,S,Xh,bad62,c2,d5,e4,f4,h1,j,n,p,plusprev,r]
        ·linarith only[E,F,G,J,M,S,Xh,a2,a3,b0,bad62,c2,d5,e4,f4,h1,l0,n,p,plusprev,q,r]
        ·linarith only[B,E,F,G,I,M,S,Xh,a5,b0,bad62,c2,c7,d5,e4,f4,j,n,old62,p,plusprev,r]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[F,I,M,V,Xh,a2,b5,bad62,c2,c3,d3,f4,j,n,p,plusprev,q,r,t]
        ·linarith only[F,G,I,M,N,V,Xh,a2,bad62,c1,c2,c3,f4,h1,n,p,plusprev,q,r,t]
        ·rcases d4 with d4|d4
         ·linarith only[B,F,I,L,V,Xh,a2,a5,bad62,c0,c3,c7,d4,h1,n,p,plusaug29,plusprev,r,t]
         ·linarith only[B,F,I,L,V,Xh,a2,a5,bad62,c0,c1,c3,c7,d4,h1,n,p,plusaug29,plusprev,r,t]
     ·rcases n with n|n
      ·rcases Xh with Xh|Xh|Xh
       ·linarith only[B,E,F,G,I,J,M,S,Xh,bad62,c2,d5,e4,f4,h1,j,n,p,plusprev,r]
       ·linarith only[B,E,J,M,S,Xh,b0,b9,bad62,c1,c2,d5,e4,f4,h1,n,p,plusprev,q,score61]
       ·linarith only[B,E,F,G,I,M,S,Xh,a5,b0,bad62,c2,c7,d5,e4,f4,j,n,old62,p,plusprev,r]
      ·linarith only[c1,j3,l0,n]
    ·rcases n with n|n
     ·rcases Xh with Xh|Xh|Xh
      ·linarith only[B,C,E,I,J,M,S,Xh,b9,bad62,d5,e4,f4,h1,j,n,p,plusprev]
      ·linarith only[B,C,E,I,J,S,Xh,b0,b9,bad62,c0,c1,d5,e4,h1,n,p,plusprev]
      ·linarith only[B,C,E,F,I,J,S,Xh,a5,b0,bad62,c2,c7,d5,e4,h1,n,old62,p,plusprev,r]
     ·rcases B8 with B8|B8
      ·rcases j5 with j5|j5
       ·linarith only[B8,a3,f4,j5]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B,I,M,V,Xh,a2,b9,bad62,f4,g7,h1,j,j5,p,plusprev,t]
        ·linarith only[B,I,M,V,Xh,a2,b0,b9,bad62,f4,g7,h1,j5,p,plusprev,t]
        ·linarith only[B,F,I,L,V,Xh,a2,a5,a6,b0,bad62,c7,h1,j2,j5,p,plusprev,r,t]
      ·rcases u8 with u8|u8
       ·rcases c3 with c3|c3
        ·rcases r1 with r1|r1
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[E,M,Q,Xh,b9,bad62,c4,d5,e4,f4,h1,h9,j,j3,p,plush1,plusprev,r1,t]
          ·linarith only[E,M,Q,Xh,a2,b0,b9,bad62,c4,d5,e4,f4,g7,h1,h9,j3,p,plush1,plusprev,r1,t]
          ·linarith only[B,C,E,Q,V,Xh,b0,b9,bad62,c0,c1,c4,d5,e4,h1,h9,j3,n,p,plusprev,r1,s2,u8]
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,B8,C,I,V,Xh,a5,bad62,c1,c3,c6,e4,j,n,plusprev,r1,t]
          ·rcases h7 with h7|h7
           ·rcases q9 with q9|q9
            ·rcases W with W|W
             ·linarith only[B,B8,I,M,V,W,Xh,a5,a6,bad62,c1,c3,c6,d5,e4,h7,j,n,plusprev,q9,r1]
             ·linarith only[B,B8,C,E,I,V,W,Xh,a5,bad62,c0,c1,c3,c6,e4,j,j2,n,plusprev,q9,r1,x]
            ·linarith only[B,B8,V,Xh,a5,b0,b9,bad62,c0,c1,c3,c6,d3,g7,j,n,plusprev,q9,r1,t]
           ·linarith only[B,C,I,V,Xh,a2,b0,b9,bad62,c0,c1,e4,h1,h7,n,p,plusprev]
          ·linarith only[B,C,I,L,V,Xh,a5,b0,bad62,c0,c1,c3,c4,c7,e4,j,n,p,plusprev,r,t,u8]
        ·rcases n5 with n5|n5
         ·rcases h7 with h7|h7
          ·rcases b6 with b6|b6
           ·linarith only[B,B8,I,a6,b5,b6,bad62,c0,c1,c2,c3,c4,g8,h7,n,n5,p,plusaug26,plush1,plush2,plusprev,score61]
           ·rcases Xh with Xh|Xh|Xh
            ·rcases h4 with h4|h4
             ·rcases q9 with q9|q9
              ·rcases plusaug30 with plusaug30|plusaug30
               ·rcases plusaug24 with plusaug24|plusaug24
                ·linarith only[B,I,M,Xh,b9,bad62,c2,c3,c4,d3,f4,g8,h4,h7,n,n5,plusaug24,plusaug30,plush2,q9,score61]
                ·linarith only[B,I,M,Xh,b5,b6,b9,bad62,c2,c3,c4,f4,g8,j,n,n5,plusaug24,plush2,plusprev,q,t]
               ·linarith only[B,C,I,M,Xh,b5,b6,b9,bad62,c2,c3,c4,e4,f4,g8,n,p,plusaug29,plusaug30,plush2,q,t]
              ·linarith only[B,M,V,Xh,b9,bad62,c2,c3,c4,d3,f4,g8,h1,n,p,plush2,plusprev,q,q9,t]
             ·linarith only[B8,I,M,Xh,b5,b9,bad62,c4,d3,f4,h4,j,n,plush1,plusprev,t]
            ·rcases h4 with h4|h4
             ·rcases q9 with q9|q9
              ·rcases plusaug30 with plusaug30|plusaug30
               ·rcases P with P|P
                ·rcases d7 with d7|d7
                 ·linarith only[B,I,P,b5,bad62,c2,c3,c4,d7,g8,h4,h7,j,n,n5,plush2,plusprev,q,q9,score61]
                 ·linarith only[B,C,I,V,Xh,b9,bad62,c0,c1,d3,d7,e4,n,plusaug30,plusprev,q9,t]
                ·linarith only[B,I,M,P,Xh,b0,b6,b9,bad62,c2,c3,c4,f4,g8,n,n5,p,plusaug30,plush2,q9,score61]
               ·rcases m2 with m2|m2
                ·linarith only[B,C,I,V,Xh,b6,b9,bad62,c0,c1,e4,m2,n,p,plusaug29,plusaug30,t]
                ·rcases j9 with j9|j9
                 ·rcases d7 with d7|d7
                  ·linarith only[M,N,bad62,c2,c3,c4,d7,f4,g8,h7,j9,m2,n,n5,p,plusaug26,plusaug29,plush2,q,q9,score61]
                  ·linarith only[B,C,I,V,Xh,b0,b9,bad62,c0,c1,d7,e4,n,p,plusaug29,plusaug30,t]
                 ·linarith only[B,I,M,V,a6,b6,bad62,f4,j9,m2,n,p,plusaug30,plusprev,q9,t]
              ·rcases plusaug24 with plusaug24|plusaug24
               ·linarith only[B,V,Xh,b0,b9,bad62,c0,c1,d3,g7,h1,n,plusaug24,plusprev,q9,t]
               ·rcases P with P|P
                ·linarith only[B,M,P,V,Xh,b9,bad62,f4,h1,j,n,plusaug24,plusprev,q9,t]
                ·linarith only[B,P,V,Xh,a6,b0,b6,b9,bad62,c0,c1,n,p,plusaug29,q9,t]
             ·linarith only[B8,I,M,V,Xh,a6,b5,b6,b9,bad62,c4,d3,f4,h4,n,plush1,plusprev,t]
            ·linarith only[B,I,L,V,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,n,p,plusaug29,plusprev,r,t,u8]
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,I,M,V,Xh,a2,b9,bad62,f4,g7,h1,h7,j,n,p,plusprev]
           ·linarith only[B,C,I,V,Xh,a2,b0,b9,bad62,c0,c1,e4,h1,h7,n,p,plusprev]
           ·linarith only[B,I,L,V,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,h7,n,p,plusaug29,plusprev,r,u8]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,I,M,Xh,a2,b9,bad62,d3,f4,g7,h1,n5,plusaug24,plusprev,t]
           ·linarith only[B,I,M,Xh,a2,b9,bad62,f4,g7,h1,n5,plusaug24,plusaug29,plusprev,t]
           ·linarith only[B,I,L,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,n,n5,plusaug24,plusaug29,plusprev,r,t,u8]
          ·rcases P with P|P
           ·rcases Xh with Xh|Xh|Xh
            ·linarith only[B,I,M,P,Xh,a2,b9,bad62,f4,h1,j,n5,plusaug24,plusprev,t]
            ·linarith only[B,I,M,P,Xh,a2,b9,bad62,f4,h1,j,n5,plusaug24,plusprev,t]
            ·linarith only[B,I,L,P,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,n,n5,p,plusprev,r,t,u8]
           ·rcases Xh with Xh|Xh|Xh
            ·linarith only[B,C,I,M,P,Xh,a2,b9,bad62,e4,f4,n5,p,plusaug14,plusaug29,t]
            ·rcases w8 with w8|w8
             ·linarith only[B,F,I,Xh,b5,bad62,c0,c1,c3,g7,h,n,plusaug14,plusaug26,plusaug29,q,r,score61,t,w8]
             ·rcases b6 with b6|b6
              ·linarith only[B,I,M,P,Xh,a2,b6,b9,bad62,c2,c4,f4,g7,g8,p,plusaug29,plush2,t,w8]
              ·linarith only[B,I,P,Xh,b0,b6,b9,bad62,g7,n5,p,plusaug29,t]
            ·linarith only[B,I,L,Xh,a5,b0,b9,bad62,c0,c1,c3,c4,c7,n,n5,p,plusaug29,plusprev,r,t,u8]
       ·rcases r1 with r1|r1
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[E,M,Q,Xh,b9,bad62,c4,d5,e4,f4,h1,h9,j,j3,p,plush1,plusprev,r1,t]
         ·linarith only[E,M,Q,Xh,a2,b0,b9,bad62,c4,d5,e4,f4,g7,h1,h9,j3,p,plush1,plusprev,r1,t]
         ·linarith only[E,M,Q,Xh,a2,b0,bad62,c2,c4,c7,d5,e4,e5,f4,g7,h1,h9,j3,n,p,plush1,plusprev,r,r1,t]
        ·rcases w8 with w8|w8
         ·rcases j9 with j9|j9
          ·linarith only[B,C,F,b5,c0,c1,e4,h,j9,n,plusaug14,plusaug26,r,t,w8]
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,B8,C,I,Xh,bad62,c4,e4,j,j9,n,plush1,plusprev,t]
           ·linarith only[B,B8,I,Xh,a6,b0,bad62,c0,c1,c4,d5,e5,g7,j9,n,p,plush1,plusprev,score61,t,w8]
           ·linarith only[B,B8,F,I,L,Xh,a2,a5,b0,bad62,c0,c1,c2,c7,j9,n,old62,p,plush1,plusprev,r,t,w8]
         ·rcases q9 with q9|q9
          ·rcases h7 with h7|h7
           ·rcases c3 with c3|c3
            ·rcases j9 with j9|j9
             ·linarith only[B8,F,a5,c1,c3,c6,c7,j9,n,r,r1,u8]
             ·linarith only[B,B8,I,M,a5,a6,b5,bad62,c3,c4,c6,d5,e4,f4,j,j9,p,plush1,plusprev,q9,r1,t]
            ·rcases h4 with h4|h4
             ·rcases n5 with n5|n5
              ·rcases P with P|P
               ·linarith only[B,I,L,P,b5,bad62,c2,c3,c4,g5,g8,h4,h7,n,n5,plush2,plusprev,q9,score61,score62,u8]
               ·rcases m2 with m2|m2
                ·rcases Xh with Xh|Xh|Xh
                 ·linarith only[C,I,L,M,P,Xh,b9,bad62,c2,c3,c4,e4,f4,g8,m2,n,n5,p,plusaug29,plush2,t,u8,w8]
                 ·linarith only[B,I,L,M,P,Xh,b9,bad62,c2,c3,c4,f4,g8,m2,n,n5,p,plusaug29,plush2,t,u8,w8]
                 ·linarith only[B,F,I,L,M,P,V,Xh,a5,b9,bad62,c2,c3,c7,f4,m2,n,p,plusaug29,r,t,w8]
                ·linarith only[I,L,M,N,a6,bad62,c2,c3,c4,f4,g8,h7,m2,n,n5,plusaug26,plusaug29,plush2,q9,score61,score62,u8]
              ·rcases P with P|P
               ·linarith only[B,I,P,a2,b5,b9,bad62,g7,h4,j,n5,plusprev,q9,t]
               ·rcases b6 with b6|b6
                ·rcases Xh with Xh|Xh|Xh
                 ·linarith only[B,C,I,M,P,Xh,a2,b6,b9,bad62,c2,c4,e4,f4,g8,p,plusaug29,plush2,t,w8]
                 ·linarith only[B,I,M,P,Xh,a2,b6,b9,bad62,c2,c4,f4,g7,g8,p,plusaug29,plush2,t,w8]
                 ·linarith only[B,I,L,M,P,Xh,a2,a5,b9,bad62,c2,c3,c7,f4,n,n5,p,plusaug29,q9,t,w8]
                ·rcases Xh with Xh|Xh|Xh
                 ·linarith only[B,C,F,I,L,M,P,Xh,b0,b6,b9,bad62,c3,e4,f4,n,n5,plusaug29,t,u8]
                 ·linarith only[B,F,I,L,M,P,Xh,b6,b9,bad62,c3,f4,g7,n,n5,plusaug29,q9,t,u8]
                 ·linarith only[B,F,I,L,P,Xh,a5,b6,bad62,c2,c3,c7,n,n5,p,plusaug29,q9,r,t,w8]
             ·linarith only[B8,I,M,N,a2,a6,b5,b9,bad62,c4,f4,h4,n,p,plush1,plusprev,q9,t]
           ·linarith only[B,I,M,V,a2,b5,b9,bad62,f4,g7,h7,n,p,plusaug29,plusprev,q9]
          ·rcases Xh with Xh|Xh|Xh
           ·linarith only[B,M,V,Xh,b9,bad62,f4,h1,j,n,p,plusprev,q9,t]
           ·rcases n5 with n5|n5
            ·rcases j9 with j9|j9
             ·rcases c3 with c3|c3
              ·linarith only[B8,F,a5,c1,c3,c6,c7,j9,n,r,r1,u8]
              ·rcases plusaug24 with plusaug24|plusaug24
               ·linarith only[B,F,M,V,Xh,a6,b9,bad62,c3,f4,h1,n,plusaug24,plusaug29,plusprev,q9,score62,t,u8]
               ·rcases P with P|P
                ·linarith only[B,M,P,V,Xh,b9,bad62,f4,h1,j,n,plusaug24,plusprev,q9,t]
                ·linarith only[B,B8,P,Xh,a6,b0,b9,bad62,c0,c1,c4,n,n5,p,plusaug29,plush1,q9,t]
             ·linarith only[B,B8,Xh,a6,b0,bad62,c0,c1,c4,h1,j,j9,n,n5,plush1,plusprev,q9,t]
            ·linarith only[B,Xh,b0,b9,bad62,c0,c1,g7,h1,j,n5,p,plusprev,q9,t]
           ·linarith only[B,B8,F,I,L,V,Xh,a5,b0,bad62,c0,c1,c2,c7,j,n,p,plush1,plusprev,q9,r,t,w8]
  ·rcases c7 with c7|c7
   ·rcases n with n|n
    ·rcases Xh with Xh|Xh|Xh
     ·rcases f4 with f4|f4
      ·linarith only[B,E,F,G,I,J,M,S,Xh,bad62,c2,d5,e4,f4,h1,j,n,p,plusprev,r]
      ·linarith only[B,E,F,G,I,J,M,S,Xh,bad62,c1,c2,d5,e4,f4,h1,j,n,p,plusprev,r]
     ·linarith only[B,C,E,J,S,Xh,b0,b9,bad62,c1,c2,d5,e4,h1,n,p,plusprev,q,score61]
     ·linarith only[B,C,E,F,J,S,Xh,a5,b0,bad62,c1,c2,c7,d5,e4,h1,n,old62,p,plusprev,q,r]
    ·rcases r1 with r1|r1
     ·rcases f4 with f4|f4
      ·rcases Xh with Xh|Xh|Xh
       ·linarith only[B,F,I,M,V,Xh,a2,bad62,c2,d5,e4,f4,j,n,p,plusprev,q,r,score61,t]
       ·linarith only[E,F,G,M,Q,Xh,a2,b0,bad62,c2,d5,e4,f4,h1,h9,j3,n,p,plush1,plusprev,q,r,r1,t]
       ·linarith only[E,F,M,V,Xh,a2,b0,bad62,c2,c7,d5,e4,f4,h1,h9,j3,n,old62,p,plusprev,q,r,r1,t]
      ·rcases Xh with Xh|Xh|Xh
       ·linarith only[M,Q,Xh,bad62,c1,d5,e4,f4,h1,h9,j,j3,n,p,plush1,plusprev,r,r1,t]
       ·linarith only[E,M,Q,Xh,a2,b0,bad62,c1,c4,d5,e4,f4,g7,h1,h9,j3,n,p,plush1,plusprev,r,r1,t]
       ·linarith only[E,F,M,Q,Xh,a2,b0,bad62,c1,c7,d5,e4,f4,g7,h1,h9,j3,n,p,plush1,plusprev,r,r1,t]
     ·rcases q9 with q9|q9
      ·rcases B8 with B8|B8
       ·rcases f4 with f4|f4
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,F,I,M,V,Xh,a2,bad62,c2,d5,e4,f4,j,n,p,plusprev,q9,r,score61,t]
         ·linarith only[B,B8,F,I,M,V,Xh,a2,a3,a6,bad62,c2,f4,g7,p,plusprev,q9,r,s2,score61,t]
         ·linarith only[B,B8,F,I,L,M,V,Xh,a2,a3,a5,bad62,c2,c7,f4,old62,p,plusaug26,plusprev,q9,r,s2,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,B8,F,I,M,V,Xh,a2,a3,bad62,c1,c2,f4,j,p,plusprev,q9,r,s2,score61,t]
         ·linarith only[B,B8,F,I,M,V,Xh,a2,a3,a6,bad62,c1,f4,g7,p,plusprev,q9,r,t]
         ·linarith only[B,B8,F,I,L,M,V,Xh,a2,a3,a5,bad62,c1,c7,f4,p,plusaug26,plusprev,q9,r,s2,t]
       ·rcases n5 with n5|n5
        ·linarith only[B,B8,I,M,a6,b5,bad62,c1,c4,j,j3,n,n5,p,plush1,plusprev,q9,r,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,B8,F,I,M,Xh,a2,a5,b5,bad62,c1,c2,c6,j,j3,n,n5,p,plusprev,q,r,r1,t]
         ·linarith only[B,B8,F,I,M,Xh,a2,bad62,c1,g7,j3,n,n5,p,plusaug29,plusprev,q9,r,t]
         ·linarith only[B,B8,F,I,L,M,Xh,a2,a5,bad62,c1,c6,c7,g7,n,n5,p,plusaug29,plusprev,q9,r,r1,t]
      ·rcases Xh with Xh|Xh|Xh
       ·rcases f4 with f4|f4
        ·linarith only[B,F,M,V,Xh,a2,bad62,d3,f4,h1,n,p,plusprev,q9,r,t]
        ·linarith only[B,F,M,V,Xh,a2,bad62,c1,d3,f4,h1,n,p,plusprev,q9,r,t]
       ·linarith only[B,C,F,V,Xh,a2,b0,bad62,c1,e4,g7,h1,n,p,plusprev,q9,r,t]
       ·linarith only[B,E,F,L,V,Xh,a2,a3,a5,b0,bad62,c1,c6,c7,h1,n,p,plusprev,q9,r,r1,t]
   ·rcases n with n|n
    ·rcases Xh with Xh|Xh|Xh
     ·rcases f4 with f4|f4
      ·linarith only[B,E,F,G,I,J,M,S,Xh,bad62,c2,d5,e4,f4,h1,j,n,p,plusprev,r]
      ·linarith only[B,E,F,G,I,J,M,S,Xh,bad62,c1,c2,d5,e4,f4,h1,j,n,p,plusprev,r]
     ·linarith only[B,C,E,J,S,Xh,b0,b9,bad62,c1,c2,d5,e4,h1,n,p,plusprev,q,score61]
     ·linarith only[B,C,E,F,I,J,S,Xh,a5,b0,bad62,c2,c7,d5,e4,h1,n,old62,p,plusprev,r]
    ·rcases r1 with r1|r1
     ·rcases f4 with f4|f4
      ·rcases Xh with Xh|Xh|Xh
       ·linarith only[B,F,I,M,V,Xh,a2,bad62,c2,d5,e4,f4,j,n,p,plusprev,q,r,score61,t]
       ·linarith only[E,F,G,M,Q,Xh,a2,b0,bad62,c2,d5,e4,f4,h1,h9,j3,n,p,plush1,plusprev,q,r,r1,t]
       ·rcases b6 with b6|b6
        ·linarith only[B,F,I,L,M,Xh,a2,a5,b5,b6,bad62,c2,c7,f4,n,old62,p,plusaug29,plusprev,r,t]
        ·linarith only[B,F,G,I,L,M,V,Xh,a5,b0,b6,bad62,c2,c7,f4,h1,j,n,plusprev,r,t]
      ·rcases Xh with Xh|Xh|Xh
       ·linarith only[M,Q,Xh,bad62,c1,d5,e4,f4,h1,h9,j,j3,n,p,plush1,plusprev,r,r1,t]
       ·linarith only[E,M,Q,Xh,a2,b0,bad62,c1,c4,d5,e4,f4,g7,h1,h9,j3,n,p,plush1,plusprev,r,r1,t]
       ·linarith only[E,M,Q,Xh,a2,b0,bad62,c2,c4,c7,d5,e4,e5,f4,g7,h1,h9,j3,n,p,plush1,plusprev,r,r1,t]
     ·rcases q9 with q9|q9
      ·rcases B8 with B8|B8
       ·rcases f4 with f4|f4
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,F,I,M,V,Xh,a2,bad62,c2,d5,e4,f4,j,n,p,plusprev,q9,r,score61,t]
         ·linarith only[B,B8,F,I,M,V,Xh,a2,a3,a6,bad62,c2,f4,g7,p,plusprev,q9,r,s2,score61,t]
         ·linarith only[B,F,I,L,M,Xh,a2,a5,bad62,c2,c7,f4,g7,n,old62,p,plusaug26,plusprev,q9,r,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,B8,F,I,M,V,Xh,a2,a3,bad62,c1,c2,f4,j,p,plusprev,q9,r,s2,score61,t]
         ·linarith only[B,B8,F,I,M,V,Xh,a2,a3,a6,bad62,c1,f4,g7,p,plusprev,q9,r,t]
         ·linarith only[B,B8,F,I,L,M,Xh,a2,a3,a5,bad62,c1,c2,c7,f4,old62,p,plusaug26,plusprev,q9,r,s2,t]
       ·rcases n5 with n5|n5
        ·linarith only[B,B8,I,M,a6,b5,bad62,c1,c4,j,j3,n,n5,p,plush1,plusprev,q9,r,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,B8,F,I,M,Xh,a2,a5,b5,bad62,c1,c2,c6,j,j3,n,n5,p,plusprev,q,r,r1,t]
         ·linarith only[B,B8,F,I,M,Xh,a2,bad62,c1,g7,j3,n,n5,p,plusaug29,plusprev,q9,r,t]
         ·linarith only[B,B8,F,I,L,M,Xh,a2,a5,bad62,c1,c6,c7,g7,n,n5,p,plusaug29,plusprev,q9,r,r1,t]
      ·rcases Xh with Xh|Xh|Xh
       ·rcases f4 with f4|f4
        ·linarith only[B,F,M,V,Xh,a2,bad62,d3,f4,h1,n,p,plusprev,q9,r,t]
        ·linarith only[B,F,M,V,Xh,a2,bad62,c1,d3,f4,h1,n,p,plusprev,q9,r,t]
       ·linarith only[B,C,F,V,Xh,a2,b0,bad62,c1,e4,g7,h1,n,p,plusprev,q9,r,t]
       ·rcases P with P|P
        ·linarith only[B,F,J,L,P,Xh,a5,bad62,c7,h1,j,n,plusprev,q9,r,t]
        ·linarith only[B,F,I,L,P,S,Xh,a2,a5,b0,bad62,c2,c7,n,old62,p,plusaug29,q9,r,t]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67bhaX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤3*k-5*s+3*a+6*d-1*o-4*(a%2)+15*i-3*b+5*yy-1*R+7*H+2*v+2*w:=by
 have old62:=row_i r pr
 simp only[grade] at old62
 have score61:=row_i61 r pr
 have score62:=row62i r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree67bhaX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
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
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - old62;omega
 ·simp only[grade61] at score61;linarith only[score61]
 ·clear * - score62;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - prev67;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
