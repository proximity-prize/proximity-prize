import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree71haXAlt {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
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
 (b2:0≤ -g∨0≤ -yy)
 (q:0≤ -l+2*s-o)
 (h1:0≤ -d+o-z+i)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (f6:0≤ 2*a+2*i+4*R+m)
 (A:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (a5:0≤ -a+o-2*R+T+2*g-uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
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
 (y4:0≤ 4-R+T∨0≤ -8+R-T)
 (c3:0≤ -rA∨0≤ -2+rA)
 (e3:0≤ -4-k-2*z∨0≤ k+2*z)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (r0:0≤ -4+l-2*a-o-2*g∨0≤ -l+2*a+o+2*g)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (x9:0≤ 4-5*R+T∨0≤ -8+5*R-T)
 (p2:0≤ -R+T+xr-rE∨0≤ -4+R-T-xr+rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (C3:0≤ -4*yy-R+T+4*g-uu-4*rA+rB-rE∨0≤ -4+4*yy+R-T-4*g+uu+4*rA-rB+rE)
 (D4:0≤ -16+yy-R+T-g+2*zz+rA∨0≤ 12-yy+R-T+g-2*zz-rA)
 (x7:0≤ 4-R+T+xr-rE∨0≤ -8+R-T-xr+rE)
 (old62:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (score61:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (score62:0≤ 12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug51:0≤ -rE∨0≤ rE-2)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (plusumn:0≤ -uu-4∨0≤ uu):
 0≤9*k-3*l-9*s+4*a+6*d-3*z+38*i-8*b+8*yy-3*R+9*H+4*v+6*w:=by
 by_contra! bad62
 rcases e3 with e3|e3
 ·linarith only[C,d0,e3,e4,plusaug26]
 ·rcases r with r|r
  ·rcases w8 with w8|w8
   ·rcases n with n|n
    ·rcases p2 with p2|p2
     ·rcases y with y|y
      ·rcases b2 with b2|b2
       ·rcases W with W|W
        ·linarith only[B,M,Q,W,a6,b2,bad62,d5,e3,e5,f6,g5,g7,h,p2,plusaug29,plusprev,q,r,w8,y]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases plusaug51 with plusaug51|plusaug51
          ·linarith only[B,C,W,b2,b5,bad62,d0,f6,g0,g5,h,j2,plusaug30,plusaug51,plusprev,r,score61,w8,x]
          ·linarith only[I,M,Q,W,a6,b2,b9,bad62,d3,d5,f6,g5,h,j2,p2,plusaug30,plusaug51,r,score61,score62,x,y]
         ·linarith only[B,C,I,J,M,Q,S,W,a6,b2,bad62,d5,e3,f6,g5,h,n,p2,plusaug29,plusaug30,r,x,y]
       ·linarith only[E,S,b2,n]
      ·linarith only[B,E,F,I,J,S,a6,b5,b9,bad62,d5,e3,e4,f6,h,n,plusaug29,plusprev,w8,y]
     ·rcases b2 with b2|b2
      ·rcases plusumn with plusumn|plusumn
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[B,I,L,Q,a3,a6,b2,b5,bad62,c0,d3,d5,e5,g0,g5,h,p2,plusaug30,plusumn,q,r]
        ·linarith only[B,I,L,Q,a3,a6,b2,b5,bad62,c0,d5,e5,g5,h,j2,p2,plusaug29,plusaug30,plusumn,r,score61]
       ·rcases y with y|y
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,I,Xh,a3,a5,b2,b5,c0,e3,h,p2,plusumn,q,w8,y]
         ·linarith only[B,I,S,Xh,a3,a5,c0,e3,n,p2,plusumn,q,w8]
         ·rcases P with P|P
          ·rcases W with W|W
           ·linarith only[B,L,P,W,a3,a5,b2,b5,c0,g5,h,p2,plusumn,w8,y]
           ·linarith only[B,P,W,a3,a5,b2,b5,bad62,c0,d0,e5,g0,g5,g7,h,p2,plusumn,q,r,w8,x,y]
          ·rcases W with W|W
           ·linarith only[B,I,W,a3,a5,b2,c0,e3,g5,h,p2,plusumn,w8,y]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug29,plusboost63]
            ·linarith only[B,I,P,Xh,a3,a5,b2,b5,b9,bad62,c0,e3,g7,j2,p,p2,plusboost63,plusumn,score61]
            ·linarith only[B,I,J,P,S,W,Xh,a3,a5,b2,b5,b9,bad62,c0,e3,e5,n,p2,plusaug29,plusboost63,plusumn,w8,x]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[B,I,P,W,Xh,a3,a5,b1,b2,bad62,c0,e3,e5,h,p2,plusadv12,plusaug29,plusumn,r,score61,w8,y]
             ·linarith only[B,I,J,P,S,W,Xh,a3,a5,b2,b5,b9,bad62,c0,e3,e5,n,p2,plusadv12,plusaug29,plusumn,w8,x]
             ·rcases x7 with x7|x7
              ·rcases plusaug51 with plusaug51|plusaug51
               ·linarith only[B,I,J,L,P,S,a5,a6,b2,b5,bad62,c0,g0,h,n,p2,plusaug29,plusaug51,plusumn,r,score61,w8]
               ·linarith only[B,I,J,M,P,S,W,Xh,a5,b1,b2,b9,bad62,e5,g5,j2,n,plusadv12,plusaug29,plusaug51,plusumn,w8,x7]
              ·linarith only[B,I,J,P,S,W,a3,a5,b2,b5,bad62,c0,e5,g0,g5,h,n,plusaug29,plusumn,r,score61,w8,x,x7]
             ·linarith only[d0,plusadv12,plusboost63,x]
        ·linarith only[B,F,I,S,a3,a5,c0,e3,h,n,p2,plusumn,w8,y]
      ·linarith only[E,S,b2,n]
    ·rcases B8 with B8|B8
     ·rcases p2 with p2|p2
      ·rcases j5 with j5|j5
       ·rcases y with y|y
        ·linarith only[B,B8,I,Q,V,a2,a6,b5,b9,bad62,d5,e3,e4,f6,h,j5,p2,plusaug29,plusprev,t,w8,y]
        ·linarith only[B,B8,F,I,V,a2,a3,a6,bad62,c0,d5,e3,e4,h,j5,p,plusaug26,plusprev,r,t,w8,y]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[Xh,b5,j5,plusaug14,q,s2,t,w8]
        ·linarith only[B,C,I,V,Xh,b5,b9,bad62,f6,j5,p,plusaug14,plusaug29,plusprev,q,s2,t,w8]
        ·linarith only[B,B8,I,L,Xh,a3,b5,b9,bad62,c0,c4,h,j5,p,p2,plusaug29,plush1,plusprev,q,r,s2,t]
      ·rcases plusumn with plusumn|plusumn
       ·rcases d4 with d4|d4
        ·rcases P with P|P
         ·linarith only[B,L,P,Q,a2,a3,b5,bad62,c0,d0,d4,g5,g7,h,plusprev,plusumn,q,r,score61,w8]
         ·rcases y4 with y4|y4
          ·linarith only[B,I,L,P,Q,a2,a3,a6,bad62,c0,d4,e3,g7,h,old62,plusaug29,plusprev,plusumn,r,y4]
          ·linarith only[B,I,J,L,a3,b5,bad62,c0,d4,g0,g7,h,p,plusaug29,q,r,t,w8,y4]
        ·linarith only[B,B8,I,L,Q,a3,a6,b5,bad62,c0,c4,d4,g5,g7,h,j2,plusaug29,plush1,plusprev,plusumn,r,s2,t]
       ·rcases y with y|y
        ·rcases j5 with j5|j5
         ·linarith only[B,B8,I,a3,c0,e3,h,j5,plusumn,w8,y]
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[Xh,b5,j5,plusaug14,q,s2,t,w8]
          ·linarith only[B,I,L,Q,V,Xh,a2,a3,b5,b9,bad62,c0,h,j5,p2,plusaug14,plusaug29,plusprev,s2,t,w8,y]
          ·rcases x9 with x9|x9
           ·rcases plusaug30 with plusaug30|plusaug30
            ·linarith only[B,B8,I,L,V,Xh,a3,b0,bad62,c0,h,j5,p,p2,plusaug30,plusumn,r,s2,t,x9,y]
            ·rcases A with A|A
             ·linarith only[A,B,I,L,V,Xh,a2,b5,b9,bad62,e5,j5,p,plusaug29,plusaug30,q,s2,t,x9]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug29,plusboost63]
              ·linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,c4,h,p,p2,plusaug30,plusboost63,plush1,plusumn,q,r,s2,t,y]
              ·linarith only[A,Xh,h,j5,plusaug14,plusaug26,plusboost63,plusumn,q,s2,t,w8,x9,y]
              ·linarith only[A,B,B8,I,V,Xh,a3,a5,bad62,c0,h,j5,p,p2,plusaug29,plusaug30,plusboost63,plusumn,r,s2,t,x9,y]
           ·rcases x7 with x7|x7
            ·rcases plusaug30 with plusaug30|plusaug30
             ·linarith only[B,B8,I,L,M,V,Xh,b5,b9,bad62,c4,d3,h,p,plusaug30,plush1,q,r,s2,t,x7,x9]
             ·linarith only[B,B8,I,L,M,V,Xh,b5,b9,bad62,c4,h,p,plusaug29,plusaug30,plush1,q,r,s2,t,x7,x9]
            ·rcases plusaug30 with plusaug30|plusaug30
             ·linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,c4,d3,h,p,plusaug30,plush1,plusumn,q,r,s2,t,x7,y]
             ·linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,c4,h,p,plusaug29,plusaug30,plush1,plusumn,q,r,s2,t,x7,y]
        ·linarith only[B,F,I,L,a3,a5,b5,c0,e3,h,p2,plusaug14,plusaug26,plusumn,t,w8,y]
     ·rcases plusaug51 with plusaug51|plusaug51
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases y with y|y
        ·rcases A with A|A
         ·linarith only[A,B,I,L,Q,a6,b5,b9,bad62,c0,c4,d3,e5,f6,h,old62,plusaug30,plusaug51,plush1,plusprev,r,y]
         ·linarith only[A,B,C,I,L,Q,a6,b5,bad62,c0,c4,g0,g5,h,j2,plusaug30,plusaug51,plush1,plusprev,r,score61,y]
        ·linarith only[B,C,F,I,a2,b5,bad62,c0,f6,g5,g7,h,plusaug30,plusaug51,plush1,plusprev,r,score61,t,w8,y]
       ·rcases y with y|y
        ·rcases plusintD with plusintD|plusintD
         ·linarith only[B,I,L,Q,b5,bad62,c0,c4,e3,g7,h,p,plusaug29,plusaug30,plusaug51,plush1,plusintD,plusprev,r,y]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[B,I,L,Q,b5,b9,bad62,c0,c4,g0,g7,h,j2,p,plusaug30,plusaug51,plusboost63,plush1,r,score61,y]
          ·linarith only[B,I,a2,a6,bad62,e3,e5,f6,g7,h,plusaug29,plusaug30,plusaug51,plusboost63,plusintD,r,score61,w8]
          ·rcases p2 with p2|p2
           ·rcases A with A|A
            ·linarith only[A,B,I,L,M,Q,a6,b9,bad62,c4,f6,h,j3,old62,p,p2,plusaug29,plusaug30,plusboost63,plush1,r,y]
            ·linarith only[A,B,I,Q,a6,b5,bad62,c0,c4,e5,g0,h,p2,plusaug29,plusaug30,plusaug51,plusboost63,plush1,plusprev,r,score61,y]
           ·linarith only[B,I,J,L,Q,b5,b9,bad62,c0,c4,h,j2,old62,p,p2,plusaug29,plusaug30,plusaug51,plush1,r,t,y]
        ·linarith only[B,C,F,I,bad62,c0,e3,f6,g7,h,plusaug29,plusaug30,plusaug51,plush1,plusprev,q,r,score61,t,w8,y]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B8,C,I,M,Xh,a2,b5,b9,bad62,d3,f6,g7,n,plusaug30,plusaug51,plusprev,q,score61]
        ·linarith only[B8,C,M,Xh,a2,b9,bad62,d3,d5,f6,g7,h1,n,plusaug30,plusaug51,plusprev,q,score61,t,w8]
        ·rcases plusintD with plusintD|plusintD
         ·linarith only[B,I,L,Xh,a2,a3,b5,b9,bad62,c0,c4,g7,h,j2,p,plusaug30,plush1,plusintD,r,score61]
         ·rcases r0 with r0|r0
          ·rcases P with P|P
           ·rcases A with A|A
            ·linarith only[A,P,b5,e5,r0]
            ·rcases p2 with p2|p2
             ·rcases C3 with C3|C3
              ·rcases j5 with j5|j5
               ·linarith only[A,C3,P,Q,b5,d5,e5,h9,j5,plusaug51,r0]
               ·linarith only[B,B8,C3,I,Q,Xh,b5,b9,bad62,c0,c4,d3,g7,h9,j5,p,p2,plusaug30,plusaug51,plush1,q,s2,t]
              ·rcases j5 with j5|j5
               ·rcases b2 with b2|b2
                ·rcases W with W|W
                 ·linarith only[A,P,W,b2,b5,d5,e5,g5,r0]
                 ·linarith only[A,P,W,b2,b5,e5,g5,r0,x]
                ·rcases W with W|W
                 ·rcases l0 with l0|l0
                  ·rcases c3 with c3|c3
                   ·linarith only[A,C3,I,M,W,Xh,a5,a6,b2,b5,bad62,c3,c6,d5,e5,g5,g7,j5,p2,plusaug30,plusaug51,q,r0]
                   ·linarith only[A,B,C,M,Xh,a2,b5,b9,bad62,c3,c4,d3,h1,j5,l0,p2,plusaug30,plusaug51,plush1,plusintD,q,t]
                  ·linarith only[A,B,M,S,W,Xh,a3,b2,bad62,c4,d3,e5,g5,g7,h,h1,l0,n,p2,plusaug30,plush1,q,r]
                 ·rcases c3 with c3|c3
                  ·linarith only[A,C3,I,M,W,Xh,a5,a6,b2,b5,bad62,c3,c6,d5,e5,g0,g5,j5,p2,plusaug30,plusaug51,q,r0,x]
                  ·rcases l0 with l0|l0
                   ·linarith only[A,B,C,M,Xh,a2,b5,b9,bad62,c3,c4,d3,h1,j5,l0,p2,plusaug30,plusaug51,plush1,plusintD,q,t]
                   ·linarith only[A,I,M,S,W,Xh,b2,b5,b9,bad62,c4,d3,g5,g7,h,l0,n,p2,plusaug30,plusaug51,plush1,q,r,x]
               ·linarith only[B,C3,I,Xh,a3,a5,b5,b9,bad62,c0,c4,c6,d3,g0,g7,h,j5,p,p2,plusaug30,plush1,q,r]
             ·rcases y4 with y4|y4
              ·linarith only[A,B,L,P,Xh,a3,b5,c0,e5,p2,q,r0,y4]
              ·rcases d4 with d4|d4
               ·linarith only[A,B,L,P,Xh,b5,c0,d4,e5,h,q,r0,y4]
               ·rcases W with W|W
                ·rcases j5 with j5|j5
                 ·rcases l0 with l0|l0
                  ·linarith only[B,L,P,a3,b5,c0,d4,h,j5,l0,p2,r0]
                  ·linarith only[B,I,L,W,Xh,a3,b5,b9,bad62,c0,c4,d3,d4,h,l0,n,p,plusaug30,plush1,q]
                 ·linarith only[B,B8,I,L,W,Xh,a3,b5,b9,bad62,c0,c4,d3,d4,h,j5,p,plusaug30,plush1,q]
                ·rcases j5 with j5|j5
                 ·rcases l0 with l0|l0
                  ·linarith only[B,L,P,a3,b5,c0,d4,h,j5,l0,p2,r0]
                  ·rcases b2 with b2|b2
                   ·linarith only[A,L,M,W,a6,b2,b5,bad62,d3,d4,g5,h,l0,n,p2,plusaug30,plusaug51,plusprev,r,r0,score62,x]
                   ·linarith only[A,I,L,M,S,W,a6,b2,b5,bad62,d3,d4,g5,h,j5,l0,old62,p2,plusaug30,plusaug51,r,score62,x]
                 ·rcases plusumn with plusumn|plusumn
                  ·linarith only[A,B,B8,I,L,Q,W,a3,a6,b5,b9,bad62,c0,c4,d4,g5,h,j2,j5,plusaug30,plush1,plusprev,plusumn,x]
                  ·rcases b2 with b2|b2
                   ·linarith only[b2,j5,s2,t]
                   ·rcases c3 with c3|c3
                    ·linarith only[A,B8,I,L,M,V,W,Xh,a5,b2,b5,bad62,c3,c4,d3,d4,g5,h,j5,plusaug30,plusaug51,plush1,plusumn,r,x]
                    ·rcases C8 with C8|C8
                     ·linarith only[B,C8,L,V,Xh,a3,b5,bad62,c0,c3,c4,d3,h,j5,p,plusaug30,plush1,q,r,t]
                     ·rcases l0 with l0|l0
                      ·rcases D4 with D4|D4
                       ·linarith only[B,D4,I,L,V,Xh,a3,b5,b9,bad62,c0,c3,c4,d3,d4,h,l0,p,plusaug30,plush1,q,t]
                       ·rcases n9 with n9|n9
                        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                         ·linarith only[B,C8,W,Xh,a5,b0,b1,b9,bad62,d4,e5,g5,h,h1,plusadv12,plusaug30,plusprev,plusumn,r0,score62]
                         ·linarith only[B,B8,C8,I,M,W,Xh,b0,b9,bad62,e5,g5,h,j5,plusadv12,plusaug30,plusprev,r,r0,score62,x,y4]
                         ·linarith only[A,B,I,L,V,Xh,a3,a5,b1,b9,bad62,c0,c3,c4,d3,d4,h,j5,l0,p,plusadv12,plusaug30,plush1,plusumn,t]
                         ·linarith only[A,B,C,C8,D4,F,J,L,S,Xh,a3,b9,bad62,c0,d3,d4,h,l0,n9,p,plusadv12,plusaug30,t,x]
                        ·linarith only[B,B8,D4,F,I,L,Xh,a3,a5,b5,b9,bad62,c0,c3,d3,d4,h,n9,p,plusaug30,plush1,plusumn,t]
                      ·linarith only[A,I,J,M,S,W,Xh,a5,b2,b5,bad62,c4,d3,d4,g0,g5,h,j5,l0,plusaug30,plusaug51,plush1,plusumn,r,x]
           ·linarith only[B,I,L,P,Xh,a3,b5,b9,bad62,c0,c4,g0,g7,h,j2,p,plusaug30,plush1,r,score61]
          ·rcases plusumn with plusumn|plusumn
           ·linarith only[B,B8,G,L,M,Q,Xh,a2,a3,a6,bad62,d3,h,n,old62,plusaug30,plusprev,plusumn,r,r0,score62]
           ·rcases C3 with C3|C3
            ·rcases j5 with j5|j5
             ·linarith only[B8,C3,M,Q,a6,bad62,d3,d5,e5,f6,g7,h,h1,h9,j5,plusaug30,plusaug51,plusintD,plusprev,q,r,w8]
             ·linarith only[B,B8,C3,M,Q,b0,b9,bad62,c4,d3,g0,h,h9,j2,j5,plusaug30,plusaug51,plush1,plusprev,r,r0,s2,t]
            ·rcases p2 with p2|p2
             ·rcases W with W|W
              ·linarith only[B,C,C3,L,M,W,Xh,a3,a5,b9,bad62,c4,c6,d3,f6,h1,n,p2,plusaug30,plush1,plusprev,q,r0]
              ·linarith only[C,C3,L,M,W,Xh,a5,b9,bad62,c4,c6,d3,f6,h1,n,p2,plusaug30,plusaug51,plush1,plusprev,q,r0,score62,x]
             ·rcases c3 with c3|c3
              ·rcases P with P|P
               ·rcases y4 with y4|y4
                ·rcases b2 with b2|b2
                 ·linarith only[B,I,P,Xh,a3,a5,b2,b5,bad62,c0,g0,g5,h,p2,plusaug30,plusumn,q,r,w8,y4]
                 ·linarith only[B,B8,I,P,Xh,a3,a5,b2,b5,bad62,c0,c3,g0,g5,h,p2,plusaug30,plusumn,q,r,w8,y4]
                ·linarith only[B,B8,I,M,V,a3,a5,b0,b9,bad62,c3,d3,g0,h,plusaug30,plusprev,plusumn,q,r,r0,score62,y4]
               ·linarith only[B,B8,C3,I,M,P,V,Xh,a5,b0,b9,bad62,c3,c6,g7,h,n,p,plusaug30,plusumn,r,r0,score61]
              ·rcases y4 with y4|y4
               ·linarith only[B,I,L,V,Xh,a3,b9,bad62,c0,c3,d3,h,n,p2,plusaug30,plusintD,q,r,r0,t,y4]
               ·rcases x7 with x7|x7
                ·rcases A with A|A
                 ·linarith only[A,B,L,M,Xh,b9,bad62,c3,d0,d3,e5,n,old62,plusaug30,plusaug51,plusprev,r0,score62,t,x7,y4]
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[A,I,L,M,a5,a6,b1,b5,bad62,c4,e5,h,plusadv12,plusaug30,plusaug51,plush1,plusprev,plusumn,r,score62,w8,x7,y4]
                  ·linarith only[A,I,L,M,a5,a6,b5,bad62,c4,e5,h,old62,plusadv12,plusaug30,plusaug51,plush1,plusprev,plusumn,r,r0,x7,y4]
                  ·linarith only[A,B,L,Xh,a3,a5,b1,bad62,c0,c3,d3,h,n,p2,plusadv12,plusaug30,plusprev,plusumn,q,r,r0,score62,t,y4]
                  ·linarith only[A,B,C,L,M,Xh,a6,b9,bad62,c3,d3,n,old62,plusadv12,plusaug30,plusaug51,plusprev,r0,t,x,x7,y4]
                ·linarith only[B,I,L,Xh,a3,a5,a6,b5,b9,bad62,c0,c3,d3,n,old62,plusaug30,plusprev,plusumn,r0,t,x7]
       ·rcases C3 with C3|C3
        ·rcases j5 with j5|j5
         ·linarith only[B8,C3,M,Q,a2,a6,b0,bad62,d5,e5,f6,g7,h,h9,j5,p,plusaug29,plusaug30,plusaug51,r,score61,w8]
         ·linarith only[B,B8,C3,I,Q,b5,b9,bad62,c0,c4,g7,h,h9,j5,p,plusaug29,plusaug30,plusaug51,plush1,q,r,s2,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,B8,C,C3,I,M,V,Xh,a2,a5,b9,bad62,c6,e3,f6,n,plusaug29,plusaug30,plusprev,q,t,w8]
         ·linarith only[B,B8,C,C3,I,M,Xh,a2,a5,b9,bad62,c6,f6,n,p,plusaug29,plusaug30,plusaug51,q,score61,t,w8]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug29,plusboost63]
          ·linarith only[B,I,L,Xh,a3,b5,b9,bad62,c0,c4,g0,g7,h,j2,p,plusaug30,plusboost63,plush1,r,score61]
          ·linarith only[B8,C3,I,J,L,M,Xh,a5,a6,b5,bad62,c6,e3,e5,f6,n,p,plusaug26,plusaug29,plusaug51,plusboost63,t,w8]
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·linarith only[B,B8,C3,G,M,Xh,a2,a5,a6,b1,bad62,c6,e5,f6,n,plusadv12,plusaug29,plusaug30,plusaug51,plusboost63,plusprev,score62,w8]
           ·linarith only[B8,C3,I,J,L,M,Xh,a5,a6,b5,bad62,c6,e3,e5,f6,n,p,plusadv12,plusaug26,plusaug29,plusaug51,t,w8]
           ·rcases A with A|A
            ·rcases r0 with r0|r0
             ·linarith only[A,b5,e5,plusaug26,r0]
             ·rcases plusintD with plusintD|plusintD
              ·linarith only[B,B8,C3,I,L,Xh,a2,a3,a5,b1,b9,bad62,c0,c4,c6,e5,n,p,plusadv12,plusaug29,plusaug30,plush1,plusintD,r0]
              ·rcases plusumn with plusumn|plusumn
               ·linarith only[A,B,B8,I,J,L,M,Q,S,Xh,a3,a6,bad62,e5,h,n,old62,plusaug29,plusaug30,plusprev,plusumn,r,r0]
               ·rcases c3 with c3|c3
                ·rcases W with W|W
                 ·linarith only[A,B,B8,C3,I,L,M,V,W,Xh,a5,b9,bad62,c3,c6,e5,h,n,p,plusaug29,plusaug30,plusumn,r,r0]
                 ·rcases b2 with b2|b2
                  ·linarith only[B8,I,M,V,W,Xh,a5,b2,b5,b9,bad62,c3,e5,g0,g5,j2,n,plusaug29,plusaug30,plusaug51,plusumn,r0,x]
                  ·linarith only[B,B8,I,M,V,W,Xh,a5,b2,b5,b9,bad62,c3,e5,g0,g5,j2,plusaug29,plusaug30,plusaug51,plusumn,r0,x]
                ·rcases y4 with y4|y4
                 ·linarith only[A,B,I,L,V,Xh,b9,bad62,c3,e5,n,plusaug29,plusaug30,plusintD,q,r0,t,y4]
                 ·linarith only[A,B,I,L,Xh,a5,a6,b9,bad62,c3,e5,n,old62,p,plusaug29,plusaug30,plusumn,r0,t,y4]
            ·rcases d4 with d4|d4
             ·linarith only[A,B,B8,C3,I,V,Xh,a5,a6,b1,b5,bad62,c0,c6,d4,h,n,plusadv12,plusaug29,plusaug30,plusaug51,plusprev,score62,t,w8]
             ·rcases plusumn with plusumn|plusumn
              ·linarith only[B,E,I,L,Q,a3,b5,bad62,c0,c4,d4,g0,h,j2,old62,p,plusaug29,plusaug30,plush1,plusumn,r]
              ·rcases W with W|W
               ·linarith only[A,B,C3,I,W,Xh,a3,a5,b1,b9,bad62,c0,c4,c6,d4,h,n,old62,p,plusadv12,plusaug29,plusaug30,plusboost63,plush1,plusumn]
               ·linarith only[A,B,C3,I,W,Xh,a3,a5,b1,b9,bad62,c0,c4,c6,h,n,old62,p,plusadv12,plusaug29,plusaug30,plusboost63,plush1,plusumn,r]
           ·linarith only[d0,plusadv12,plusboost63,x]
   ·rcases B8 with B8|B8
    ·rcases p2 with p2|p2
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases plusintD with plusintD|plusintD
       ·linarith only[B,C,I,J,a2,a3,b5,b9,bad62,e3,e5,g7,h,p,plusaug30,plusintD,r,t,w8]
       ·rcases j5 with j5|j5
        ·rcases y with y|y
         ·linarith only[B,B8,C,E,Q,V,a2,a6,b9,bad62,e3,e4,f6,g5,h,j5,p2,plusaug30,plusprev,score62,t,y]
         ·rcases C3 with C3|C3
          ·linarith only[B,B8,C,C3,F,Q,V,a3,bad62,c0,d3,e4,g7,h,h1,h9,j5,plusaug30,plusintD,plusprev,r,t,w8,y]
          ·linarith only[B,B8,C,C3,F,I,J,S,a3,a5,a6,bad62,c0,c6,e3,e4,g5,h,h1,j5,plusaug30,plusprev,t,y]
        ·rcases y with y|y
         ·linarith only[B,L,M,Q,V,b9,bad62,c4,d3,g5,g7,h,h1,j5,p2,plusaug30,plush1,plusprev,r,s2,t,w8,y]
         ·linarith only[B,F,I,V,a2,b5,b9,bad62,d3,g7,h,j5,plusaug30,plusintD,q,t,y]
      ·rcases y with y|y
       ·linarith only[B,B8,C,I,L,M,Q,V,a2,b0,b9,bad62,f6,g7,h,p2,plusaug29,plusaug30,plusprev,r,t,w8,y]
       ·rcases plusintD with plusintD|plusintD
        ·linarith only[B,F,I,J,a2,b9,bad62,e3,g7,h,p,plusaug29,plusaug30,plusintD,plusprev,t,w8,y]
        ·rcases j5 with j5|j5
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,B8,C,F,I,V,Xh,a2,a3,b9,bad62,c0,e3,e4,h,plusaug29,plusaug30,plusintD,q,t,y]
          ·linarith only[B,B8,C,V,Xh,a2,a3,b0,b9,bad62,c0,e4,e5,j5,plusaug29,plusaug30,plusintD,q,t]
          ·linarith only[B,B8,C,E,V,Xh,a2,b0,b9,bad62,e4,f6,j5,p,p2,plusaug29,plusaug30,plusprev,q,t]
         ·linarith only[B,C,F,I,V,a2,b9,bad62,e3,f6,g7,h,j5,plusaug29,plusaug30,plusintD,q,t,y]
     ·rcases plusumn with plusumn|plusumn
      ·rcases y with y|y
       ·linarith only[B,B8,J,L,Q,V,a2,a3,a6,bad62,c0,e3,g5,h,plusaug29,plusprev,plusumn,r,score62,t,w8,y]
       ·linarith only[B,B8,E,F,L,Q,V,a2,a3,a6,bad62,c0,e3,g5,h,plusaug29,plusprev,plusumn,r,score62,t,w8,y]
      ·rcases y with y|y
       ·rcases j5 with j5|j5
        ·rcases x7 with x7|x7
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,B8,C,Q,V,Xh,a2,a3,b9,bad62,c0,e3,e4,g5,h,j5,plusprev,r,t,w8,x7,y]
          ·linarith only[B,B8,C,L,Q,V,Xh,a2,a3,bad62,c0,e4,g5,h,j5,plusaug29,plusprev,r,t,x7,y]
          ·linarith only[B,B8,C,E,L,V,Xh,a3,bad62,c0,e4,g5,h,j5,plusaug29,plusprev,plusumn,q,r,t,x7,y]
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,C,I,J,L,Q,Xh,a3,bad62,c0,e3,e4,g5,h,plusprev,plusumn,r,t,x7,y]
          ·linarith only[B,C,I,J,L,Q,Xh,a3,bad62,c0,e3,e4,g5,h,h1,plusaug29,plusprev,plusumn,r,t,x7,y]
          ·linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,g0,h,j5,plusaug29,plusprev,plusumn,q,r,s2,t,x7,y]
        ·linarith only[B,J,L,Q,V,a3,b5,b9,bad62,d0,g5,g7,h,j5,plusaug29,plusprev,r,t,w8,y]
       ·rcases j5 with j5|j5
        ·rcases c3 with c3|c3
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,B8,C,F,V,Xh,a3,a5,bad62,c0,c3,e3,e4,g5,h,j5,p2,plusprev,plusumn,r,t,w8,y]
          ·linarith only[B,B8,C,L,V,Xh,a3,a5,bad62,c0,c3,e4,g5,h,j5,p2,plusaug29,plusprev,plusumn,q,r,t]
          ·linarith only[B,B8,C,F,L,V,Xh,a3,a5,b9,bad62,c0,c3,e4,g5,h,j5,plusaug29,plusprev,plusumn,r,t,y]
         ·rcases plusintD with plusintD|plusintD
          ·linarith only[B,F,I,J,S,a2,a6,b9,bad62,e3,h,j5,p,plusaug26,plusintD,plusprev,t,w8,y]
          ·rcases C3 with C3|C3
           ·linarith only[B,B8,C,C3,F,I,Q,V,a2,a6,bad62,c0,c3,e3,e4,h,h9,j5,plusaug29,plusintD,plusprev,r,t,y]
           ·rcases Xh with Xh|Xh|Xh
            ·linarith only[B,B8,C,C3,F,J,S,Xh,a3,a5,bad62,c0,c6,e3,e4,g5,h,h1,j5,plusprev,t,y]
            ·linarith only[B,B8,C,C3,J,L,S,Xh,a2,a3,a5,bad62,c0,c6,e4,g5,j5,p2,plusaug29,plusprev,q,t]
            ·linarith only[B,B8,C,C3,F,I,J,L,V,Xh,a3,a5,bad62,c0,c6,e3,e4,g5,h,plusaug29,plusprev,plusumn,q,t,y]
        ·linarith only[B,F,I,L,V,a2,a3,b9,bad62,c0,e3,g7,h,h1,j5,p2,plusaug29,plusprev,q,t,y]
    ·rcases n with n|n
     ·rcases y with y|y
      ·rcases p2 with p2|p2
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[B,C,J,M,Q,S,b9,bad62,d3,f6,g0,g7,h,j2,n,p2,plusaug30,plusprev,r,score61,score62,w8,y]
        ·linarith only[B,C,I,J,M,Q,S,a6,b0,b9,bad62,f6,h,j2,n,old62,p2,plusaug29,plusaug30,plusprev,r,w8,y]
       ·rcases plusumn with plusumn|plusumn
        ·linarith only[B,C,J,L,Q,S,a2,a3,a6,bad62,e3,e4,g5,h,n,plusaug29,plusprev,plusumn,q,r,w8,y]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,C,E,I,J,L,S,Xh,a3,b9,bad62,c0,d3,e4,h,n,p2,plusaug30,plusprev,q,r,w8]
          ·linarith only[B,C,E,J,L,S,Xh,a3,a5,b9,bad62,c0,e4,g5,n,p2,plusaug30,plusprev,plusumn,q]
          ·linarith only[B,E,I,J,L,S,Xh,a3,b9,bad62,c0,d3,h,n,p2,plusaug30,plusprev,q,r,score62,w8]
         ·rcases x7 with x7|x7
          ·linarith only[B,C,E,J,L,M,Q,S,a3,b0,b9,bad62,e4,h,j2,n,p,plusaug29,plusaug30,r,w8,x7,y]
          ·linarith only[B,E,I,J,L,S,a3,a5,b9,bad62,c0,e3,g0,h,n,p,plusaug29,plusaug30,plusumn,r,w8,x7]
      ·linarith only[B,C,E,F,J,S,a2,a6,b9,bad62,e3,e4,f6,g5,h,n,plusaug29,plusprev,w8,y]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases plusintD with plusintD|plusintD
       ·linarith only[B,B8,I,J,M,S,a2,b5,b9,bad62,e3,g7,h,p,plusaug30,plusintD,plusprev,r,w8]
       ·rcases c3 with c3|c3
        ·linarith only[B,B8,C,G,I,M,V,b9,bad62,c3,d3,f6,g0,g5,h,h1,n,plusaug30,plusprev,r,w8]
        ·rcases C3 with C3|C3
         ·linarith only[B,B8,C3,M,Q,a2,b9,bad62,c3,c4,d3,g7,h,h1,h9,j3,plusaug30,plush1,plusprev,q,r,t,w8]
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B8,C,C3,J,M,S,Xh,a2,a5,b5,bad62,c6,d3,f6,g5,g7,h1,n,plusaug30,plusprev,q]
          ·linarith only[B,B8,C,C3,J,M,S,Xh,a5,bad62,c6,d3,f6,h1,n,plusaug30,plusintD,plusprev,q,score61,t]
          ·linarith only[B,C3,L,V,Xh,a3,a5,b9,bad62,c0,c3,c4,c6,d3,h,n,plusaug30,plush1,plusprev,q,r,score62,t,w8]
      ·rcases y with y|y
       ·linarith only[B,B8,J,L,M,Q,S,a6,b0,b9,bad62,c4,h,n,plusaug29,plusaug30,plush1,plusprev,r,score62,t,w8,y]
       ·rcases c3 with c3|c3
        ·linarith only[B,B8,C,I,M,V,b0,b9,bad62,c3,e4,g0,h,j2,n,plusaug29,plusaug30,plusprev,r,t,w8]
        ·rcases plusintD with plusintD|plusintD
         ·linarith only[B,B8,F,I,J,M,S,a2,b9,bad62,e3,g7,h,j3,p,plusaug26,plusintD,plusprev,r,w8,y]
         ·rcases C3 with C3|C3
          ·linarith only[B,B8,C,C3,F,M,Q,a2,b0,b9,bad62,c3,f6,g7,h,h9,j3,plusaug29,plusaug30,plush1,plusintD,r,t,y]
          ·linarith only[B,B8,C,C3,F,I,J,M,S,a5,a6,b0,b9,bad62,c6,f6,h,n,plusaug29,plusaug30,plusintD,t,w8,y]
  ·rcases n with n|n
   ·linarith only[B,C,F,S,a2,a6,bad62,d5,e3,e4,g5,g7,h,n,plusaug29,plusprev,q,r]
   ·rcases c3 with c3|c3
    ·linarith only[B,F,I,a2,a6,bad62,c3,e3,g5,g7,h,h1,plusaug29,plusprev,q,r,t]
    ·rcases B8 with B8|B8
     ·rcases C3 with C3|C3
      ·rcases y with y|y
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[B,F,I,L,Q,V,a2,a6,b5,bad62,e3,h,n,p,plusaug30,plusprev,r,t,y]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,C,F,I,L,Q,V,Xh,a2,bad62,e3,e4,h,n,p,plusaug29,plusaug30,r,t,y]
         ·linarith only[B,B8,C,C3,I,L,Q,V,Xh,a2,b9,bad62,c0,c3,e3,e4,h,h9,p,plusaug29,plusaug30,plusprev,t,y]
         ·linarith only[B,F,I,L,Xh,a2,a6,b5,bad62,c3,h,n,old62,plusaug29,plusaug30,plusprev,r,t]
       ·rcases j5 with j5|j5
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,B8,C,C3,F,J,Q,V,Xh,a2,bad62,c0,e3,e4,h,h1,h9,j5,plusprev,r,t,y]
         ·linarith only[B,B8,C,C3,F,Q,V,Xh,a2,bad62,c0,c3,d3,e4,g7,h,h9,j5,p,plusaug29,plusprev,q,r,t]
         ·linarith only[B,B8,C3,F,I,L,Q,V,Xh,a2,bad62,c0,c3,e3,h,h9,n,p,plusaug29,plusprev,q,r,t,y]
        ·linarith only[B,F,I,J,a2,b5,b9,bad62,e3,g5,g7,h,j5,plusaug29,plusprev,q,r,t,y]
      ·rcases x7 with x7|x7
       ·rcases y with y|y
        ·linarith only[B,B8,C3,F,I,L,Q,V,a2,a3,a6,b5,bad62,c0,c6,g5,h,plusaug29,plusprev,r,t,x7,y]
        ·rcases j5 with j5|j5
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,B8,C,C3,F,J,S,Xh,a3,a5,bad62,c0,c6,e3,e4,g5,h,h1,j5,plusprev,t,y]
          ·linarith only[B,B8,C,C3,J,S,Xh,a2,a3,a5,bad62,c0,c6,d3,e4,g5,g7,j5,plusaug29,plusprev,q,t]
          ·linarith only[B,B8,C3,I,L,V,Xh,a2,a3,a5,b5,bad62,c0,c3,c6,e3,j5,plusaug29,plusprev,q,t,x7]
         ·linarith only[B,C,C3,F,I,J,S,a3,a5,b5,bad62,c6,f6,g5,g7,h,j5,plusaug29,plusprev,q,r,t,y]
       ·rcases y with y|y
        ·rcases plusaug30 with plusaug30|plusaug30
         ·linarith only[B,C3,F,I,J,L,Q,a2,a3,a6,b5,bad62,c6,h,n,old62,p,plusaug30,plusprev,r,t,y]
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B,C3,I,J,L,Q,Xh,a2,a3,bad62,c6,e3,h,n,old62,plusaug29,plusaug30,plusprev,q,t,y]
          ·linarith only[B,C3,I,J,L,Q,V,Xh,a2,a3,bad62,c0,c6,e3,h,n,plusaug29,plusaug30,plusprev,q,t,x7,y]
          ·linarith only[B,F,I,L,Xh,a2,a6,b5,bad62,c3,h,n,old62,plusaug29,plusaug30,plusprev,r,t]
        ·linarith only[B,C,C3,F,I,L,S,a3,a5,bad62,c0,c6,e3,e4,g5,g7,h,h1,n,plusaug29,plusprev,score62,t,x7,y]
     ·rcases C3 with C3|C3
      ·rcases A with A|A
       ·linarith only[A,B8,C3,F,I,M,Q,a2,b5,bad62,c3,e5,g7,h,h9,j3,n,p,plusaug29,plush1,plusprev,q,r,t]
       ·linarith only[A,B,B8,C3,F,I,M,Q,a2,b5,bad62,c3,e5,g7,h,h9,j3,p,plusaug29,plush1,plusprev,q,r,t]
      ·rcases plusaug51 with plusaug51|plusaug51
       ·rcases w8 with w8|w8
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,C3,I,V,Xh,a2,a5,b5,bad62,c3,c6,e3,n,plusaug51,plusprev,q,score61,t,w8]
         ·linarith only[B,C,C3,I,Xh,a2,a5,bad62,c0,c4,c6,e3,f6,n,plusaug26,plusaug29,plusaug51,plush1,plusprev,q,score61,t,w8]
         ·linarith only[B,B8,F,I,L,Xh,a2,a6,b5,bad62,c0,c3,h,n,old62,plusaug29,plusaug51,plush1,plusprev,q,r,t]
        ·rcases b2 with b2|b2
         ·linarith only[b2,c3,n,t]
         ·rcases plusaug30 with plusaug30|plusaug30
          ·rcases y with y|y
           ·linarith only[B,C3,F,L,Q,S,b5,bad62,c6,d0,g5,h,j2,n,plusaug30,plusaug51,plusprev,r,score62,t,w8,y]
           ·linarith only[B,C,C3,F,I,J,S,a5,b2,b5,bad62,c6,e3,f6,g0,g5,h,n,plusaug30,plusaug51,plusprev,score61,y]
          ·linarith only[B,C3,F,I,S,a5,b2,bad62,c6,e3,g0,g5,h,j2,n,plusaug29,plusaug30,plusaug51,r,score61,w8]
       ·rcases w8 with w8|w8
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B8,C,C3,I,M,V,Xh,a2,a3,a5,b5,bad62,c3,c6,e3,f6,n,plusprev,q,score61,t,w8]
         ·linarith only[B,B8,C,C3,I,M,V,Xh,a2,a5,b5,bad62,c3,c6,f6,h,n,p,plusaug29,plush1,q,r,t,w8]
         ·rcases d4 with d4|d4
          ·linarith only[B,C3,I,L,V,Xh,a2,a3,a5,b5,bad62,c0,c3,c6,d4,h,n,p,plusaug29,q,t,w8]
          ·linarith only[B,B8,F,I,L,Xh,a2,a3,b5,bad62,c0,c3,d4,h,n,old62,plusaug29,plush1,plusprev,q,r,t]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases Xh with Xh|Xh|Xh
          ·linarith only[B8,C,F,I,M,S,Xh,a2,a6,b9,bad62,d3,f6,h,n,plusaug30,plusaug51,plusprev,q,r,score61,w8]
          ·linarith only[B,B8,C,M,Xh,a2,b9,bad62,d3,f6,g7,h1,n,plusaug30,plusaug51,plusprev,q,score61,t]
          ·linarith only[B,B8,C3,F,L,M,V,Xh,a2,a5,b9,bad62,c3,c6,d3,h,h1,n,plusaug30,plusprev,q,r,t,w8]
         ·linarith only[B,B8,C,F,M,S,a2,a6,b0,bad62,f6,h,j2,n,p,plusaug29,plusaug30,plusaug51,r,score61,t,w8]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r71haXAlt (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤9*k-3*l-9*s+4*a+6*d-3*(a%2)+38*i-8*b+8*yy-3*R+9*H+4*v+6*w:=by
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
 refine tree71haXAlt (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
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
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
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
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - old62;omega
 ·simp only[grade61] at score61;linarith only[score61]
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - prev67;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
