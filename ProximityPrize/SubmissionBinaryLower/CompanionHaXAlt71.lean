import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.Mask71
set_option Elab.async false
set_option linter.all false
section ProofsCompanionHaXAlt71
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
end ProofsCompanionHaXAlt71
section ProofsCompanionHaX71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
namespace _IS158_0
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def c:=d (a v0 (m 2 v7)) v17
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 42 (b 21 (b 10 (b 5 (b 2 (b 1 (l (L z0 v7)) (l (L z0 v8))) (b 3 (l (L z0 (d v7 v8))) (b 4 (l (L z0 (a (g v7) v16))) (l (L z0 (d z1 v16)))))) (b 7 (b 6 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11)))) (b 8 (l (L z0 (a (g v11) v16))) (b 9 (l (L z0 v3)) (l (L z0 (d v3 v6))))))) (b 15 (b 12 (b 11 (l (L z0 v6)) (l (L z0 (d z1 v6)))) (b 13 (l (L z0 (d (a (m 2 v5) (m 4 v15)) v17))) (b 14 (l (L z0 c)) (l (L z0 (a (m (-2) v4) v5)))))) (b 18 (b 16 (l (L z0 (d (a z1 (m 2 v4)) v5))) (b 17 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v9)))) (b 19 (l (A (L z0 (g v15)) (L z0 (g v9)))) (b 20 (l (L z0 (d (a (g v1) (m 2 v2)) v5))) (l (L z0 (a (d (a (g v4) v5) v6) v7)))))))) (b 31 (b 26 (b 23 (b 22 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v17))))) (b 24 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v15))))) (b 25 (l (A (L z0 (a (a (d (a v3 v4) v5) v10) v15)) (L z0 (d (d (a (a (a (d (a (a (n 2) (m 2 v3)) (m 4 v4)) (m 2 v5)) (m 2 v7)) (m 4 v10)) (m 8 v15)) (m 2 v16)) v17)))) (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19))))))) (b 28 (b 27 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v19)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v15)) (m 2 v20))))) (b 29 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v15) v22))) (b 30 (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v15) v22))) (l (A (L z0 (a (g v19) v20)) (L z0 v20))))))) (b 36 (b 33 (b 32 (l (L z0 (d (a (a (n 2) v9) v13) v15))) (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8))))) (b 34 (l (L z0 (a (a (a (d (a (d (d (a (a (d (d (m 10 v0) (m 2 v1)) (m 10 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 34 v7)) (m 2 v8)) (m 4 v9)) v11) (m 2 v13)))) (b 35 (l (L z0 (a (a (d (a (d (d (a (a (d (d (m 10 v0) (m 7 v1)) v2) (m 4 v3)) (m 9 v4)) (m 7 v5)) (m 2 v6)) (m 39 v7)) (m 6 v8)) (m 10 v9)) (m 5 v13)))) (l (L z0 (a (a (d (a (d (a (a (d (d (m 3 v0) v1) (m 3 v2)) (m 2 v3)) (m 2 v4)) (m 3 v6)) (m 13 v7)) v8) (m 6 v9)) (m 3 v13))))))) (b 39 (b 37 (l (L z0 (a (a (d (a (d (a (a (d (m 11 v0) (m 16 v2)) (m 4 v3)) (m 8 v4)) (m 2 v6)) (m 40 v7)) (m 4 v8)) (m 8 v9)) (m 4 v13)))) (b 38 (l (L z0 (a (a (d (a (d (a (a (d (m 13 v0) (m 20 v2)) (m 6 v3)) (m 12 v4)) (m 4 v6)) (m 52 v7)) (m 8 v8)) (m 16 v9)) (m 8 v13)))) (l (L z0 v23)))) (b 40 (l (L z0 (d (n 2) v23))) (b 41 (l (L z0 (a (d (a v9 v13) v15) v23))) (l (L z0 v26)))))))) (b 63 (b 52 (b 47 (b 44 (b 43 (l (L z0 (d (n 2) v26))) (l (A (L z0 (d v9 v15)) (L z0 (a (d (g (n 2)) v9) v15))))) (b 45 (l (A (L z0 (d (g z1) v4)) (L z0 v4))) (b 46 (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))) (l (A (L z0 (g v23)) (L z0 (a (g (n 2)) v23))))))) (b 49 (b 48 (l (A (L z0 (d (d (g (n 4)) v0) (m 2 v6))) (L z0 (a v0 (m 2 v6))))) (l (A (L z0 (g v7)) (L z0 (a (g z1) v7))))) (b 50 (l (A (L z0 (a (d (d (a (d (g (n 4)) (m 4 v9)) (m 4 v15)) v19) (m 4 v23)) v26)) (L z0 (d (a (a (d (m 4 v9) (m 4 v15)) v19) (m 4 v23)) v26)))) (b 51 (l (A (L z0 (a (d v9 v15) v23)) (L z0 (d (a (d (g (n 4)) v9) v15) v23)))) (l (A (L z0 (d (d (n 28) v0) (m 2 v6))) (L z0 (a (a (g (n 32)) v0) (m 2 v6))))))))) (b 57 (b 54 (b 53 (l (A (L z0 (g v26)) (L z0 (a (g (n 2)) v26)))) (l (A (L z0 (a (d (n 4) (m 5 v10)) v12)) (L z0 (d (a (g (n 8)) (m 5 v10)) v12))))) (b 55 (l (A (L z0 (a (d (d (a (m (-4) v9) (m 4 v15)) v19) (m 4 v23)) v26)) (L z0 (d (a (a (d (a (g (n 4)) (m 4 v9)) (m 4 v15)) v19) (m 4 v23)) v26)))) (b 56 (l (A (L z0 (a (d (a (n 4) v9) v15) v23)) (L z0 (d (a (d (g (n 8)) v9) v15) v23)))) (l (A (L z0 (a (d (d (a (d (n 4) (m 4 v9)) (m 4 v15)) v19) (m 4 v23)) v26)) (L z0 (d (a (a (d (a (g (n 8)) (m 4 v9)) (m 4 v15)) v19) (m 4 v23)) v26))))))) (b 60 (b 58 (l (A (L z0 (a (d (a (n 8) v9) v15) v23)) (L z0 (d (a (d (g (n 12)) v9) v15) v23)))) (b 59 (l (A (L z0 (a (d (d (a (d (n 8) (m 4 v9)) (m 4 v15)) v19) (m 4 v23)) v26)) (L z0 (d (a (a (d (a (g (n 12)) (m 4 v9)) (m 4 v15)) v19) (m 4 v23)) v26)))) (l (A (L z0 (d (d (n 40) v0) (m 2 v6))) (L z0 (a (a (g (n 44)) v0) (m 2 v6))))))) (b 61 (l (A (L z0 (a (d (n 52) v0) (m 2 v3))) (L z0 (d (a (g (n 56)) v0) (m 2 v3))))) (b 62 (l (A (L z0 (a (d (n 56) v0) (m 2 v6))) (L z0 (d (a (g (n 60)) v0) (m 2 v6))))) (l (A (L z0 (a (d (a (n 12) v9) v15) v23)) (L z0 (d (a (d (g (n 16)) v9) v15) v23))))))))) (b 74 (b 68 (b 65 (b 64 (l (A (L z0 (a (a (d (a (d (a (n 4) (m 4 v9)) v10) v12) (m 4 v15)) (m 2 v22)) (m 4 v23))) (L z0 (d (d (a (d (a (d (g (n 8)) (m 4 v9)) v10) v12) (m 4 v15)) (m 2 v22)) (m 4 v23))))) (l (A (L z0 (d (d (d (a (g (n 36)) v1) (m 2 v3)) v5) (m 2 v15))) (L z0 (a (a (a (d (n 32) v1) (m 2 v3)) v5) (m 2 v15)))))) (b 66 (l (A (L z0 (d (a (a (d (n 4) v10) v12) v19) v26)) (L z0 (a (d (d (a (g (n 8)) v10) v12) v19) v26)))) (b 67 (l (A (L z0 (a (a (d (a (d (a (g (n 4)) (m 4 v9)) v10) v12) (m 4 v15)) (m 2 v22)) (m 4 v23))) (L z0 (d (d (a (d (a (m (-4) v9) v10) v12) (m 4 v15)) (m 2 v22)) (m 4 v23))))) (l (A (L z0 (d (d (n 32) v0) (m 2 v6))) (L z0 (a (a (g (n 36)) v0) (m 2 v6)))))))) (b 71 (b 69 (l (A (L z0 (d (d (d (a (g (n 32)) v1) (m 2 v3)) v5) (m 2 v15))) (L z0 (a (a (a (d (n 28) v1) (m 2 v3)) v5) (m 2 v15))))) (b 70 (l (A (L z0 (a (a (d (a (d (a (n 4) (m 3 v9)) v10) v12) (m 3 v15)) (m 2 v22)) (m 3 v23))) (L z0 (d (d (a (d (a (d (g (n 8)) (m 3 v9)) v10) v12) (m 3 v15)) (m 2 v22)) (m 3 v23))))) (l (A (L z0 (d (d (a v3 v16) v7) v17)) (A (L z0 (g v17)) (A (L z0 (d (d (a (a c v6) v16) v7) (n 2))) (L z0 (d z0 (d (a (a c v6) v16) v7))))))))) (b 72 (l (A (L z0 (g v16)) (A (L z0 (g v15)) (L z0 (d (d v5 (m 2 v4)) z1))))) (b 73 (l (L z0 (a z1 v5))) (l (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d (d v5 (m 2 v4)) z1)))))))) (b 79 (b 76 (b 75 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8)))) (b 77 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v17)) (L z0 (d c z1)))))) (b 78 (l (A (L z0 (d (g (n 7)) v10)) (L z0 (d v10 (g (n 6)))))) (l (A (L z0 (d (g z1) (a v4 (m 2 v10)))) (L z0 (d (a v4 (m 2 v10)) z0))))))) (b 82 (b 80 (l (A (L z0 (d (g (n 2)) (d v13 (m 1 v15)))) (L z0 (d (d v13 (m 1 v15)) (g z1))))) (b 81 (l (A (L z0 (d (n 3) (d v4 (m 1 v15)))) (L z0 (d (d v4 (m 1 v15)) (n 4))))) (l (L z0 (a (d (a (a (d v13 v15) v9) v22) v19) v26))))) (b 83 (l (A (L z0 (d (a (m 2 v5) (m 4 v15)) (m 3 v17))) (B (L z0 (d (d (d (d (a v5 (m 2 v15)) v17) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v15)) v17) v7) v3) (m 2 v10)))))) (b 84 (l (L z0 (a (a (a (d (a (d (d (a (a (d (m 2 v0) (m 3 v2)) (m 2 v3)) (m 6 v4)) (m 2 v5)) (m 2 v6)) (m 13 v7)) (m 4 v8)) (m 2 v9)) (m 3 v11)) v13))) (l (T (a (a (d (a (d (d (a (a (d (d (m 59 v0) (m 42 v1)) (m 15 v2)) (m 20 v3)) (m 34 v4)) (m 17 v5)) (m 5 v6)) (m 244 v7)) (m 42 v8)) (m 52 v9)) (m 26 v13)) z0)))))))))
def e:=u 25 11 0x700701640800f40a81600090c641288b80404a002c2c492f3770011bc0b31ec8026
def f:=u 25 15 0x7007018815019c04610701008580486080883cf02624792f16840c8b4206cb4202a5a109e2d090b98e800968400a
def h:=u 24 18 0x210120320a80c701e0d904013103213c01013c09619509026203a2620542620a226232e2b20502b22644c400a5460047c6022834026
def i:=u 21 21 0x403203054020150104c41000a0801d0402883c0242004e1d8160ec690c4020620963300f2180991807c9a0049312b5980aacc85d92022
def j:=u 25 22 0x608000f04800a054010c0480dc33813e01a0c000807300e839814425c00c14601a0c1801069006c3ea23028c13414a0a94d1c03869023c3721381f5003b72009db90224
def k:=u 22 20 0x30100100a80580d82c23c0bc0c84404215c0b05e0541e0028822a420c068ba2742f00711803a460289540266e04c200004ba013ae8224
def o:=u 20 14 0x1040120a82504840044690367101490000a3010cb026d2124d223cd229cde004ee01c
def q:=u 25 22 0x608000f04800a054010c0480dc33813e01a0c000807300e839814425c00c14601a0c1801069006c3ea23028c13414a0a94d1c03869023c3721311f5003b7202b9b90224
def r:=u 23 23 0x202a00902101601204007c1640983b01507642e1180742302884d00609a01015c06834c0d88c1181182a5258008570148d311e1de01c3d04e88c003bc01127a004e
def t:=u 24 22 0x204a0050480080a801601202003e08c03a08c0a20b001012c0041500361740001870341fc2301fc2a522400c2a023c30e26839001c39a2743f800ee48224e6804e
def w:=u 28 17 0x3120a6062409606e40a8100a040119c044136e0201bbf25e208c0122c05032580a022580a03a580a0a2580a168580a32e8540004a624026a6de00a
def x:=u 26 18 0x800700e304005182a024b25e0ec804842c03213240b0603018197c10885816821605b08582a42944028d0204c5178141f2c0269be00135be156
def y:=u 24 19 0x2d04a03403203c0460480a806803a0680540680a20b62a40d000a0d02921e60363cc23c4cc0224cc03e4d702c89c130908124a2c004dcf698
def z:=u 22 20 0xc100040200102a0110120740c82e26c0e81503f01e1a02886825c1d002891090288010a80363700a8dc2845400e15023c88008a50164
def D:=u 25 16 0x402400702580b00800c00a808e81604c40603500402260361131180f8011089800c44c23c23400a1d500110f8525a40124
def E:=u 20 18 0x50a80b03a0b0a2120321502c190421916c1f164240542f00a3d32e3f01a450504829276026a0004a4258c7022
def G:=u 24 14 0x780a80a00200d42580e80101740441a404620d02c20d1a43c602657c01466416083402a83442e954004
def H:=u 22 15 0xd02c0701002302609c060320a81f00809525e36c0c8db0364101111801c6d84f1e40049484936c00a
def I:=u 19 16 0x21500824028090a02c143483c040784b1101e2609858098d0281b0045a4c8ec0a9da1747022
def J:=u 23 13 0x380400f015027c000f280e2190104e0088a800995e14e2c0014642041280012bc01157832e
def M:=u 24 12 0x3104804c0a80640200aa01a0d725e15e02c16404435c00435c1923700189e415adc0124
def N:=u 27 21 0x6804e01c208409d41202560540dd5094283833851740c8afd022195f01e34c6028a1b00a94361422886262510c4d0a2800d97a081034c6096a0e0045424c02a86c01c514013c
def V:=u 25 21 0x140a80a59180538a942ec4c41f800c1040280d2001069004c41002224c81a1760070dbc0207bc1823de2171f809912585389322686b900a3759a31bb203506c00e
def W:=u 26 20 0xac9c005603602b01380ac23c07c02a02a7044151c05054709623400c89a90423dc408901d32e46801511cb03a472c28999700a77e40728dd004ac9c09abfd25a
def c0:=u 23 22 0x205400904201602403c0980802804603a08c1441340403b000087036124068258010618060c723018e54a4388f09202916501c2d44e063803acc1125b815c
def c1:=u 25 20 0x4e05403f00c825e05814604a0d511807601083c60301f225e0fc01d07e02883f02d021800a11401b0d500186a84c045023c31200e2ee00122c404d92c124
def c2:=u 25 20 0xf053008410006415007e01e04e80909ec0c862002031602218b12b0d3025885c00842e13027b01d13d81509ec1448340364c90052f58a957acd3106823c
def c3:=u 24 20 0x92300100a80120060120140620120b302c0d402013209013a0261a002a1a00381a00a21a02621a02841d201e21001a2a00042f825636432e99c022
def c4:=u 25 19 0x141200540840640a804612b028025033865c1c70320f913608e02584980882d80141c702a1110a48b000745800a23790051cf0678f9009d418224
def c5:=u 27 17 0x10701e051e0800ff02a023180204ba19c14fa06452e0110a7d02a14fa1622ca004c604c050feb8102080022410065c861c2594fa00553e8164
def c6:=u 25 18 0xd21500e601208982204a80802c80841bd02810812f0a0c0c850606c2830502350131418150a0c2e050623c40000222a002a32a4b969b156
def c7:=u 26 17 0x2402801700480780a8060c0b01831a4076010037c32e1550070c3003a30c0288c3026c3eb04c100000442a809923c2246c2095b0c004e
def c8:=u 21 21 0x50a80681b06404834478520322a80f164010b82fc652723c8081e4259040a0a4054520b82e00e98a04d0325ca400553c08af2055d542e
def c9:=u 23 19 0x882a0148200350140b6088298a705781611700035a0746b4288d693a1b90263c20547850b90695226301c6400091ec4c35a0276b4224
def ca:=u 23 19 0x741282105407203e0e44ac2a00185400a0a818e25e0645f81092f01d25e0544bc144978cb99f005342022828039a7096b780027d8026
def cb:=u 25 17 0x11a0a80e992f09c81107e20644440422a901019500d8fc40747e20a23f10b421e0071700014ca823c72501345b84c2e20009e16124
def cc:=u 13 3 0x408a4ad38e
def cd:=u 21 20 0x400a0202a01809420004168160b4690700643819c2c008170078e0074700a2380b4300089804acd0096700053d809ae80557442e
def ce:=u 23 18 0x1605403f0180800381100502881606819c1685483100408e0191200423b02c08e00e91c0512381684c8248d4002a2b0134f8004
def cf:=u 21 19 0x2c2a026094150140a84b10c0c8ea248780364301d2181510c144f023c7b80e43002a420092625aab0135684c3aa055d542e
def cg:=u 21 19 0x2c050167300d0a8130221280c90006c9403a4a02a2502893004c9f1248011e474a4a5001532258998025b04c39a055cd42e
def ch:=u 20 20 0x20a80a0120a01e0e03a0e0a21c032220102209625026260222603e2a2822f0363013032004380545e23c6842e7000a9202a
def ci:=u 23 17 0x2101206415031c0786c82013103226206c4f00409e04b1950904c407c9884f1590282b2264988015518013818137c6022
def cj:=u 24 16 0x40a80630320680500a80040a80260c60540c616c14f25e18c00a18c32e25c0222b01642b201232802091401eb50158
def ck:=u 19 20 0x215014048792e1101e2a04c540c8a81b17278340a07c00150022a054542e0a88f1c8153942e7a0210c08aa0057f172
def cl:=u 22 15 0x180180a8068300a80c4030310421ac080841a42680b0dc096398111032924340513e0049c055a70224
def cm:=u 19 17 0x30a80c088181285800102302054a54050c01b200064e0549d0b950023023c7804cf896a580e69124
def cn:=u 20 15 0x1040120a82504840044690367101490000a3010cb026d2156d2224d223cd229cde004ee01c
def co:=u 13 2 0x232548e
def cp:=u 22 13 0x504a040120360200d82a09725e3080a8c242e3800b0e01a44101112401c970012be124
def cq:=u 22 13 0x104802c100180a80d40804602c1840107c0442340508d01e234258d201889856348124
def cr:=u 13 3 0x408a249256
def cs:=u 17 11 0x40d0402022682006100a88504516631362025140298264
def ct:=u 13 4 0x8034052d19698
def cu:=u 15 5 0x1010204042518c94158
def cv:=u 13 3 0x45722c9256
def cw:=u 13 3 0x401a31d260
def cx:=s 199 cc co
def _p:IntSum67.Proof:=(s 23 (u 20 11 0x301e04090070400f0a84e0445402657010580147802094004af12e) (s 47 (u 22 11 0x280a80a81006d0101cc070d00443800990b0205702595e15eb3c253be014) (s 76 (u 13 2 0x212d198) (s 58 (s 24 (s 56 (s 53 (s 82 (s 54 (s 18 (s 151 (u 26 18 0x22c0c80fb048045815011616c08b010822c32e0f202a045805011d80809c125e27e4068adc02237ac69112404444f80b12d401cbed00137ac124) cp) (s 73 (s 44 cu (s 48 (s 151 (s 50 (s 45 (s 79 (u 23 18 0x10190040540082d8020028041970110a829c04053c118bd80217b02646609c8cc679218b2390192730028e60582700ad691224) (s 46 (s 78 (u 15 9 0x119c404084c10ae216042c888920c9515a) J) (u 25 18 0x4e0240300a805b81903241001b02c80da01006d0b004280802dc0a816e16c16e0050b70cb877c4b04e025c27014f1938010fc004d17c022))) (u 21 18 0x1007c080a80409804c1082a0802016c108190880e84414442054351971c4029000a08401c8000248096a5404d72022)) h) G) (s 71 cw (s 199 (s 151 (u 25 19 0x1200c81200a809016c08e0060480cb82fc04c1f40a811e02109001406e804050c25e2d00111cc40b0e623488d00444da00e62c025b3984c1cc438e) (u 22 13 0x504a040120360200d82a09725e3080a8c242e3800b0e01a44101112401c970012be38e)) co)))) (s 43 cl (s 49 (s 50 (s 151 (u 24 17 0x4b2920620400790100a00a815e0321c10042bc0542bc1623400443800263c201443b0964db02057800a57802257832eaf0164) (s 30 f (s 65 (u 25 20 0x702001401400c81500a002205980c02cc0c818452415002c0b302a06800803f008820a01410504b09c80105980142cc1821662170cf40688642c5078164) ch))) (s 151 h I)) (s 151 (s 50 (s 44 cj E) h) i))))) (s 46 (u 30 20 0x5e602a017e8034075600502a140440a9700e82a5c0a20bae00702fd00520d4dc0603f28040109200405a2c26c172886905fa000c1b97c0b089fc1305a2c0141dba6026990a0012d16015c) (s 30 (s 151 (s 18 H (s 43 (u 19 18 0x20160404a08150106903021090321808834978902a121702804470080f0052432e680090009a412e58156) c7)) f) (s 43 c6 (s 18 cr (s 151 c7 (u 22 19 0x80a8020890140100505a82403e0a00484b02c12c690640962b00e8ac0a22b09b0ba0263b0011101307600a9ec42ea1095ab004e))))))) (s 49 (s 43 (u 23 19 0x780980f8200320a80c403824c0405080a0af03217c0884d0258af02815e0542bc2c4578a90b901624e004578014be006a0d0266d6156) (s 151 (u 24 19 0xf0320140a601e05401e0a801e1620780500800440920140ba0960e20040eb09014101e16c0261bf0201d101a1d12a53a22563de32e870022) (s 30 f (s 50 (u 26 20 0x1042a009802c05140481960940720a9031016a0f640804b80321a6814082a01e25c015097016225e8098aaa0964b800293332564ecc0a96c342e7c98592067022) (s 204 (u 21 21 0x40a8060b10500483c03c330361d019110990940204a39826098178010cc4786803a340511d0088e8098740543a8133a002a4c0552642e) (s 332 e c2)))))) (s 54 (s 78 (s 52 (s 151 w (s 30 f (s 43 x (u 24 20 0x504801a0400280a809d01e0a40121fe03226f01026f0962800222802563521303d90043fc03a3fc0a23fc1686900367f800a97901a9792a5d2023c)))) (s 66 (s 46 (s 151 (u 21 16 0x10130202a028088182a5100110900e848144242621580c120140b82606102c34197360011b02b91001a) (u 23 21 0xa02c01e54a0540480f05402d018072038204100528190bb01017612c528150a50b615e1842bc85c5a04c14a0052bc03a6180a0cbc011ae0ae4d8026)) (s 151 (u 24 19 0x509003c0a806009408c0320d219c11805411816c13804414401415002623000a23001a2302a526101e28809637802046025c4ec32e94c022) (u 25 21 0x3109404305403a42403840281e419c1180220a3c06851e54a2ac0501c180814c40c8d5804c75e18446e04b25909714c40a8a6216c5d20153af00ea60485d4c400a))) (s 30 N (s 43 (u 25 16 0x2605401601101980801ed0180fe011084c0b044005422028411c0980a0013088007044c2a42f501318001411a00090c4156) (s 204 (s 46 (s 50 cv (u 24 20 0x1301c0280a803a04008e0120aa2621180261b30321df0101df3982a826436605441003a4100a241a13043d0045780366cc00a78501a7852a5af023c)) (u 28 22 0xae04a017516a017528401b80a80232050024001404100a60cf401e12ee16c19f60321e1403a20fe0a2224c010328039833ec05448300364f5a25c56a80225ba800a6e6801a6e682a5906023c)) (s 332 e c2)))))) (s 151 J (s 30 f (s 18 o (s 43 cn (u 22 20 0x241280c0a80600481e0320bc0703c0540f05b0642561e002886130294000f0050410a71630106c0011f803691008a6d01a9b4a97f023c)))))) (s 46 (s 18 (u 24 19 0x600280640a80a00321010181400541940401c702c1c826c28000a28001c30803a3080a24542a472005079c124930130cda026d40004e4015c) (u 22 19 0x100a8054068220400b01402e0420bc0c84102c1781508e00a2b8a90ba26c2f00711803a460289b813070809a00004af08931415c)) (s 18 (u 23 19 0x40040180540310420f60402300c84d0160b601a1cc0883cc0708680a1180542302e0460a908e84a1ff00a43400918008a3012e690124) (s 43 (u 26 19 0x7801005a02a02530420af00b041a03211100984d902019881106f101c1e5c01080f01420d015083417020d0a9088709638540290682248340973138156) (s 30 (u 25 21 0xf04a00a05400e00f81f403c11600409081905600e82b01441ba0140dd04b078804869006c3d402222702912100289f40344fa2a52d31311a404f2d3009da34256) (s 151 (u 21 17 0x20a80380c028048560403403a1a0510d09b0721204d01e2a002150098ec0347d2a56319734013b48045ae256) (s 66 (u 22 20 0x40d80223c0182a00a0460a00c82e26c1401507e0a2280028a001c2c8610f10263c80116c02a7880e9f81308790ba40256a908938004e) (s 50 z (u 24 20 0x2601c0500a807404011c01215426c36603236b0363be0103be0965502646cc0546d623c82003a8200a283413087a0049b5026d9800af0a02af0a42e))))))))))) (s 151 (u 22 14 0xc2400e0400dc2a05101e2bc0a8af26a478111340264dc0518501076c08236004dac08b6b32e) (s 30 f (s 65 (u 21 17 0x201e030250202a020024770363c1352800e940144a0182550003104c1b204cee23c900024d804314055b242e) ch)))) (s 30 (s 18 H (u 25 19 0x49810029815022205218201d0c102886f24bc43402026a01314989c0b2e06462404435401b1d204c10f0038d5013c7aa002526013a93044965c00a)) (s 78 (s 52 (s 18 cb (u 23 20 0x300800802a02080c05e0320da0582201085701b0bc1681e0014418068ae11e1742702f00388c00e9180512a80266e0261000012e80275d0224)) (s 73 (s 45 (s 18 M (u 24 20 0x140a801b02804904005503408202c0aa19c0aa26814902015400c18601820803a2080a22440262b22702b60043fc1924b013085f15aac804eac8224)) (s 151 W (s 18 cf (u 21 20 0x202301c128101502627019819198150d406c8c03a4605126013930448cc00a6600e3508f1c404ce425a8a0025a04c348055a442e)))) (s 18 (s 44 cq (s 82 (u 22 14 0xa8068300a80c4030310421009606b0202306909a02c370258e6044434051232924f801230124) (s 151 (s 204 (u 29 21 0x3fb048021700a010b8e60101015009a6270091802209a601384d3065c2e270322e2702a197d00e8cbe8144b46e2925c4e00533d104c1a02c008d200036739012c4995806a4cac54ba40023c) (s 332 e y)) (s 204 cg (s 332 e y))))) (u 23 20 0x300800802a02080c05e0320da0582201085701b0bc0541e0014418068ae11e1742702f05248c00e9180512a80266e0261000012e80275d0224)))) (s 18 o (u 26 18 0xcc1001040a814b412057901416d00e85b40a216d09c06e003624404c0944000259c040c1229c37008f0e9a01c56380116d004e5b408923c8026))))) (s 78 (s 66 (s 49 (s 151 (s 50 c5 h) (u 23 21 0x501c0320400c02a04400a0bc0442680444d0140d2019201010460308a24019448042bc026658098d20151a40b13780048c00755700ab4800578c42e)) (s 30 (s 151 (s 18 H (s 43 (u 25 16 0x6202003ec0b029a0301900a80d200d0e300809344bc6ca03236501b2080111180038d9413c7ac0024b2055a590449b2800a) (s 50 (s 45 (s 79 (s 44 (u 24 19 0x304a0040a80800540802620900040a80360b019e0e803210003a1000a215013c1ad25e20004e2a40203602243620123a000a9d801ee04158) (s 73 (s 71 (u 23 18 0x1019002036008278020028058540d60201b208c3cc0987a80216d19e2e209c5c4591260c92540064a8028950639940ad44b224) cx) (s 54 E c4))) (s 204 (u 26 16 0x41c2a03230a6100408040504013a801052801417d00c85f403618e0040bab2562fa04f0e6700a4698e6179329e94c809bad1022) (s 332 e (u 22 17 0x180a80681081a0a60a8128620121a40c8690363484f0d229e3740b0e00143c0011140964f00299902669008a97698)))) (u 23 16 0x3a0941082a03912b0a801415012c4bc0c89781b17e0424bc278b400f99f0053420228280399200134e12d6a9026)) ci))) f) (s 52 (s 151 w (s 43 (s 18 (s 82 cp (s 48 ce c1)) (s 48 (u 22 21 0x60400240d8112300488f01a0a8088018260140a80b06d018288108b00323006716003a580289601686105821e00a93855a4e224a8c09af4004) (u 23 21 0x200a80600640c01101e8160562300b84bc1800e8300510601680c20301b80d83e0240ac0061584c03000286e11e15401c460008c2009a880ab510224))) (s 82 cd (s 18 cr (s 56 (u 24 21 0x200120260a809e0420f701010802a10b0941f101e28a19c2a00502d703246501a4652a54cc2565000265000965061845ae1685ae17060e42ea0c03aabe00a) (s 46 c0 (s 73 (s 71 (u 22 22 0x282a0122560c80484c19c18c0d8901743188f0ca032330040d01924100e9040a250409964006590639941686900124025c94808b1802ac610bb2800a) cx) (s 48 (s 50 (u 22 23 0xc0a804004816230058a942c0061105d0680021ac0d872032260298a003a280288ac0222b0958d623c3905a1040144405912829263409a0602a8190ba70160) (u 25 22 0x501500c80161139180ba807882014444e00627c81917885d0d2000869002635480d1e200a8fe0308838264468152a4806713e42d0d2a1607bc2173f808927c80153f003a)) (u 24 22 0x204a0050480080a802019c0a00140ac03a0ac0a20b601212c09615003618703420c23020c2a52a023c30e0523a02923ba27041800661c00ca80260ee804eee8224))))))))) (s 46 (s 18 (s 151 (u 29 20 0xe50ce013c02a00d4e02411400100904820053240d029a8018168d02c0f9411807e5807048fe03025e832e14c91310a6489a07ca001c6494124403002828918099569c00926a815c) (u 25 20 0x5a05403000481f806c1f823c11d80c09480b05880802ec19c1860c20c310b873c02045801c25d91818600e92ec00d248050aa80925fa009b000009e7815c)) (s 82 (u 23 20 0x28150088670118090410400ac0341806903700e0770341100202208c0550160cc00c1dc4c43b89a0880071b02243e804c820141630025c015c) q)) (s 56 (s 43 c6 (s 18 cr (s 79 (s 73 (s 44 cu (s 71 (s 48 (s 50 (s 82 (s 151 (s 45 (u 23 20 0x40640100e80202a0040a200865c020028058540d60201b208c3d40107a81317104e2e22c85c4679260c92540064a8028950639940ad44f224) ca) G) (u 27 22 0x25825006404600f015002e05902b10b8109419221e8008457c0c89a601b1490224296033c5340970ac20ce1d5c03a3ab81448af815134c11e280c01a501854aac200195840c7457c00a)) (s 151 h (s 82 I (u 26 22 0x6099004b04801402a00fa0160eb85c0bf40042fe8648c6f03234800d8da822438f0678ed025c3eb067153003a54c02898de05469008f1ba601a6e98a95e5e006797863b1bc00a)))) cw) cx)) (s 48 (s 44 (u 15 5 0x10102040458180f4158) (s 151 (s 54 (u 23 18 0x1000a0201600501500ac100340b60af03217a0843d80e87b05115e0543400a0718cb8ff80529c29298000941808a8b013518258) (u 24 19 0x570a81b700a1ca0a61df04221532e23d03226526c36000439119e3c001447a0545342926032566df03a6df0a275416089e22499404ea88026)) (s 82 G (u 24 21 0x1c19c05c0a809c02a16804e18904a1f503229801a2982a52d00042f019e30c2923ea0543ea1704441844580144901604e042e7d400a88803af18026fd0224)))) (s 151 (s 54 (s 50 (s 44 cj E) h) c4) (s 82 i (s 54 (u 24 20 0x1a00402425c02a0a80370a607a04409001410e2561b30322140102441842b919e31209636605436616c38e02646405048803a62700a62f02a87342e) (s 53 (s 50 (s 45 (u 21 20 0x854014048500642a0261504b0d4250a00a85026c2f80818c0a8c685c8619e4380f28002940074a00a2760ad47495a5e4494004e) (s 65 (s 204 (s 70 (u 26 23 0x300a801a80c80d405403588c00f001606100781a800a0e2c0d8455026178067871623c1dd00207e0398234098092018c27b09b09f62a52b000e8ac00a22de80a8b7a42e9ec013b370256) (s 198 (u 23 19 0x42a00280b02a02605412c0b40701d80d0631840c685c2c86705f8cf0d90a21b24d84b89689a84a17838c33e0746cca9678027734256) (s 326 (u 22 22 0x482a03825a1080784a25c1c05c0780322000e8800a22dc098d40463c01512819e5a40d97616478002a0622488098220398888022222a5889632d223c) (u 21 21 0x30a80780303da3028064142a51180d0a0150a00145f2923c0c11f8098fc7308d2604e0112805c162054e11649212d4a50baa233d9f050)))) (s 332 e (u 22 21 0x60a80780482d0100b425841032104a485a1821690b88205433c010dc1703f00d90400a4b059138022538969a32a568da61a819e7e08f244050))) (u 24 22 0x200a80362300362a504c01e05004405b17006c00610902615d16a16c1641b00221b003e2070362560323600043a242e40e23c4512824ac05450809469602a95800a))) (u 21 22 0x815014016121490d08c06c4b848032248b51a0018d00a07602a4802a2405c128448a80265404b2f80699a308f22a5900056310bb244c99a03a)) (u 22 21 0x20a800c048070160d0140540261502587e26a290970bd0323190b92301e4cc069332a55106117a0545e85c17c2246c42520219ca200eaf400a))))))) (s 44 (s 151 (s 204 (u 25 19 0x1c1000641500f301209881909880e84c40a82620a21311970ac895856453c41a02c262005151808104c02082639853c011313806ab2803da22158) (s 332 e (u 18 19 0x10a6042a03012180c8c03a30150c0a230cb8d25634a78f01044259500454029502c68561b01ecc08bf698))) (u 22 20 0x1c2a01f00408c0486004e1b85c0861842480c89d0222d82890701041c2591301e490151260264e0561c203a82495a2f02a92002ab542e)) (s 71 (s 151 (s 54 (u 26 20 0x1740480780a805a00e81680a207ec10020d032087808027e00609f804027e18e0ac85b041a0541b30cb883400a2128960ac825c2b20a78fba0044ec009a724022) (s 73 (s 45 (u 24 20 0x270120500a81690402b226c2b70322bc0222bc32e32219241a15a49000649001049018e56e05482003a8200a2a4e004ac804eac8256adc00ad20026) ca) (u 25 20 0x4585402aca783be08025d26c1930050e900c879c14c3d80042759971b10050dd80447480543e614925d013934a0749a50a250f92b3980019cc031d6ce026))) (u 24 21 0x2e0a807a19c1190a614c0142980102bf0322ca25632800435818439329e57e05457e1706b003a70a00670a18e78c0267b100a89825cb2702abd8022e7f42e)) (s 199 cc (s 151 (s 204 (u 24 18 0x2700404f0a812604015d0a61bf0322550142e500a32b25632b29e37e03a37e05437e0a237e32e4a748e4ba25850f398cf6026cff022) (s 332 e (u 25 20 0x24054013810821807410c0a208d00904ec0c82b404c16a17011900808c82584ec0a83de01e1f019712780289da0585a825c2d414f2408011d8ed314d8022))) (s 82 (u 19 15 0x42a0212c05012140582869078080f01e1e12c58098d14f1b0045a4acec0a9da1761022) (s 48 (u 22 21 0xb0a80380d81c23c0bc9583200a1e80087a032230a7890184248298ed0143d0150f41703ed2392003a640971b7022700099df02a9bd0ba8b160) (s 204 (u 21 21 0x50a80681b06404834478520322a80f164980b8308652563c808208a79480a8a41705c01d314099a47312025ca40055e40aba2045d542e) (s 332 e (u 22 22 0x282a0110260c8048a40322a8078b20042e0610b842e328958f20103c82590429e520151481705c00e9930369009729000abc8a96f2698c988f3a2022)))))))))))) (s 73 (s 45 (s 18 M (u 26 21 0x1c0a800f010005001201f80600ee19c061809818902c06a80402d803a0b602882f00340e1803039801c10748c042000417809a060615a20e80388b82708b8013a2e0224)) (s 151 W (s 82 (u 23 15 0x400880801f0280100701502d01287a8160f51a43480386c0010dc00a1e00964904b4f100a9e2217746026) (s 18 cm j)))) (s 18 D (s 82 (u 23 21 0x20060180880602a0230d204e0100d40901d00503e816082034118074230288529180c000c2084d0520038c8138190292400008a8809b20027640224) j)))))))) (s 49 (s 30 (s 151 (s 50 c5 ci) f) (s 43 (u 24 20 0x2802204c0a809603609702c0b00140b40440c40400d419c10003212c23c1c50182000542001622580963cc04c40000a4340504600045c8026c0c156) (s 18 cr (s 50 (u 30 21 0x1a904a009902a002a804405cd40c823980500aae02502e6a0540b9a858838f419c112609584730096147400d857c802017350028741c02a1d070a1086fc01e28e808f0e8380385d00008a6680164) (s 151 h (s 82 I (s 204 (s 69 (s 53 (u 23 21 0xc0a803606c0d88f01e00904518a0b22d42500406600f0e01621fa4c84300c89c0511c203a3ba04c7e0e610c02a32402275c098f400aa1800546e42e) (s 65 (u 20 19 0x2036020a80423c0a0120e18a2201e2926a3200033162340a25003a520265400467182720107602a86022a204cc242e) (s 48 (s 70 (u 14 10 0x402101e462918c49a92a580ea19c8893264) (s 198 (u 27 18 0x2d054006001202c408013d8890393217089804c118a4d4249014049600f0c003981d603383b100987f58c510a42a5214871846d0040feb01d417d264) (s 326 (u 22 23 0x926a0342a0240001cc140bd1623380c8dc026374078df03a37c28946036524021492a55256318a012670152220049ed0ba8104ca100aa8c23cce002b67022) (s 55 (u 23 20 0x28150178250900b112c19c29c028564098d90091de0323d403c7bc0d90402827816e538504d20e61de02a3de23c7bc85d04008b3d01577800a) (s 62 (s 68 (u 17 16 0x81b088f0804c402a201910628a310803a40262015102c4842e60083058182f9000a) (s 57 (s 59 (u 21 18 0x21500f02a0880f0681405404c2a3981f00810c088a42ec5418a31a171f8068fc54a9f0145401d2cc5816e099cd26e) (u 22 22 0x102a0140120f067045026188078630361a01408103229c9d8a80043180a8c623c3190b8d0022358001020544085894e0065380694e68c81002ba0172)) (u 21 23 0x182a03606c1c1620f0000780183c0341e68c140190d00e8681443623c24944140150cc03c680504c013280029744e4c204c7e0026280ab1485d92022))) (u 21 21 0x50a80493e0640484c0a03b036240b11480c8aa03c590042e01d170288ec478790103c9cc25c099480a90304ca400553c08af20557942e)))))) (u 22 21 0xa0a8048a08320121781407f036240588a40322980e8a60a22a8078b22603c8040fe23c49409948054690e61e204ca4002a9e022b810baf202a)))) (u 21 21 0x50a804932064048442c42628a1b01d1380d8a40645501e2c8021e4040f2730820a2420132708f1480a90304ca400553c08aa685d7902a)) (s 332 e (u 25 21 0x1826402582401402a01f40241700501d70b110900789320645180042c201d1610288db80206dc09649902a34800d9ac00990400229320054f40a967a0d31a4023c))))))))) (s 52 (s 151 w (s 30 f (s 54 (s 73 (s 82 (s 46 (u 24 18 0x401c00803a0082840180a20182620700a81560261a425e1a80442280122b902c2b91a42d002230005034015c79442e79c02a870004) (u 22 20 0x202a02702c09c69028012150240700941e05b0a40323400e8d00a2380670f801e40809948168540259e00227809727c02a9f10ba9000a)) (s 43 x (s 71 (u 22 22 0x282a0122560c80484c19c18c0d89016c3188f0ca032330040d01924100e9040a250409964006590639941686900124004c94808b1802ac610bb2800a) cx))) (s 18 D (s 82 (s 43 cl cd) (s 46 (s 43 x (s 50 cv (s 63 (u 24 23 0x903600a0a801223c01a03403201203405206800c1040a213826219817e19b0261a40041aa2641b02301b02a51c42921e419c23402a3600063cc42e43403a99615ccc6224) (u 24 23 0x280a804827e0720320c80120e41680e819c1c800a2082922922302922a530b03632c26235401038003a3850264100a252400661623c69000496242e9aa02ab00224b9015c)))) (u 22 21 0x204a014120080a80580482019c1300105e16c1e007885032280040ac03a2b0288e00964285a1500365e00897825c83006a0c2a585002aa023c))))) (s 82 (u 25 22 0xa015008804004e01003800d024009c1c00521778160bbc6905f004c38000c1c000a11280d88a803c48801241005122508f13300549982844f01362c400e1820009210022) (s 50 (u 25 22 0x2002001009600d82000902a013202409d03209d0b405b00b042603c26e26c13a0050c400d864a1203a80a22221521688010c4047875402a3aa1422c000e1d50045398164) (s 18 (u 13 4 0x8114132249264) (s 46 (u 24 22 0x626400a0a800f04202301203419c08701a0b70100e603a0e60a211f00c1310341860041860361da2302612a526205230c23c31d01c34826c3b400ed1a15cd1a224) (s 56 (u 25 21 0x1826402582401402a01f402417019c1780020eb85c09b803c5510323120081bd00e8de81449040965510b434800d9da0044ed025ca4400d5220a96a88015a4023c) (s 204 (u 24 23 0x280a804828406c27009004e0b801e0c80120e819c1322301322a51d203225b0362640062c039835401038003a3a41683d00044100a24350264b623c74800aac242eb0a02a) (s 332 e (u 25 23 0x600a803050804b04802805403e80482744e015819c1341180b740c882012c4582242440271340018b742d063001036201d1bd0288fc8008b7400a69001b47f1a628c854ba4023c))))))))))) (s 30 N (s 73 (s 43 (u 30 23 0x3ae040013a02a014da028099f06482a9b02c0b4b867031660200cea80d03a26230116ac0605a5c00c19d5098867542681d13003878da0361fe40140b69c02a2da70a10bd9004c31ad0010f1b423c5b4e00e329e8156) (s 151 c3 (s 82 i (s 18 cr (s 46 q (s 56 (s 71 (s 50 (u 24 22 0x100a80470100500140500a60a80320fc19c1500541500a21600041b000a1d70202302562751922a003632f00632f18e3b802a3b828454023c6200389a0022ee0164) (s 55 (s 51 (u 24 22 0x504801a0400280a81a91661fe0322461922ae0143fc03a3fc0543fc0a24bc01064800469003676a00676a18e7f800a92402292425c924264b2201ab222a5d2023c) (u 23 22 0x705406626613e06c2f06708900913e23c2882e0530648ac01916c03a2d81445e0018bc0c71ad0264442dc9300115802a2ee0225dc4b90b00aa1621756000a)) (u 22 22 0x282a01226e0c80484c19c18c0d8901703188f0ca032330040d01924100e9040a25040996400659063994054690012520229489731802ac610bb2800a))) cx) j)))))) (s 18 D (s 43 (u 29 23 0x12601200e401500c0803407bf81603e6803023be03015680200c080150604098830204d018102840c5b003072788c0410c01c2160044115101b0a1400506040070454423c285000214d10a4a22e04494190156) (s 151 c3 (s 82 i (s 46 q (s 56 (s 79 (s 44 (u 17 16 0x80d040c8254a205418080c25080144262280f180e8c144619e50ac3095a009d0224) (s 65 (u 23 20 0x808c0242a0108090470320c40a02381506d14911c00a2ec0085d8098d214224e01a49c54a9440e96f12c36742ea1630547467acc85162e25c) (s 54 (u 22 21 0xa0a8048a08320121781407f0362405b0a40322980e8a60a22a8078b20043c8040f20963f88f125026520151e225ca4002a9e022b810baf202a) (s 50 z (s 70 (u 23 20 0x14150070a080f91803200006402c0d8a943581606c01e19c04c4100e88205111a0082404d8560630d20021a605034c33c8c90b927015626264) (s 198 (u 24 19 0x30400040a803601403b01e04701205402c0680500bf03416f09017e26217e26817e2a527a38c2c60022fc00c2fc04c3680043cc02295c264) (s 51 cs (s 67 (s 55 (s 326 (u 22 21 0x304a0102a0250320c80784819e1281504e26c1a06187c022228048900042500289803a260288a80364309715023c548021522a554963244264) (u 21 23 0x42a01e85c1101e0f81107c0c84833c2a0041501b0cc0687c0a83e0a2249331508f0c85486504e331421d40a8f80148e0384b80025c0192ed19fd16e)) (u 17 11 0x40d0402022682006100a8850451863136202514029826e)) (s 55 (u 23 21 0x60a803c14c0900881a00f05019c0c0000210010440270a103215a50c3106787901c0fc036234054468a109e00b1420542841447e08f1150054f016e) (s 60 (s 48 (u 22 21 0x80a80789b02419e0a00482e0361708f06b0321e45e08801e358150f403a3d028922026540011ac00a790581f40228f0972b426eaf00aabc42e) (s 326 (u 21 23 0x142a0120a00926e0680f0740f8484602e0321781112c0a89685c5c03a2e02a1702892202c91260490092e002984010d20046901b4296325c54ba423c) (s 77 (s 204 (u 22 22 0x202a00c292088a942868c0a85e0350360e06783c0941288c06a23c1c0890840322f00190803a420151080a246c0995039868066a1000aab80aaae42e) (s 332 e ct)) (s 204 (u 19 20 0x2150080d021340426c0a02420030792e1101e2a04c540d8d0282a23c54730e40a9c9373942e7a0210c08a89305c29a) (s 332 e ct))))) (s 57 ck (s 68 (s 63 c8 (s 204 (s 48 (u 22 21 0x31880102a00601a018a94140120f05c0782242a0e60ab0262b0078ac0322d0678d019c3c0970f81604700e91c0a25601519202a6490bab000a) (u 22 21 0xa0a80489f8320120e81407e1701fc0d8a40322980e8aa01e2c8980ca0a23c8040fe23c49409948054690e620625ca4002a9e022b810baf202a)) (s 332 e (u 21 23 0x142a0120a0092720680f0640483a07c24230170190bc0886212c480062581512d0b8b80745c0542e0511e404142008b800a6901b429a625c54ba423c)))) (u 21 23 0x182a01c4600e2a50d0190700183c02c220361a01d0d0150681443a0002211e124a209403c5219e34005244099740a0ba272680113f0012f80557c42e))))))))))))) (s 54 (u 22 21 0x60900202a028012110a785f0361e05b0820322200788c03a230288920042f8040be0962f88f0f1026410151e025c82002a5a02a9690ba68022) (s 50 z (s 204 (s 65 (u 21 21 0x50a80c8090986085006c2f264240b81408f0a40645501e2c8021e4040f27308203a410512901515404d4800aa781153c972f20559f42e) (s 55 (u 24 20 0x1e0a809601216419c1b017021d02622401029e0322b001e2cf03630c29e35616e36a25c38c2824ec39853c05459e23c5fc42e98202298802aa7800a) (s 63 (u 23 21 0xf0a80960242c86705e80d0bd2a522402053c0c8ac00f18629e38c2fc7849b93b01327639853c0a8a785c1c601d40702a9820454f002aa092e5cd42e) (s 57 (u 21 21 0x50a8038b8064048365044127e2901914c5c8aa03c59004348131a40d8f202079398410512901519a4b8d223c8ea1752002a9e0457902a) (s 62 (s 64 (u 20 21 0x20a80a0120a094131802201e230362a17c2c170300323403a340a2440264623c543985e01060054860228625ca602aa642ec000a) (u 22 20 0x302a03c0121140d84c1701900c8792801f00e87c0a22288f0bc29e320150cc01e4e09c93a026640029f80049a09732802aca10bbe0022)) (u 21 21 0x50a80493e0640484c53c3b036240b81480c8aa03c590042e01d170288ec478790103c9cc25c099480a92925ca40055d408af20557942e)))))) (s 332 e (u 25 21 0x1826402582401402a01f402417029e1d70b810900789320645180042c201d1610288db80206dc09649902a34800d9da04b91b00229320054f40a967a0d31a4023c)))))) j))))))))))) (s 151 J (s 30 f (s 18 o (s 43 cn (s 49 (u 21 20 0x1021010048081500601e038530640c8640a8321621e01b118a709a0145d050340131ac130f04787e0104400238c0a9c685d25022) (s 82 i (s 45 (u 21 15 0x502a07c088460462800e1a00014204caf036680ad3a8052bc0555e23caf14e5790bad40218e004) (s 70 (u 24 17 0x1c04a09e2300d60a836f00842c04449a0144ab18c5492a554b29c5e80365fc00062e02a62e42e934004bd023cd0325af9b01c) (s 198 (u 24 16 0xc04003c02606e00c06e0420780a80cf02c11e03611e29c11e2a523c23c2440442aa01438b38c5240048e401c95a25a) (s 56 (s 326 (u 26 22 0x1700700800a8024011816a03207d88c02d40540b505c034d02616a00288c029c2d40140c6a02a31a90b8ce4008434163112303646000011a00124b18a954700045a8008a24623c) (s 53 (u 23 21 0x70a80180640601500c0b8023006046d180c00282b01f0600500e854a22c0004b80d12301c24c0084980989a81518016a56a85ccd0a71f992b509022) (s 50 (u 25 20 0x905302882a02700001c204a0ef01909480f84a409c3bc0541de0b810080509c84d474200a3fd81b2d490b9878008e320107fb11e40d80aa2842c9299026) (s 54 (s 46 (s 52 (u 23 22 0xa0540242640580981080c82711804e2a50c80242105a0420b609c0061c0000420028b781b17029c3b204c8201414e0082de23c6900090f008a6f0154de42e) (s 65 V (u 24 22 0x280a804828205e0340bc2680c801210426217800e1a22301a22a51cc0061e80001e801c29829c31d0263730364100505140106900046e623c82015c89242e8da02a))) (u 21 20 0x285402499022000190121201909c078900a84816c2901b170a710004c82050480052908f14e020a725c6900252c0aa9685dab022)) (s 46 (u 23 22 0x1005402c0060900841580d02c0090ac0521584d83988c07315290c0003380386800390d81b23029c52a04cac0141c000843623c8740550e90ba5800256015c) (s 52 (u 24 21 0x1b26a0270a805303a0530a20c301214503217201e23717024a29c27703628a1683a30503ef0264ee23c50001051400a53925c666004a2742ea4202ac7f022) (s 65 V (s 51 cs (s 66 (u 25 21 0x3001e04401f03002a032a4cc2ba01216400d0b20a948600844c402a2920081490258d82064a9805056e0c23608151b042e0fa042e8fe00256e00eada8015720026) (s 55 (u 25 23 0x102a001606401605400b0b800b002807885c06803e04f00e02a001015006c15023c0e214e0b400886b24cc42828423201517a0138d8c00c6c62a436334621400e149c0016e016e) (s 60 (u 22 20 0x10070060a8078048210340c0040422681089b0490361fc5e08400c2488f09c0502cc098d429c3f00112e25c7000a9c042e99808ad226e) (s 57 ck (s 73 (u 21 20 0x28540249c822000190121201909c648900a8481702901b170a710004c82050480052908f14e020a725c6900252c0aa9685dab022) (s 62 (s 63 c8 (u 22 23 0x50a80641384b42e1e8a487d0342080f8d20043480d8e32a43e89a0fa26c4440693917c5089f9610106340a99e29c6908f1db0147d0039f468ca100e2ed022)) (u 21 20 0x28540249f022000190121201909c078900a8481702901b170a710004c82050480052908f14e020a725c6900252c0aa9685dab022))))))))))))))) (s 46 c0 (s 53 (u 23 19 0x880e81105102227004a1501380682715287404a11009c45c050ac80025502a4e4008ba85a9e480e53f42ebb604584809b3192b70c29c) (s 50 (u 25 20 0x3700302882a01504600a82a507100703881083ac09435600021c00e12900a89484d451001436481b2880011530020d9223c8c10274608592304449207026) (s 326 (u 21 21 0x50a8049320700984c07c2b0001580b13c070a44605c03a2e0511709c1060548342e490092916316c06cd20047b152d04892ce09d6c23c) (s 52 (s 67 (u 22 21 0x10a80480701301a04ca941a03a068288260340a80102a026118a704c0521846186302a18d0b86627019c040890222249709800c2f405221264) (s 55 (u 22 21 0x60a801889012012080a90220420ec0d84b0321600f85e04e1d88f0792861f4098961682585d0b80042f0068dc000370018dc68c42802ab616e) (s 61 (s 204 (u 21 21 0x40a8063460400702c54a1c0220e12e080a7044460230362311e1385e8a000c6803a340511a09c10a04ca4012541cc5180aa8c85dbc26e) (s 332 e ct)) (s 57 (u 20 19 0x20a815026280102a2302a2a52e27a3201c3403e3f0364802a4842e5201454004540067e23c92000ca224fe04efe172) (s 64 (s 62 (u 18 18 0x88c022a50c0984006180a86032190b8c01c305a0c17440a7110365025141806002a223cc05f38010) (s 71 (u 25 23 0x500780a015009027c05e13806400484a831c26003e1300270a080c853c46029e2a527f81b14105a0b800745c00a23c80031e4004104204c9fe23c50400534800129e40554f242e) (s 199 cc (u 23 23 0x502a01213e0560320c80242412384c01f0ac1681884e03c88c07915295800a2ca06c5c00e8b80511e30263c800c7900412a1122ca23c5d809cd20012790154f242e)))) (s 79 (s 80 (u 23 20 0x615003c0480c91802d02a05a85c0c80001900307e0040fc5002100684e95295019e30003c6780e8cf05119e27039a4e4bf86825582774b224) (u 21 22 0x81500a2300515285001828020140120a1400780c8484e42d0361e0b40f05d0b4478602a0338131e002950008ac19e680114280aa1485d14050)) (u 21 21 0x60a8051528580782c09c1e68c1001b0a08c068074340a21a1381008f0925006829e370001b80192604cba0225d1393f0013000558042e))))))) (u 16 11 0x100c101410341230168c201c22682270300e804e8224)))))))))))))))))) (s 82 (s 18 (s 45 (u 25 12 0x4982502880802281502c015a19212f10c46908680384b004431080d18f00b19200090c4124) (u 24 20 0x4603208c05408c2740bc00c0bc0140c40a811803a1180a213a25e1d404223003e23004e2980442d302c2d31a44b202653825a6c001c6ec124cf0004)) (u 21 20 0xc05406c06058064340441e8d21180b09c0204e01429005160150b04e85e0423600e27025960074b00a29e013580012c009d60224)) (s 151 (u 20 20 0x2042080a80a0320e01c0e02614054182741a0141a096200442600a2c03a2c0a22f02c31018322a56004e6032e720048e01a) (s 30 f (s 52 (s 78 (s 48 (s 18 ce (s 24 k r)) (s 24 (s 18 cb k) (s 18 c1 r))) (s 18 o (s 24 c9 r))) (s 78 (s 73 (s 45 (s 18 M (u 24 20 0x30400040a802219c04801405402c05901206803a0680a20a20040bf03417e2681d42a51e62742700002d00182fc00c47e19279804e79822486415a)) (s 24 (s 18 cf k) (s 18 cm t))) (s 18 (s 24 (s 44 cq (s 204 cg (s 332 e y))) (u 24 15 0x404800e09600f01802c0400600a80d402011323011802c1f00442260062262a42340143aa00443e292d20124)) (s 24 k t))) (s 18 o (s 24 c9 t)))))))))))
end _IS158_0
set_option maxHeartbeats 140000000 in
private theorem tree71haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (F0:0≤ i-b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (t:0≤ yy)
 (b2:0≤ -g∨0≤ -yy)
 (q:0≤ -l+2*s-o)
 (h1:0≤ -d+o-z+i)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (c8:0≤ yy-g∨0≤ -2-yy+g)
 (b6:0≤ -1-d∨0≤ d)
 (d7:0≤ -d∨0≤ -1+d)
 (c3:0≤ -rA∨0≤ -2+rA)
 (e3:0≤ -4-k-2*z∨0≤ k+2*z)
 (P:0≤ -i∨0≤ -1+i)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (k1:0≤ -rE∨0≤ -2+rE)
 (x9:0≤ 4-5*R+T∨0≤ -8+5*R-T)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (q1:0≤ 8+yy-g+rA∨0≤ -12-yy+g-rA)
 (r6:0≤ 8-4*yy+4*g-xr-4*rA+rE∨0≤ -12+4*yy-4*g+xr+4*rA-rE)
 (x3:0≤ 40-k-2*z∨0≤ -44+k+2*z)
 (z9:0≤ 52-k+2*a∨0≤ -56+k-2*a)
 (A0:0≤ 56-k+2*z∨0≤ -60+k-2*z)
 (D0:0≤ 12+yy-g+rA∨0≤ -16-yy+g-rA)
 (E7:0≤ 4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -8-4*yy+R-T+4*g-2*zz-4*rA)
 (E8:0≤ -36+l-2*a-o-2*g∨0≤ 32-l+2*a+o+2*g)
 (x7:0≤ 4-R+T+xr-rE∨0≤ -8+R-T-xr+rE)
 (z7:0≤ -4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4*yy+R-T+4*g-2*zz-4*rA)
 (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z)
 (z8:0≤ -32+l-2*a-o-2*g∨0≤ 28-l+2*a+o+2*g)
 (w9:0≤ 4+3*yy-R+T-3*g+2*zz+3*rA∨0≤ -8-3*yy+R-T+3*g-2*zz-3*rA)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut2:0≤ (-7)-(R)∨0≤ (R)-(-6))
 (pluscut4:0≤ (-1)-(d+2*R)∨0≤ (d+2*R)-(0))
 (pluscut6:0≤ (-2)-(v-1*g)∨0≤ (v-1*g)-(-1))
 (pluscut9:0≤ (3)-(d-1*g)∨0≤ (d-1*g)-(4))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0≤59*k-42*l-15*s+20*a+34*d-17*o-5*z+244*i-42*b+52*yy+26*v:=by
 by_contra! bad62
 exact IntSum67.M71.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  _IS158_0._t
  _IS158_0._p
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨F0,⟨x,b1⟩⟩⟩,⟨⟨B,N⟩,⟨d8,⟨b5,I⟩⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨d5,⟨C,g5⟩⟩⟩,⟨⟨p,⟨a2,t⟩⟩,⟨b2,⟨q,h1⟩⟩⟩⟩⟩,⟨⟨⟨⟨L,e5⟩,⟨Xh,⟨W,c0⟩⟩⟩,⟨⟨M,h⟩,⟨F,⟨c4,d4⟩⟩⟩⟩,⟨⟨⟨J,g7⟩,⟨g0,⟨g3,G⟩⟩⟩,⟨⟨j2,⟨a6,s2⟩⟩,⟨S,⟨V,j3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a3,c8⟩,⟨b6,⟨d7,c3⟩⟩⟩,⟨⟨e3,P⟩,⟨B8,⟨j5,C8⟩⟩⟩⟩,⟨⟨⟨k1,x9⟩,⟨w6,⟨n9,l0⟩⟩⟩,⟨⟨q1,⟨r6,x3⟩⟩,⟨z9,⟨A0,D0⟩⟩⟩⟩⟩,⟨⟨⟨⟨E7,E8⟩,⟨x7,⟨z7,C6⟩⟩⟩,⟨⟨z8,⟨w9,plusadv12⟩⟩,⟨plusaug0,⟨plusaug14,plusaug24⟩⟩⟩⟩,⟨⟨⟨plusaug26,plusaug29⟩,⟨plusboost63,⟨pluscut2,pluscut4⟩⟩⟩,⟨⟨pluscut6,⟨pluscut9,plush1⟩⟩,⟨pluspolar62,⟨plusprev,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r71haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤59*k-42*l-15*s+20*a+34*d-17*o-5*(a%2)+244*i-42*b+52*yy+26*v:=by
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
 refine tree71haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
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
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex nc;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex nc;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r20 r8;omega
 ·clear * - prev67;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionHaX71
