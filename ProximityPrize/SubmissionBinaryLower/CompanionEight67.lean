import ProximityPrize.SubmissionBinaryLower.CompanionEight66
import ProximityPrize.SubmissionBinaryLower.CompanionEightPlus66
import ProximityPrize.SubmissionBinaryLower.CompanionEight63
import ProximityPrize.SubmissionBinaryLower.CompanionEight65
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67eight {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0≤ b)
 (n:0≤ -i+e)
 (a0:0≤ 1-e)
 (w:0≤ H)
 (r:0≤ 1-i-H)
 (c1:0≤ -H+e)
 (a1:0≤ a)
 (G:0≤ a-z)
 (V:0≤ z)
 (B:0≤ 1-z)
 (d2:0≤ m)
 (b6:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (A:0≤ -2*d+o)
 (b8:0≤ 1+2*d-o)
 (a7:0≤ -a-2*d+3*o+i)
 (b4:0≤ g)
 (a9:0≤ yy)
 (v:0≤ -l+2*s-o)
 (W:0≤ k+3*i+T)
 (L:0≤ 1+4*R-e+π₀)
 (N:0≤ 1+4*T+π₀)
 (u:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (U:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (b1:0≤ -2*l+4*i+3*m)
 (D:0≤ 2*a+2*i+4*R+m)
 (t:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (c:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (a3:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (S:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (M:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (d7:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (c9:0≤ 17*k-l-20*s+5*a+10*d-3*o-3*z+56*i-8*b+yy+2*R+4*H)
 (K:0≤ 22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+yy+4*R+4*H)
 (I:0≤ -R+T∨0≤ -8+R-T)
 (c0:0≤ -i∨0≤ -1+i)
 (b3:0≤ -yr∨0≤ -4+yr)
 (a5:0≤ -d∨0≤ -1+d)
 (c8:0≤ -2*k-4*b+2*xr∨0≤ -4+2*k+4*b-2*xr)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (score62:0≤ 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug52:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug77:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug89:0≤ -(xr)+(0)∨0≤ (xr)-(4))
 (pluscut9:0≤ (0)-(4*g-1*xr)∨0≤ (4*g-1*xr)-(4))
 (pluse63:0≤ 4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H)
 (pluse65:0≤ 4*k-2*l-s+2*a-3*d-5*z+17*i-8*b+R+H)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusnnI:0≤ i)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plussu:0≤ s):
 0≤15*k-3*l-13*s+5*a+13*d-7*o-3*z+50*i-24*b+13*yy+3*R+23*H:=by
 by_contra! bad62
 rcases pluscut9 with pluscut9|pluscut9
 ·rcases c8 with c8|c8
  ·rcases c5 with c5|c5
   ·linarith only[B,c5,c8,d4]
   ·rcases plusaug24 with plusaug24|plusaug24
    ·rcases b3 with b3|b3
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[D,E,a9,b3,b6,bad62,c5,c9,d0,old62,plusaug24,plusaug30,v,w]
      ·rcases plusaug52 with plusaug52|plusaug52
       ·rcases plusaug89 with plusaug89|plusaug89
        ·rcases I with I|I
         ·rcases a5 with a5|a5
          ·linarith only[a4,a5,a7,a9,b3,b4,bad62,d0,old62,plusaug24,plusaug26,plusaug52,plusaug89,v,w]
          ·rcases U with U|U
           ·linarith only[A,E,U,a5,a9,b3,b4,bad62,c5,c8,d0,old62,plusaug26,plusaug52,pluscut9,r]
           ·rcases S with S|S|S
            ·linarith only[A,E,S,a5,a9,b3,b4,bad62,c5,c8,d0,d2,plusaug30,plusaug52,pluse65,v,y]
            ·linarith only[A,E,S,U,a5,a7,a9,b3,b4,bad62,c5,c8,d0,plusaug26,plusaug89,w,y]
            ·linarith only[A,E,I,S,U,W,a5,a9,b3,b4,bad62,c5,c8,d0,plusaug26,plusaug89,w,y]
         ·linarith only[I,W,c8,d4,plusaug26,plusaug52,plusaug89]
        ·rcases S with S|S|S
         ·linarith only[D,E,G,K,S,a7,a9,b3,b6,bad62,c8,d0,plusaug24,plusaug30,plusaug89,pluse63,v]
         ·linarith only[E,S,a7,a9,b1,b3,b4,bad62,c5,c8,d0,old62,plusaug24,plusaug89,r,v,y]
         ·rcases I with I|I
          ·linarith only[E,I,S,W,a7,a9,b3,b4,bad62,c8,d0,plusaug24,plusaug30,plusaug89,pluse63,r,v]
          ·rcases U with U|U
           ·linarith only[D,E,G,I,U,W,a1,a9,b3,b4,b6,bad62,c8,d0,d7,plusaug24,plusaug26,plusaug89]
           ·rcases u with u|u|u
            ·linarith only[E,I,N,S,a9,b1,b4,b6,bad62,c5,c8,plusaug24,plusaug26,plusaug52,plusaug89,r,u,v]
            ·rcases plusintz with plusintz|plusintz
             ·rcases t with t|t
              ·linarith only[E,I,K,N,U,a9,b3,b4,bad62,c5,c8,c9,d0,n,plusaug24,plusaug52,plusaug89,r,t,u]
              ·rcases plusparA with plusparA|plusparA|plusparA
               ·linarith only[E,K,N,S,a9,b3,b6,bad62,c8,d0,n,plusaug24,plusaug30,pluscut9,plusintz,plusparA,t,u,w]
               ·rcases M with M|M
                ·rcases c with c|c|c
                 ·linarith only[M,U,a9,b1,bad62,c,old62,plusaug24,plusaug30,plusintz,t,w,y]
                 ·linarith only[E,I,M,N,S,U,a9,bad62,c,c5,c8,n,plusaug24,plusaug52,plusaug89,plusparA,r,t,u]
                 ·linarith only[D,E,M,N,S,a9,b1,b6,bad62,c,c8,n,plusaug24,plusaug26,plusintz,r,u]
                ·rcases c with c|c|c
                 ·linarith only[M,S,U,W,a7,a9,bad62,c,n,plusaug24,plusaug30,plusintz,plusparA,t,w,y]
                 ·linarith only[E,I,M,N,S,U,a9,bad62,c,c5,c8,n,plusaug24,plusaug52,plusaug89,plusparA,r,t,u]
                 ·linarith only[E,M,N,S,U,a7,a9,bad62,c,c8,n,plusaug24,plusaug26,plusintz,plusparA,r,t,u]
               ·linarith only[plusintz,plusparA]
             ·linarith only[D,E,a9,b3,b6,bad62,c5,d0,old62,plusaug24,plusaug26,pluse63,plusintz,v,w]
            ·linarith only[A,E,I,N,S,a7,a9,b6,bad62,c5,c8,plusaug26,pluscut9,pluse65,r,u,v,y]
       ·linarith only[E,G,K,a1,a9,b3,b4,bad62,c8,c9,d0,old62,plusaug24,plusaug30,plusaug52,pluscut9]
     ·rcases a5 with a5|a5
      ·linarith only[D,E,G,a1,a5,a9,b3,bad62,c3,c8,d7,plusaug24,plusaug26,plusaug29,pluscut9,y]
      ·rcases plusaug77 with plusaug77|plusaug77
       ·linarith only[D,E,G,a1,a9,b3,bad62,c3,c8,d2,plusaug24,plusaug29,plusaug77,pluscut9,v,w,y]
       ·rcases I with I|I
        ·rcases c0 with c0|c0
         ·rcases S with S|S|S
          ·linarith only[S,plusaug77]
          ·rcases u with u|u|u
           ·linarith only[E,L,S,a9,b3,bad62,c0,c3,c5,c8,d2,n,plusaug24,plusaug77,pluscut9,pluse65,u,v,y]
           ·linarith only[D,E,L,S,a9,b3,bad62,c0,c3,c5,c8,n,plusaug24,plusaug77,pluscut9,pluse65,u,v,y]
           ·linarith only[D,E,L,S,a7,a9,b3,bad62,c0,c1,c3,c5,c8,d7,old62,plusaug24,pluscut9,u,y]
          ·linarith only[D,E,I,S,W,a9,b3,b4,bad62,c0,c3,c5,c8,plusaug24,plusaug77,pluse65,v,y]
         ·rcases M with M|M
          ·rcases u with u|u|u
           ·linarith only[A,E,L,M,a5,a9,b3,b4,bad62,c3,c5,c8,d2,d7,n,pluscut9,r,u,y]
           ·rcases plusaug89 with plusaug89|plusaug89
            ·linarith only[A,E,L,M,a5,a9,b3,bad62,c3,c5,c8,d7,n,plusaug26,plusaug89,pluscut9,u,w,y]
            ·rcases t with t|t
             ·rcases S with S|S|S
              ·linarith only[S,plusaug77]
              ·rcases c with c|c|c
               ·linarith only[D,E,L,S,a9,b3,bad62,c,c0,c3,c5,n,plusaug24,plusaug89,pluscut9,u,v,w,y]
               ·linarith only[D,E,K,L,S,a9,b3,bad62,c,c1,c3,c8,old62,plusaug24,plusaug89,pluscut9,pluse65,r,u]
               ·linarith only[D,E,L,S,a9,b3,bad62,c,c3,c5,c8,n,plusaug24,plusaug26,plusaug89,pluscut9,r,u,v]
              ·linarith only[D,E,I,L,M,S,a9,bad62,c8,n,plusaug24,plusaug26,plusaug29,plusaug89,pluse63,t,u,v,y]
             ·linarith only[B,D,E,M,a9,b3,bad62,c3,c8,d7,plusaug24,plusaug26,t,w,y]
           ·rcases t with t|t
            ·linarith only[A,E,L,M,a5,a9,b3,bad62,c3,c5,c8,d7,n,old62,pluscut9,r,t,u,y]
            ·linarith only[B,D,E,M,a9,b3,bad62,c3,c8,d7,plusaug24,plusaug26,t,w,y]
          ·rcases plusaug52 with plusaug52|plusaug52
           ·rcases S with S|S|S
            ·linarith only[S,plusaug77]
            ·rcases u with u|u|u
             ·rcases a3 with a3|a3|a3|a3|a3
              ·linarith only[D,E,L,S,a3,a9,b3,bad62,c0,c3,d2,n,plusaug24,pluscut9,pluse65,u,v,w,y]
              ·linarith only[L,a3,n,plusaug26,plusaug52,u]
              ·linarith only[E,L,S,a3,a9,b3,b4,bad62,c0,c3,c8,n,plusaug24,pluscut9,pluse65,r,u,v]
              ·linarith only[E,L,S,a3,a9,b3,bad62,c0,c3,c8,n,plusaug24,plusaug52,pluscut9,pluse65,u,v,w]
              ·linarith only[a3,plusaug52]
             ·rcases c with c|c|c
              ·linarith only[D,E,G,L,S,a9,b3,bad62,c,c0,c3,n,plusaug24,pluscut9,pluse65,u,v,w,y]
              ·linarith only[L,c,n,plusaug26,plusaug52,u]
              ·linarith only[D,E,L,S,a9,b3,bad62,c,c3,c8,n,plusaug24,plusaug26,plusaug52,pluscut9,pluse65,u,v,w]
             ·linarith only[A,B,D,E,L,S,a5,a7,a9,b3,bad62,c3,c8,n,plusaug26,plusaug29,pluscut9,u,y]
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·linarith only[A,D,I,M,S,n,plusaug26,plusaug77,plusparA]
             ·rcases u with u|u|u
              ·linarith only[E,I,L,S,a9,b3,b4,bad62,c0,c3,c8,n,plusaug24,pluscut9,pluse65,plusparA,r,u,v]
              ·rcases c with c|c|c
               ·linarith only[D,E,I,L,M,S,W,a9,b3,bad62,c,c0,c3,c5,n,plusaug24,plusparA,u,v,w]
               ·linarith only[E,I,L,S,W,a9,b3,b4,bad62,c,c3,c8,n,plusaug24,pluscut9,pluse65,plusparA,r,u,v]
               ·linarith only[D,E,I,L,M,S,a9,b3,bad62,c,c3,c5,c8,n,plusaug24,plusaug26,pluse65,plusparA,u,v]
              ·linarith only[A,B,D,E,I,L,M,S,a5,a7,a9,b3,bad62,c3,c8,n,plusaug26,plusaug29,u,y]
             ·rcases a3 with a3|a3|a3|a3|a3
              ·linarith only[D,E,G,I,M,S,W,a3,a9,b3,bad62,c3,c5,n,plusaug24,plusaug52,pluse65,v,w]
              ·linarith only[G,a3,plusparA]
              ·rcases plusaug89 with plusaug89|plusaug89
               ·rcases u with u|u|u
                ·linarith only[E,L,a3,c5,d2,n,plusparA,r,u,y]
                ·linarith only[E,L,a3,c5,n,plusaug26,plusaug89,plusparA,r,u,y]
                ·linarith only[A,E,I,L,S,a5,a9,b3,bad62,c3,c5,c8,d7,n,plusaug26,plusaug89,pluscut9,u,w,y]
               ·linarith only[D,E,I,M,S,W,a9,b3,bad62,c3,c8,n,plusaug24,plusaug29,plusaug89,pluscut9,pluse63,plusparA,y]
              ·rcases c with c|c|c
               ·linarith only[D,E,I,M,S,W,a3,a9,b3,bad62,c,c0,c3,c5,n,plusaug24,v,w,y]
               ·linarith only[D,E,a3,c,c0,c5,plusparA,r]
               ·linarith only[D,E,c,c5,plusparA,r]
              ·linarith only[a3,plusaug52]
           ·linarith only[E,V,a1,a9,b4,bad62,c0,c8,c9,plusaug24,plusaug52,pluscut9,pluse65,r,v]
        ·rcases S with S|S|S
         ·linarith only[E,G,I,S,W,a1,a5,a9,bad62,c8,plusaug24,plusaug26,plusaug29,v,w]
         ·linarith only[B,D,E,G,I,S,W,a5,a9,bad62,c8,plusaug24,plusaug29,v,w,y]
         ·rcases t with t|t
          ·rcases M with M|M
           ·linarith only[A,D,E,I,M,S,W,a9,b1,b3,bad62,c3,c5,c8,plusaug26,pluscut9,r,t]
           ·rcases u with u|u|u
            ·linarith only[E,I,N,S,a1,a9,b4,bad62,c5,c8,c9,plusaug24,plusaug26,pluscut9,r,u,v]
            ·linarith only[D,E,G,I,M,N,S,W,a1,a9,bad62,c8,n,plusaug26,plusaug29,pluscut9,t,u,v]
            ·linarith only[A,E,G,I,N,W,a1,a9,b3,b6,bad62,c3,c8,d7,old62,pluscut9,r,t,u]
          ·rcases M with M|M
           ·linarith only[B,D,E,M,a9,b3,bad62,c3,c8,d7,plusaug24,plusaug29,t,w,y]
           ·linarith only[A,E,G,M,a1,a5,a9,b3,bad62,c3,c8,d7,n,plusaug26,t,w,y]
    ·rcases M with M|M
     ·rcases plusaug52 with plusaug52|plusaug52
      ·rcases c0 with c0|c0
       ·rcases plusaug77 with plusaug77|plusaug77
        ·linarith only[D,E,a7,a9,b8,bad62,c0,c5,c8,d2,plusaug52,plusaug77,score62,v,y]
        ·rcases plusaug89 with plusaug89|plusaug89
         ·rcases u with u|u|u
          ·linarith only[E,L,M,V,a9,bad62,c0,c8,c9,d4,n,plusaug24,plusaug52,plusaug77,pluscut9,u,v]
          ·linarith only[E,L,M,V,a9,bad62,c0,c8,c9,d4,n,plusaug24,plusaug77,plusaug89,pluscut9,u,v,y]
          ·linarith only[E,L,V,a7,a9,b1,bad62,c0,c8,c9,d4,n,plusaug24,plusaug77,plusaug89,u,y]
         ·rcases I with I|I
          ·rcases S with S|S|S
           ·linarith only[S,plusaug77]
           ·rcases u with u|u|u
            ·linarith only[E,G,K,L,S,a7,a9,b8,bad62,c0,c1,c8,old62,plusaug52,plusaug89,u]
            ·linarith only[D,E,L,S,a7,a9,b8,bad62,c0,c1,c5,c8,plusaug89,pluse63,u,v,y]
            ·linarith only[D,E,L,S,V,a7,a9,b8,bad62,c0,c1,c8,plusaug89,pluse63,u,v,y]
           ·linarith only[D,E,I,S,V,W,a7,a9,b4,b8,bad62,c0,c8,plusaug89,pluse63,v,y]
          ·rcases plusaug30 with plusaug30|plusaug30
           ·rcases b3 with b3|b3
            ·rcases t with t|t
             ·linarith only[E,G,I,M,W,a9,b1,b3,bad62,c0,c5,c8,c9,d0,old62,pluscut9,t]
             ·rcases plusparA with plusparA|plusparA|plusparA
              ·linarith only[D,E,K,M,a9,b1,b6,bad62,c5,c8,c9,plusaug24,plusaug30,pluscut9,plusparA]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
                ·linarith only[D,E,V,a7,b3,b6,bad62,c0,c1,c8,c9,d0,d4,plusaug2,plusaug24,v]
                ·linarith only[plusaug2,plusaug24]
                ·linarith only[E,a0,a7,a9,b1,b8,bad62,c0,c5,c8,c9,d4,plusadv12,plusaug2,t,y]
               ·linarith only[D,E,I,M,W,a9,b1,b8,bad62,c0,c5,c8,d7,plusadv12,plusaug89,plusparA,t]
               ·linarith only[D,E,M,a0,a9,b1,b8,bad62,c0,c5,c8,c9,plusadv12,plusaug30,t]
               ·linarith only[E,V,a7,b3,bad62,c0,c1,c8,c9,d0,d4,plusadv12,plusaug24,t,v,y]
              ·linarith only[D,E,M,a9,b3,b6,b8,bad62,c0,c5,c9,d0,plusaug30,pluse63,plusparA]
            ·rcases U with U|U
             ·linarith only[D,E,I,M,U,W,a9,b6,b8,bad62,c0,c5,c8,d7,plusaug30,pluscut9,y]
             ·linarith only[D,E,M,U,a9,b3,b8,bad62,c0,c3,c5,c8,d7,w,y]
           ·linarith only[c0,plusaug30]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[c0,n,plusaug2]
        ·linarith only[plusaug2,plusaug24]
        ·rcases I with I|I
         ·rcases plusparA with plusparA|plusparA|plusparA
          ·linarith only[D,E,G,M,a9,b1,b6,bad62,c0,c8,old62,plusaug24,pluscut9,plusparA,r]
          ·rcases b3 with b3|b3
           ·rcases S with S|S|S
            ·linarith only[E,K,S,a7,a9,b3,b8,bad62,c0,c8,d0,plusaug2,pluscut9,pluse63,plusparA,v]
            ·linarith only[E,S,a7,a9,b1,b3,b8,bad62,c5,c8,d0,old62,plusaug2,pluscut9,r,v,y]
            ·linarith only[E,I,S,W,a7,a9,b3,b8,bad62,c0,c8,d0,plusaug2,pluscut9,pluse63,r,v]
           ·rcases t with t|t
            ·rcases S with S|S|S
             ·linarith only[D,E,M,S,a9,b3,b8,bad62,c0,c3,plusaug2,plusaug29,pluscut9,pluse63,plusparA,r,y]
             ·rcases u with u|u|u
              ·linarith only[E,L,M,a9,b3,b8,bad62,c0,c3,c5,c8,n,old62,plusaug2,pluscut9,plusparA,r,u]
              ·rcases c with c|c|c
               ·linarith only[D,E,L,M,S,a9,b3,b8,bad62,c,c0,c3,c5,n,pluscut9,u,v,w,y]
               ·linarith only[E,L,M,a9,b3,b8,bad62,c,c0,c3,c5,c8,n,old62,plusaug2,pluscut9,plusparA,r,u]
               ·linarith only[D,E,L,M,S,a9,b3,b8,bad62,c,c3,c5,c8,n,plusaug26,pluscut9,r,u,v]
              ·linarith only[B,D,E,L,S,a9,b3,bad62,c0,c3,c8,d7,n,plusaug2,plusaug24,pluscut9,r,t,u]
             ·linarith only[B,D,E,I,S,W,a9,b3,b8,bad62,c3,c8,plusaug2,plusaug26,plusaug29,pluscut9,v,y]
            ·linarith only[B,D,E,M,a9,b3,b8,bad62,c3,c8,d7,plusaug29,t,w,y]
          ·rcases b3 with b3|b3
           ·linarith only[D,E,a7,b3,b6,bad62,c5,c9,d0,d4,plusaug24,plusaug26,plusparA,r,v]
           ·rcases c with c|c|c
            ·rcases U with U|U
             ·rcases u with u|u|u
              ·linarith only[E,G,L,M,a9,b3,bad62,c,c0,c3,c5,d7,n,plusaug2,plusaug24,pluscut9,plusparA,u]
              ·linarith only[D,E,L,M,U,a9,b8,bad62,c,c0,c5,d7,n,plusaug2,pluscut9,u,w,y]
              ·linarith only[D,E,L,M,U,a9,b3,b8,bad62,c,c0,c3,c5,d7,n,pluscut9,u,w,y]
             ·linarith only[D,E,M,U,a9,b3,b8,bad62,c,c3,c5,d7,w,y]
            ·linarith only[D,E,c,c0,c5,plusaug2,pluscut9,plusparA,r]
            ·linarith only[D,E,c,c5,plusparA,r]
         ·rcases plusintz with plusintz|plusintz
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[D,E,M,a9,b1,b6,bad62,c0,c8,old62,plusaug24,pluscut9,plusintz,plusparA,r]
           ·rcases t with t|t
            ·rcases U with U|U
             ·linarith only[D,E,I,M,U,W,a9,b8,bad62,c8,d7,plusaug26,pluscut9,plusintz,plusparA,r,t]
             ·linarith only[D,E,I,M,U,W,a9,bad62,c8,d7,plusaug24,plusaug26,plusaug29,pluscut9,plusintz,r,t]
            ·rcases c with c|c|c
             ·rcases S with S|S|S
              ·linarith only[D,E,I,S,W,a9,b6,b8,bad62,c,c8,plusaug26,pluscut9,plusintz,plusparA,v,w]
              ·linarith only[D,E,I,M,S,W,a9,b6,b8,bad62,c,c8,pluscut9,plusintz,v,w,y]
              ·linarith only[M,S,W,a9,b1,b6,b8,bad62,c,c0,plusintz,t,w,y]
             ·linarith only[D,E,I,M,W,a9,b1,b8,bad62,c,c5,c8,d7,plusaug26,plusparA,t,w]
             ·rcases u with u|u|u
              ·linarith only[E,I,M,N,V,a9,b1,b2,bad62,c8,plusaug2,plusaug26,plusaug52,pluscut9,r,t,u,v]
              ·rcases U with U|U
               ·linarith only[D,E,I,M,N,U,a9,b8,bad62,c,c8,d7,n,plusaug26,plusaug29,pluscut9,plusintz,plusparA,u]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[E,U,a0,a7,a9,b8,bad62,c,c8,c9,plusadv12,plusaug2,plusaug26,plusintz,t,w]
                ·linarith only[I,N,n,plusadv12,plusaug26,plusaug52,u]
                ·rcases S with S|S|S
                 ·linarith only[D,E,I,M,N,S,a9,b6,b8,bad62,c,c8,plusadv12,plusaug29,pluscut9,plusintz,plusparA,u,v]
                 ·linarith only[D,E,I,N,S,a0,a9,b6,b8,bad62,c,c8,plusadv12,plusaug29,pluscut9,plusintz,plusparA,u,v]
                 ·linarith only[D,E,M,N,S,a0,a9,b1,b6,b8,bad62,c0,c8,plusadv12,plusintz,r,u]
                ·linarith only[V,c,n,plusadv12]
              ·rcases S with S|S|S
               ·linarith only[E,I,N,S,a7,a9,b6,bad62,c,c8,plusaug14,plusaug29,pluscut9,pluse63,plusparA,t,u,v]
               ·linarith only[D,E,I,N,S,a7,a9,b6,b8,bad62,c,c8,plusaug26,plusaug29,pluscut9,plusintz,u,v]
               ·linarith only[E,I,N,S,a7,a9,b6,bad62,c,c8,plusaug24,plusaug26,plusaug29,pluscut9,plusintz,t,u,v]
           ·linarith only[plusintz,plusparA]
          ·rcases b3 with b3|b3
           ·linarith only[D,E,a7,b3,b6,bad62,c5,c9,d0,d4,plusaug24,plusaug26,plusintz,r,v]
           ·rcases t with t|t
            ·rcases U with U|U
             ·linarith only[D,E,G,I,M,U,W,a9,b3,bad62,c3,c8,d7,plusaug24,plusaug26,pluscut9,r,t]
             ·linarith only[B,D,E,I,M,U,W,a9,bad62,c8,d7,plusaug24,plusaug26,plusaug29,pluscut9,r,t]
            ·linarith only[B,D,E,M,a9,b3,b8,bad62,c3,c8,d7,plusaug26,t,w,y]
      ·linarith only[E,K,M,a9,b1,b6,bad62,c5,c8,c9,d2,old62,plusaug24,plusaug52,pluscut9,plussu]
     ·rcases c0 with c0|c0
      ·rcases plusaug89 with plusaug89|plusaug89
       ·rcases b3 with b3|b3
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·linarith only[E,K,V,a9,b3,b4,bad62,c0,c8,c9,d0,d4,plusaug24,plusaug89,plusparA,plussu]
         ·linarith only[E,M,V,a7,a9,b1,b3,b8,bad62,c0,c1,c8,c9,d0,d4,plusparA,v]
         ·linarith only[c0,c5,d2,plusaug89,plusparA,y]
        ·rcases plusaug77 with plusaug77|plusaug77
         ·linarith only[D,E,G,a1,a9,b3,b8,bad62,c0,c3,c8,d2,plusaug77,plusaug89,pluscut9,v,y]
         ·rcases S with S|S|S
          ·linarith only[S,plusaug77]
          ·rcases u with u|u|u
           ·linarith only[E,L,S,a9,b3,b4,b8,bad62,c0,c1,c3,c5,c8,c9,plusaug77,pluscut9,u,v]
           ·linarith only[L,M,S,a9,b3,bad62,c0,c3,c5,c8,n,plusaug24,plusaug77,plusaug89,pluscut9,u,v,w,y]
           ·linarith only[D,E,L,M,V,a9,b3,bad62,c0,c3,c8,d7,n,plusaug77,plusaug89,pluscut9,u,w,y]
          ·linarith only[E,M,S,W,a1,a9,b3,bad62,c0,c3,c5,c8,d2,d4,n,plusaug24,plusaug77,plusaug89,v]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases b3 with b3|b3
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[E,M,V,a7,a9,b1,b3,b8,bad62,c0,c8,c9,d0,old62,plusadv12,plusaug89,v]
          ·linarith only[D,E,G,M,a9,b1,b3,b8,bad62,c0,c8,c9,d0,d7,n,plusadv12,plusaug30,plusaug89]
          ·linarith only[D,E,G,M,a9,b1,b3,bad62,c0,c5,c8,c9,d0,plusadv12,plusaug24,plusaug30,pluscut9]
          ·linarith only[E,V,a7,b3,b6,bad62,c0,c1,c8,c9,d0,d4,plusadv12,plusaug24,v,y]
         ·rcases S with S|S|S
          ·linarith only[D,E,K,S,a1,a9,b3,b8,bad62,c3,c8,plusaug30,plusaug89,pluscut9,plusnnI,score62,y]
          ·rcases u with u|u|u
           ·linarith only[E,G,K,L,S,a1,a9,b3,b8,bad62,c0,c1,c3,c9,plusaug30,plusaug89,pluscut9,u]
           ·linarith only[D,E,L,M,S,a9,b3,b8,bad62,c3,c5,c8,n,plusaug30,plusaug89,pluscut9,u,v,y]
           ·linarith only[D,E,L,M,S,a7,a9,b3,bad62,c3,c5,c8,d7,n,plusaug30,pluscut9,u,w,y]
          ·linarith only[D,E,G,M,S,W,a1,a9,b3,bad62,c0,c3,c8,n,plusaug30,pluscut9,v,y]
        ·linarith only[c0,plusaug30]
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[c0,n,plusaug2]
       ·linarith only[plusaug2,plusaug24]
       ·rcases plusintz with plusintz|plusintz
        ·rcases I with I|I
         ·rcases S with S|S|S
          ·linarith only[D,E,G,K,S,a9,b6,b8,bad62,c0,plusaug2,plusaug29,pluscut9,plusintz,v,y]
          ·rcases u with u|u|u
           ·linarith only[D,E,G,K,L,S,a1,a9,b6,b8,bad62,c0,c8,n,plusaug2,pluscut9,r,u]
           ·linarith only[D,E,L,M,S,a7,a9,bad62,c0,c8,n,plusaug2,plusaug24,pluscut9,plusintz,r,u,v]
           ·linarith only[D,E,L,M,S,a7,a9,bad62,c0,c8,n,plusaug2,plusaug24,pluscut9,plusintz,r,u,v]
          ·linarith only[D,E,I,M,S,W,a7,a9,bad62,c0,c8,n,plusaug2,plusaug24,pluscut9,plusintz,r,v]
         ·rcases t with t|t
          ·rcases U with U|U
           ·rcases S with S|S|S
            ·linarith only[D,E,G,I,S,U,W,a1,a9,b8,bad62,c8,plusaug26,pluscut9,r,t,v]
            ·linarith only[D,E,G,I,M,S,W,a9,b8,bad62,c8,n,plusaug26,plusaug29,pluscut9,plusintz,t,v]
            ·linarith only[D,E,G,I,M,S,U,W,a1,a9,bad62,c8,n,plusaug24,plusaug26,pluscut9,r,v]
           ·linarith only[D,E,G,I,M,U,W,a1,a9,bad62,c0,c8,d7,n,plusaug24,pluscut9,r,t]
          ·rcases u with u|u|u
           ·linarith only[E,I,M,N,a1,a9,b8,bad62,c5,c8,c9,n,plusaug2,plusaug26,pluscut9,r,t,u,v]
           ·rcases S with S|S|S
            ·linarith only[E,G,I,M,N,S,W,a1,a9,b6,b8,bad62,c8,n,plusaug29,pluscut9,t,u,v]
            ·linarith only[D,E,G,I,M,S,W,a9,b6,b8,bad62,c8,n,plusaug29,pluscut9,plusintz,v,y]
            ·linarith only[D,E,G,K,M,N,S,a9,b6,bad62,c0,c8,n,plusaug24,pluscut9,plusintz,r,u]
           ·rcases S with S|S|S
            ·linarith only[E,G,I,N,S,a1,a7,a9,bad62,c8,plusaug14,plusaug29,pluscut9,pluse65,t,u,v,y]
            ·linarith only[E,I,M,N,S,a7,a9,b6,bad62,c8,n,plusaug24,plusaug29,pluscut9,plusintz,u,v,y]
            ·linarith only[E,I,N,S,a7,a9,b6,bad62,c8,plusaug24,plusaug26,plusaug29,pluscut9,plusintz,t,u,v,y]
        ·linarith only[D,E,M,c0,c5,n,plusaug24,pluscut9,plusintz,r]
  ·rcases c5 with c5|c5
   ·rcases plusaug30 with plusaug30|plusaug30
    ·rcases M with M|M
     ·rcases b3 with b3|b3
      ·linarith only[M,a4,a9,b2,b3,b8,bad62,c5,c9,d0,plusaug30,v,w]
      ·rcases U with U|U
       ·rcases u with u|u|u
        ·linarith only[E,L,M,a9,b3,b4,bad62,c3,c5,c8,d7,n,plusaug30,pluscut9,plusnnI,score62,u,w]
        ·linarith only[E,L,M,U,a9,b3,b4,b8,bad62,c3,d7,n,plusaug30,pluscut9,plusnnI,score62,u,w,y]
        ·linarith only[B,L,M,U,a4,a9,b3,b8,bad62,c3,c8,d7,n,plusaug30,pluscut9,plusnnI,u,w,y]
       ·linarith only[B,M,U,a4,a9,b3,b8,bad62,c3,c8,d7,plusaug30,plusnnI,w,y]
     ·rcases b3 with b3|b3
      ·linarith only[G,M,a4,a9,b1,b2,b3,b8,bad62,c1,c5,c9,d0,plusaug30,v,w]
      ·rcases plusintz with plusintz|plusintz
       ·rcases S with S|S|S
        ·linarith only[G,S,a4,a9,b3,b4,b8,bad62,c3,c5,plusaug30,pluscut9,plusintz,plusnnI,score62,w]
        ·rcases u with u|u|u
         ·linarith only[L,S,a4,a9,b3,b4,b8,bad62,c3,c5,n,plusaug30,pluscut9,plusintz,plusnnI,u,v,w]
         ·linarith only[L,M,S,a4,a9,b3,b4,bad62,c3,c5,n,plusaug30,pluscut9,plusintz,plusnnI,u,v,w,y]
         ·linarith only[L,M,S,a4,a7,a9,b3,bad62,c3,c5,d7,n,plusaug30,pluscut9,plusintz,plusnnI,u,w,y]
        ·linarith only[G,M,S,W,a4,a9,b1,b8,bad62,c5,c9,n,plusaug30,plusintz,plusnnI,v,w]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases S with S|S|S
         ·linarith only[S,a4,a9,b3,b4,bad62,c3,c5,c8,d7,plusaug24,plusaug30,pluscut9,pluse65,plusnnI,w]
         ·rcases u with u|u|u
          ·linarith only[L,S,a9,b3,b4,bad62,c3,c5,c8,d7,n,plusaug24,plusaug30,pluscut9,pluse65,score62,u,w]
          ·linarith only[L,S,a4,a9,b3,b4,bad62,c3,c5,c8,d7,n,plusaug24,plusaug30,pluscut9,score62,u,w,y]
          ·linarith only[L,S,a4,a7,a9,b3,bad62,c3,c8,d7,n,plusaug24,plusaug30,pluscut9,pluse63,plusnnI,u,w,y]
         ·linarith only[M,S,W,a4,a9,b1,b3,bad62,c3,c5,c9,n,plusaug24,plusaug26,plusaug30,pluse65,plusintz,w]
        ·rcases c0 with c0|c0
         ·rcases U with U|U
          ·rcases S with S|S|S
           ·linarith only[G,S,a4,a9,b3,b4,b8,bad62,c3,c5,c8,plusaug30,pluscut9,plusnnI,score62,w]
           ·rcases u with u|u|u
            ·linarith only[L,S,a4,a9,b3,b4,b8,bad62,c3,c5,c8,n,plusaug30,pluscut9,plusnnI,score62,u,w]
            ·linarith only[L,M,S,a9,b3,b4,b8,bad62,c3,c5,c8,n,plusaug30,pluscut9,plusnnI,score62,u,w,y]
            ·linarith only[B,L,M,S,U,a4,a9,b3,bad62,c3,c8,d7,n,plusaug30,pluscut9,plusnnI,u,w,y]
           ·linarith only[D,M,S,W,a9,b1,b3,b8,bad62,c0,c3,d7,n,plusaug30,pluse65,plusintz,w]
          ·linarith only[E,M,U,a9,b3,b8,bad62,c3,c5,d7,n,plusaug30,pluscut9,pluse65,plusintz,w,y]
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[c0,n,plusaug2]
          ·linarith only[plusaug2,plusaug24]
          ·rcases U with U|U
           ·rcases S with S|S|S
            ·linarith only[D,G,M,S,a9,b3,b8,bad62,c0,c3,c5,c8,n,plusaug2,plusaug30,pluscut9,v,w]
            ·rcases u with u|u|u
             ·linarith only[B,G,L,S,a9,b3,b8,bad62,c0,c3,c8,n,plusaug2,plusaug30,pluscut9,u,v,w]
             ·linarith only[B,E,L,M,S,U,a9,bad62,c0,c8,n,plusaug2,plusaug24,plusaug30,pluscut9,u,v,w]
             ·linarith only[B,E,L,M,S,U,a9,b3,bad62,c0,c3,c8,d7,n,plusaug24,plusaug30,pluscut9,u,w]
            ·linarith only[G,S,U,W,a4,a9,b8,bad62,c0,c5,c8,plusaug2,plusaug30,pluscut9,v,w]
           ·linarith only[E,G,M,U,a9,b3,bad62,c0,c3,c5,d7,n,plusaug24,plusaug30,pluscut9,plusintz,w]
    ·rcases t with t|t
     ·rcases U with U|U
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases a5 with a5|a5
        ·linarith only[B,G,U,a4,a5,a9,b4,bad62,c5,d7,plusaug24,plusaug29,plusaug30,pluscut9,w]
        ·rcases b3 with b3|b3
         ·rcases S with S|S|S
          ·linarith only[E,G,S,a5,a9,b3,b4,bad62,c5,d0,plusaug24,plusaug29,plusaug30,pluscut9,pluse65,w]
          ·linarith only[B,E,S,U,a7,a9,b3,b4,bad62,c5,d0,plusaug24,plusaug29,plusaug30,pluscut9,w]
          ·rcases u with u|u|u
           ·linarith only[B,L,N,S,a4,a5,a9,b4,bad62,c5,n,plusaug24,plusaug29,plusaug30,pluscut9,pluse63,u,w]
           ·linarith only[E,G,N,S,U,a9,b3,b4,bad62,c5,d0,n,plusaug24,plusaug29,plusaug30,pluscut9,pluse65,t,u,w]
           ·linarith only[B,N,S,U,W,a4,a7,a9,b4,bad62,c5,plusaug24,plusaug29,plusaug30,pluscut9,t,u,w]
         ·rcases I with I|I
          ·rcases S with S|S|S
           ·linarith only[B,G,S,a4,a9,b3,b4,bad62,c3,c5,plusaug24,plusaug29,plusaug30,pluscut9,pluse65,w]
           ·rcases u with u|u|u
            ·linarith only[B,L,S,a4,a9,b3,b4,bad62,c3,c5,n,plusaug24,plusaug29,plusaug30,pluscut9,pluse65,u,w]
            ·linarith only[B,L,S,a4,a9,b3,b4,bad62,c3,c5,n,plusaug24,plusaug29,plusaug30,pluscut9,u,v,w,y]
            ·linarith only[B,L,S,a4,a9,b3,bad62,c3,c5,d7,n,plusaug24,plusaug29,plusaug30,pluscut9,t,u,w,y]
           ·linarith only[B,I,S,W,a4,a9,b3,b4,bad62,c3,c5,plusaug24,plusaug29,plusaug30,pluscut9,v,w]
          ·rcases S with S|S|S
           ·linarith only[E,G,I,S,W,a1,a9,b3,b4,bad62,c3,plusaug24,plusaug29,plusaug30,pluscut9,v,w]
           ·linarith only[D,G,I,S,U,W,a9,bad62,c5,plusaug24,plusaug29,pluscut9,pluse65,t,v,w]
           ·rcases u with u|u|u
            ·linarith only[E,G,I,K,N,S,a1,a9,b3,b4,bad62,c3,old62,plusaug24,plusaug29,pluscut9,r,u]
            ·rcases c with c|c|c
             ·linarith only[G,I,S,U,W,a4,a9,b4,bad62,c,c5,d7,plusaug24,pluse65,w]
             ·linarith only[E,G,I,K,N,S,a1,a9,b3,b4,bad62,c,c1,c3,n,plusaug24,plusaug29,pluscut9,r,u]
             ·linarith only[B,G,I,N,S,U,a4,a9,b4,bad62,c,c5,n,plusaug24,plusaug29,plusaug30,pluse65,u,w]
            ·linarith only[A,E,G,I,N,S,a1,a9,b3,b4,b6,bad62,c3,d7,plusaug26,plusaug29,pluscut9,t,u]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[n,plusaug2,plusaug30]
        ·linarith only[plusaug2,plusaug24]
        ·rcases I with I|I
         ·rcases S with S|S|S
          ·linarith only[B,D,G,S,a9,b8,bad62,c5,plusaug2,plusaug29,plusaug30,pluscut9,pluse63,t,w]
          ·rcases u with u|u|u
           ·linarith only[B,E,G,L,S,U,a9,b8,bad62,c5,n,plusaug2,plusaug29,plusaug30,pluscut9,score62,u]
           ·linarith only[B,L,S,U,a4,a9,b8,bad62,c5,n,plusaug2,plusaug29,plusaug30,pluscut9,u,v,w,y]
           ·linarith only[B,E,L,S,U,a7,a9,bad62,c5,n,plusaug2,plusaug24,plusaug29,plusaug30,pluscut9,t,u]
          ·linarith only[B,I,S,U,W,a4,a9,b8,bad62,c5,plusaug2,plusaug29,plusaug30,pluscut9,v,w]
         ·rcases u with u|u|u
          ·linarith only[E,I,N,U,V,a1,a9,b8,bad62,c9,plusaug2,plusaug26,plusaug29,pluscut9,pluse65,u,w]
          ·rcases M with M|M
           ·linarith only[B,E,I,M,N,U,W,a9,b8,bad62,d7,n,plusaug2,plusaug29,plusaug30,pluscut9,t,u,w]
           ·rcases S with S|S|S
            ·linarith only[E,G,I,M,N,S,W,a1,a9,b8,bad62,n,plusaug2,plusaug29,plusaug30,pluscut9,t,u,v]
            ·linarith only[D,E,G,I,M,N,S,W,a9,bad62,c5,n,plusaug29,plusaug30,pluscut9,score62,t,u,w]
            ·linarith only[E,G,I,M,N,S,U,a9,bad62,c5,n,plusaug2,plusaug24,plusaug29,plusaug30,pluscut9,pluse65,r,u]
          ·linarith only[E,G,I,N,U,a1,a9,b1,bad62,d7,plusaug2,plusaug24,plusaug26,plusaug29,pluscut9,t,u,w]
      ·rcases I with I|I
       ·rcases S with S|S|S
        ·linarith only[B,G,S,a4,a9,b4,b6,b8,bad62,c5,d2,plusaug29,plusaug30,pluscut9,pluse63,w]
        ·rcases c with c|c|c
         ·linarith only[B,S,U,a4,a9,b4,b8,bad62,c,c8,d7,plusaug30,pluscut9,t,w,y]
         ·linarith only[B,S,U,a4,a7,a9,b4,b8,bad62,c,c5,d7,plusaug29,plusaug30,pluscut9,w]
         ·linarith only[B,S,U,a4,a7,a9,b4,b8,bad62,c,c5,d7,plusaug29,plusaug30,pluscut9,w]
        ·linarith only[B,I,S,U,W,a4,a9,b4,b8,bad62,c5,plusaug29,plusaug30,pluscut9,t,w,y]
       ·rcases M with M|M
        ·rcases S with S|S|S
         ·linarith only[E,G,I,S,W,a1,a9,b1,b4,b6,b8,bad62,plusaug29,plusaug30,pluscut9,v,w]
         ·linarith only[B,D,E,G,I,M,S,U,W,a9,b8,bad62,plusaug29,plusaug30,pluscut9,t,w]
         ·linarith only[B,E,I,M,S,U,W,a9,b4,b8,bad62,d7,plusaug29,plusaug30,pluscut9,t,w]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[n,plusaug2,plusaug30]
         ·rcases S with S|S|S
          ·linarith only[E,G,I,S,W,a1,a9,b1,b4,b6,bad62,plusaug2,plusaug29,plusaug30,pluscut9,v,w]
          ·linarith only[B,D,E,G,I,S,U,W,a9,bad62,plusaug2,plusaug29,pluscut9,score62,t,v,w]
          ·rcases u with u|u|u
           ·linarith only[E,G,I,K,N,S,a1,a9,b1,b4,bad62,old62,plusaug2,plusaug29,pluscut9,r,t,u]
           ·rcases c with c|c|c
            ·linarith only[G,I,M,U,W,a9,bad62,c,c9,n,plusaug2,plusaug30,pluse65,t,v,w,y]
            ·linarith only[E,G,I,N,S,U,a1,a9,b1,b4,bad62,c,c1,n,plusaug2,plusaug29,pluscut9,r,u]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[B,E,I,N,S,U,a0,a9,b4,bad62,c,plusadv12,plusaug2,plusaug29,plusaug30,pluscut9,t,u,w]
             ·linarith only[E,G,I,N,S,U,a1,a9,b1,b4,bad62,c1,n,plusadv12,plusaug2,plusaug29,pluscut9,r,u]
             ·linarith only[G,I,M,N,S,a0,a9,b4,bad62,c,plusadv12,plusaug2,plusaug29,pluse65,t,u,w]
             ·linarith only[V,c,n,plusadv12]
           ·linarith only[A,E,I,N,S,a7,a9,b1,b4,b6,bad62,old62,plusaug29,pluscut9,pluse65,t,u]
         ·rcases b3 with b3|b3
          ·linarith only[E,G,U,a1,a9,b3,b8,bad62,c5,d0,d7,plusaug2,plusaug26,plusaug29,pluscut9,t,w]
          ·rcases S with S|S|S
           ·linarith only[E,G,I,S,W,a1,a9,b3,b8,bad62,c3,plusaug2,plusaug29,plusaug30,pluscut9,v,w]
           ·linarith only[B,D,E,G,I,S,U,W,a9,b8,bad62,plusaug29,pluscut9,score62,t,v,w]
           ·rcases u with u|u|u
            ·linarith only[E,G,I,K,N,S,a1,a9,b3,b8,bad62,c3,old62,plusaug2,plusaug29,pluscut9,r,u]
            ·rcases c with c|c|c
             ·linarith only[E,G,I,M,S,U,W,a9,b3,bad62,c,c3,c5,n,plusaug30,pluscut9,t,w,y]
             ·linarith only[E,G,I,N,S,U,a1,a9,b3,b8,bad62,c,c1,c3,n,plusaug2,plusaug29,pluscut9,r,u]
             ·linarith only[E,G,M,N,S,U,a9,b3,bad62,c,c3,c5,n,plusaug29,plusaug30,pluscut9,pluse65,u,w]
            ·linarith only[A,E,G,I,N,S,a1,a9,b3,b6,bad62,c3,d7,plusaug2,plusaug29,pluscut9,r,t,u]
     ·rcases U with U|U
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[n,plusaug2,plusaug30]
       ·rcases b3 with b3|b3
        ·rcases S with S|S|S
         ·linarith only[S,a4,a9,b3,b4,bad62,c5,d0,d2,plusaug2,plusaug29,plusaug30,pluscut9,pluse63,pluse65,t,w]
         ·linarith only[B,E,S,U,a7,a9,b3,b4,bad62,c5,d0,plusaug2,plusaug29,plusaug30,pluscut9,w]
         ·rcases u with u|u|u
          ·linarith only[B,N,S,a4,a7,a9,b4,bad62,c5,plusaug2,plusaug29,plusaug30,pluscut9,pluse63,u,w]
          ·linarith only[E,G,N,S,U,a9,b3,b4,bad62,c5,d0,n,plusaug2,plusaug29,plusaug30,pluscut9,pluse65,t,u,w]
          ·linarith only[B,N,S,U,W,a4,a9,b3,b4,bad62,c5,d0,plusaug2,plusaug29,plusaug30,pluscut9,t,u,w]
        ·linarith only[B,G,U,a4,a9,b3,b4,bad62,c3,c5,d7,plusaug2,plusaug29,plusaug30,t,w,y]
       ·linarith only[B,E,G,U,a9,b8,bad62,c5,d7,plusaug2,plusaug29,plusaug30,pluscut9,t,w,y]
      ·rcases M with M|M
       ·rcases a5 with a5|a5
        ·linarith only[B,M,U,a4,a5,a9,b8,bad62,c5,d7,plusaug29,plusaug30,pluscut9,t,w]
        ·rcases c with c|c|c
         ·linarith only[B,M,U,a4,a9,b8,bad62,c,c8,c9,plusaug30,t,w,y]
         ·linarith only[B,E,M,U,a5,a9,b4,bad62,c,c5,d7,plusaug29,plusaug30,pluscut9,t,w]
         ·rcases S with S|S|S
          ·linarith only[B,E,M,S,a5,a9,b4,bad62,c5,plusaug29,plusaug30,pluscut9,pluse65,score62,w]
          ·linarith only[B,S,U,a4,a7,a9,b4,b8,bad62,c,c5,plusaug29,plusaug30,pluscut9,t,w]
          ·rcases u with u|u|u
           ·linarith only[B,L,N,S,U,a4,a9,b4,b8,bad62,c5,n,plusaug29,plusaug30,pluscut9,t,u,v,w]
           ·linarith only[B,M,N,S,U,a4,a9,b8,bad62,c,c5,n,plusaug29,plusaug30,t,u,w]
           ·linarith only[B,L,N,S,U,W,a4,a9,b8,bad62,c,c5,n,plusaug29,plusaug30,pluscut9,t,u,w]
       ·rcases c with c|c|c
        ·linarith only[E,G,M,U,a9,bad62,c,c5,c9,n,plusaug30,pluscut9,pluse65,t,v,w]
        ·linarith only[B,G,U,a4,a9,b4,b8,bad62,c,c5,d7,plusaug29,plusaug30,pluscut9,t,w]
        ·rcases S with S|S|S
         ·linarith only[B,G,S,a4,a9,b4,b8,bad62,c5,d2,plusaug29,plusaug30,pluscut9,t,v,w]
         ·linarith only[B,E,M,S,U,a7,a9,b4,bad62,c,c5,n,plusaug29,plusaug30,pluscut9,t,w]
         ·rcases u with u|u|u
          ·linarith only[B,E,M,N,S,U,a9,b4,b8,bad62,c5,n,plusaug29,plusaug30,pluscut9,t,u,v,w]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases b3 with b3|b3
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[M,N,S,U,a4,a9,b4,bad62,c,c5,n,plusadv12,plusaug24,plusaug29,plusaug30,pluse65,t,u,w]
             ·linarith only[B,G,N,S,a4,a9,b4,bad62,c5,n,plusadv12,plusaug24,plusaug29,plusaug30,pluscut9,pluse65,t,u,w]
             ·linarith only[G,M,N,S,a0,a4,a9,b3,bad62,c5,d0,plusadv12,plusaug24,plusaug29,pluse65,t,u,w]
             ·linarith only[V,c,n,plusadv12]
            ·linarith only[G,M,a1,a4,a9,b3,bad62,c,c3,c5,d7,n,plusaug24,plusaug29,plusaug30,t,w]
           ·linarith only[B,E,G,M,N,S,U,a9,bad62,c5,n,plusaug24,plusaug29,plusaug30,pluscut9,r,t,u]
          ·linarith only[B,L,M,N,S,U,W,a4,a9,bad62,c,c5,n,plusaug29,plusaug30,pluscut9,t,u,w]
   ·rcases plusaug30 with plusaug30|plusaug30
    ·linarith only[V,c5,c8,plusaug30]
    ·rcases t with t|t
     ·rcases I with I|I
      ·rcases M with M|M
       ·rcases S with S|S|S
        ·linarith only[E,M,S,a9,b4,b6,b8,bad62,c5,c8,d2,plusaug29,plusaug30,pluscut9,v,w]
        ·rcases U with U|U
         ·rcases a5 with a5|a5
          ·linarith only[S,U,a4,a5,a7,a9,b4,b8,bad62,c5,c8,plusaug29,plusaug30,pluscut9,w]
          ·rcases b3 with b3|b3
           ·linarith only[E,S,U,a5,a7,a9,b3,b4,bad62,c5,c8,d0,plusaug29,plusaug30,pluscut9,r]
           ·rcases u with u|u|u
            ·linarith only[E,L,M,S,a5,a9,b3,b4,bad62,c3,c5,c8,n,plusaug29,plusaug30,pluscut9,u,w]
            ·linarith only[L,M,S,U,a4,a9,b3,b8,bad62,c3,c5,c8,n,plusaug29,plusaug30,pluscut9,u,w,y]
            ·linarith only[L,S,a4,a5,a9,b3,bad62,c3,c5,c8,d7,n,plusaug29,plusaug30,pluscut9,t,u,w,y]
         ·rcases a5 with a5|a5
          ·linarith only[S,U,a4,a5,a7,a9,b4,b8,bad62,c5,c8,plusaug29,plusaug30,pluscut9,t,w]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases c with c|c|c
            ·linarith only[V,c,c5,c8]
            ·linarith only[S,U,a4,a7,a9,b4,bad62,c,c5,c8,d7,plusaug24,plusaug29,plusaug30,pluscut9,w]
            ·rcases u with u|u|u
             ·linarith only[L,S,U,a4,a5,a9,b4,bad62,c,c5,c8,n,plusaug24,plusaug29,plusaug30,pluscut9,u,w]
             ·linarith only[L,S,a4,a5,a9,b4,bad62,c,c5,c8,n,plusaug24,plusaug29,plusaug30,pluscut9,u,v,w]
             ·linarith only[A,E,L,S,U,a5,a7,a9,b4,bad62,c,c5,n,plusaug29,plusaug30,pluscut9,u,w]
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[n,plusaug2,plusaug30]
            ·linarith only[plusaug2,plusaug24]
            ·rcases u with u|u|u
             ·linarith only[E,L,M,S,a5,a9,bad62,c5,c8,n,plusaug2,plusaug24,plusaug29,plusaug30,pluscut9,u,v]
             ·linarith only[L,S,U,a4,a9,b8,bad62,c5,c8,n,plusaug2,plusaug29,plusaug30,pluscut9,t,u,w,y]
             ·linarith only[E,L,S,U,a7,a9,bad62,c5,c8,n,plusaug2,plusaug24,plusaug29,plusaug30,pluscut9,r,t,u]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[n,plusaug2,plusaug30]
         ·rcases U with U|U
          ·linarith only[I,S,U,W,a4,a9,b4,bad62,c5,c8,plusaug2,plusaug29,plusaug30,pluscut9,v,w]
          ·rcases c with c|c|c
           ·linarith only[V,c,c5,c8]
           ·linarith only[I,S,U,W,a4,a7,a9,b4,bad62,c,c5,c8,plusaug2,plusaug29,plusaug30,pluscut9,w]
           ·linarith only[I,S,U,W,a4,a7,a9,b4,bad62,c,c5,c8,plusaug2,plusaug29,plusaug30,pluscut9,w]
         ·linarith only[I,S,W,a4,a7,a9,b8,bad62,c5,c8,plusaug2,plusaug29,plusaug30,pluscut9,v,w]
       ·rcases U with U|U
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[n,plusaug2,plusaug30]
         ·rcases S with S|S|S
          ·linarith only[G,S,a1,a4,a9,b4,b6,bad62,c8,d2,plusaug2,plusaug29,plusaug30,pluscut9,v,w]
          ·rcases b3 with b3|b3
           ·linarith only[E,S,U,a7,a9,b3,b4,bad62,c5,c8,d0,plusaug2,plusaug29,plusaug30,pluscut9,w]
           ·rcases u with u|u|u
            ·linarith only[L,S,a4,a9,b3,b4,bad62,c3,c5,c8,n,plusaug2,plusaug29,plusaug30,pluscut9,u,v,w]
            ·linarith only[L,M,S,a4,a9,b3,b4,bad62,c3,c5,c8,n,plusaug29,plusaug30,pluscut9,u,v,w,y]
            ·linarith only[L,M,S,a4,a9,b3,bad62,c3,c5,c8,d7,n,plusaug29,plusaug30,pluscut9,t,u,w,y]
          ·linarith only[I,S,U,W,a4,a9,b4,bad62,c5,c8,plusaug2,plusaug29,plusaug30,pluscut9,v,w]
         ·rcases S with S|S|S
          ·linarith only[D,E,G,M,S,a1,a9,b8,bad62,c8,n,plusaug2,plusaug29,plusaug30,pluscut9,t,v]
          ·rcases u with u|u|u
           ·linarith only[E,G,L,S,U,a1,a9,b8,bad62,c8,n,plusaug2,plusaug29,plusaug30,pluscut9,u,v]
           ·linarith only[E,L,M,S,U,a9,bad62,c5,c8,n,plusaug2,plusaug29,plusaug30,pluscut9,u,v,w,y]
           ·linarith only[A,E,L,S,U,a7,a9,bad62,c5,c8,n,plusaug2,plusaug29,plusaug30,pluscut9,t,u]
          ·linarith only[I,S,U,W,a4,a9,b8,bad62,c5,c8,plusaug2,plusaug29,plusaug30,pluscut9,v,w]
        ·rcases b3 with b3|b3
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[n,plusaug2,plusaug30]
          ·rcases S with S|S|S
           ·linarith only[G,S,a1,a4,a9,b4,b6,bad62,c8,d2,plusaug2,plusaug29,plusaug30,pluscut9,v,w]
           ·rcases c with c|c|c
            ·linarith only[V,c,c5,c8]
            ·linarith only[S,U,a4,a7,a9,b3,b4,bad62,c,c5,c8,d0,plusaug2,plusaug29,plusaug30,pluscut9,w]
            ·linarith only[S,U,a4,a7,a9,b3,b4,bad62,c,c5,c8,d0,plusaug2,plusaug29,plusaug30,pluscut9,w]
           ·rcases c with c|c|c
            ·linarith only[V,c,c5,c8]
            ·linarith only[I,S,U,a4,a7,a9,b3,b4,bad62,c,c5,c8,d0,plusaug2,plusaug29,plusaug30,pluscut9,w]
            ·linarith only[I,S,U,a4,a7,a9,b3,b4,bad62,c,c5,c8,d0,plusaug2,plusaug29,plusaug30,pluscut9,w]
          ·linarith only[E,U,V,a1,a9,b3,b8,bad62,c5,d0,d7,plusaug14,plusaug2,plusaug26,plusaug29,pluscut9,t]
         ·rcases S with S|S|S
          ·linarith only[E,G,M,S,a1,a9,b3,b4,bad62,c3,c8,d2,n,plusaug29,plusaug30,pluscut9,v,w]
          ·rcases u with u|u|u
           ·linarith only[E,L,M,S,U,a9,b3,b4,bad62,c3,c5,c8,n,plusaug29,plusaug30,pluscut9,u,v,w]
           ·linarith only[L,M,S,a4,a9,b3,b4,bad62,c3,c5,c8,n,plusaug29,plusaug30,pluscut9,u,v,w,y]
           ·linarith only[L,M,S,a4,a9,b3,bad62,c3,c5,c8,d7,n,plusaug29,plusaug30,pluscut9,t,u,w,y]
          ·linarith only[I,M,S,U,W,a4,a9,b3,b4,bad62,c3,c5,c8,n,plusaug29,plusaug30,pluscut9,w,y]
      ·rcases b3 with b3|b3
       ·linarith only[E,I,V,W,a1,b1,b3,c5,d0,plusaug26,r,t]
       ·rcases u with u|u|u
        ·linarith only[E,I,N,V,W,a1,b4,c5,pluscut9,r,u]
        ·rcases c with c|c|c
         ·linarith only[V,c,c5,c8]
         ·linarith only[E,I,N,V,W,a1,b4,c,c5,n,pluscut9,r,u]
         ·rcases S with S|S|S
          ·linarith only[E,I,N,S,V,a1,a9,b8,bad62,c,c5,n,plusaug26,plusaug29,pluscut9,t,u,v,w]
          ·linarith only[D,E,G,I,N,S,a9,b8,bad62,c,c5,n,plusaug29,plusaug30,pluscut9,t,u,v,w]
          ·rcases M with M|M
           ·linarith only[A,E,I,M,N,S,V,a9,b3,bad62,c,c3,c5,n,plusaug29,pluscut9,r,t,u,v]
           ·linarith only[E,I,M,N,S,V,a1,a9,bad62,c,c5,n,plusaug29,plusaug30,pluscut9,t,u,v,w]
        ·linarith only[A,E,I,N,V,a1,a9,b3,b4,b6,bad62,c3,c5,d7,plusaug26,plusaug29,pluscut9,t,u]
     ·rcases I with I|I
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[n,plusaug2,plusaug30]
       ·rcases a5 with a5|a5
        ·rcases S with S|S|S
         ·linarith only[G,S,a1,a4,a5,a9,bad62,c8,d2,plusaug2,plusaug29,plusaug30,pluscut9,t,v,w]
         ·linarith only[S,a4,a5,a7,a9,b1,bad62,c5,c8,d2,plusaug2,plusaug29,plusaug30,pluscut9,t,w]
         ·linarith only[I,S,a4,a5,a7,a9,b1,bad62,c5,c8,d2,plusaug2,plusaug29,plusaug30,pluscut9,t,w]
        ·rcases b3 with b3|b3
         ·rcases plusaug52 with plusaug52|plusaug52
          ·rcases U with U|U
           ·rcases S with S|S|S
            ·linarith only[A,E,S,a5,a9,b3,bad62,c8,d0,d2,plusaug29,plusaug30,plusaug52,pluscut9,pluse65,t,v]
            ·linarith only[E,S,U,a7,a9,b3,b4,bad62,c5,c8,d0,plusaug2,plusaug29,plusaug30,pluscut9,w]
            ·linarith only[E,I,S,U,a7,a9,b3,b4,bad62,c5,c8,d0,plusaug2,plusaug29,plusaug30,pluscut9,w]
           ·rcases S with S|S|S
            ·linarith only[A,E,S,a5,a9,b3,bad62,c8,d0,d2,plusaug29,plusaug30,plusaug52,pluscut9,pluse65,t,v]
            ·rcases c with c|c|c
             ·linarith only[V,c,c5,c8]
             ·linarith only[A,E,S,U,a5,a7,a9,b4,bad62,c,c5,c8,plusaug29,plusaug30,pluscut9,t]
             ·linarith only[E,S,U,a5,a7,a9,b4,bad62,c,c5,plusaug2,plusaug29,pluscut9,t,w]
            ·rcases c with c|c|c
             ·linarith only[V,c,c5,c8]
             ·linarith only[A,E,I,S,U,a5,a7,a9,b4,bad62,c,c5,plusaug29,plusaug30,pluscut9,r,t]
             ·linarith only[E,I,S,U,a5,a7,a9,b4,bad62,c,c5,plusaug2,plusaug29,pluscut9,t,w]
          ·linarith only[A,E,K,V,a1,a5,a9,b3,b4,bad62,c5,c8,d0,plusaug26,plusaug52,r]
         ·rcases S with S|S|S
          ·linarith only[E,G,S,a1,a5,a9,b3,b4,bad62,c3,c8,plusaug29,plusaug30,pluscut9,t,w,y]
          ·linarith only[S,a4,a9,b3,b4,bad62,c3,c5,c8,d7,plusaug2,plusaug29,plusaug30,pluscut9,t,w,y]
          ·linarith only[I,S,a4,a9,b3,b4,bad62,c3,c5,c8,d7,plusaug2,plusaug29,plusaug30,pluscut9,t,w,y]
       ·rcases S with S|S|S
        ·linarith only[D,E,G,S,a1,a9,b6,b8,bad62,c8,plusaug2,plusaug29,plusaug30,pluscut9,v,w]
        ·linarith only[S,a4,a7,a9,b8,bad62,c5,c8,plusaug2,plusaug29,plusaug30,pluscut9,t,v,w,y]
        ·linarith only[I,S,a4,a7,a9,b8,bad62,c5,c8,plusaug2,plusaug29,plusaug30,pluscut9,t,v,w,y]
      ·rcases U with U|U
       ·linarith only[E,I,U,V,W,a1,a9,b4,b8,bad62,c5,d7,plusaug26,plusaug29,t,w,y]
       ·rcases M with M|M
        ·rcases b3 with b3|b3
         ·rcases u with u|u|u
          ·linarith only[A,E,I,K,M,N,V,W,a9,bad62,c5,d2,old62,plusaug29,pluscut9,r,t,u]
          ·rcases S with S|S|S
           ·linarith only[E,I,M,N,S,V,W,a1,a9,b3,bad62,c1,c5,d0,plusaug29,plusaug30,pluscut9,t,u,v]
           ·linarith only[E,I,N,S,W,a7,a9,b3,b8,bad62,c5,d0,n,plusaug29,plusaug30,pluscut9,pluse63,t,u,v]
           ·rcases c with c|c|c
            ·linarith only[V,c,c5,c8]
            ·linarith only[A,E,I,M,N,V,a1,c,c1,c5,pluscut9,r,t,u]
            ·rcases plusaug24 with plusaug24|plusaug24
             ·linarith only[M,N,S,U,a4,a9,bad62,c,c5,c8,n,plusaug24,plusaug29,plusaug30,t,u,w]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
               ·linarith only[n,plusaug2,plusaug30]
               ·linarith only[plusaug2,plusaug24]
               ·linarith only[N,S,U,a0,a4,a9,b8,bad62,c,c5,c8,plusadv12,plusaug2,plusaug29,plusaug30,t,u,w]
              ·linarith only[E,I,M,N,V,a1,c1,c5,plusadv12,plusaug24,pluscut9,r,t,u]
              ·linarith only[M,N,S,U,a0,a4,a9,b8,bad62,c5,c8,plusadv12,plusaug29,plusaug30,t,u,w]
              ·linarith only[V,c,n,plusadv12]
          ·rcases S with S|S|S
           ·linarith only[E,I,N,S,V,a1,a7,a9,b3,bad62,d0,plusaug29,pluscut9,pluse65,score62,t,u,v,y]
           ·linarith only[E,I,N,S,a7,a9,b3,b8,bad62,c5,d0,plusaug29,pluscut9,pluse63,t,u,v,y]
           ·linarith only[A,E,I,N,S,a7,a9,b3,bad62,c5,d0,plusaug29,pluscut9,pluse65,t,u,v,y]
         ·linarith only[M,a4,a9,b3,b8,bad62,c3,c5,c8,d7,plusaug29,plusaug30,t,w,y]
        ·rcases b3 with b3|b3
         ·rcases u with u|u|u
          ·linarith only[E,I,N,V,W,a1,b4,c5,pluscut9,r,u]
          ·rcases a5 with a5|a5
           ·rcases S with S|S|S
            ·linarith only[E,I,N,S,W,a1,a5,a9,b3,b8,bad62,c1,c5,d0,plusaug29,plusaug30,pluscut9,t,u,v]
            ·linarith only[E,I,N,S,W,a7,a9,b3,b8,bad62,c5,d0,n,plusaug29,plusaug30,pluscut9,pluse63,t,u,v]
            ·linarith only[E,G,M,N,S,U,a1,a5,a9,bad62,c8,n,plusaug29,plusaug30,pluscut9,t,u,w]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[A,E,K,M,V,a5,a9,b3,bad62,c5,c8,d0,n,plusaug26,plusparA,r,t]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[E,I,M,N,V,W,a0,a7,c5,plusadv12,r,t,u]
             ·linarith only[E,I,N,V,W,b4,c5,n,plusadv12,pluscut9,plusparA,r,u]
             ·linarith only[A,E,M,V,a0,a5,c5,plusadv12,plusaug30,r,t]
             ·rcases c with c|c|c
              ·linarith only[V,c,c5,c8]
              ·linarith only[E,I,N,V,W,b4,c,c5,n,pluscut9,plusparA,r,u]
              ·linarith only[V,c,n,plusadv12]
            ·linarith only[c5,c8,plusaug29,plusparA]
          ·rcases S with S|S|S
           ·linarith only[E,I,N,S,V,a1,a7,a9,b3,bad62,d0,plusaug29,pluscut9,pluse65,score62,t,u,v,y]
           ·linarith only[E,I,N,S,a7,a9,b3,b8,bad62,c5,d0,plusaug29,pluscut9,pluse63,t,u,v,y]
           ·linarith only[A,E,I,N,S,a7,a9,b3,bad62,c5,d0,plusaug29,pluscut9,pluse65,t,u,v,y]
         ·linarith only[E,G,M,a1,a9,b3,bad62,c3,c8,d7,n,plusaug29,plusaug30,pluscut9,t,w,y]
 ·rcases c5 with c5|c5
  ·rcases t with t|t
   ·rcases U with U|U
    ·rcases plusaug30 with plusaug30|plusaug30
     ·rcases P with P|P
      ·rcases b3 with b3|b3
       ·linarith only[G,P,U,a4,a7,a9,b3,b8,bad62,c5,d0,d7,plusaug30,pluscut9,w]
       ·rcases S with S|S|S
        ·linarith only[B,G,P,S,a4,a7,a9,b8,bad62,c5,plusaug30,plusnnI,score62,w]
        ·rcases u with u|u|u
         ·linarith only[B,L,P,S,a4,a9,b8,bad62,c5,d7,n,plusaug30,pluse63,score62,u,w]
         ·linarith only[B,L,P,S,U,a4,a9,b8,bad62,c5,d7,n,plusaug30,score62,u,w,y]
         ·linarith only[B,L,P,S,U,a4,a9,b8,bad62,c5,d7,n,plusaug30,score62,u,w,y]
        ·linarith only[B,G,S,U,W,a4,a9,b3,b8,bad62,c3,c5,plusaug30,pluscut9,score62,v,w]
      ·linarith only[G,P,U,a4,a9,b2,b8,bad62,c5,plusaug30,pluscut9,pluse63,v,w]
     ·rcases P with P|P
      ·rcases b3 with b3|b3
       ·rcases S with S|S|S
        ·linarith only[B,G,P,S,a4,a7,a9,b8,bad62,c5,plusaug29,plusaug30,pluse63,w]
        ·linarith only[B,P,S,U,a4,a7,a9,b3,b8,bad62,c5,d0,plusaug29,plusaug30,pluscut9,w]
        ·rcases u with u|u|u
         ·linarith only[B,N,P,S,a4,a7,a9,b8,bad62,c5,plusaug29,plusaug30,pluscut9,pluse63,u,w]
         ·linarith only[B,G,N,P,S,U,a4,a9,b3,b8,bad62,c5,d0,n,plusaug29,plusaug30,pluscut9,r,t,u]
         ·linarith only[B,N,P,S,U,a4,a7,a9,b3,b8,bad62,c5,d0,plusaug29,plusaug30,pluscut9,t,u,w]
       ·rcases I with I|I
        ·rcases S with S|S|S
         ·linarith only[B,G,P,S,a4,a7,a9,b8,bad62,c5,plusaug29,plusaug30,pluse63,w]
         ·rcases u with u|u|u
          ·linarith only[B,L,P,S,U,a4,a9,b8,bad62,c5,n,plusaug29,plusaug30,u,v,w]
          ·linarith only[B,L,P,S,U,a4,a9,b8,bad62,c5,n,plusaug29,plusaug30,u,v,w,y]
          ·linarith only[B,L,P,S,U,a4,a7,a9,b8,bad62,c5,n,plusaug29,plusaug30,u,w,y]
         ·linarith only[B,I,P,S,W,a4,a9,b3,b8,bad62,c3,c5,plusaug29,plusaug30,pluscut9,v,w]
        ·rcases S with S|S|S
         ·linarith only[G,I,P,S,U,W,a1,a9,b8,bad62,plusaug29,plusaug30,v,w]
         ·linarith only[D,G,I,S,U,W,a4,a9,b8,bad62,c5,plusaug29,v,w,y]
         ·rcases u with u|u|u
          ·linarith only[G,I,K,N,P,S,a1,a4,a9,b3,b8,bad62,c3,old62,plusaug29,pluscut9,r,u]
          ·rcases c with c|c|c
           ·linarith only[G,I,S,U,W,a4,a9,b3,b8,bad62,c,c3,c5,pluscut9,v,w]
           ·linarith only[G,I,K,N,P,S,a1,a4,a9,b3,b8,bad62,c,c1,c3,n,plusaug29,pluscut9,r,u]
           ·linarith only[G,I,N,S,U,a1,a4,a9,b3,b8,bad62,c,c3,n,plusaug29,plusaug30,pluscut9,u,v,w]
          ·linarith only[G,I,N,P,S,U,a7,a9,b8,bad62,plusaug14,plusaug29,t,u,w,y]
      ·rcases S with S|S|S
       ·linarith only[G,K,P,S,a4,a7,a9,b6,b8,bad62,c5,d2,plusaug29,plusaug30,r,v]
       ·linarith only[P,S,U,a4,a7,a9,b8,bad62,c5,plusaug29,pluscut9,pluse63,v,w]
       ·rcases I with I|I
        ·linarith only[I,P,S,U,a4,a7,a9,b8,bad62,c5,plusaug29,plusaug30,pluscut9,pluse63,r,v]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[n,plusaug2,plusaug30]
         ·rcases u with u|u|u
          ·linarith only[G,I,N,P,U,W,a9,b4,bad62,old62,plusaug2,plusaug29,u,w]
          ·linarith only[G,I,K,N,P,S,U,a9,b4,bad62,n,old62,plusaug2,plusaug29,plusaug30,t,u,w]
          ·linarith only[G,I,N,P,U,W,a9,b4,bad62,old62,plusaug2,plusaug29,pluse65,t,u,w]
         ·rcases u with u|u|u
          ·linarith only[G,I,K,N,P,S,W,a7,a9,b8,bad62,plusaug2,plusaug29,r,u,v]
          ·linarith only[G,I,N,P,S,U,W,a1,a9,b8,bad62,n,plusaug14,plusaug2,plusaug29,r,t,u]
          ·linarith only[G,I,K,N,P,S,U,a7,a9,b8,bad62,plusaug14,plusaug2,plusaug29,r,u,y]
    ·rcases plusaug30 with plusaug30|plusaug30
     ·linarith only[G,U,a4,a9,b2,b8,bad62,c5,c9,plusaug30,pluscut9,v,w,y]
     ·rcases P with P|P
      ·rcases S with S|S|S
       ·linarith only[B,G,P,S,a4,a7,a9,b8,bad62,c5,plusaug29,plusaug30,pluse63,w]
       ·linarith only[B,P,S,U,a4,a7,a9,b8,bad62,c5,d7,plusaug29,plusaug30,pluscut9,w,y]
       ·rcases I with I|I
        ·linarith only[B,I,P,S,W,a4,a7,a9,b8,bad62,c5,plusaug29,plusaug30,pluscut9,pluse63,w]
        ·rcases c with c|c|c
         ·linarith only[G,I,P,S,U,W,a4,a9,b8,bad62,c,c5,pluscut9,t,w,y]
         ·linarith only[G,I,P,U,W,a4,a9,b8,bad62,c,c5,d7,plusaug14,plusaug29,pluscut9,w]
         ·rcases u with u|u|u
          ·linarith only[G,I,K,N,P,S,a1,a4,a9,b1,b8,bad62,old62,plusaug29,pluscut9,r,t,u]
          ·linarith only[G,I,N,P,S,U,a1,a4,a9,b8,bad62,c,n,plusaug29,plusaug30,pluscut9,t,u,w]
          ·linarith only[G,I,N,P,S,a7,a9,b8,bad62,c,plusaug14,plusaug29,pluse63,t,u,v]
      ·rcases S with S|S|S
       ·linarith only[G,K,P,S,a4,a7,a9,b6,b8,bad62,c5,d2,plusaug29,plusaug30,r,v]
       ·linarith only[B,P,S,U,a4,a7,a9,b8,bad62,c5,plusaug29,plusaug30,pluscut9,pluse63,t,y]
       ·rcases I with I|I
        ·linarith only[I,P,S,U,a4,a7,a9,b8,bad62,c5,plusaug29,pluscut9,pluse63,t,v,y]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[n,plusaug2,plusaug30]
         ·rcases a5 with a5|a5
          ·linarith only[G,I,K,P,U,W,a5,a9,bad62,old62,plusaug2,plusaug26,plusaug29,t,v,w]
          ·rcases u with u|u|u
           ·linarith only[A,I,N,P,S,U,a5,a9,b4,bad62,plusaug29,pluse63,t,u,v,y]
           ·rcases c with c|c|c
            ·linarith only[G,I,N,P,U,a1,a4,a9,b2,b4,bad62,c,c9,n,plusaug2,pluscut9,t,u,w]
            ·linarith only[A,G,I,K,N,P,S,U,a5,a9,b4,bad62,c,n,old62,plusaug29,plusaug30,u]
            ·linarith only[G,I,K,N,S,U,a4,a9,b4,bad62,c,n,plusaug2,plusaug29,plusaug30,pluscut9,t,u,w]
           ·linarith only[A,B,I,N,P,S,U,W,a5,a9,b4,bad62,plusaug29,plusaug30,t,u,y]
         ·rcases c with c|c|c
          ·linarith only[G,I,P,S,U,W,a4,a9,b8,bad62,c,c5,plusaug2,pluscut9,t,w]
          ·linarith only[G,I,S,U,W,a1,a9,b8,bad62,c,d7,plusaug14,plusaug2,plusaug26,plusaug29,w]
          ·rcases u with u|u|u
           ·linarith only[G,I,N,P,S,U,a7,a9,b8,bad62,c,plusaug14,plusaug2,plusaug29,u,w]
           ·linarith only[G,I,N,S,U,a1,a4,a9,b8,bad62,c,n,plusaug2,plusaug29,plusaug30,pluscut9,t,u,w]
           ·linarith only[B,G,I,N,P,S,U,a7,a9,b8,bad62,c,plusaug2,plusaug29,plusaug30,u,w]
   ·rcases plusaug30 with plusaug30|plusaug30
    ·linarith only[G,a4,a9,b2,b8,bad62,c5,c9,plusaug30,pluscut9,t,v,w,y]
    ·rcases b3 with b3|b3
     ·rcases P with P|P
      ·rcases S with S|S|S
       ·linarith only[B,G,P,S,a4,a7,a9,b8,bad62,c5,plusaug29,plusaug30,pluse63,w]
       ·linarith only[B,P,S,a4,a7,a9,b8,bad62,c5,plusaug29,plusaug30,pluscut9,pluse63,t,w,y]
       ·rcases I with I|I
        ·linarith only[I,P,S,a4,a7,a9,b3,b8,bad62,c5,d0,plusaug29,pluscut9,pluse63,t,w,y]
        ·rcases u with u|u|u
         ·linarith only[G,I,K,N,P,S,a1,a4,a9,b8,bad62,d2,old62,plusaug29,pluscut9,r,t,u]
         ·rcases c with c|c|c
          ·linarith only[B,G,N,S,W,a4,a9,b8,bad62,c,c5,n,plusaug30,pluscut9,t,u,v,w]
          ·linarith only[G,I,K,N,P,S,a1,a4,a9,b8,bad62,c,c1,n,plusaug29,pluscut9,r,t,u]
          ·linarith only[B,G,N,S,a4,a9,b8,bad62,c,c5,n,plusaug29,plusaug30,pluscut9,t,u,v,w]
         ·linarith only[G,I,N,P,S,a7,a9,b8,bad62,plusaug29,pluse63,t,u,v,w,y]
      ·rcases S with S|S|S
       ·linarith only[G,P,S,a4,a7,a9,b1,b8,bad62,c5,d2,plusaug29,plusaug30,pluse63,t,w]
       ·linarith only[P,S,a4,a7,a9,b8,bad62,c5,plusaug29,pluscut9,pluse63,t,v,w,y]
       ·rcases I with I|I
        ·linarith only[I,P,S,W,a4,a7,a9,b8,bad62,c5,plusaug29,pluscut9,pluse63,v,w]
        ·rcases u with u|u|u
         ·linarith only[G,I,K,N,P,S,a4,a9,b8,bad62,d2,plusaug29,pluscut9,pluse65,r,t,u,v]
         ·rcases c with c|c|c
          ·linarith only[B,G,N,S,W,a4,a9,b8,bad62,c,c5,n,plusaug30,pluscut9,t,u,v,w]
          ·linarith only[G,I,K,N,P,S,a1,a4,a9,b8,bad62,c,c1,n,plusaug29,pluscut9,t,u,v]
          ·linarith only[B,G,N,S,a4,a9,b8,bad62,c,c5,n,plusaug29,plusaug30,pluscut9,t,u,v,w]
         ·linarith only[G,I,N,P,S,a7,a9,b8,bad62,plusaug29,pluse63,t,u,v,w,y]
     ·linarith only[G,a1,a4,a9,b3,b8,bad62,c3,c5,d7,plusaug26,plusaug29,pluscut9,t,w,y]
  ·rcases b3 with b3|b3
   ·rcases c0 with c0|c0
    ·linarith only[E,K,V,a1,a7,a9,b3,b8,bad62,c0,c5,c9,d0,d4,pluscut9]
    ·rcases c8 with c8|c8
     ·rcases plusaug89 with plusaug89|plusaug89
      ·rcases I with I|I
       ·rcases P with P|P
        ·rcases S with S|S|S
         ·linarith only[E,G,K,P,S,a1,a7,a9,b3,b8,bad62,c0,c8,d0,pluscut9,v]
         ·linarith only[P,S,a4,a7,a9,b1,b3,b8,bad62,c0,c5,c8,d0,pluscut9,r,v,y]
         ·linarith only[I,P,S,W,a4,a7,a9,b3,b8,bad62,c0,c8,d0,pluscut9,pluse63,r,v]
        ·rcases S with S|S|S
         ·linarith only[G,K,P,S,a1,a7,a9,b3,b8,bad62,c0,c8,d0,plusaug89,pluscut9,v]
         ·linarith only[P,S,a4,a7,a9,b1,b3,b8,bad62,c0,c5,c8,d0,pluscut9,r,v,y]
         ·linarith only[I,P,S,W,a4,a7,a9,b3,b8,bad62,c0,c8,d0,pluscut9,pluse63,r,v]
       ·linarith only[E,I,W,a1,a9,b3,b8,bad62,c5,c8,c9,d0,d4,plusaug26,plusaug89,pluscut9,v]
      ·rcases U with U|U
       ·linarith only[E,G,U,a7,a9,b3,b8,bad62,c8,d0,d7,old62,plusaug14,plusaug89,pluscut9,r]
       ·rcases c with c|c|c
        ·linarith only[G,K,U,a4,a7,a9,b8,bad62,c,c5,c9,plusaug26,pluscut9,w,y]
        ·linarith only[E,G,U,a7,a9,b3,b8,bad62,c,c8,d0,d7,old62,plusaug14,plusaug89,pluscut9,r]
        ·linarith only[E,G,U,a7,a9,b3,b8,bad62,c,c8,c9,d0,plusaug14,plusaug26,pluscut9,w]
     ·rcases U with U|U
      ·rcases I with I|I
       ·rcases P with P|P
        ·rcases S with S|S|S
         ·linarith only[G,P,S,a1,a4,a7,a9,b8,bad62,c0,c8,plusaug29,v,w]
         ·linarith only[P,S,U,a4,a7,a9,b3,b8,bad62,c0,c5,c8,d0,plusaug29,pluscut9,w]
         ·linarith only[I,P,S,U,a4,a7,a9,b3,b8,bad62,c0,c5,d0,plusaug29,pluscut9,r,v]
        ·rcases S with S|S|S
         ·linarith only[P,S,V,a1,a4,a7,a9,b8,bad62,c0,c5,plusaug29,pluscut9,r,v]
         ·linarith only[P,S,U,a4,a7,a9,b8,bad62,c0,c5,c8,plusaug29,pluscut9,r,v]
         ·linarith only[I,P,S,U,a4,a7,a9,b3,b8,bad62,c0,c5,d0,plusaug29,pluscut9,r,v]
       ·linarith only[E,I,U,V,W,a1,b3,c5,d0,plusaug14,plusaug26,pluscut9,r]
      ·rcases P with P|P
       ·rcases I with I|I
        ·rcases S with S|S|S
         ·linarith only[G,P,S,a1,a4,a7,a9,b8,bad62,c0,c8,plusaug29,v,w]
         ·rcases c with c|c|c
          ·linarith only[V,c,c5,c8]
          ·linarith only[G,P,S,U,a4,a7,a9,b3,b8,bad62,c,c0,c8,d0,plusaug29,pluscut9,w]
          ·linarith only[P,S,U,a4,a7,a9,b3,b8,bad62,c,c0,c5,c8,d0,plusaug29,pluscut9,w]
         ·linarith only[I,P,S,U,a4,a7,a9,b3,b8,bad62,c0,c5,d0,plusaug29,pluscut9,r,v,y]
        ·rcases u with u|u|u
         ·linarith only[E,I,K,N,P,V,a1,a9,b3,b8,bad62,c5,d0,old62,plusaug29,pluscut9,r,u]
         ·rcases t with t|t
          ·linarith only[E,I,N,U,V,W,a1,b3,c5,d0,n,plusaug26,r,t,u]
          ·rcases c with c|c|c
           ·linarith only[V,c,c5,c8]
           ·linarith only[E,I,N,P,V,a1,c,c1,c5,n,r,u]
           ·rcases S with S|S|S
            ·linarith only[E,I,N,P,S,V,a1,a9,b8,bad62,c,c5,n,plusaug14,plusaug29,u,v,w]
            ·linarith only[E,I,N,S,V,a7,a9,b3,b8,bad62,c,c5,d0,n,plusaug14,plusaug29,t,u,v,w]
            ·linarith only[G,N,S,U,a1,a4,a9,b8,bad62,c,c0,c8,n,plusaug29,pluscut9,t,u,w]
         ·rcases S with S|S|S
          ·linarith only[E,I,K,N,P,S,V,a1,a7,a9,bad62,c5,plusaug14,plusaug29,u,v,y]
          ·linarith only[E,I,N,S,V,a7,a9,b8,bad62,c5,plusaug14,plusaug26,plusaug29,u,v,w,y]
          ·linarith only[E,I,N,S,V,a1,a7,a9,b6,bad62,c5,plusaug14,plusaug26,plusaug29,r,u,v,y]
       ·rcases plusaug77 with plusaug77|plusaug77
        ·linarith only[P,V,a1,a4,a7,a9,b8,bad62,c0,c5,plusaug29,plusaug77,pluscut9,r,v]
        ·rcases I with I|I
         ·rcases S with S|S|S
          ·linarith only[S,plusaug77]
          ·rcases c with c|c|c
           ·linarith only[V,c,c5,c8]
           ·linarith only[P,S,U,a4,a7,a9,b8,bad62,c,c5,c8,plusaug26,plusaug29,plusaug77,pluscut9,r]
           ·linarith only[P,S,U,a4,a7,a9,b3,b8,bad62,c,c5,c8,d0,plusaug29,plusaug77,pluscut9,w]
          ·linarith only[I,P,S,U,a4,a7,a9,b3,b8,bad62,c0,c5,d0,plusaug29,pluscut9,r,v,y]
         ·rcases u with u|u|u
          ·linarith only[E,I,N,V,W,a1,c5,plusaug26,r,u]
          ·rcases t with t|t
           ·linarith only[E,I,N,U,V,W,a1,b3,c5,d0,n,plusaug26,r,t,u]
           ·rcases c with c|c|c
            ·linarith only[V,c,c5,c8]
            ·linarith only[E,I,N,P,U,V,a1,c,c1,c5,n,r,t,u]
            ·rcases S with S|S|S
             ·linarith only[E,I,N,P,S,V,a1,a9,b8,bad62,c,c5,n,plusaug14,plusaug29,t,u,v,w]
             ·linarith only[E,I,N,S,V,a7,a9,b3,b8,bad62,c,c5,d0,n,plusaug14,plusaug29,t,u,v,w]
             ·linarith only[G,N,S,U,a1,a4,a9,b8,bad62,c,c0,c8,n,plusaug29,pluscut9,t,u,w]
          ·rcases S with S|S|S
           ·linarith only[E,I,N,S,V,a1,a7,a9,bad62,c5,plusaug14,plusaug26,plusaug29,r,u,v,y]
           ·linarith only[E,I,N,S,V,a7,a9,b8,bad62,c5,plusaug14,plusaug26,plusaug29,u,v,w,y]
           ·linarith only[E,I,N,S,V,a1,a7,a9,b6,bad62,c5,plusaug14,plusaug26,plusaug29,r,u,v,y]
   ·rcases c8 with c8|c8
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases t with t|t
      ·rcases plusaug89 with plusaug89|plusaug89
       ·rcases I with I|I
        ·rcases plusaug52 with plusaug52|plusaug52
         ·rcases plusaug77 with plusaug77|plusaug77
          ·rcases a3 with a3|a3|a3|a3|a3
           ·linarith only[D,E,a3,a7,a9,bad62,c5,c8,d2,plusaug24,plusaug52,plusaug77,v,w,y]
           ·linarith only[D,a3,a4,plusaug26,plusaug52,plusaug89,w,y]
           ·linarith only[D,E,a3,a7,a9,bad62,c8,d2,plusaug24,plusaug26,plusaug77,pluse63,v,w,y]
           ·linarith only[D,E,a3,a7,a9,bad62,c8,d2,plusaug24,plusaug52,plusaug77,pluse63,v,w,y]
           ·linarith only[a3,plusaug52]
          ·rcases a5 with a5|a5
           ·linarith only[a4,a5,a7,a9,bad62,old62,plusaug24,plusaug26,plusaug52,plusaug77,plusaug89,w]
           ·rcases c0 with c0|c0
            ·rcases u with u|u|u
             ·linarith only[E,L,V,a9,bad62,c0,c8,c9,d2,d4,n,plusaug24,plusaug52,pluse65,u,v,y]
             ·linarith only[L,c0,c8,d4,n,plusaug52,plusaug89,u,y]
             ·linarith only[A,E,L,V,a5,a9,b2,bad62,c0,c8,d4,n,plusaug52,plusaug89,u,v,y]
            ·rcases S with S|S|S
             ·linarith only[S,plusaug77]
             ·rcases u with u|u|u
              ·rcases a3 with a3|a3|a3|a3|a3
               ·linarith only[E,L,S,a3,a5,a9,bad62,c0,c5,d2,n,plusaug24,pluse65,u,v,w,y]
               ·linarith only[D,a3,a4,plusaug26,plusaug52,plusaug89,w,y]
               ·rcases P with P|P
                ·linarith only[E,L,P,S,a3,a5,a9,bad62,c0,c5,c8,n,plusaug24,r,u,v]
                ·linarith only[P,a4,b3,c3,plusaug89]
               ·linarith only[E,L,S,a3,a5,a9,bad62,c0,c5,c8,n,plusaug24,plusaug89,u,v,w]
               ·linarith only[a3,plusaug52]
              ·rcases c with c|c|c
               ·linarith only[D,G,L,S,a5,a9,bad62,c,c0,c5,n,plusaug24,plusaug89,u,v,w,y]
               ·linarith only[L,c,n,plusaug26,plusaug52,u]
               ·linarith only[L,S,a4,a5,a9,bad62,c,c5,c8,n,plusaug24,plusaug26,plusaug52,plusaug89,u,v,w]
              ·linarith only[A,E,L,S,a5,a7,a9,bad62,c5,c8,n,plusaug26,plusaug89,r,u,v,y]
             ·linarith only[I,S,W,a4,a9,b3,bad62,c3,c5,c8,plusaug24,plusaug26,plusaug77,plusaug89,pluscut9,v,w]
         ·rcases S with S|S|S
          ·linarith only[D,E,G,K,S,a1,a9,bad62,c8,d2,old62,plusaug24,plusaug52,w,y]
          ·linarith only[D,E,G,K,S,a1,a9,bad62,c8,d2,old62,plusaug24,plusaug52,w,y]
          ·linarith only[G,I,S,a1,a9,b3,bad62,c3,c8,d2,plusaug24,plusaug26,plusaug52,pluscut9,plussu,v,w,y]
        ·linarith only[E,I,W,a1,c8,d4,plusaug26,plusaug89,r]
       ·rcases S with S|S|S
        ·linarith only[D,E,G,K,S,a7,a9,bad62,c8,old62,plusaug24,plusaug29,plusaug89,pluse65,y]
        ·rcases a5 with a5|a5
         ·linarith only[D,E,S,a5,a7,a9,bad62,c8,plusaug24,plusaug26,plusaug29,plusaug89,pluse63,v,y]
         ·rcases U with U|U
          ·rcases u with u|u|u
           ·linarith only[E,G,K,L,S,a1,a5,a9,bad62,c1,n,plusaug24,plusaug29,plusaug89,r,u]
           ·linarith only[B,D,E,L,S,U,a9,bad62,c8,n,plusaug24,plusaug26,plusaug29,plusaug89,u,v,y]
           ·linarith only[B,D,E,L,S,U,a7,a9,bad62,c8,n,plusaug24,plusaug29,plusaug89,u,w,y]
          ·rcases c with c|c|c
           ·linarith only[D,E,S,U,a7,a9,bad62,c,c5,d7,plusaug24,plusaug89,pluscut9,w,y]
           ·linarith only[B,D,E,S,U,a9,bad62,c,c8,d7,old62,plusaug24,plusaug89,pluscut9,pluse65,r]
           ·linarith only[D,E,S,U,a7,a9,bad62,c,c5,c8,d7,plusaug24,plusaug26,plusaug89,pluscut9,r]
        ·linarith only[D,E,G,S,W,a1,a9,bad62,c8,plusaug24,plusaug26,plusaug29,plusaug89,pluscut9,t,v,w]
      ·linarith only[E,G,a1,a7,a9,b3,bad62,c3,c8,d7,plusaug24,plusaug26,pluscut9,t,w,y]
     ·rcases plusaug77 with plusaug77|plusaug77
      ·rcases plusaug89 with plusaug89|plusaug89
       ·rcases c0 with c0|c0
        ·rcases a5 with a5|a5
         ·rcases plusparA with plusparA|plusparA|plusparA
          ·linarith only[E,V,a5,a9,bad62,c0,c8,c9,d4,plusaug24,plusaug89,plusparA,plussu,w]
          ·linarith only[D,E,a7,a9,b8,bad62,c0,c5,c8,d2,plusaug77,plusaug89,plusparA,v,y]
          ·linarith only[c0,c5,d2,plusaug89,plusparA,y]
         ·linarith only[D,E,G,a1,a5,a9,b8,bad62,c0,c8,d2,plusaug77,plusaug89,v,y]
        ·rcases plusaug52 with plusaug52|plusaug52
         ·rcases a3 with a3|a3|a3|a3|a3
          ·linarith only[D,E,a3,a7,a9,b8,bad62,c0,c5,d2,plusaug52,plusaug77,v,w,y]
          ·linarith only[D,a3,a4,plusaug26,plusaug52,plusaug89,w,y]
          ·rcases u with u|u|u
           ·linarith only[E,L,a3,a7,a9,b8,bad62,c5,c8,d2,n,plusaug26,plusaug77,r,u,v,y]
           ·linarith only[E,L,a3,a7,a9,b8,bad62,c5,c8,n,plusaug26,plusaug77,plusaug89,u,v,w,y]
           ·linarith only[E,L,a3,a7,a9,b8,bad62,c5,c8,d2,n,plusaug26,plusaug77,r,u,v,y]
          ·linarith only[a3,a4,a7,a9,b8,bad62,c0,c5,c8,plusaug52,plusaug77,plusaug89,v,w]
          ·linarith only[a3,plusaug52]
         ·linarith only[E,G,K,a1,a7,a9,b8,bad62,c0,c8,d2,plusaug52,plusaug77,w,y]
       ·linarith only[D,E,G,K,a7,a9,b8,bad62,c8,old62,plusaug29,plusaug77,plusaug89,pluse63,y]
      ·rcases c0 with c0|c0
       ·rcases S with S|S|S
        ·linarith only[S,plusaug77]
        ·rcases plusaug89 with plusaug89|plusaug89
         ·rcases u with u|u|u
          ·linarith only[E,L,S,a9,b8,bad62,c0,c1,c5,c8,c9,d2,d4,plusaug77,u,v,y]
          ·linarith only[L,S,a9,c0,c8,d4,n,plusaug77,plusaug89,u,y]
          ·linarith only[E,L,V,a7,a9,b1,bad62,c0,c8,c9,d4,n,plusaug24,plusaug77,plusaug89,u,y]
         ·rcases u with u|u|u
          ·linarith only[E,G,K,L,S,a1,a7,a9,b8,bad62,c0,c1,c8,old62,plusaug89,u]
          ·linarith only[D,E,L,S,a7,a9,b8,bad62,c0,c1,c5,c8,plusaug89,pluse63,u,v,y]
          ·linarith only[D,E,L,S,V,a7,a9,b8,bad62,c0,c1,c8,plusaug89,pluse63,u,v,y]
        ·linarith only[D,E,G,S,W,a1,a9,b3,b8,bad62,c0,c3,c8,pluscut9,v,w,y]
       ·rcases plusaug52 with plusaug52|plusaug52
        ·rcases S with S|S|S
         ·linarith only[S,plusaug77]
         ·rcases u with u|u|u
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[L,n,plusaug26,plusaug52,plusparA,u]
           ·rcases P with P|P
            ·rcases plusintz with plusintz|plusintz
             ·rcases U with U|U
              ·linarith only[E,L,P,S,U,a9,b8,bad62,c0,c8,n,plusintz,plusparA,r,u,v]
              ·linarith only[E,L,P,S,U,a9,b3,b8,bad62,c0,c3,c8,n,pluscut9,plusintz,plusparA,r,u,y]
             ·linarith only[E,L,P,c0,c5,n,plusintz,plusparA,r,u]
            ·linarith only[E,K,L,P,S,a7,a9,b3,b8,bad62,c1,c3,c8,n,pluse63,plusparA,r,u]
           ·rcases a5 with a5|a5
            ·linarith only[E,G,L,a5,a9,bad62,c5,c9,n,plusaug24,plusaug26,plusaug77,plusparA,r,u]
            ·rcases a3 with a3|a3|a3|a3|a3
             ·linarith only[D,E,L,S,a3,a5,a9,b8,bad62,c0,c5,d2,n,u,v,w,y]
             ·linarith only[G,a3,plusparA]
             ·linarith only[E,L,a3,c5,d2,n,plusparA,r,u,y]
             ·linarith only[E,G,L,a3,c0,c5,n,plusparA,r,u]
             ·linarith only[a3,plusaug52]
          ·rcases plusaug89 with plusaug89|plusaug89
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[D,a4,plusaug26,plusaug52,plusaug89,plusparA,w,y]
            ·rcases c with c|c|c
             ·linarith only[L,S,a4,a7,a9,b8,bad62,c,c0,c5,n,plusaug89,plusparA,u,v,w,y]
             ·linarith only[L,c,n,plusaug26,plusaug52,u]
             ·linarith only[E,L,S,a9,b1,b8,bad62,c,c5,c8,n,plusaug26,plusaug89,plusparA,u,v,w]
            ·linarith only[L,c5,n,plusaug26,plusaug52,plusaug89,plusparA,u,y]
           ·rcases c with c|c|c
            ·linarith only[D,E,L,S,a7,a9,b8,bad62,c,c0,c5,n,plusaug89,u,v,w,y]
            ·linarith only[D,E,L,S,a9,b1,b8,bad62,c,c0,c1,c8,plusaug89,pluse63,pluse65,r,u]
            ·linarith only[D,E,L,S,a7,a9,b8,bad62,c,c5,c8,n,plusaug26,plusaug89,r,u,v]
          ·rcases plusaug89 with plusaug89|plusaug89
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[D,a4,plusaug26,plusaug52,plusaug89,plusparA,w,y]
            ·rcases U with U|U
             ·rcases P with P|P
              ·rcases c with c|c|c
               ·linarith only[E,L,P,U,a7,a9,b8,bad62,c,c5,c9,n,plusparA,u,w,y]
               ·rcases plusintz with plusintz|plusintz
                ·linarith only[E,L,P,S,U,a7,a9,b8,bad62,c,c0,c8,n,plusintz,plusparA,r,u]
                ·linarith only[E,L,P,a7,c,c0,c5,n,plusintz,plusparA,r,u]
               ·rcases plusintz with plusintz|plusintz
                ·linarith only[E,L,S,a7,a9,b1,b8,bad62,c,c8,n,plusaug26,plusaug89,plusintz,plusparA,u,w]
                ·linarith only[E,L,a7,c,c5,n,plusaug26,plusaug89,plusintz,plusparA,r,u]
              ·linarith only[P,a4,b3,c3,plusaug89]
             ·rcases c with c|c|c
              ·linarith only[D,L,U,a4,a9,b3,b8,bad62,c,c3,c5,d7,n,plusaug89,plusparA,u,w,y]
              ·rcases P with P|P
               ·linarith only[E,L,P,U,a7,a9,b3,b8,bad62,c,c0,c3,c5,c8,d7,n,plusparA,r,u]
               ·linarith only[P,a4,b3,c3,plusaug89]
              ·linarith only[E,L,S,U,a7,a9,b3,b8,bad62,c,c3,c5,c8,n,plusaug26,plusaug89,plusparA,u,w]
            ·linarith only[E,L,a7,a9,bad62,c5,c9,n,plusaug24,plusaug26,plusaug77,plusaug89,plusparA,r,u,y]
           ·rcases c with c|c|c
            ·linarith only[D,E,L,S,a7,a9,b8,bad62,c,c0,c5,n,plusaug89,u,v,w,y]
            ·linarith only[D,E,L,S,a9,b1,b8,bad62,c,c0,c1,c8,old62,plusaug89,pluse63,r,u]
            ·linarith only[D,E,L,S,a7,a9,b8,bad62,c,c8,n,plusaug26,plusaug89,pluse63,r,u,v]
         ·rcases c with c|c|c
          ·linarith only[D,G,S,W,a1,a4,a9,b3,b8,bad62,c,c3,plusaug26,pluscut9,v,w,y]
          ·linarith only[D,E,S,W,a9,b3,b8,bad62,c,c3,c5,c8,plusaug26,plusaug52,plusaug77,pluscut9,v,w]
          ·linarith only[D,E,G,S,W,a1,a9,b3,b8,bad62,c,c3,c8,plusaug26,pluscut9,v,w]
        ·rcases S with S|S|S
         ·linarith only[S,plusaug77]
         ·linarith only[S,a9,plusaug52,plusaug77]
         ·linarith only[E,G,S,W,a1,a9,b3,b8,bad62,c3,c8,plusaug26,plusaug52,plusaug77,pluscut9,v,w]
    ·rcases plusaug30 with plusaug30|plusaug30
     ·linarith only[V,c5,c8,plusaug30]
     ·rcases U with U|U
      ·rcases P with P|P
       ·rcases I with I|I
        ·rcases S with S|S|S
         ·linarith only[G,P,S,a1,a4,a7,a9,b8,bad62,c8,plusaug29,plusaug30,v,w]
         ·rcases a5 with a5|a5
          ·linarith only[P,S,U,a4,a5,a7,a9,b8,bad62,c5,c8,plusaug29,plusaug30,w]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases u with u|u|u
            ·linarith only[L,P,S,a4,a5,a9,bad62,c5,c8,n,plusaug24,plusaug29,plusaug30,u,v,w]
            ·linarith only[L,P,S,U,a4,a9,bad62,c5,c8,n,plusaug24,plusaug29,plusaug30,u,v,w,y]
            ·rcases c with c|c|c
             ·linarith only[V,c,c5,c8]
             ·linarith only[A,E,L,P,S,U,a5,a7,a9,bad62,c,c5,n,plusaug29,plusaug30,r,u]
             ·linarith only[A,E,L,P,S,U,a5,a7,a9,bad62,c,c5,n,plusaug29,plusaug30,u,w]
           ·rcases u with u|u|u
            ·linarith only[L,P,S,a4,a5,a9,b8,bad62,c5,c8,n,plusaug29,plusaug30,u,v,w]
            ·rcases c with c|c|c
             ·linarith only[V,c,c5,c8]
             ·linarith only[L,P,S,a4,a5,a9,b8,bad62,c,c5,c8,n,plusaug29,plusaug30,u,v,w]
             ·linarith only[L,P,S,a4,a5,a9,b8,bad62,c,c5,c8,n,plusaug29,plusaug30,u,v,w]
            ·rcases c with c|c|c
             ·linarith only[V,c,c5,c8]
             ·linarith only[E,L,P,S,U,a5,a7,a9,bad62,c,c5,n,plusaug24,plusaug29,plusaug30,r,u]
             ·linarith only[E,L,S,U,V,a5,a7,a9,bad62,c,c5,n,plusaug24,plusaug26,plusaug29,r,u]
         ·linarith only[I,P,S,W,a4,a9,b3,b8,bad62,c3,c5,c8,plusaug29,plusaug30,pluscut9,v,w]
        ·rcases S with S|S|S
         ·linarith only[E,I,P,S,U,V,W,a1,a9,b8,bad62,c5,plusaug29,v,w]
         ·linarith only[D,G,I,S,U,W,a1,a4,a9,b8,bad62,c8,plusaug29,v,w,y]
         ·linarith only[E,I,S,U,V,W,a1,a9,b8,bad62,c5,plusaug26,plusaug29,pluscut9,v,w]
       ·linarith only[G,P,U,a1,a4,a9,b3,b8,bad62,c3,c8,d7,plusaug29,plusaug30,pluscut9,w]
      ·rcases P with P|P
       ·rcases I with I|I
        ·rcases S with S|S|S
         ·linarith only[G,P,S,U,a1,a4,a9,b3,b8,bad62,c3,c8,plusaug29,plusaug30,v,w,y]
         ·rcases u with u|u|u
          ·linarith only[L,P,S,U,a4,a9,b3,b8,bad62,c3,c5,c8,n,plusaug29,plusaug30,u,v,w,y]
          ·linarith only[L,P,S,U,a4,a9,b3,b8,bad62,c3,c5,c8,n,plusaug29,plusaug30,pluscut9,u,w,y]
          ·linarith only[L,P,S,U,a4,a7,a9,b3,b8,bad62,c3,c5,c8,n,plusaug29,plusaug30,u,w,y]
         ·linarith only[I,P,S,U,W,a4,a9,b3,b8,bad62,c3,c5,c8,plusaug29,plusaug30,pluscut9,w,y]
        ·rcases t with t|t
         ·rcases S with S|S|S
          ·linarith only[E,I,P,S,V,W,a1,a9,b8,bad62,c5,plusaug14,plusaug29,v,w]
          ·linarith only[D,E,G,I,S,U,W,a9,b8,bad62,c5,plusaug29,t,v,w,y]
          ·linarith only[E,I,S,U,V,W,a1,a9,b8,bad62,c5,plusaug26,plusaug29,pluscut9,t,w,y]
         ·linarith only[G,a1,a4,a9,b3,b8,bad62,c3,c8,d7,plusaug26,plusaug29,pluscut9,t,w,y]
       ·rcases S with S|S|S
        ·linarith only[D,G,P,S,a1,a4,a7,a9,b3,b8,bad62,c3,c8,plusaug29,plusaug30,v,y]
        ·linarith only[P,S,U,a4,a7,a9,b3,b8,bad62,c3,c5,c8,plusaug29,plusaug30,pluscut9,w,y]
        ·rcases I with I|I
         ·linarith only[I,P,S,U,W,a4,a9,b3,b8,bad62,c3,c5,c8,plusaug29,plusaug30,pluscut9,w,y]
         ·rcases t with t|t
          ·linarith only[E,I,P,S,U,V,W,a1,a9,b8,bad62,c5,plusaug26,plusaug29,pluscut9,t,w]
          ·linarith only[G,S,W,a1,a4,a9,b3,b8,bad62,c3,c8,plusaug29,plusaug30,pluscut9,t,w,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67eight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v)
 {flag active:Bool} (det0:BonusSite64 .eight flag active (k+4*H) o l a g yy R T v w fee):
 0≤15*k-3*l-13*s+5*a+13*d-7*o-3*(a%2)+50*i-24*b+13*yy+3*R+23*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
 have score62:=row62l r pr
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
 have na:=he
 subst zd
 have ex65:=r65eight r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,_,_,hu,hz,det⟩:=det0
 rw[show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail64] at det
 obtain ⟨eo,et,_⟩:=det
 have prev66:=r66eight r pr
 have prev66b:=r66beight r pr
 have ex63:=r63eight r pr
 refine tree67eight (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r0 r11 r3 r40 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - pa;omega
 ·clear * - pd;omega
 ·clear * - pb;omega
 ·clear * - pe;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - ex63;omega
 ·clear * - ex65;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r31;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
