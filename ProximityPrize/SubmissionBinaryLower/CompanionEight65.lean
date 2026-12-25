import ProximityPrize.SubmissionBinaryLower.CompanionEight63
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65eight {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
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
 (a7:0≤ -a-2*d+3*o+i)
 (b4:0≤ g)
 (a9:0≤ yy)
 (v:0≤ -l+2*s-o)
 (W:0≤ k+3*i+T)
 (L:0≤ 1+4*R-e+π₀)
 (N:0≤ 1+4*T+π₀)
 (J:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b1:0≤ -2*l+4*i+3*m)
 (D:0≤ 2*a+2*i+4*R+m)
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
 (b3:0≤ -yr∨0≤ -4+yr)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (score62:0≤ 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusdynamic11:0≤ (-4)-(4*k-2*l+2*a-2*o-6*z+16*i-8*b+4*H-1*xr)∨0≤ (4*k-2*l+2*a-2*o-6*z+16*i-8*b+4*H-1*xr)-(0))
 (plusdynamic24:0≤ (-2)-(k-2*d+2*i+2*R-2*g+yr)∨0≤ (k-2*d+2*i+2*R-2*g+yr)-(0))
 (plusdynamic26:0≤ (0)-(k-1*a+2*d+z-2*R+2*g-2*m-1*yr)∨0≤ (k-1*a+2*d+z-2*R+2*g-2*m-1*yr)-(2))
 (plusdynamic6:0≤ (-4)-(4*k-4*s-4*z+16*i-8*b+4*H-1*xr)∨0≤ (4*k-4*s-4*z+16*i-8*b+4*H-1*xr)-(0))
 (pluse63:0≤ 4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H)
 (plusnnI:0≤ i)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤4*k-2*l-1*s+2*a-3*d-5*z+17*i-8*b+1*R+1*H:=by
 by_contra! bad62
 rcases plusdynamic11 with plusdynamic11|plusdynamic11
 ·rcases P with P|P
  ·rcases b3 with b3|b3
   ·rcases S with S|S|S
    ·linarith only[A,B,E,G,P,S,a0,b3,b4,c1,d0,plusaug29,plusdynamic11,r,score62,v]
    ·linarith only[A,B,D,E,G,S,a9,b3,b4,b6,d0,plusaug29,plusdynamic11,pluse63,r,score62,v]
    ·rcases J with J|J
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·linarith only[A,B,E,G,J,N,S,b3,b4,d0,plusaug29,plusdynamic11,plusnnI,pluspolar62,r,score62,v,y]
      ·linarith only[A,B,E,G,J,N,P,S,b3,b4,d0,plusaug29,plusdynamic11,pluse63,pluspolar62,r,score62,v]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[A,B,E,G,J,N,S,b2,b3,b4,d0,n,plusaug30,plusdynamic11,plusnnI,pluspolar62,v,w]
       ·rcases M with M|M
        ·rcases c with c|c|c
         ·linarith only[A,B,E,G,M,S,W,c,plusaug30,plusdynamic11,pluse63,v]
         ·linarith only[A,B,E,G,J,M,N,P,S,b3,c,d0,n,plusaug29,plusaug30,plusdynamic11,pluse63,r,v]
         ·linarith only[A,B,E,G,J,M,N,S,c,n,plusaug29,plusaug30,plusdynamic11,pluse63,v]
        ·rcases plusdynamic26 with plusdynamic26|plusdynamic26
         ·rcases c with c|c|c
          ·linarith only[B,E,G,M,P,b2,b3,c,d0,n,plusaug30,plusdynamic11,plusdynamic26,pluspolar62,v,y]
          ·linarith only[B,E,G,P,b3,b4,c,d0,plusaug29,plusaug30,plusdynamic11,plusdynamic26,pluse63,r,score62,v]
          ·linarith only[B,E,G,J,M,N,S,c,c3,n,plusaug29,plusaug30,plusdynamic11,plusdynamic26,v,w]
         ·linarith only[A,B,E,G,J,M,N,S,d0,n,plusaug29,plusaug30,plusdynamic11,plusdynamic26,v,w]
      ·rcases c5 with c5|c5
       ·rcases M with M|M
        ·rcases plusaug30 with plusaug30|plusaug30
         ·linarith only[A,B,E,G,M,S,W,plusaug30,plusdynamic11,pluse63,plusnnI,v]
         ·rcases c with c|c|c
          ·linarith only[A,B,E,G,M,b2,c,plusaug30,plusdynamic11,pluse63,pluspolar62,v,w,y]
          ·linarith only[A,B,G,J,M,N,P,S,a4,c,c5,n,plusaug29,plusaug30,plusdynamic11,pluse63,v]
          ·linarith only[A,B,E,G,J,M,N,S,c,n,plusaug29,plusaug30,plusdynamic11,pluse63,v]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·linarith only[A,B,E,G,M,b2,b3,d0,n,plusaug30,plusdynamic11,plusnnI,pluspolar62,v,w]
         ·rcases c with c|c|c
          ·linarith only[A,B,E,G,M,b2,b3,c,d0,n,plusaug30,plusdynamic11,pluspolar62,v,w]
          ·linarith only[A,B,G,J,N,P,S,a4,b4,c,c5,n,plusaug29,plusaug30,plusdynamic11,pluse63,pluspolar62,v]
          ·rcases plusdynamic24 with plusdynamic24|plusdynamic24
           ·linarith only[A,B,E,J,M,N,S,c,d0,n,plusaug29,plusaug30,plusdynamic11,plusdynamic24,v,w]
           ·linarith only[B,E,G,J,M,N,S,c,c3,n,plusaug29,plusaug30,plusdynamic11,plusdynamic24,v,w]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[A,D,E,G,a1,b3,b6,c5,d0,old62,plusaug30,plusdynamic11,plusnnI,r,v]
        ·linarith only[A,D,E,G,a1,b3,b6,c5,d0,old62,plusaug29,plusaug30,plusdynamic11,r,v]
   ·rcases J with J|J
    ·rcases plusaug30 with plusaug30|plusaug30
     ·rcases S with S|S|S
      ·rcases c5 with c5|c5
       ·linarith only[B,G,P,S,a4,c5,plusaug30,plusdynamic11,plusnnI,v,w]
       ·linarith only[D,E,G,J,L,S,c1,c5,d2,plusaug30,plusdynamic11,plusnnI,v,y]
      ·rcases c5 with c5|c5
       ·linarith only[B,P,S,a4,a9,c5,plusaug30,plusdynamic11,plusnnI,v,w]
       ·linarith only[D,E,G,J,L,S,a9,c1,c5,plusaug30,plusdynamic11,v,y]
      ·rcases c5 with c5|c5
       ·linarith only[B,G,J,N,P,S,a4,b4,c5,plusaug30,plusdynamic11,plusnnI,v,w,y]
       ·linarith only[B,D,E,G,J,N,S,W,b4,c5,plusaug30,plusdynamic11,plusnnI,v,y]
     ·rcases plusdynamic24 with plusdynamic24|plusdynamic24
      ·rcases c with c|c|c
       ·rcases S with S|S|S
        ·linarith only[B,D,E,G,P,S,c,d2,plusaug30,plusdynamic11,v,y]
        ·linarith only[B,D,E,P,S,a9,c,d2,plusaug30,plusdynamic11,v,y]
        ·linarith only[B,D,E,G,J,N,S,W,b4,c,plusaug30,plusdynamic11,v,w,y]
       ·rcases a3 with a3|a3|a3|a3|a3
        ·rcases S with S|S|S
         ·linarith only[B,D,E,G,P,S,a3,d2,plusaug30,plusdynamic11,v,y]
         ·linarith only[B,D,E,P,S,a3,a9,d2,plusaug30,plusdynamic11,v,y]
         ·linarith only[B,D,E,G,J,N,S,W,a3,b4,c,plusaug30,plusdynamic11,v,w]
        ·rcases S with S|S|S
         ·linarith only[D,E,G,P,S,a3,d2,plusaug29,plusaug30,plusdynamic11,v,y]
         ·linarith only[D,E,G,P,S,a3,a9,d2,plusaug29,plusaug30,plusdynamic11,v,y]
         ·linarith only[A,S,W,a3,d0,plusaug26,plusdynamic24,v]
        ·rcases plusdynamic26 with plusdynamic26|plusdynamic26
         ·linarith only[J,L,P,a3,b4,bad62,c,c3,n,old62,plusaug29,plusaug30,plusdynamic24,plusdynamic26,r,v]
         ·rcases S with S|S|S
          ·linarith only[B,E,J,L,P,S,a3,n,plusaug29,plusaug30,plusdynamic11,r,v,y]
          ·linarith only[B,E,J,L,P,S,a3,a9,c,n,plusaug29,plusaug30,plusdynamic11,r,v]
          ·linarith only[A,B,E,J,L,N,S,a3,b4,d0,d2,n,plusaug29,plusaug30,plusdynamic11,plusdynamic26,v,w]
        ·rcases c5 with c5|c5
         ·rcases S with S|S|S
          ·linarith only[B,G,P,S,a4,c5,plusaug29,plusaug30,plusdynamic11,v,w]
          ·linarith only[B,P,S,a4,a9,c5,plusaug29,plusaug30,plusdynamic11,v,w]
          ·linarith only[A,B,J,N,P,S,a4,b4,c,c5,d0,plusaug29,plusaug30,plusdynamic11,plusdynamic24,v,w]
         ·rcases S with S|S|S
          ·linarith only[D,E,G,S,a3,c,c5,plusaug29,plusaug30,plusdynamic11,r,v]
          ·linarith only[D,E,S,a3,a9,c,c5,plusaug29,plusaug30,plusdynamic11,r,v]
          ·linarith only[A,E,J,L,N,S,a3,b4,c,c5,d0,n,plusaug29,plusaug30,plusdynamic11,plusdynamic24,r,v]
        ·rcases S with S|S|S
         ·linarith only[E,G,P,S,a3,d2,plusaug29,plusaug30,plusdynamic11,r,v,y]
         ·linarith only[E,G,P,S,a1,a3,a9,plusaug29,plusaug30,plusdynamic11,r,v]
         ·linarith only[A,J,N,P,S,W,a3,c,d0,plusaug30,plusdynamic24,r,v]
       ·rcases c5 with c5|c5
        ·rcases S with S|S|S
         ·linarith only[B,G,P,S,a4,c5,plusaug29,plusaug30,plusdynamic11,v,w]
         ·linarith only[B,P,S,a4,a9,c5,plusaug29,plusaug30,plusdynamic11,v,w]
         ·linarith only[A,B,J,N,P,S,a4,b4,c,c5,d0,plusaug29,plusaug30,plusdynamic11,plusdynamic24,v,w]
        ·rcases S with S|S|S
         ·linarith only[D,E,G,S,c,c5,d2,plusaug29,plusaug30,plusdynamic11,r,v]
         ·linarith only[D,E,S,a9,c,c5,d2,plusaug29,plusaug30,plusdynamic11,r,v]
         ·linarith only[A,E,J,L,N,S,b4,c,c5,d0,d2,n,plusaug29,plusaug30,plusdynamic11,plusdynamic24,r,v]
      ·rcases M with M|M
       ·linarith only[B,E,G,M,b3,bad62,c3,plusaug29,plusaug30,plusdynamic11,plusdynamic24,pluse63,r]
       ·rcases S with S|S|S
        ·linarith only[B,G,M,S,b3,bad62,c3,d2,n,plusaug29,plusaug30,plusdynamic24,pluse63,r,score62,y]
        ·linarith only[B,D,G,M,S,a9,b3,bad62,c3,d2,n,old62,plusaug29,plusaug30,plusdynamic24,r,score62]
        ·linarith only[B,G,J,M,N,P,S,b3,bad62,c3,d2,n,old62,plusaug29,plusaug30,plusdynamic24,r,score62]
    ·rcases plusaug30 with plusaug30|plusaug30
     ·rcases S with S|S|S
      ·linarith only[B,E,G,J,L,P,S,n,plusaug30,plusdynamic11,plusnnI,v,w,y]
      ·rcases c5 with c5|c5
       ·linarith only[B,P,S,a4,a9,c5,plusaug30,plusdynamic11,plusnnI,v,w]
       ·linarith only[B,D,E,G,J,L,S,a9,c1,c5,plusaug30,plusdynamic11,plusnnI,v,y]
      ·rcases M with M|M
       ·linarith only[A,B,D,E,G,M,S,W,b3,c3,plusaug30,plusdynamic11,plusnnI,v,w,y]
       ·rcases plusdynamic24 with plusdynamic24|plusdynamic24
        ·linarith only[A,B,E,J,M,N,S,W,d0,n,plusaug30,plusdynamic11,plusdynamic24,plusnnI,v,w]
        ·linarith only[B,G,J,M,N,S,W,b3,bad62,c3,n,plusaug30,plusdynamic24,plusnnI,v,w]
     ·rcases plusdynamic24 with plusdynamic24|plusdynamic24
      ·rcases c with c|c|c
       ·rcases S with S|S|S
        ·linarith only[B,D,E,G,J,L,P,S,c,n,plusaug30,plusdynamic11,v,y]
        ·linarith only[B,D,E,G,J,L,S,a9,c,n,plusaug30,plusdynamic11,v,w,y]
        ·rcases M with M|M
         ·linarith only[A,B,D,E,G,M,S,W,b3,c,c3,plusaug30,plusdynamic11,v,w,y]
         ·linarith only[A,B,E,G,J,M,N,S,W,c,n,plusaug30,plusdynamic11,v,w]
       ·rcases a3 with a3|a3|a3|a3|a3
        ·rcases S with S|S|S
         ·linarith only[B,D,E,G,J,L,P,S,a3,n,plusaug30,plusdynamic11,v,y]
         ·linarith only[B,E,G,J,L,P,S,a3,a9,c,n,plusaug30,plusdynamic11,v,y]
         ·linarith only[B,E,G,J,L,N,P,S,W,a3,b4,c,n,plusaug30,plusdynamic11,v]
        ·rcases S with S|S|S
         ·linarith only[D,E,G,P,S,a3,d2,plusaug29,plusaug30,plusdynamic11,v,y]
         ·linarith only[D,E,G,P,S,a3,a9,d2,plusaug29,plusaug30,plusdynamic11,v,y]
         ·linarith only[A,S,W,a3,d0,plusaug26,plusdynamic24,v]
        ·rcases S with S|S|S
         ·linarith only[B,E,J,L,P,S,a3,c,n,plusaug29,plusaug30,plusdynamic11,r,v]
         ·linarith only[B,E,J,L,P,S,a3,a9,c,n,plusaug29,plusaug30,plusdynamic11,r,v]
         ·linarith only[B,E,J,L,N,P,S,a3,b4,c,n,plusaug29,plusaug30,plusdynamic11,r,v]
        ·rcases S with S|S|S
         ·linarith only[B,E,G,J,L,S,a3,c,n,plusaug29,plusaug30,plusdynamic11,v,w]
         ·linarith only[B,E,G,J,L,S,a3,a9,c,n,plusaug29,plusaug30,plusdynamic11,v,w]
         ·linarith only[A,J,L,N,P,S,a3,c,d0,n,plusaug30,plusdynamic24,r,v]
        ·rcases S with S|S|S
         ·linarith only[E,G,P,S,a3,d2,plusaug29,plusaug30,plusdynamic11,r,v,y]
         ·linarith only[E,G,P,S,a1,a3,a9,plusaug29,plusaug30,plusdynamic11,r,v]
         ·linarith only[A,J,N,P,S,W,a3,c,d0,n,plusaug30,plusdynamic24,r,v]
       ·rcases S with S|S|S
        ·linarith only[B,E,G,J,L,P,S,c,n,plusaug29,plusaug30,plusdynamic11,v,w]
        ·linarith only[B,D,E,G,J,L,S,a9,c,n,plusaug29,plusaug30,plusdynamic11,v,w]
        ·rcases M with M|M
         ·linarith only[A,B,D,E,J,M,N,S,b3,c,n,plusaug29,plusaug30,plusdynamic11,plusdynamic24,v,w]
         ·linarith only[A,B,E,J,M,N,S,c,d0,n,plusaug29,plusaug30,plusdynamic11,plusdynamic24,v,w]
      ·rcases M with M|M
       ·linarith only[B,E,G,M,b3,bad62,c3,plusaug29,plusaug30,plusdynamic11,plusdynamic24,pluse63,r]
       ·rcases c5 with c5|c5
        ·rcases S with S|S|S
         ·linarith only[B,G,P,S,a4,c5,plusaug29,plusaug30,plusdynamic11,v,w]
         ·linarith only[B,P,S,a4,a9,c5,plusaug29,plusaug30,plusdynamic11,v,w]
         ·rcases c with c|c|c
          ·linarith only[B,G,J,M,N,S,b2,b3,bad62,c,c3,n,plusaug30,plusdynamic24,v,w]
          ·linarith only[A,B,G,J,N,P,S,a4,b3,b4,bad62,c,c3,c5,n,plusaug29,plusaug30,v,w]
          ·linarith only[B,G,J,M,N,S,b3,bad62,c,c3,n,plusaug29,plusaug30,plusdynamic24,v,w]
        ·linarith only[D,E,G,M,bad62,c3,c5,n,old62,plusaug29,plusaug30,plusdynamic11,plusdynamic24,r,v]
  ·rcases b3 with b3|b3
   ·rcases S with S|S|S
    ·linarith only[A,B,E,G,P,S,b3,b4,d0,plusaug29,plusdynamic11,plusnnI,r,score62,v]
    ·linarith only[A,B,D,E,G,S,a9,b3,b4,b6,d0,plusaug29,plusdynamic11,pluse63,r,score62,v]
    ·rcases J with J|J
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·linarith only[A,B,E,G,J,N,S,b3,b4,d0,plusaug29,plusdynamic11,plusnnI,pluspolar62,r,score62,v,y]
      ·linarith only[A,B,E,G,J,N,P,S,b3,b4,d0,plusaug29,plusdynamic11,pluse63,pluspolar62,r,score62,v]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases M with M|M
       ·linarith only[A,B,E,G,M,S,W,plusaug30,plusdynamic11,pluse63,plusnnI,v]
       ·linarith only[A,B,E,G,J,M,N,S,b2,b3,d0,n,plusaug30,plusdynamic11,plusnnI,v,w]
      ·rcases c5 with c5|c5
       ·rcases M with M|M
        ·rcases c with c|c|c
         ·linarith only[A,B,E,G,M,S,W,c,plusaug30,plusdynamic11,pluse63,v]
         ·linarith only[A,B,E,G,J,N,P,S,b4,c,c5,n,plusaug29,plusaug30,plusdynamic11,r,score62,v]
         ·linarith only[A,B,E,G,J,M,N,S,c,n,plusaug29,plusaug30,plusdynamic11,pluse63,v]
        ·rcases c with c|c|c
         ·linarith only[A,B,E,G,J,M,N,S,b2,b3,c,d0,n,plusaug30,plusdynamic11,v,w]
         ·linarith only[A,B,E,G,J,N,P,S,b4,c,c5,n,plusaug29,plusaug30,plusdynamic11,r,score62,v]
         ·rcases plusdynamic24 with plusdynamic24|plusdynamic24
          ·linarith only[A,B,E,J,M,N,S,c,d0,n,plusaug29,plusaug30,plusdynamic11,plusdynamic24,v,w]
          ·linarith only[B,E,G,J,M,N,S,c,c3,n,plusaug29,plusaug30,plusdynamic11,plusdynamic24,v,w]
       ·linarith only[A,D,E,G,a1,b3,b6,c5,d0,old62,plusaug29,plusaug30,plusdynamic11,r,v]
   ·rcases plusaug30 with plusaug30|plusaug30
    ·rcases S with S|S|S
     ·linarith only[B,D,E,G,P,S,b3,c3,plusaug30,plusdynamic11,plusnnI,r,v,y]
     ·linarith only[B,D,E,P,S,a9,b3,c3,plusaug30,plusdynamic11,plusnnI,r,v,y]
     ·rcases c5 with c5|c5
      ·rcases J with J|J
       ·linarith only[A,B,G,J,N,P,S,a4,b3,b4,bad62,c3,c5,plusaug30,plusnnI,v,w,y]
       ·rcases M with M|M
        ·linarith only[A,B,G,M,S,W,b3,c3,c5,plusaug30,plusdynamic11,plusnnI,v,w]
        ·rcases plusdynamic24 with plusdynamic24|plusdynamic24
         ·linarith only[A,B,E,J,M,N,S,W,d0,n,plusaug30,plusdynamic11,plusdynamic24,plusnnI,v,w]
         ·linarith only[B,G,J,M,N,S,W,b3,bad62,c3,n,plusaug30,plusdynamic24,plusnnI,v,w]
      ·rcases M with M|M
       ·linarith only[A,B,D,E,G,M,S,W,b3,c3,c5,plusaug30,plusdynamic11,plusnnI,v,y]
       ·linarith only[A,B,D,E,G,M,S,W,c1,c5,plusaug30,plusdynamic11,plusnnI,v,y]
    ·rcases S with S|S|S
     ·linarith only[B,D,E,G,P,S,b3,c3,plusaug29,plusaug30,plusdynamic11,r,v,y]
     ·linarith only[B,D,E,P,S,a9,b3,c3,plusaug29,plusaug30,plusdynamic11,r,v,y]
     ·rcases M with M|M
      ·rcases c with c|c|c
       ·linarith only[A,B,D,E,G,M,S,W,b3,c,c3,plusaug30,plusdynamic11,v,w,y]
       ·linarith only[A,B,D,E,G,M,P,b1,b3,c,c3,plusaug29,plusaug30,plusdynamic11,r]
       ·linarith only[A,B,D,E,G,M,S,W,b3,c,c3,plusaug29,plusaug30,plusdynamic11,v,w]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases J with J|J
        ·linarith only[A,B,D,E,G,J,M,N,P,S,b3,c3,n,plusaug29,plusaug30,plusdynamic11,pluspolar62,r,v]
        ·rcases c with c|c|c
         ·linarith only[A,B,E,G,J,M,N,S,W,c,n,plusaug30,plusdynamic11,v,w]
         ·linarith only[A,B,D,E,G,J,M,N,P,S,b3,c,c3,n,plusaug29,plusaug30,plusdynamic11,r,v]
         ·rcases plusdynamic24 with plusdynamic24|plusdynamic24
          ·linarith only[A,B,E,J,M,N,S,c,d0,n,plusaug29,plusaug30,plusdynamic11,plusdynamic24,v,w]
          ·linarith only[B,G,J,M,N,S,b3,bad62,c,c3,n,plusaug29,plusaug30,plusdynamic24,v,w]
       ·linarith only[A,B,E,G,M,b3,c3,n,plusaug29,plusaug30,plusdynamic11,pluspolar62,w,y]
 ·rcases plusdynamic6 with plusdynamic6|plusdynamic6
  ·rcases P with P|P
   ·rcases b3 with b3|b3
    ·rcases c5 with c5|c5
     ·rcases S with S|S|S
      ·linarith only[A,B,P,S,a4,a7,bad62,c5,plusaug29,plusdynamic11,plusdynamic6,plusnnI,score62]
      ·linarith only[A,B,P,S,a4,a9,bad62,c5,plusaug29,plusdynamic11,plusnnI,score62,v]
      ·rcases J with J|J
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[A,B,J,N,P,S,W,a4,b4,bad62,c5,plusaug30,plusdynamic11,plusdynamic6,plusnnI,score62,y]
        ·linarith only[A,B,J,N,P,S,a4,b4,bad62,c5,plusaug29,plusaug30,plusdynamic6,pluse63,v,w,y]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·rcases plusaug30 with plusaug30|plusaug30
         ·linarith only[A,B,J,N,P,S,W,a4,b4,bad62,c1,plusaug30,plusdynamic11,plusdynamic6,plusnnI,pluspolar62,v]
         ·rcases c with c|c|c
          ·linarith only[B,E,J,N,S,W,b3,b4,c,d0,n,plusaug30,plusdynamic6,pluspolar62,v,w]
          ·linarith only[A,B,J,N,P,S,a4,b4,bad62,c,c5,n,plusaug29,plusaug30,plusdynamic11,plusdynamic6,pluse63]
          ·linarith only[A,B,J,N,P,S,a4,b4,bad62,c,n,plusaug29,plusaug30,plusdynamic11,pluspolar62,r,v]
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases plusdynamic26 with plusdynamic26|plusdynamic26
          ·linarith only[a4,b2,b3,bad62,d0,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,plusnnI,pluspolar62,r,v,y]
          ·rcases M with M|M
           ·linarith only[A,B,J,M,N,S,a4,bad62,c1,c5,d0,plusaug30,plusdynamic11,plusdynamic26,pluse63,plusnnI,pluspolar62,v]
           ·linarith only[A,B,J,M,N,S,a4,bad62,c1,d0,n,plusaug30,plusdynamic11,plusdynamic26,plusnnI,pluspolar62,v]
         ·rcases c with c|c|c
          ·linarith only[A,B,a4,b2,bad62,c,plusaug30,plusdynamic11,r,v]
          ·linarith only[A,B,J,L,N,P,S,a4,b4,bad62,c,c5,n,plusaug29,plusaug30,plusdynamic11,plusdynamic6,pluspolar62]
          ·rcases M with M|M
           ·linarith only[A,B,J,M,N,S,a4,bad62,c,c5,n,plusaug29,plusaug30,plusdynamic11,pluspolar62,v,w]
           ·linarith only[A,B,J,M,N,S,a4,bad62,c,n,plusaug29,plusaug30,plusdynamic11,pluspolar62,r,v]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·linarith only[A,E,a7,b1,b3,b4,bad62,c5,d0,old62,plusaug30,plusdynamic6,plusnnI,pluspolar62,r,y]
       ·rcases plusdynamic26 with plusdynamic26|plusdynamic26
        ·linarith only[b3,bad62,c5,d0,old62,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,plusnnI,pluspolar62,r,v,y]
        ·rcases M with M|M
         ·linarith only[A,D,E,M,b1,bad62,c5,d0,old62,plusaug30,plusdynamic26,plusdynamic6,plusnnI,pluspolar62,r]
         ·linarith only[A,E,M,a7,b1,bad62,c1,c5,d0,old62,plusaug30,plusdynamic26,plusdynamic6,plusnnI,pluspolar62,r]
      ·linarith only[A,D,E,b3,b6,bad62,c5,d0,old62,plusaug29,plusaug30,plusdynamic11,pluse63,r,v]
    ·rcases J with J|J
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases S with S|S|S
       ·linarith only[A,B,J,L,S,a4,a7,bad62,c1,d2,plusaug30,plusdynamic11,plusdynamic6,plusnnI,score62,y]
       ·rcases c5 with c5|c5
        ·linarith only[A,B,P,S,a4,a9,bad62,c5,plusaug30,plusdynamic11,plusnnI,score62,v]
        ·linarith only[D,E,J,L,S,a9,c1,c5,plusaug30,plusdynamic6,y]
       ·linarith only[A,B,J,L,N,S,W,a4,b3,b4,bad62,c1,c3,plusaug30,plusdynamic11,plusnnI,r,v,y]
      ·rcases S with S|S|S
       ·linarith only[A,P,S,a4,bad62,d2,plusaug29,plusaug30,plusdynamic11,plusdynamic6,pluse63,r,y]
       ·rcases c5 with c5|c5
        ·linarith only[A,B,P,S,a4,a9,bad62,c5,plusaug29,plusaug30,plusdynamic11,score62,v]
        ·linarith only[A,J,L,S,a4,a9,bad62,c5,n,old62,plusaug29,plusaug30,plusdynamic11,pluse63,r,v,y]
       ·linarith only[A,B,J,L,N,S,W,a4,b3,b4,bad62,c3,n,plusaug29,plusaug30,plusdynamic11,r,v,y]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases S with S|S|S
       ·linarith only[A,B,J,L,P,S,a4,a7,bad62,c1,d2,plusaug30,plusdynamic11,plusdynamic6,plusnnI,y]
       ·rcases c5 with c5|c5
        ·linarith only[A,B,P,S,a4,a9,bad62,c5,plusaug30,plusdynamic11,plusnnI,score62,v]
        ·linarith only[A,B,D,E,J,L,S,a7,a9,bad62,c1,c5,plusaug30,plusdynamic6,plusnnI,v,y]
       ·rcases M with M|M
        ·linarith only[A,B,D,M,S,W,a4,b3,bad62,c3,plusaug30,plusdynamic11,plusnnI,v,y]
        ·linarith only[A,B,J,M,N,S,W,a4,b3,bad62,c1,c3,plusaug30,plusdynamic11,plusnnI,r,v]
      ·rcases S with S|S|S
       ·linarith only[A,J,L,P,S,a4,bad62,n,old62,plusaug29,plusaug30,plusdynamic11,plusdynamic6,pluse63,r,y]
       ·linarith only[A,B,J,L,P,S,a4,a9,bad62,n,plusaug29,plusaug30,plusdynamic11,pluse63,r,v,y]
       ·rcases M with M|M
        ·linarith only[A,B,M,S,W,a4,b3,bad62,c3,plusaug29,plusaug30,plusdynamic11,pluse63,r,v]
        ·linarith only[A,B,J,M,N,S,W,a4,b3,bad62,c3,n,plusaug29,plusaug30,plusdynamic11,r,v]
   ·rcases c5 with c5|c5
    ·rcases plusaug30 with plusaug30|plusaug30
     ·rcases S with S|S|S
      ·linarith only[B,E,P,S,a7,b2,b4,c5,d2,plusaug30,plusdynamic6,plusnnI,score62,y]
      ·linarith only[A,B,P,S,a4,a9,b4,bad62,c5,d2,plusaug30,plusdynamic6,plusnnI,score62,v,y]
      ·rcases J with J|J
       ·linarith only[A,B,J,N,S,W,a4,b2,b4,bad62,c5,plusaug30,plusdynamic11,plusdynamic6,plusnnI,score62,y]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·linarith only[A,B,J,N,S,W,a4,b4,bad62,n,plusaug30,plusdynamic11,plusdynamic6,plusnnI,pluspolar62,v]
        ·rcases M with M|M
         ·rcases plusdynamic26 with plusdynamic26|plusdynamic26
          ·linarith only[A,B,M,a4,b2,bad62,c3,c5,plusaug30,plusdynamic11,plusdynamic26,pluse63,plusnnI,pluspolar62,y]
          ·linarith only[A,B,J,M,N,S,a4,bad62,c1,c5,d0,plusaug30,plusdynamic11,plusdynamic26,pluse63,plusnnI,pluspolar62,v]
         ·linarith only[A,B,J,M,N,S,W,a4,bad62,c1,plusaug30,plusdynamic11,plusdynamic6,plusnnI,pluspolar62,v]
     ·rcases S with S|S|S
      ·linarith only[B,E,P,S,a7,b4,b6,c5,d2,plusaug29,plusaug30,plusdynamic6,pluse63,r]
      ·linarith only[A,B,P,S,a4,a9,b4,bad62,c5,plusaug29,plusaug30,plusdynamic6,pluse63,r,v]
      ·rcases J with J|J
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·linarith only[A,B,E,J,N,P,S,b4,bad62,c5,plusaug29,plusaug30,plusdynamic6,pluse63,pluspolar62,r,v]
        ·linarith only[A,B,J,N,P,S,a4,b4,bad62,c5,plusaug29,plusaug30,pluse63,pluspolar62,v,w,y]
       ·rcases c with c|c|c
        ·linarith only[A,B,a4,b2,bad62,c,plusaug30,plusdynamic11,r,v]
        ·linarith only[A,B,E,J,N,P,S,b4,bad62,c,c5,n,old62,plusaug29,plusaug30,plusdynamic6,pluse63,r]
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·linarith only[A,B,J,N,S,a4,b4,bad62,c,n,plusaug29,plusaug30,plusdynamic11,plusdynamic6,pluspolar62,v]
         ·rcases M with M|M
          ·linarith only[A,B,J,M,N,S,a4,bad62,c,c5,n,plusaug29,plusaug30,plusdynamic11,pluspolar62,v,w]
          ·linarith only[A,B,J,M,N,S,a4,bad62,c,n,plusaug29,plusaug30,plusdynamic11,pluspolar62,r,v]
    ·rcases plusaug30 with plusaug30|plusaug30
     ·rcases J with J|J
      ·rcases S with S|S|S
       ·linarith only[A,E,G,J,L,S,a7,bad62,c1,c5,d2,plusaug30,plusdynamic11,plusdynamic6,plusnnI,y]
       ·linarith only[D,E,J,L,S,a9,c1,c5,plusaug30,plusdynamic6,y]
       ·linarith only[B,D,E,J,L,N,S,b4,c1,c5,plusaug30,plusdynamic6,plusnnI,y]
      ·rcases S with S|S|S
       ·linarith only[A,E,G,J,L,S,a7,bad62,c1,c5,old62,plusaug30,plusdynamic11,plusdynamic6,plusnnI,y]
       ·linarith only[A,B,D,E,J,L,S,a7,a9,bad62,c1,c5,plusaug30,plusdynamic6,plusnnI,v,y]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·linarith only[A,J,L,N,S,W,a4,b4,bad62,c1,c5,plusaug30,plusdynamic11,plusdynamic6,plusnnI,pluspolar62,r,v]
        ·rcases plusdynamic26 with plusdynamic26|plusdynamic26
         ·rcases M with M|M
          ·linarith only[M,S,W,a4,b6,bad62,c3,plusaug30,plusdynamic11,plusdynamic26,pluspolar62,y]
          ·linarith only[A,E,G,M,S,W,a7,bad62,c1,c3,c5,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,y]
         ·rcases M with M|M
          ·linarith only[A,D,E,J,M,N,S,b1,bad62,c1,c5,d0,plusaug30,plusdynamic26,plusdynamic6,plusnnI,pluspolar62,r]
          ·linarith only[A,E,J,M,N,S,a7,c1,c5,d0,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,plusnnI,pluspolar62,r,v]
     ·rcases b3 with b3|b3
      ·linarith only[A,D,E,b3,b6,bad62,c5,d0,old62,plusaug29,plusaug30,plusdynamic11,pluse63,r,v]
      ·rcases c with c|c|c
       ·linarith only[A,B,a4,bad62,c,c5,old62,plusaug30,plusdynamic11,r,v]
       ·linarith only[A,D,P,a4,b1,b3,b4,bad62,c,c3,c5,old62,plusaug29,plusaug30,plusdynamic11,r]
       ·rcases S with S|S|S
        ·linarith only[A,D,P,S,a4,a7,b3,bad62,c,c3,plusaug29,plusaug30,plusdynamic11,plusdynamic6,r,v]
        ·linarith only[A,D,E,P,S,a9,b3,b4,bad62,c,c3,c5,plusaug29,plusaug30,pluse63,r,v]
        ·rcases M with M|M
         ·linarith only[A,D,M,S,W,b3,bad62,c,c3,c5,plusaug29,plusaug30,plusdynamic11,pluse63,r,v]
         ·linarith only[A,D,M,S,W,a4,b3,bad62,c3,c5,n,plusaug29,plusaug30,plusdynamic11,r,v]
  ·rcases c5 with c5|c5
   ·rcases plusaug30 with plusaug30|plusaug30
    ·rcases plusdynamic26 with plusdynamic26|plusdynamic26
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·linarith only[V,a1,a4,b2,b4,bad62,c3,plusaug30,plusdynamic11,plusdynamic26,pluspolar62,r,v,y]
      ·linarith only[A,a0,a4,b2,bad62,c1,c3,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,pluspolar62,v,y]
     ·rcases P with P|P
      ·rcases S with S|S|S
       ·linarith only[A,B,G,P,S,a4,a7,bad62,c5,plusaug30,plusdynamic11,plusnnI,v]
       ·linarith only[A,B,P,S,a4,a7,a9,bad62,c5,plusaug30,plusdynamic11,plusdynamic6,plusnnI,v]
       ·rcases J with J|J
        ·linarith only[A,B,J,N,P,S,a4,b1,b4,bad62,c5,d0,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,plusnnI,v]
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·linarith only[A,B,G,J,N,P,S,a4,b4,bad62,c1,d0,plusaug30,plusdynamic11,plusdynamic26,plusnnI,pluspolar62,v]
         ·linarith only[A,J,N,S,a4,bad62,c1,d0,plusdynamic11,plusdynamic26,plusdynamic6,plusnnI,pluspolar62,r,v]
      ·rcases S with S|S|S
       ·linarith only[A,B,G,P,S,a4,a7,bad62,c5,d0,d2,plusaug30,plusdynamic26,plusnnI,v,y]
       ·linarith only[A,B,P,S,a4,a7,a9,bad62,c5,d0,d2,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,plusnnI,v]
       ·rcases plusdynamic24 with plusdynamic24|plusdynamic24
        ·rcases J with J|J
         ·linarith only[A,B,J,N,S,W,a4,b1,b4,bad62,d0,plusaug30,plusdynamic24,plusdynamic26,plusdynamic6,plusnnI,v]
         ·linarith only[A,B,J,N,S,a4,b2,bad62,c1,d0,plusaug30,plusdynamic24,plusdynamic26,plusdynamic6,plusnnI,r,v]
        ·rcases J with J|J
         ·linarith only[B,G,J,N,S,a4,b1,b4,b6,bad62,c3,plusaug30,plusdynamic11,plusdynamic24,plusdynamic26,plusnnI]
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[G,J,N,S,a4,b4,bad62,c3,n,plusaug30,plusdynamic11,plusdynamic24,plusdynamic26,plusnnI,pluspolar62,v]
          ·linarith only[A,J,N,S,a4,bad62,c1,d0,plusdynamic11,plusdynamic26,plusdynamic6,plusnnI,pluspolar62,r,v]
    ·rcases S with S|S|S
     ·linarith only[A,B,G,S,a4,bad62,d2,plusaug29,plusaug30,plusdynamic11,pluse63,r,v,y]
     ·linarith only[A,B,S,a4,a7,a9,bad62,c5,d2,plusaug29,plusaug30,plusdynamic11,plusdynamic6,v,y]
     ·rcases J with J|J
      ·rcases P with P|P
       ·linarith only[A,J,N,P,S,a4,b4,b6,bad62,c5,plusaug29,plusaug30,plusdynamic11,plusdynamic6,r,v,y]
       ·rcases plusdynamic26 with plusdynamic26|plusdynamic26
        ·rcases c with c|c|c
         ·linarith only[A,B,G,J,N,P,S,a4,b2,b4,bad62,c,c5,plusaug30,v,w,y]
         ·linarith only[A,G,P,a4,b4,bad62,c,c3,c5,old62,plusaug29,plusaug30,plusdynamic26,pluse63,r,v]
         ·linarith only[G,J,N,S,a4,b4,b6,bad62,c,c3,c5,plusaug29,plusaug30,plusdynamic11,plusdynamic26,pluse63,r,v]
        ·linarith only[A,B,J,N,S,a4,b4,bad62,d0,d2,plusaug29,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,pluse63,r,v]
      ·rcases P with P|P
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·linarith only[A,J,N,P,S,V,W,a4,bad62,n,plusaug30,plusdynamic11,plusdynamic6,pluspolar62,r,v]
        ·linarith only[A,J,N,S,V,W,a4,bad62,n,plusaug30,plusdynamic11,plusdynamic6,pluspolar62,r,v]
       ·rcases plusdynamic26 with plusdynamic26|plusdynamic26
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·rcases c with c|c|c
          ·linarith only[A,B,a4,b2,bad62,c,plusaug30,plusdynamic11,r,v]
          ·linarith only[A,G,P,a4,b4,bad62,c,c3,c5,old62,plusaug29,plusaug30,plusdynamic26,pluse63,r,v]
          ·linarith only[G,J,N,S,a4,b4,bad62,c,c3,n,plusaug29,plusaug30,plusdynamic11,plusdynamic26,pluspolar62,v]
         ·linarith only[A,J,N,S,V,W,a4,bad62,n,plusaug30,plusdynamic11,plusdynamic6,pluspolar62,r,v]
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·linarith only[A,B,G,J,N,S,a4,b4,bad62,d0,n,plusaug29,plusaug30,plusdynamic11,plusdynamic26,pluspolar62,v]
         ·linarith only[A,J,N,S,a4,bad62,d0,n,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,pluspolar62,r,v]
   ·rcases plusaug30 with plusaug30|plusaug30
    ·rcases S with S|S|S
     ·linarith only[A,G,S,a4,a7,bad62,c5,d2,plusaug30,plusdynamic11,plusnnI,r,v,y]
     ·linarith only[A,S,a4,a7,a9,b1,bad62,d2,plusaug30,plusdynamic11,plusdynamic6,plusnnI,r,v,y]
     ·rcases plusdynamic26 with plusdynamic26|plusdynamic26
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·linarith only[G,S,W,a4,b4,bad62,c3,plusaug30,plusdynamic11,plusdynamic26,pluspolar62,v,y]
       ·linarith only[A,a4,bad62,c3,c5,old62,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,plusnnI,pluspolar62,r,v,y]
      ·linarith only[A,S,W,a0,a4,b1,bad62,c1,c5,d0,old62,plusaug30,plusdynamic11,plusdynamic26,plusdynamic6,v]
    ·linarith only[A,a4,bad62,c5,old62,plusaug29,plusaug30,plusdynamic11,plusdynamic6,pluse63,r,v]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65eight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v)
 {flag active:Bool} (det0:BonusSite64 .eight flag active (k+4*H) o l a g yy R T v w fee):
 0≤4*k-2*l-1*s+2*a-3*d-5*(a%2)+17*i-8*b+1*R+1*H:=by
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
 obtain ⟨x₀,y₀,u₀,z₀,_,_,hu,hz,det⟩:=det0
 rw[show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail64] at det
 obtain ⟨eo,et,_⟩:=det
 have ex63:=r63eight r pr
 refine tree65eight (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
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
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - ex63;omega
 ·clear * - r0;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
