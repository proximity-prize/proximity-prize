import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part0 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases c0 with c0|c0
 ·rcases R4 with R4|R4
  ·rcases p0 with p0|p0
   ·linarith only[M,Q9,R4,W,a0,bad62,c1,h,old62,p,p0,plusaug20,plusaug23]
   ·rcases x1 with x1|x1
    ·rcases d8 with d8|d8
     ·rcases c with c|c|c
      ·linarith only[M,Q9,W,Xh,a0,a7,b2,bad62,c,c2,c3,d4,d8,e2,h,p,t,v]
      ·linarith only[M,Q9,W,Xh,a1,a7,b2,bad62,c,c3,c4,c8,d2,d8,d9,e2,h,q,t,v,x1]
      ·rcases pluscross67 with pluscross67|pluscross67
       ·linarith only[Q9,R4,W,Xh,a9,b2,bad62,c,d9,j,n,p0,plusaug20,plusaug23,pluscross67,r,t,v]
       ·linarith only[Q9,R4,W,Xh,a0,b2,bad62,c,c0,h,j,n,plusaug20,plusaug8,pluscross67,r,t,v]
     ·rcases c with c|c|c
      ·linarith only[M,Q9,W,Xh,a0,a7,b2,bad62,c,c2,c3,d4,d8,e2,h,p,t]
      ·linarith only[M,Xh,a1,a7,b2,bad62,c,d2,d8,d9,e2,h,q,t,x,x1]
      ·rcases pluscross67 with pluscross67|pluscross67
       ·linarith only[Q9,R4,W,Xh,a7,b2,bad62,c,d2,d8,d9,h,j,n,p0,plusaug20,pluscross67,q,r,t,v,x1]
       ·linarith only[M,Q9,R4,V,W,Xh,a0,a7,b2,bad62,c,c3,d2,d8,e7,pluscross67,r,x,x1]
    ·rcases c with c|c|c
     ·linarith only[A,I,Q9,W,Xh,a0,b2,bad62,c,c6,e2,h,j,p,t,x,x1]
     ·linarith only[Q9,W,a0,a1,b2,bad62,c,c1,c6,h,j,p,plusaug20,plusaug23,plusaug8,t,x1]
     ·rcases C with C|C
      ·linarith only[C,M,Q9,R4,W,a0,b2,b3,bad62,c,j,n,p,p0,plusaug20,plusaug23,r,v]
      ·linarith only[A,C,E,G,I,Q9,W,a0,b2,bad62,c,c6,j,n,p,p0,plusaug23,plusaug8,r,x1]
  ·rcases d8 with d8|d8
   ·rcases x1 with x1|x1
    ·rcases c with c|c|c
     ·linarith only[L,M,Q9,R4,W,Xh,a7,b2,bad62,c,c0,c2,d4,d8,e2,h,n,p,t,v]
     ·linarith only[M,Q9,R4,W,Xh,a1,a7,b2,bad62,c,c0,c8,d2,d8,d9,e2,h,n,q,t,v,x1]
     ·rcases e8 with e8|e8
      ·rcases C with C|C
       ·rcases j7 with j7|j7
        ·linarith only[C,d2,d8,j7]
        ·rcases U4 with U4|U4
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[C,F,M,Q9,U4,W,a7,b2,b3,bad62,c,d2,d9,j,j7,n,p,plusaug41,q,r,score62,v,x1]
          ·linarith only[Q9,U4,W,a7,b3,bad62,c,c3,c8,d9,j7,n,old62,p,plusaug20,plusaug23,plusaug41,q,r,v,x1]
          ·linarith only[Q9,R4,U4,W,bad62,c,c0,d9,j,n,old62,plusaug20,plusaug41,r,score62,v]
         ·linarith only[Q9,U4,W,a0,b2,bad62,c,c0,j,n,old62,p,plusaug20,r,score62,v]
       ·linarith only[C,E,G,a7,c8,d2,d8,e8,x1]
      ·linarith only[Q9,R4,W,a0,b2,bad62,c,c0,c3,e8,h,n,p,r,score62,t,v]
    ·rcases D with D|D
     ·rcases c with c|c|c
      ·linarith only[D,Q9,W,Xh,a7,a9,b2,bad62,c,c4,c6,d8,e2,h,old62,p,t,x,x1]
      ·linarith only[D,Q9,R4,W,Xh,a1,a7,a9,b2,bad62,c,c0,c1,c4,c6,d8,d9,e2,old62,p,t,x1]
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[D,F,M,Q9,W,b2,bad62,c,c0,d9,j,n,old62,p,plusaug41,q,r,score62,v]
       ·linarith only[D,Q9,W,a0,a9,b2,bad62,c,c0,c6,j,n,old62,p,plusaug20,plusaug41,r,score62,t,v,x1]
       ·linarith only[Q9,R4,W,b2,bad62,c,c0,d9,j,n,old62,plusaug20,plusaug41,r,score62,v]
     ·rcases c with c|c|c
      ·linarith only[A,D,I,Q9,R4,W,Xh,a0,a7,a9,b2,bad62,c,c2,c4,c6,d8,e2,h,p,t,x1]
      ·linarith only[A,I,M,Q9,R4,W,Xh,a1,a9,b2,bad62,c,c0,c1,c6,d9,h,j,p,t,x1]
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[F,Q9,R4,W,a0,b2,bad62,c,c0,h,j,n,p,plusaug41,r,score62,t,v]
       ·linarith only[D,Q9,W,a0,b2,bad62,c,c0,c2,c6,j,n,old62,p,plusaug20,plusaug41,r,score62,t,v,x1]
       ·linarith only[Q9,R4,W,b2,bad62,c,c0,d9,j,n,old62,plusaug20,plusaug41,r,score62,v]
   ·rcases c with c|c|c
    ·linarith only[L,M,Q9,R4,W,Xh,a7,b2,bad62,c,c0,c2,d4,d8,e2,h,n,p,t,v]
    ·linarith only[M,Q9,R4,W,Xh,a1,a7,a9,b2,bad62,c,c0,c1,d8,d9,e2,h,p,t]
    ·rcases s8 with s8|s8
     ·rcases U4 with U4|U4
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[F,Q9,R4,U4,W,bad62,c,c0,d9,j,n,p,plusaug41,r,s8,score62,t,v]
       ·linarith only[Q9,U4,W,a0,a7,a9,bad62,c,c0,c3,d8,e2,n,old62,p,plusaug41,r,s8,score62,v]
       ·linarith only[Q9,R4,U4,W,bad62,c,c0,d9,j,n,old62,plusaug20,plusaug41,r,score62,v]
      ·linarith only[Q9,U4,W,a0,b2,bad62,c,c0,j,n,old62,p,plusaug20,r,score62,v]
     ·linarith only[Q9,R4,W,a0,b2,bad62,c,c0,h,j,n,p,r,s8,score62,t,v]
 ·rcases x1 with x1|x1
  ·rcases d8 with d8|d8
   ·rcases c with c|c|c
    ·linarith only[M,Q9,W,Xh,a0,a7,b2,bad62,c,c2,c3,d4,d8,e2,h,p,t,v]
    ·linarith only[M,Q9,W,Xh,a1,a7,b2,bad62,c,c3,c4,c8,d2,d8,d9,e2,h,q,t,v,x1]
    ·rcases C with C|C
     ·rcases j7 with j7|j7
      ·linarith only[C,d2,d8,j7]
      ·rcases U4 with U4|U4
       ·rcases pluscross67 with pluscross67|pluscross67
        ·rcases f5 with f5|f5
         ·linarith only[Q9,U4,W,Xh,a0,a7,b2,b3,bad62,c,c3,c8,d2,f5,j7,n,old62,plusaug20,r,score62,v,x1]
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[M,Q9,U4,W,bad62,c,d2,d9,f5,j,n,old62,plusaug20,plusaug23,pluscross67,pluspolar62,q,r,t,v,x1]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[C,F,Q9,U4,W,b2,b3,bad62,c,c0,d2,d9,f5,j,n,plusaug20,plusboost63,pluscross67,pluspolar62,q,r,v,x1]
           ·linarith only[U4,W,a5,bad62,c,d9,f5,j,n,p,plusaug20,plusaug23,plusboost63,pluspolar62,q,r,t,v]
           ·linarith only[Q9,U4,W,b2,bad62,c,d2,d9,f5,j,n,plusaug20,plusaug23,plusboost63,pluscross67,pluspolar62,q,r,t,v,x1]
        ·linarith only[Q9,U4,W,Xh,a7,b2,b3,bad62,c,c3,c8,d2,d9,j7,n,old62,plusaug20,pluscross67,r,score62,v,x1]
       ·rcases D with D|D
        ·rcases a8 with a8|a8
         ·linarith only[C,M,Q9,U4,W,a0,a5,a7,a8,b2,b3,b8,bad62,c,c8,d2,h,j7,n,p,q,score62,v,x1]
         ·linarith only[D,F,Q9,U4,W,a8,a9,b2,b8,bad62,c,c0,d9,j,n,old62,p,q,r,score62,v]
        ·rcases f5 with f5|f5
         ·linarith only[D,M,Q9,U4,W,a0,a7,b2,b3,bad62,c,c2,c3,d2,d8,e7,f5,j7,n,plusaug23,r,t,v,x1]
         ·rcases E0 with E0|E0
          ·linarith only[C,E0,F,M,Q9,U4,a0,b2,b3,bad62,c,c0,j,n,p,plusaug20,plusaug23,r,t,v]
          ·rcases a8 with a8|a8
           ·linarith only[C,D,M,Q9,W,a5,a7,a8,b2,b3,b8,bad62,c,c0,c6,c8,d9,f5,h,j7,n,p,q,score62,v]
           ·rcases s8 with s8|s8
            ·rcases pluscross67 with pluscross67|pluscross67
             ·linarith only[D,E0,F,Q9,W,a8,b2,b8,bad62,c,c0,d2,d9,j,n,old62,pluscross67,q,r,s8,score62,v,x1]
             ·linarith only[C,D,E0,M,Q9,U4,a8,b3,b8,bad62,c,c0,c2,d9,j,n,p,plusaug23,pluscross67,r,s8,v]
            ·rcases pluscross67 with pluscross67|pluscross67
             ·linarith only[D,E0,M,Q9,W,b2,bad62,c,c0,d2,d9,h,j,n,old62,p,pluscross67,q,s8,score62,v,x1]
             ·linarith only[C,D,M,Q9,W,a0,b2,b3,bad62,c,c0,c2,h,j,n,p,pluscross67,r,s8,score62,v]
     ·linarith only[C,E,G,M,Q9,W,a0,a5,a7,b2,bad62,c,c3,c8,d2,d8,e2,h,n,p,r,score62,v,x1]
   ·rcases c with c|c|c
    ·linarith only[M,Q9,W,Xh,a0,a7,b2,bad62,c,c2,c3,d4,d8,e2,h,p,t]
    ·linarith only[M,Xh,a1,a7,b2,bad62,c,d2,d8,d9,e2,h,q,t,x,x1]
    ·rcases C with C|C
     ·rcases U4 with U4|U4
      ·rcases R4 with R4|R4
       ·linarith only[C,M,Q9,R4,W,Xh,a0,a7,b2,b3,bad62,c,d2,d8,j,n,plusaug20,plusaug23,q,r,v,x1]
       ·rcases j7 with j7|j7
        ·linarith only[C,F,M,Q9,R4,U4,W,a7,b3,bad62,c,c0,d2,d8,d9,e2,j,j7,n,plusaug20,plusaug23,q,r,x1]
        ·rcases f5 with f5|f5
         ·linarith only[Q9,R4,U4,W,Xh,a7,b2,b3,bad62,c,c3,c8,d2,d8,f5,j7,n,old62,plusaug20,r,v,x1]
         ·rcases pluscross67 with pluscross67|pluscross67
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·linarith only[M,Q9,U4,W,bad62,c,d2,d9,f5,j,n,old62,plusaug20,plusaug23,pluscross67,pluspolar62,q,r,t,v,x1]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[C,F,R4,U4,W,b3,bad62,c,c0,d2,d9,f5,j,n,plusaug20,plusboost63,pluscross67,pluspolar62,q,r,v,x1]
            ·linarith only[Q9,U4,W,a5,a7,bad62,c,c8,d8,d9,f5,n,p,plusaug20,plusaug23,plusboost63,pluspolar62,q,r,t,v]
            ·linarith only[Q9,R4,U4,W,bad62,c,d2,d9,f5,j,n,plusaug20,plusaug23,plusboost63,pluscross67,pluspolar62,q,r,t,v,x1]
          ·linarith only[M,Q9,U4,W,a7,b3,bad62,c,c3,d2,d9,f5,j7,n,old62,p,plusaug20,plusaug23,pluscross67,r,v,x1]
      ·rcases a8 with a8|a8
       ·linarith only[C,L,M,Q9,U4,W,a0,a5,a8,b2,b3,b8,bad62,c,c8,d2,h,j,n,p,score62,v,x1]
       ·rcases p0 with p0|p0
        ·linarith only[C,F,M,Q9,U4,W,a0,a8,b2,b3,b8,bad62,c,c0,j,n,old62,p,p0,score62,v]
        ·rcases D with D|D
         ·linarith only[D,F,Q9,U4,W,a8,a9,b2,b8,bad62,c,d9,j,n,old62,p0,plusaug20,q,r,score62,v]
         ·rcases pluscross67 with pluscross67|pluscross67
          ·linarith only[D,Q9,U4,W,a8,b2,b8,bad62,c,c2,d2,d9,j,n,old62,p0,plusaug20,pluscross67,q,r,score62,v,x1]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[C,D,M,Q9,U4,W,a8,b2,b3,b8,bad62,c,c2,d9,j,n,p,p0,plusboost63,pluscross67,r,v]
           ·linarith only[C,L,M,Q9,U4,V,a0,a5,a7,a8,b2,b3,b8,bad62,c,d4,d8,n,p,p0,plusboost63,score62,v]
           ·linarith only[C,D,M,Q9,U4,W,a8,b2,b3,b8,bad62,c,c2,d9,j,n,p,p0,plusaug23,plusboost63,pluscross67,v]
     ·linarith only[C,E,F,G,M,Q9,W,a5,a7,b2,bad62,c,c0,c3,d2,d8,d9,e2,h,n,plusaug23,q,r,x1]
  ·rcases c with c|c|c
   ·linarith only[A,I,Q9,W,Xh,a0,b2,bad62,c,c6,e2,h,j,p,t,x,x1]
   ·linarith only[Q9,W,a0,a1,b2,bad62,c,c1,c6,h,j,p,plusaug20,plusaug23,plusaug8,t,x1]
   ·rcases D with D|D
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·linarith only[D,Q9,W,a0,a5,a9,b2,bad62,c,c6,j,p,plusaug20,plusaug23,pluspolar62,r,t,x1]
     ·rcases f5 with f5|f5
      ·linarith only[D,F,Q9,W,a0,a9,b2,bad62,c,c0,c6,f5,j,p,plusaug20,plusaug23,pluspolar62,r,t,x1]
      ·rcases a8 with a8|a8
       ·linarith only[D,F,Q9,W,Xh,a8,a9,b2,b8,bad62,c,c0,c6,f5,h,j,p,pluspolar62,q,t,x1]
       ·rcases s8 with s8|s8
        ·rcases U4 with U4|U4
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[F,a8,b8,plusaug41,s8]
          ·linarith only[Q9,U4,W,bad62,c6,d9,f5,old62,p,plusaug20,plusaug23,plusaug41,x1]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[D,F,Q9,W,b2,bad62,c,c0,d9,h,j,n,old62,plusaug20,plusaug41,plusboost63,pluspolar62,q,r,v]
           ·linarith only[F,Q9,U4,W,a5,a8,b8,bad62,c,c6,d9,f5,j,old62,plusaug41,plusboost63,q,score62,t,x1]
           ·linarith only[F,Q9,U4,W,a0,a8,b2,b8,bad62,c,j,n,plusaug20,plusaug23,plusaug41,plusboost63,pluspolar62,t,v]
         ·linarith only[D,F,Q9,U4,a8,b2,b8,bad62,c,c0,d9,j,n,old62,p,pluspolar62,q,s8,score62,t,v]
        ·linarith only[D,F,Q9,W,a0,b2,bad62,c,c0,h,j,n,old62,p,pluspolar62,q,s8,score62,t,v]
    ·rcases C with C|C
     ·rcases U4 with U4|U4
      ·rcases R4 with R4|R4
       ·linarith only[C,M,Q9,R4,W,a0,b2,b3,bad62,c,h,j,n,p,plusaug20,plusaug23,r,t,v]
       ·rcases a8 with a8|a8
        ·linarith only[A,C,D,I,Q9,R4,U4,W,a8,a9,b3,b8,bad62,c,c2,c6,d9,h,j,n,old62,p,score62,x1]
        ·rcases m4 with m4|m4
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[C,D,Q9,R4,W,a8,b2,b3,b8,bad62,c,c2,c6,d9,j,m4,n,p,plusaug23,pluspolar62,r,x1]
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·linarith only[F,Q9,R4,U4,W,b2,bad62,c,h,j,n,p,plusaug41,pluspolar62,r,score62,t,v]
           ·linarith only[Q9,U4,W,bad62,c6,d9,m4,old62,p,plusaug20,plusaug23,plusaug41,x1]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[C,F,Q9,R4,U4,W,b3,bad62,c,c0,d9,h,j,n,plusaug20,plusaug41,plusboost63,pluspolar62,r,v]
            ·linarith only[D,Q9,R4,U4,W,Xh,a8,b8,bad62,c,c2,c6,d9,j,m4,old62,plusaug41,plusboost63,t,x1]
            ·linarith only[F,Q9,R4,U4,W,a8,b8,bad62,c,d9,j,n,plusaug20,plusaug23,plusaug41,plusboost63,pluspolar62,t,v]
         ·linarith only[A,C,D,I,M,R4,W,a0,a8,b2,b3,b8,bad62,c,c2,j,m4,n,old62,p,plusaug23,r,v]
      ·rcases a8 with a8|a8
       ·linarith only[C,D,L,Q9,U4,W,a0,a8,b2,b3,b8,bad62,c,c0,c2,c6,j,n,old62,p,score62,t,v,x1]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·linarith only[C,D,M,Q9,U4,W,a0,a8,b2,b3,b8,bad62,c,c2,c6,j,n,p,pluspolar62,r,score62,v,x1]
        ·rcases pluscross67 with pluscross67|pluscross67
         ·linarith only[F,M,Q9,U4,W,a8,b2,b8,bad62,c,c0,d9,j,n,old62,p,pluscross67,pluspolar62,score62,v]
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[D,F,Q9,U4,W,b2,bad62,c,d9,j,n,old62,p,plusaug41,pluscross67,pluspolar62,r,score62,v]
          ·linarith only[C,D,L,Q9,U4,W,a0,a8,b2,b3,b8,bad62,c,c0,c2,c6,j,n,old62,p,plusaug41,pluspolar62,score62,x1]
          ·linarith only[C,D,Q9,U4,W,a8,b2,b3,b8,bad62,c,c0,c2,d9,j,n,plusaug41,pluscross67,pluspolar62,r,score62,v]
     ·rcases plusaug70 with plusaug70|plusaug70
      ·linarith only[A,C,D,E,G,I,M,Q9,W,a0,bad62,c,c1,c2,h,j,n,old62,p,plusaug20,plusaug23,plusaug70,r]
      ·linarith only[A,C,D,E,G,I,M,Q9,W,a0,b2,bad62,c,c2,c6,e2,j,n,p,plusaug23,plusaug70,r,score62,x1]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part1 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases v with v|v
 ·exact tree67NqCross_part0 L V F c2 j c3 d4 b2 d9 a0 e2 a9 h p e7 I a5 A c8 a1 G q x r b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh d2 c6 W v f5 j7 e8 x1 m4 s8 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug41 plusaug70 plusaug8 plusboost63 pluscross67 pluspolar62 bad62
 ·rcases x1 with x1|x1
  ·rcases c with c|c|c
   ·linarith only[A,E,G,I,Q9,U,W,Xh,a0,b2,bad62,c,e2,h,j,n,old62,p,t,v]
   ·linarith only[E,G,Q9,U,W,Xh,a1,b2,bad62,c,d2,d9,e2,h,j,n,q,t,v,x,x1]
   ·rcases D with D|D
    ·linarith only[D,E,Q9,W,a5,a9,b2,bad62,c,d9,e2,j,m7,n,old62,p,plusaug20,plusaug23,r,v,x]
    ·rcases U4 with U4|U4
     ·rcases t7 with t7|t7
      ·linarith only[E,Q9,W,a9,b2,bad62,c,h,j,m7,n,p,plusaug20,plusaug23,plusaug8,r,t,t7,v,x]
      ·rcases R4 with R4|R4
       ·linarith only[E,G,Q9,R4,U,W,a0,b2,bad62,c,h,j,n,p,plusaug20,plusaug23,plusaug8,r,t,v,x]
       ·rcases s8 with s8|s8
        ·rcases d8 with d8|d8
         ·rcases a8 with a8|a8
          ·linarith only[A,D,E,I,Q9,W,a0,a7,a8,b8,bad62,c,c2,c3,c4,d8,e2,m7,old62,p,s8,score62,t,t7,v]
          ·linarith only[A,D,E,G,I,Q9,R4,U,W,a7,a8,b8,bad62,c,c2,c3,d8,d9,n,old62,p,plusaug23,s8,t,t7,v]
         ·linarith only[E,G,U,U4,W,a7,b2,bad62,c,c3,d2,d8,d9,e2,h,n,old62,q,r,s8,score62,v,x,x1]
        ·linarith only[A,D,E,G,I,Q9,R4,U,U4,W,Xh,a0,bad62,c,c2,h,j,k1,n,p,s8,t,v]
     ·linarith only[A,D,E,G,I,Q9,U,U4,W,a0,a5,b2,bad62,c,c2,e2,j,n,p,r,score62,t,v]
  ·rcases D with D|D
   ·rcases c with c|c|c
    ·linarith only[D,Q9,W,Xh,a9,b2,bad62,c,c6,e2,h,j,old62,p,t,x,x1]
    ·linarith only[D,E,Q9,W,Xh,a1,a9,b2,bad62,c,c1,c6,d9,j,m7,n,old62,p,t,v,x,x1]
    ·linarith only[D,E,Q9,W,a5,a9,b2,bad62,c,c6,e2,j,m7,n,old62,p,plusaug20,plusaug23,r,v,x1]
   ·rcases R4 with R4|R4
    ·rcases c with c|c|c
     ·linarith only[A,I,Q9,W,Xh,a0,b2,bad62,c,c6,e2,h,j,p,t,x,x1]
     ·linarith only[Q9,W,a0,a1,b2,bad62,c,c1,c6,h,j,p,plusaug20,plusaug23,plusaug8,t,x1]
     ·linarith only[E,G,Q9,R4,U,W,a0,b2,bad62,c,c6,h,j,n,p,plusaug20,plusaug23,plusaug8,r,t,v,x1]
    ·rcases c with c|c|c
     ·linarith only[A,D,I,Q9,R4,W,Xh,a0,b2,bad62,c,c2,c6,e2,h,j,p,t,x1]
     ·linarith only[A,D,E,G,I,Q9,R4,U,W,Xh,a1,b2,bad62,c,c1,c2,c6,d9,h,j,n,p,t,v,x1]
     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
      ·linarith only[A,D,E,F,G,I,Q9,U,W,a0,b2,bad62,c,c6,j,n,old62,p,plusaug41,r,score62,t,v,x1]
      ·linarith only[D,E,G,Q9,U,W,a0,b2,bad62,c,c2,c6,j,n,p,plusaug20,plusaug23,plusaug41,r,score62,t,v,x1]
      ·linarith only[A,D,E,G,I,Q9,R4,U,W,b2,bad62,c,c2,c6,d9,j,n,plusaug23,plusaug41,r,score62,t,v,x1]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part2 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases plusaug24 with plusaug24|plusaug24
 ·rcases j7 with j7|j7
  ·rcases c with c|c|c
   ·rcases U4 with U4|U4
    ·rcases R4 with R4|R4
     ·linarith only[M,R4,V,Xh,bad62,c,c1,d9,h,h3,j,p,p0,t,x]
     ·linarith only[A,I,R4,U4,W,bad62,c,c6,d9,h,h3,j,old62,p,plusaug24,t,x,x1]
    ·linarith only[L,U4,b2,bad62,c,c0,d9,j,n,old62,p,plusaug24,v,x]
   ·rcases U4 with U4|U4
    ·rcases plusaug70 with plusaug70|plusaug70
     ·rcases C with C|C
      ·linarith only[A,C,I,M,a1,b1,b3,bad62,c,c1,d2,h,h3,j,j7,n,p,plusaug24,plusaug70,r,x,x1]
      ·rcases m4 with m4|m4
       ·rcases t7 with t7|t7
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·rcases pluscross67 with pluscross67|pluscross67
          ·linarith only[C,E,F,G,M,V,Xh,a1,a9,bad62,c,c1,h,h3,j,m4,n,old62,plusaug41,plusaug70,pluscross67]
          ·linarith only[C,E,F,G,M,V,Xh,a1,a9,bad62,c,c1,h,h3,j,m4,n,old62,plusaug41,plusaug70,pluscross67,t7]
         ·linarith only[M,a1,a9,bad62,c,c0,c1,c6,h3,j,old62,plusaug24,plusaug41,plusaug70,q,t,t7,x,x1]
         ·linarith only[C,E,G,M,V,Xh,a1,bad62,c,c1,c6,d9,h,h3,j,m4,n,plusaug41,x,x1]
        ·rcases pluscross67 with pluscross67|pluscross67
         ·linarith only[A,I,M,Q9,U4,W,Xh,a1,bad62,c,c0,h3,j,m4,n,old62,plusaug70,pluscross67,t7,v]
         ·linarith only[A,C,E,G,I,M,a1,bad62,c,c0,d9,h3,j,m4,n,old62,p,plusaug24,plusaug70,pluscross67,t7]
       ·linarith only[A,C,E,G,I,M,Q9,a1,bad62,c,c1,d9,e5,h,j,m4,n,p,plusaug24,plusaug70,x]
     ·linarith only[A,I,U4,W,Xh,a1,bad62,c,c6,d9,h,h3,j,old62,p,p0,plusaug70,t,x,x1]
    ·linarith only[L,U4,V,Xh,a1,b2,bad62,c,c0,c1,d9,h,j,n,old62,p,v,x]
   ·rcases t7 with t7|t7
    ·linarith only[M,a8,b1,b4,b8,bad62,c,c1,d2,d9,h,h3,j,j7,p,p0,plusaug24,q,t,t7,x,x1]
    ·rcases U4 with U4|U4
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[A,I,M,Q9,U4,V,Xh,b1,b4,bad62,c,c0,c6,d9,h3,j,j7,n,pluscross67,score62,t7,v,x1]
      ·rcases C with C|C
       ·linarith only[A,C,I,U4,W,a8,b1,b4,b8,bad62,c,c0,c6,d9,h,h3,j,j7,n,p,p0,plusaug24,pluscross67,r,x1]
       ·linarith only[A,C,E,G,I,L,b1,b4,bad62,c,c0,c6,d9,j,j7,n,old62,p,plusaug24,pluscross67,x1]
     ·linarith only[A,I,L,U4,V,Xh,b1,b4,bad62,c,c0,d2,d9,e5,j,j7,n,p,p0,q,v,x,x1]
  ·rcases m4 with m4|m4
   ·rcases U4 with U4|U4
    ·rcases R4 with R4|R4
     ·rcases pluscross67 with pluscross67|pluscross67
      ·rcases c with c|c|c
       ·linarith only[M,R4,Xh,a7,a9,b3,bad62,c,c1,c6,d9,h,h3,j7,p0,pluscross67,r,t,x]
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·linarith only[F,M,R4,V,Xh,a1,a9,bad62,c,c1,h3,j,old62,p0,plusaug41,pluscross67,t,x]
        ·linarith only[R4,plusaug41,x]
        ·linarith only[M,Q9,V,Xh,a1,a7,a8,b3,b8,bad62,c,c1,c6,d9,h,h3,j,j7,n,plusaug41,t,v,x]
       ·linarith only[M,Q9,R4,V,W,Xh,a7,a8,a9,b3,b8,bad62,c,c6,d9,h,j7,n,p0,pluscross67,t,v,x]
      ·linarith only[R4,d9,e7,m4,pluscross67]
     ·rcases C with C|C
      ·rcases plusaug70 with plusaug70|plusaug70
       ·rcases s8 with s8|s8
        ·rcases c with c|c|c
         ·linarith only[a8,b8,bad62,c,c1,c6,d9,h3,j,m4,plusaug24,plusaug70,q,r,s8,t,x,x1]
         ·linarith only[R4,a1,a8,a9,b8,bad62,c,c0,c1,c6,d9,h3,j,m4,old62,plusaug24,q,s8,t,x,x1]
         ·linarith only[Q9,R4,a8,a9,b8,bad62,c,c0,c6,h3,j,m4,n,old62,p,plusaug24,plusaug70,q,s8,t,v,x1]
        ·rcases e8 with e8|e8
         ·rcases pluscross67 with pluscross67|pluscross67
          ·rcases c with c|c|c
           ·linarith only[M,R4,V,Xh,a7,a9,b3,bad62,c,c0,c1,c6,h,h3,j7,plusaug70,pluscross67,s8,t,x]
           ·linarith only[C,M,R4,Xh,a1,a8,a9,b3,b8,bad62,c,c0,c1,h,h3,j,n,old62,plusaug70,pluscross67,s8]
           ·linarith only[C,M,R4,a8,a9,b3,b8,bad62,c,c0,c1,h,h3,j,n,old62,plusaug24,plusaug70,pluscross67,s8]
          ·rcases c with c|c|c
           ·linarith only[C,M,R4,U4,W,a7,a9,b3,bad62,c,c1,c6,h,h3,j7,m4,n,plusaug24,plusaug70,pluscross67,q,s8,t]
           ·linarith only[C,M,R4,U4,W,a1,a7,a9,b3,bad62,c,c1,c6,e8,h,h3,j7,m4,n,old62,plusaug24,plusaug70,pluscross67,s8]
           ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
            ·linarith only[C,F,M,R4,U4,W,a8,a9,b3,b8,bad62,c,c1,h,h3,j,m4,n,old62,plusaug24,plusaug70,pluscross67,plusord66]
            ·linarith only[C,Q9,W,a8,a9,b3,b8,bad62,c,c0,h,h3,j,m4,n,p,plusaug24,plusaug70,pluscross67,plusord66,s8,v]
            ·linarith only[Q9,R4,U4,d9,plusord66]
            ·linarith only[M,R4,U4,W,a8,b8,bad62,c,c0,h,h3,j,m4,n,old62,plusaug24,plusaug70,pluscross67,plusord66,v,x]
            ·linarith only[C,I,M,Q9,U4,W,a8,a9,b3,b8,bad62,c,c0,c1,h,h3,j,n,old62,plusaug24,plusaug70,pluscross67,plusord66]
            ·linarith only[A,C,Q9,W,a8,a9,b3,b8,bad62,c,c0,h,h3,j,m4,n,p,plusaug24,plusaug70,pluscross67,plusord66,s8,v]
            ·linarith only[C,R4,U4,W,a7,a9,b3,bad62,c,c0,c1,c6,e8,h3,j7,m4,n,old62,plusaug24,plusaug70,pluscross67,plusord66,s8]
         ·rcases c with c|c|c
          ·linarith only[M,R4,U4,W,bad62,c,c1,e8,h,h3,p,plusaug24,plusaug70,t,x]
          ·linarith only[C,M,R4,U4,V,W,a1,a8,a9,b3,b8,bad62,c,c3,e8,h,h3,n,p,plusaug70,score62,v]
          ·linarith only[C,M,R4,U4,V,W,a8,a9,b3,b8,bad62,c,c3,e8,h,h3,n,p,plusaug70,score62,v]
       ·rcases c with c|c|c
        ·linarith only[C,R4,U4,W,Xh,a7,b3,bad62,c,c6,d9,h3,j7,m4,n,old62,p,plusaug70,q,r,v,x1]
        ·linarith only[C,R4,U4,W,a1,a7,b3,bad62,c,c6,d9,h3,j7,m4,n,old62,p,plusaug24,plusaug70,q,r,v,x1]
        ·rcases s8 with s8|s8
         ·linarith only[C,Q9,a5,a7,a8,b3,b8,bad62,c,c6,d9,h3,j7,m4,n,old62,plusaug24,plusaug70,q,s8,t,v,x,x1]
         ·linarith only[C,R4,U4,W,a7,b3,bad62,c,c6,h,h3,j7,m4,n,old62,p,p0,plusaug24,plusaug70,q,s8,v]
      ·rcases plusaug70 with plusaug70|plusaug70
       ·rcases s8 with s8|s8
        ·rcases c with c|c|c
         ·linarith only[a8,b8,bad62,c,c1,c6,d9,h3,j,m4,plusaug24,plusaug70,q,r,s8,t,x,x1]
         ·linarith only[R4,a1,a8,a9,b8,bad62,c,c0,c1,c6,d9,h3,j,m4,old62,plusaug24,q,s8,t,x,x1]
         ·linarith only[C,E,G,R4,a8,a9,b8,bad62,c,c0,c6,h3,j,m4,n,old62,p,plusaug24,plusaug70,q,s8,t,x1]
        ·rcases e8 with e8|e8
         ·rcases E0 with E0|E0
          ·rcases c with c|c|c
           ·linarith only[E0,M,R4,a7,a9,b3,bad62,c,c1,c6,d9,e8,h,h3,j7,p,plusaug24,plusaug70,s8,t]
           ·linarith only[C,E,E0,G,M,R4,a1,a7,a9,b3,bad62,c,c1,c6,e8,h,h3,j7,m4,n,old62,p,plusaug24,plusaug70,s8]
           ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
            ·linarith only[C,E,E0,F,G,M,R4,a8,b8,bad62,c,c1,h,h3,j,m4,n,old62,p,plusaug24,plusaug70,plusord66]
            ·linarith only[C,E,G,M,R4,a9,bad62,c,c0,c6,h,h3,j,m4,n,p,plusaug24,plusaug70,plusord66,q,s8,x1]
            ·linarith only[Q9,R4,U4,d9,plusord66]
            ·linarith only[C,E,E0,G,M,R4,W,a7,a8,b3,b8,bad62,c,c6,h,h3,j,j7,m4,n,old62,plusaug24,plusord66,q,s8,v]
            ·linarith only[C,E,E0,G,I,R4,a8,b8,bad62,c,c1,c6,d9,h,h3,j,n,plusaug24,plusaug70,plusord66,q,s8,x1]
            ·linarith only[A,C,E,G,M,R4,a9,bad62,c,c0,c6,h,h3,j,m4,n,p,plusaug24,plusaug70,plusord66,q,s8,x1]
            ·linarith only[C,E,E0,G,R4,a7,a9,b3,bad62,c,c0,c1,c6,e8,h3,j7,m4,n,old62,p,plusaug24,plusaug70,plusord66,s8]
          ·rcases c with c|c|c
           ·linarith only[A,E0,I,M,U4,V,W,Xh,a5,a7,b3,bad62,c,c6,h,h3,j7,n,old62,plusaug70,q,r,t,v]
           ·linarith only[A,C,E,E0,G,I,M,R4,U4,W,Xh,a1,bad62,c,c0,h3,j,m4,n,old62,q,v]
           ·linarith only[C,E,E0,G,M,R4,U4,W,a8,b8,bad62,c,c0,h,h3,j,m4,n,old62,plusaug24,plusaug70,q,v]
         ·rcases c with c|c|c
          ·linarith only[M,R4,U4,W,bad62,c,c1,d9,e8,h,h3,m4,plusaug24,plusaug70,q,t,x]
          ·linarith only[M,R4,U4,V,W,Xh,a1,bad62,c,c1,c3,e8,h,h3,old62,p,plusaug70]
          ·linarith only[C,E,G,M,R4,U4,V,W,Xh,bad62,c,c3,e8,h3,m4,n,p,plusaug70,q,score62]
       ·rcases c with c|c|c
        ·linarith only[C,E,G,R4,U4,W,Xh,a7,b3,bad62,c,c6,d9,h3,j7,m4,n,old62,p,plusaug70,r,v,x,x1]
        ·linarith only[C,E,G,R4,U4,W,a1,a7,b3,bad62,c,c6,d9,h3,j7,m4,n,old62,p,plusaug24,plusaug70,r,score62,v,x1]
        ·linarith only[C,E,G,R4,U4,W,bad62,c,c6,d9,h3,j,m4,n,old62,p,plusaug24,plusaug70,q,r,x1]
    ·rcases c with c|c|c
     ·linarith only[L,U4,b2,bad62,c,c0,d9,j,m4,n,old62,plusaug24,q,v,x]
     ·linarith only[L,U4,V,Xh,a1,b2,bad62,c,c0,c1,d9,h,j,m4,n,old62,p,q,v]
     ·rcases s8 with s8|s8
      ·linarith only[Q9,U4,a5,a8,b8,bad62,c,c0,d9,e2,e5,j,m4,n,plusaug24,q,s8,t,v,x]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·linarith only[L,U4,V,Xh,a5,a8,b8,bad62,c,c0,d9,j,m4,n,p,p0,pluspolar62,q,s8,score62,v]
       ·rcases R4 with R4|R4
        ·linarith only[L,R4,U4,V,Xh,a8,b2,b8,bad62,c,c0,d9,h,j,m4,n,p,pluspolar62,q,v]
        ·linarith only[L,R4,U4,bad62,c,c0,d9,j,n,old62,p,plusaug24,pluspolar62,s8,v]
   ·rcases R4 with R4|R4
    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
     ·linarith only[A,F,I,a0,m4,plusaug41]
     ·linarith only[R4,plusaug41,x]
     ·rcases c with c|c|c
      ·linarith only[A,I,M,Q9,V,Xh,a7,a8,b2,b3,b8,bad62,c,c6,d9,h,j7,m4,n,plusaug41,v,x]
      ·linarith only[A,I,M,Q9,V,Xh,a1,bad62,c,c0,c1,d9,h,j,m4,n,p0,plusaug41,t,v,x]
      ·linarith only[A,I,M,Q9,V,W,Xh,a8,b8,bad62,c,c0,d9,h,j,m4,n,p0,plusaug41,t,v,x]
    ·rcases c with c|c|c
     ·linarith only[A,I,Q9,R4,a0,b2,bad62,c,c0,j,m4,n,old62,p,plusaug24,v,x]
     ·linarith only[A,I,Q9,R4,a0,a1,a9,bad62,c,c0,c1,e5,j,m4,n,old62,p,plusaug24,t,v,x]
     ·linarith only[A,I,Q9,R4,W,a8,a9,b8,bad62,c,c0,h,j,m4,n,old62,p,p0,plusaug20,plusaug24,v,x]
 ·rcases m4 with m4|m4
  ·rcases c with c|c|c
   ·linarith only[M,W,Xh,bad62,c,c0,c6,d9,h,j,m4,n,p,p0,plusaug24,t,v,x,x1]
   ·rcases pluscross67 with pluscross67|pluscross67
    ·linarith only[M,Q9,Xh,a1,a9,bad62,c,c1,d9,h,h3,j,n,plusaug24,pluscross67,t,v,x]
    ·linarith only[Q9,Xh,a1,a9,bad62,c,c0,c6,d9,h3,j,m4,n,old62,plusaug23,plusaug24,pluscross67,t,v,x,x1]
   ·rcases pluscross67 with pluscross67|pluscross67
    ·linarith only[Q9,Xh,a8,a9,b8,bad62,c,c0,c1,c6,d9,h,h3,j,m4,n,old62,plusaug24,pluscross67,v,x,x1]
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
      ·linarith only[plusaug23,plusboost63]
      ·linarith only[Q9,a8,b8,bad62,c,c0,d9,h3,j,m4,n,old62,p0,plusaug24,plusboost63,pluscross67,pluspolar62,q,v,x]
      ·linarith only[a5,a8,b8,bad62,c,c6,d9,h3,j,m4,old62,plusaug23,plusaug24,plusboost63,q,t,x,x1]
      ·linarith only[Q9,W,a8,b8,bad62,c,c0,d9,h3,j,m4,n,plusaug23,plusaug24,plusboost63,pluscross67,q,t,v,x]
     ·linarith only[Q9,a8,b8,bad62,c,c0,d9,h3,j,m4,n,old62,plusaug23,plusaug24,pluscross67,pluspolar62,q,v,x]
  ·rcases D with D|D
   ·rcases c with c|c|c
    ·linarith only[A,D,I,Q9,a9,bad62,c,c1,e2,j,m4,n,old62,p,plusaug23,plusaug24,v,x]
    ·linarith only[A,D,I,Q9,a1,a9,bad62,c,c1,e2,j,m4,n,old62,p,plusaug23,plusaug24,v,x]
    ·linarith only[A,D,I,Q9,a5,a8,a9,b8,bad62,c,c1,e2,j,m4,n,old62,p,plusaug24,score62,t,v,x]
   ·rcases pluscross67 with pluscross67|pluscross67
    ·rcases c with c|c|c
     ·linarith only[A,I,Q9,Xh,a9,bad62,c,c1,d9,e5,h,j,m4,n,plusaug24,pluscross67,t,v,x]
     ·linarith only[A,I,Q9,V,Xh,a1,a9,bad62,c,c1,d9,h,j,m4,n,plusaug24,pluscross67,t,v,x]
     ·linarith only[A,D,I,Q9,Xh,a8,a9,b8,bad62,c,c1,c2,d9,e5,h,j,m4,n,plusaug24,pluscross67,t,v,x]
    ·rcases c with c|c|c
     ·linarith only[A,I,Q9,Xh,bad62,c,c0,d9,e5,h,j,m4,n,p,plusaug24,pluscross67,t,v,x]
     ·linarith only[A,I,Q9,Xh,a1,bad62,c,c0,c1,d9,e5,h,j,m4,n,p,plusaug24,pluscross67,t,v,x]
     ·linarith only[A,D,I,Q9,Xh,a8,b8,bad62,c,c0,c2,d9,e5,j,m4,n,p,plusaug24,pluscross67,t,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part3 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases x1 with x1|x1
 ·rcases c with c|c|c
  ·linarith only[M,Q9,V,W,Xh,bad62,c,c0,d2,d9,e2,h,h3,j,n,p0,q,v,x,x1]
  ·linarith only[M,Q9,Xh,a1,bad62,c,c0,d2,d9,e2,h,h3,j,n,old62,p0,plusaug20,q,v,x,x1]
  ·linarith only[Q9,W,Xh,a5,a8,b8,bad62,c,c0,d2,d9,h,h3,j,n,old62,p0,q,r,v,x,x1]
 ·exact tree67NqCross_part2 L V F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I a5 A a1 G q x r b8 a8 t c1 c c0 D b1 a7 n b3 b4 E C M Xh d2 c6 e5 W v j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part4 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases p0 with p0|p0
 ·exact tree67NqCross_part3 L V F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I a5 A a1 G q x r b8 a8 t c1 c c0 D b1 a7 n b3 b4 E C M Xh d2 c6 e5 W v j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·rcases pluscross67 with pluscross67|pluscross67
  ·rcases plusaug70 with plusaug70|plusaug70
   ·rcases c with c|c|c
    ·linarith only[M,Q9,Xh,a9,bad62,c,c1,d9,h,h3,j,n,plusaug70,pluscross67,t,v,x]
    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
     ·linarith only[F,M,V,Xh,a1,a9,bad62,c,c1,h,h3,j,old62,plusaug41,plusaug70,pluscross67,t]
     ·linarith only[p0,plusaug41,plusaug70]
     ·linarith only[M,V,Xh,a1,bad62,c,c1,d9,h,h3,j,old62,plusaug41,t,x]
    ·linarith only[M,Q9,W,Xh,a8,a9,b8,bad62,c,d9,h,j,n,p0,plusaug70,pluscross67,r,t,v,x]
   ·rcases c with c|c|c
    ·linarith only[L,Q9,Xh,a9,bad62,c,d9,e2,h,j,n,old62,plusaug70,pluscross67,v,x]
    ·linarith only[L,Q9,Xh,a1,a9,bad62,c,d9,e2,h,j,n,old62,plusaug70,pluscross67,v,x]
    ·linarith only[L,Q9,V,W,Xh,a5,a8,a9,b8,bad62,c,d9,h,j,n,p0,pluscross67,score62,v,x]
  ·rcases J7 with J7|J7
   ·rcases c with c|c|c
    ·rcases d8 with d8|d8
     ·linarith only[J7,L,Q9,a7,bad62,c,c3,d8,d9,e2,h,p0,plusaug23,pluscross67,q,v,x]
     ·linarith only[J7,L,M,Q9,a7,bad62,c,c0,c2,d4,d8,d9,e2,h,n,p,p0,plusaug23,pluscross67,v,x]
    ·linarith only[A,I,J7,L,M,Xh,a1,b2,bad62,c,d9,e2,h,j,k1,p0,pluscross67,x]
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases d8 with d8|d8
      ·linarith only[J7,L,M,Q9,W,a5,a7,a8,b8,bad62,c,c3,d8,d9,h,p0,plusaug24,q,v,x]
      ·linarith only[J7,L,M,Q9,a5,a7,a8,b8,bad62,c,c0,c3,d8,d9,h,n,p,p0,plusaug24,q,v,x]
     ·linarith only[J7,Q9,a8,b8,bad62,c,c0,d9,h,h3,j,n,p,plusaug23,plusaug24,pluscross67,v,x]
   ·rcases c with c|c|c
    ·rcases U4 with U4|U4
     ·rcases C with C|C
      ·linarith only[A,C,I,J7,L,Q9,U4,W,Xh,a8,b3,b8,bad62,c,d9,h,j,n,p0,pluscross67,r,v,x]
      ·linarith only[A,C,E,G,I,J7,Q9,U4,V,Xh,bad62,c,c0,d9,j,n,p0,pluscross67,v,x]
     ·linarith only[L,U4,Xh,b2,bad62,c,c0,d9,e2,h,j,n,old62,p,v,x]
    ·linarith only[A,I,M,Q9,V,Xh,a1,b2,bad62,c,c0,d9,e5,j,k1,n,p0,pluscross67,v,x]
    ·rcases R4 with R4|R4
     ·linarith only[A,I,Q9,R4,V,W,Xh,a8,b2,b8,bad62,c,c0,d9,e7,h,j,n,pluscross67,v,x]
     ·rcases m4 with m4|m4
      ·rcases C with C|C
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases U4 with U4|U4
         ·linarith only[C,J7,R4,U4,W,a8,b3,b8,bad62,c,d9,h,j,m4,n,p,p0,plusaug24,r,v,x]
         ·rcases x1 with x1|x1
          ·linarith only[C,J7,L,Q9,U4,a5,a8,b3,b8,bad62,c,d2,d9,h,j,n,plusaug24,q,v,x,x1]
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·linarith only[C,J7,L,Q9,U4,a5,a8,b3,b8,bad62,c,d9,h,j,m4,n,p0,plusaug24,pluspolar62,q,v,x]
           ·linarith only[C,J7,L,R4,a8,b2,b3,b8,bad62,c,c6,d9,h,j,m4,n,p,p0,plusaug24,pluspolar62,x1]
        ·linarith only[C,Q9,W,a8,b3,b8,bad62,c,c0,d9,h,h3,j,m4,n,p0,plusaug23,plusaug24,q,v,x]
       ·linarith only[A,C,E,G,I,J7,L,M,R4,a8,b8,bad62,c,d9,h,j,m4,n,p,p0,r,score62]
      ·linarith only[A,I,Q9,R4,W,Xh,a8,b2,b8,bad62,c,c0,d9,h,j,m4,n,p,t,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part5 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases d8 with d8|d8
 ·rcases R4 with R4|R4
  ·rcases plusaug24 with plusaug24|plusaug24
   ·rcases pluscross67 with pluscross67|pluscross67
    ·rcases c with c|c|c
     ·linarith only[M,R4,a9,bad62,c,c1,h,h3,j,p0,plusaug24,pluscross67,t,x]
     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
      ·linarith only[F,M,R4,V,Xh,a1,a9,bad62,c,c1,h3,j,old62,p0,plusaug41,pluscross67,t,x]
      ·linarith only[R4,plusaug41,x]
      ·linarith only[M,V,Xh,a1,bad62,c,c1,d9,h,h3,j,old62,plusaug41,t,x]
     ·linarith only[M,R4,W,Xh,a8,a9,b8,bad62,c,d9,h,j,n,p0,plusaug24,pluscross67,r,t,v,x]
    ·rcases c with c|c|c
     ·linarith only[A,I,M,Q9,R4,U4,Xh,bad62,c,c1,d9,h,j,p0,plusaug24,pluscross67,t,x]
     ·linarith only[A,I,M,Q9,R4,U4,Xh,a1,bad62,c,c1,d9,h,j,p0,plusaug24,pluscross67,t,x]
     ·linarith only[A,D,I,M,R4,a8,b8,bad62,c,c2,d9,e7,h,j,p0,plusaug20,plusaug24,pluscross67,t,x]
   ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
    ·linarith only[F,plusaug24,plusaug41]
    ·linarith only[R4,plusaug41,x]
    ·rcases c with c|c|c
     ·linarith only[M,Q9,R4,Xh,a7,bad62,c,d8,d9,h,j,p0,plusaug24,plusaug41,t,v,x]
     ·linarith only[M,Xh,a1,bad62,c,c1,d9,h,h3,j,old62,plusaug24,plusaug41,t,x]
     ·rcases C with C|C
      ·linarith only[C,M,R4,W,Xh,a8,a9,b3,b8,bad62,c,d9,h,h3,j,n,plusaug24,plusaug41,v,x]
      ·linarith only[A,C,E,G,I,M,R4,Xh,a8,b8,bad62,c,c6,d9,h,h3,j,n,plusaug24,plusaug41,t,x,x1]
  ·rcases plusaug70 with plusaug70|plusaug70
   ·rcases m4 with m4|m4
    ·rcases c with c|c|c
     ·linarith only[F,M,R4,Xh,bad62,c,c0,c1,c6,h,h3,j,m4,p,plusaug70,q,t,x1]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[F,M,R4,U4,W,a1,bad62,c,c1,h,h3,j,old62,p,plusaug24,plusaug41,plusaug70,t]
       ·linarith only[F,M,a1,bad62,c,c0,c1,c6,h3,j,m4,old62,p,plusaug24,plusaug41,plusaug70,q,t,x1]
       ·linarith only[F,M,R4,V,Xh,a1,bad62,c,c0,c1,d9,h3,j,old62,plusaug41,plusaug70,t]
      ·linarith only[F,R4,a1,bad62,c,c0,c6,d9,h,h3,j,m4,p,plusaug23,plusaug24,t,x1]
     ·rcases j7 with j7|j7
      ·rcases C with C|C
       ·linarith only[C,d2,d8,j7]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases pluscross67 with pluscross67|pluscross67
         ·linarith only[F,M,V,Xh,b1,b4,bad62,c,c0,c1,c6,d9,h,h3,j,j7,m4,old62,plusaug70,pluscross67,t,x1]
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[C,E,F,G,M,R4,U4,W,a8,b8,bad62,c,c1,h,h3,j,m4,n,old62,plusaug24,plusaug41,plusaug70,pluscross67]
          ·linarith only[F,M,a7,a8,b4,b8,bad62,c,c0,c1,c4,d2,d8,h3,j7,m4,old62,p,plusaug24,plusaug41,plusaug70,pluscross67,t,x1]
          ·linarith only[C,E,F,G,M,R4,Xh,a8,b8,bad62,c,c0,c6,d9,h3,j,m4,n,old62,plusaug41,plusaug70,t,x1]
        ·linarith only[C,E,F,G,R4,a7,a8,b4,b8,bad62,c,c0,c1,c3,c6,d8,d9,h,h3,j7,m4,n,p,plusaug23,plusaug24,x1]
      ·rcases s8 with s8|s8
       ·linarith only[F,Q9,R4,a7,a8,b3,b8,bad62,c,c0,c6,d9,h3,j,j7,m4,n,old62,p,plusaug70,s8,score62,t,v,x1]
       ·rcases e8 with e8|e8
        ·rcases C with C|C
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[C,R4,U4,W,a7,a8,b3,b8,bad62,c,c6,e8,h,h3,j7,m4,n,old62,p,plusaug70,pluspolar62,q,s8,score62]
          ·rcases E0 with E0|E0
           ·rcases pluscross67 with pluscross67|pluscross67
            ·linarith only[C,E0,F,M,R4,Xh,a8,a9,b3,b8,bad62,c,c0,c1,h,h3,j,n,plusaug70,pluscross67,s8]
            ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
             ·linarith only[C,E0,F,M,R4,a8,a9,b3,b8,bad62,c,c1,h,h3,j,m4,n,old62,plusaug70,pluscross67,plusord66,score62]
             ·linarith only[C,D,M,a7,a8,b3,b8,bad62,c,c0,c6,d9,e8,h,h3,j7,m4,n,p,plusaug23,pluscross67,plusord66,pluspolar62,s8]
             ·linarith only[Q9,R4,U4,d9,plusord66]
             ·linarith only[C,E0,F,M,R4,a7,a8,b3,b8,bad62,c,c0,c6,h,h3,j7,m4,n,old62,pluscross67,plusord66,pluspolar62,s8,score62]
             ·linarith only[C,E0,F,I,M,Q9,U4,Xh,a8,a9,b3,b8,bad62,c,c0,c1,c6,h,h3,j,n,plusaug70,pluscross67,plusord66,x1]
             ·linarith only[A,C,D,M,a7,a8,b3,b8,bad62,c,c0,c6,d9,e8,h,h3,j7,m4,n,p,plusaug23,pluscross67,plusord66,pluspolar62,s8]
             ·linarith only[C,E0,F,R4,a7,a9,b3,bad62,c,c0,c1,c6,e8,h,h3,j7,m4,n,plusaug70,pluscross67,plusord66,s8,score62]
           ·linarith only[A,C,E0,I,M,R4,U4,W,a7,a8,b3,b8,bad62,c,c0,c6,d4,h3,j7,m4,n,old62,plusaug70,pluspolar62,q,score62]
         ·rcases E0 with E0|E0
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[C,E,E0,F,G,M,R4,a8,b8,bad62,c,c1,h,h3,j,m4,n,old62,p,plusaug70,plusord66,score62]
           ·linarith only[C,D,E,F,G,Q9,R4,a7,b3,bad62,c,c0,c6,d9,h,h3,j7,m4,n,p,plusaug23,plusaug70,plusord66,s8,v,x1]
           ·linarith only[Q9,R4,U4,d9,plusord66]
           ·linarith only[C,E,E0,F,G,M,R4,W,a7,b3,bad62,c,c0,c6,h,h3,j,j7,m4,n,old62,plusord66,q,s8,score62,v]
           ·linarith only[C,E,E0,G,I,R4,U4,W,a8,b8,bad62,c,c1,c6,d9,h,j,n,plusaug70,plusord66,q,s8,score62,x1]
           ·linarith only[A,C,D,E,F,G,Q9,R4,a7,b3,bad62,c,c0,c6,d9,h,h3,j7,m4,n,p,plusaug23,plusaug70,plusord66,s8,v,x1]
           ·linarith only[C,E,E0,F,G,R4,Xh,a7,a9,b3,bad62,c,c0,c1,c6,e8,h3,j7,m4,n,old62,p,plusaug70,plusord66,s8]
          ·linarith only[C,E,E0,F,G,M,R4,U4,W,a8,b8,bad62,c,c0,h,h3,j,m4,n,old62,plusaug70,q,score62]
        ·linarith only[M,R4,V,W,Xh,a7,a8,b3,b8,bad62,c,c0,c3,c6,d4,e8,h,h3,j7,n,old62,p,plusaug70,v]
    ·rcases c with c|c|c
     ·linarith only[A,D,I,Q9,R4,U4,Xh,a7,bad62,c,c0,c2,c6,d8,h,m4,p,plusaug70,t,v,x,x1]
     ·linarith only[A,D,I,M,Q9,R4,U4,Xh,a1,a7,bad62,c,c0,c3,d8,m4,old62,p,plusaug23,t,v,x]
     ·linarith only[A,D,I,M,Q9,R4,U4,a7,a8,b8,bad62,c,c2,c3,d8,m4,old62,p,plusaug23,plusaug70,t,v,x]
   ·rcases c with c|c|c
    ·linarith only[A,I,R4,U4,W,Xh,a7,bad62,c,c6,d8,d9,h,h3,old62,p,plusaug70,t,v,x,x1]
    ·linarith only[A,I,R4,U4,W,Xh,a1,a7,bad62,c,c6,d8,d9,h,h3,old62,p,plusaug70,t,v,x,x1]
    ·rcases t7 with t7|t7
     ·linarith only[Q9,R4,U4,W,a8,a9,b8,bad62,c,c6,d9,h,j,n,old62,plusaug70,q,r,score62,t7,v,x1]
     ·rcases m4 with m4|m4
      ·rcases C with C|C
       ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
        ·linarith only[plusaug23,plusboost63]
        ·linarith only[C,D,R4,U4,W,a7,a8,b3,b8,bad62,c,c2,c6,d8,h,h3,m4,n,plusaug70,plusboost63,q,t7,v,x,x1]
        ·linarith only[C,U4,W,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,h3,m4,n,plusboost63,q,r,score62,t7,x,x1]
        ·linarith only[C,U4,W,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,h3,m4,n,plusaug23,plusaug70,plusboost63,q,t7,v,x,x1]
       ·linarith only[C,E,G,R4,U4,W,a7,bad62,c,c6,d8,d9,h3,m4,n,p,plusaug70,r,score62,t7,x,x1]
      ·linarith only[A,D,I,Q9,R4,a0,a7,a8,b8,bad62,c,c2,c3,d8,m4,old62,p,p0,plusaug23,plusaug70,q,t,v]
 ·rcases E0 with E0|E0
  ·rcases plusaug24 with plusaug24|plusaug24
   ·rcases R4 with R4|R4
    ·rcases pluscross67 with pluscross67|pluscross67
     ·rcases c with c|c|c
      ·linarith only[M,R4,a9,bad62,c,c1,h,h3,j,p0,plusaug24,pluscross67,t,x]
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[F,M,R4,V,Xh,a1,a9,bad62,c,c1,h3,j,old62,p0,plusaug41,pluscross67,t,x]
       ·linarith only[R4,plusaug41,x]
       ·linarith only[M,V,Xh,a1,bad62,c,c1,d9,h,h3,j,old62,plusaug41,t,x]
      ·linarith only[M,R4,W,Xh,a8,a9,b8,bad62,c,d9,h,j,n,p0,plusaug24,pluscross67,r,t,v,x]
     ·rcases c with c|c|c
      ·linarith only[A,I,M,Q9,R4,U4,Xh,bad62,c,c1,d9,h,j,p0,plusaug24,pluscross67,t,x]
      ·linarith only[A,I,M,Q9,R4,U4,Xh,a1,bad62,c,c1,d9,h,j,p0,plusaug24,pluscross67,t,x]
      ·linarith only[A,D,I,M,R4,a8,b8,bad62,c,c2,d9,e7,h,j,p0,plusaug20,plusaug24,pluscross67,t,x]
    ·rcases m4 with m4|m4
     ·rcases s8 with s8|s8
      ·rcases c with c|c|c
       ·linarith only[a8,b8,bad62,c,c6,d9,e2,h3,j,m4,plusaug24,q,r,s8,t,x,x1]
       ·linarith only[F,R4,a1,a8,b8,bad62,c,c0,c1,c6,d9,h3,j,m4,old62,plusaug24,q,s8,t,x,x1]
       ·linarith only[a5,a8,b8,bad62,c,c6,d9,h3,j,m4,old62,plusaug20,plusaug24,q,s8,t,x,x1]
      ·rcases plusaug70 with plusaug70|plusaug70
       ·rcases c with c|c|c
        ·linarith only[E0,F,M,R4,bad62,c,c0,c1,h,h3,j,m4,p,plusaug24,plusaug70,q,t]
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·linarith only[E0,F,M,R4,a1,bad62,c,c1,h,h3,j,old62,p,plusaug24,plusaug41,plusaug70,t]
         ·linarith only[E0,F,a1,bad62,c,c0,c1,c6,h3,j,m4,old62,p,plusaug24,plusaug41,plusaug70,q,t,x1]
         ·linarith only[F,M,R4,V,Xh,a1,bad62,c,c0,c1,d9,h3,j,old62,plusaug41,plusaug70,t]
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·linarith only[E0,F,M,R4,a8,b8,bad62,c,c1,h,h3,j,old62,p,plusaug24,plusaug41,plusaug70,t]
         ·linarith only[E0,F,bad62,c,c0,c1,c6,h3,j,m4,old62,p,plusaug24,plusaug41,plusaug70,q,s8,t,x1]
         ·linarith only[D,E0,M,R4,a8,b8,bad62,c,c0,c2,c6,h,h3,j,old62,plusaug24,plusaug41,plusaug70,t,x1]
       ·rcases e8 with e8|e8
        ·linarith only[U4,W,a7,d8,e8,p0,plusaug70]
        ·linarith only[E0,R4,bad62,c3,c6,d9,e8,m4,old62,p,p0,plusaug24,plusaug70,x1]
     ·linarith only[A,E0,I,M,Q9,R4,U4,bad62,m4,old62,p,p0,plusaug20,plusaug24]
   ·rcases plusaug70 with plusaug70|plusaug70
    ·rcases j7 with j7|j7
     ·rcases R4 with R4|R4
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[F,plusaug24,plusaug41]
       ·linarith only[R4,plusaug41,x]
       ·rcases c with c|c|c
        ·linarith only[A,I,M,Xh,bad62,c,c1,c6,d9,h,j,plusaug24,plusaug41,plusaug70,t,x,x1]
        ·linarith only[M,Xh,a1,bad62,c,c1,d9,h,h3,j,old62,plusaug24,plusaug41,t,x]
        ·rcases C with C|C
         ·linarith only[A,C,I,M,R4,Xh,a8,b1,b3,b8,bad62,c,d9,h,h3,j,j7,n,plusaug24,plusaug41,plusaug70,x,x1]
         ·linarith only[A,C,E,G,I,M,R4,Xh,a8,b8,bad62,c,c6,d9,h,h3,j,n,plusaug24,plusaug41,t,x,x1]
      ·rcases m4 with m4|m4
       ·rcases c with c|c|c
        ·linarith only[D,R4,Xh,bad62,c,c0,c6,d9,h,h3,j,m4,p,plusaug24,plusaug70,q,t,x1]
        ·linarith only[F,R4,a1,bad62,c,c0,c6,d9,h,h3,j,m4,p,plusaug23,plusaug24,t,x1]
        ·rcases C with C|C
         ·linarith only[C,F,R4,a8,b1,b3,b8,bad62,c,c0,c6,d9,h,h3,j,j7,m4,n,p,plusaug23,plusaug24,plusaug70,q,x1]
         ·linarith only[C,E,F,G,R4,a8,b8,bad62,c,c0,c6,d9,h3,j,m4,n,old62,p,plusaug23,plusaug24,plusaug70,x1]
       ·linarith only[A,E0,I,M,Q9,R4,U4,bad62,m4,old62,p,p0,plusaug20,plusaug23]
     ·rcases R4 with R4|R4
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[F,plusaug24,plusaug41]
       ·linarith only[R4,plusaug41,x]
       ·rcases c with c|c|c
        ·linarith only[M,Q9,Xh,a7,a8,b3,b8,bad62,c,c6,d9,h,h3,j7,n,plusaug24,plusaug41,t,v,x]
        ·linarith only[M,Q9,Xh,a1,a7,a8,b3,b8,bad62,c,c1,c6,d9,h,h3,j,j7,n,plusaug24,plusaug41,t,v,x]
        ·rcases C with C|C
         ·linarith only[C,M,R4,W,Xh,a8,a9,b3,b8,bad62,c,d9,h,h3,j,n,plusaug24,plusaug41,v,x]
         ·linarith only[A,C,E,G,I,M,Q9,R4,Xh,a7,a8,b3,b8,bad62,c,c6,d9,h,h3,j,j7,n,plusaug24,plusaug41,t,v,x]
      ·rcases m4 with m4|m4
       ·rcases c with c|c|c
        ·linarith only[D,F,Q9,R4,Xh,a7,a8,b3,b8,bad62,c,c0,c6,d9,h,h3,j7,m4,n,plusaug24,q,t,v,x,x1]
        ·linarith only[F,Q9,R4,Xh,a1,a7,a8,b3,b8,bad62,c,c0,c6,d9,h3,j7,m4,n,old62,p,plusaug24,plusaug70,q,t,v,x1]
        ·rcases C with C|C
         ·linarith only[C,F,Q9,R4,a7,a8,b3,b8,bad62,c,c0,c3,c6,d9,h,h3,j7,n,old62,p,plusaug23,plusaug24,plusaug70,v]
         ·linarith only[C,E,F,G,R4,a8,b8,bad62,c,c0,c6,d9,h3,j,m4,n,old62,p,plusaug23,plusaug24,plusaug70,x1]
       ·linarith only[A,E0,I,M,Q9,R4,U4,bad62,m4,old62,p,p0,plusaug20,plusaug23]
    ·linarith only[U4,W,a7,c3,d8,p0,plusaug24,plusaug70]
  ·rcases c with c|c|c
   ·linarith only[A,E0,I,M,U4,V,W,Xh,a7,bad62,c,c6,d8,h,h3,p0,q,t,x,x1]
   ·linarith only[A,D,E0,F,I,M,U4,V,W,Xh,a1,bad62,c,c0,h,h3,j,old62,q,t]
   ·rcases C with C|C
    ·linarith only[A,C,D,E0,I,M,U4,W,a5,a8,b3,b8,bad62,c,c0,h,h3,j,n,old62,q,score62,v,x]
    ·linarith only[A,C,D,E,E0,G,I,M,U4,W,a5,a8,b8,bad62,c,c0,h,h3,j,n,old62,q,score62,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part6 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases x1 with x1|x1
 ·rcases pluscross67 with pluscross67|pluscross67
  ·rcases c with c|c|c
   ·linarith only[M,Q9,U4,V,W,Xh,bad62,c,d2,d9,e2,h,j,n,p0,pluscross67,q,v,x,x1]
   ·linarith only[M,Q9,V,Xh,a1,bad62,c,d2,d9,e2,h,j,n,old62,pluscross67,q,v,x,x1]
   ·linarith only[Q9,U4,V,W,Xh,a5,a8,b8,bad62,c,d2,d9,e7,h,j,n,pluscross67,q,r,v,x,x1]
  ·rcases f5 with f5|f5
   ·rcases plusaug70 with plusaug70|plusaug70
    ·linarith only[F,M,bad62,c0,d2,d9,e2,e7,f5,h3,old62,plusaug20,plusaug23,plusaug70,pluscross67,x1]
    ·rcases d8 with d8|d8
     ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
      ·linarith only[F,U4,V,W,Xh,a7,bad62,c4,c8,d2,d4,d8,e7,f5,h3,old62,p0,plusaug42,pluscross67,v,x1]
      ·linarith only[p0,plusaug42,plusaug70]
      ·linarith only[Q9,U4,a7,bad62,c3,d2,d8,d9,h3,old62,p0,plusaug23,plusaug42,q,v,x1]
     ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
      ·linarith only[Q9,U4,a7,d2,d4,d8,d9,e7,f5,plusaug42,plusaug70,pluscross67,x1]
      ·linarith only[p0,plusaug42,plusaug70]
      ·linarith only[Q9,U4,a7,c3,d2,d8,d9,e2,f5,h,p0,plusaug42,q,x1]
   ·linarith only[M,Q9,U4,W,bad62,d2,f5,h3,old62,p0,plusaug20,plusaug23,pluscross67,q,x1]
 ·exact tree67NqCross_part5 V F c2 j c3 d4 d9 a0 h3 e2 a9 h p e7 I a5 A a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 W v j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part7 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases p0 with p0|p0
 ·exact tree67NqCross_part6 V F c2 j c3 d4 d9 a0 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 W v f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·rcases pluscross67 with pluscross67|pluscross67
  ·rcases plusaug70 with plusaug70|plusaug70
   ·rcases c with c|c|c
    ·linarith only[M,Q9,Xh,a9,bad62,c,c1,d9,h,h3,j,n,plusaug70,pluscross67,t,v,x]
    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
     ·linarith only[F,M,V,Xh,a1,a9,bad62,c,c1,h,h3,j,old62,plusaug41,plusaug70,pluscross67,t]
     ·linarith only[p0,plusaug41,plusaug70]
     ·linarith only[M,V,Xh,a1,bad62,c,c1,d9,h,h3,j,old62,plusaug41,t,x]
    ·linarith only[M,Q9,W,Xh,a8,a9,b8,bad62,c,d9,h,j,n,p0,plusaug70,pluscross67,r,t,v,x]
   ·rcases c with c|c|c
    ·linarith only[L,Q9,Xh,a9,bad62,c,d9,e2,h,j,n,old62,plusaug70,pluscross67,v,x]
    ·linarith only[L,Q9,Xh,a1,a9,bad62,c,d9,e2,h,j,n,old62,plusaug70,pluscross67,v,x]
    ·linarith only[L,Q9,U4,V,W,Xh,a8,a9,b8,bad62,c,d9,h,j,n,p0,pluscross67,r,v,x]
  ·rcases j7 with j7|j7
   ·rcases C with C|C
    ·rcases d8 with d8|d8
     ·linarith only[C,d2,d8,j7]
     ·rcases c with c|c|c
      ·linarith only[A,C,I,L,M,Q9,U4,V,Xh,a7,b3,bad62,c,d2,d8,d9,j7,n,p0,pluscross67,r,score62,x]
      ·linarith only[A,C,I,M,Q9,U4,V,Xh,a1,a7,b3,bad62,c,d2,d8,d9,j7,n,p0,pluscross67,r,score62,v,x]
      ·linarith only[A,C,I,M,Q9,U4,W,a7,a8,b3,b8,bad62,c,c3,d2,d8,d9,h,j7,n,p0,pluscross67,r,score62,x]
    ·rcases c with c|c|c
     ·rcases d8 with d8|d8
      ·linarith only[A,C,E,G,I,L,M,Q9,U4,Xh,a7,bad62,c,c3,d8,d9,e2,h,n,p0,pluscross67,v,x]
      ·linarith only[A,C,E,G,I,L,M,Q9,U4,Xh,a7,bad62,c,c3,d8,d9,e2,h,n,p0,pluscross67,x]
     ·linarith only[A,C,E,G,I,M,Q9,U4,V,Xh,a1,bad62,c,d9,e5,j,k1,n,p0,pluscross67,x]
     ·rcases d8 with d8|d8
      ·linarith only[A,C,E,G,I,L,M,Q9,U4,a7,b4,bad62,c,c3,d2,d8,d9,j7,n,p0,pluscross67,r,score62,v,x]
      ·linarith only[A,C,E,G,I,M,Q9,U4,W,a7,a8,b8,bad62,c,c3,d8,d9,h,n,p0,pluscross67,r,score62,x]
   ·rcases c with c|c|c
    ·linarith only[A,I,Q9,U4,V,W,Xh,a7,b3,bad62,c,c3,c6,d9,h,j7,n,p0,pluscross67,r,score62,t,v,x]
    ·linarith only[A,I,L,M,Q9,U4,V,Xh,a1,a7,a8,b3,b8,bad62,c,c6,d9,h,j7,k1,n,p0,pluscross67,v,x]
    ·rcases C with C|C
     ·linarith only[A,C,I,Q9,U4,W,a7,a8,b3,b8,bad62,c,c6,d9,h,j,j7,n,p,p0,pluscross67,r,score62,v,x]
     ·linarith only[A,C,E,G,I,Q9,U4,W,a7,a8,b3,b8,bad62,c,c3,c6,d9,h,j7,n,p,p0,pluscross67,r,score62,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part8 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases U4 with U4|U4
 ·exact tree67NqCross_part7 L V F c2 j c3 d4 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·rcases R4 with R4|R4
  ·rcases p0 with p0|p0
   ·rcases pluscross67 with pluscross67|pluscross67
    ·rcases c with c|c|c
     ·linarith only[L,M,R4,U4,V,Xh,a9,bad62,c,c1,d9,h,j,n,p0,pluscross67,v,x]
     ·linarith only[M,R4,U4,V,Xh,a1,a9,bad62,c,c1,d9,e5,h,j,n,p0,pluscross67,v,x]
     ·linarith only[R4,U4,V,Xh,a8,a9,b2,b8,bad62,c,c1,d9,e7,h,j,n,p0,pluscross67,v,x]
    ·rcases c with c|c|c
     ·linarith only[A,D,I,M,R4,U4,V,Xh,b2,bad62,c,c0,d9,e5,j,p0,pluscross67,t,x]
     ·linarith only[A,D,I,M,R4,U4,V,Xh,a1,bad62,c,c0,c1,d9,e5,j,p0,pluscross67,t,x]
     ·linarith only[A,D,I,M,R4,U4,V,Xh,a8,b8,bad62,c,c0,c1,d9,e5,j,p0,pluscross67,t,x]
   ·rcases C with C|C
    ·rcases c with c|c|c
     ·linarith only[C,L,M,R4,U4,a8,b2,b3,b8,bad62,c,d9,e5,h,j,n,p,p0,plusaug23,v,x]
     ·linarith only[C,L,M,R4,U4,a1,a8,b2,b3,b8,bad62,c,d9,e5,h,j,n,p,p0,plusaug23,v,x]
     ·linarith only[C,D,L,M,R4,U4,a8,b2,b3,b8,bad62,c,c2,d9,h,j,n,p,p0,plusaug23,q,v,x]
    ·rcases c with c|c|c
     ·linarith only[A,C,E,G,I,L,M,R4,U4,b2,bad62,c,d9,e5,j,n,p,p0,plusaug23,x]
     ·linarith only[A,C,E,G,I,L,M,R4,U4,a1,b2,bad62,c,d9,e5,j,n,p,p0,plusaug23,x]
     ·linarith only[A,C,E,G,I,L,M,R4,U4,a8,b2,b8,bad62,c,d9,e5,h,j,n,p,p0,plusaug23,x]
  ·rcases j7 with j7|j7
   ·rcases plusaug70 with plusaug70|plusaug70
    ·rcases c with c|c|c
     ·linarith only[D,L,M,R4,U4,V,Xh,bad62,c,c0,c1,d9,e5,j,p,plusaug70,q,t]
     ·linarith only[L,M,R4,U4,Xh,a1,bad62,c,c0,c1,d4,d9,e5,h,j,p,plusaug70,t]
     ·rcases C with C|C
      ·linarith only[C,D,L,M,R4,U4,a8,b1,b3,b8,bad62,c,c0,c1,d2,d9,e5,h3,j,j7,n,p,plusaug70,q,score62]
      ·linarith only[A,C,D,E,F,G,I,L,M,R4,U4,Xh,a8,b8,bad62,c,c0,c1,e5,h3,j,n,p,plusaug70]
    ·rcases C with C|C
     ·rcases x1 with x1|x1
      ·rcases d8 with d8|d8
       ·linarith only[C,d2,d8,j7]
       ·rcases c with c|c|c
        ·linarith only[C,L,M,Q9,V,a7,b2,b3,bad62,c,d2,d8,d9,e2,h,n,q,r,score62,v,x,x1]
        ·linarith only[C,D,M,Q9,U4,V,Xh,a1,a7,b3,bad62,c,c0,c1,d2,d8,d9,h,n,q,r,score62,v,x,x1]
        ·linarith only[C,D,M,Q9,a5,a7,a8,b2,b3,b8,bad62,c,c0,d2,d8,d9,h,j7,n,q,r,score62,v,x,x1]
      ·rcases c with c|c|c
       ·linarith only[A,C,D,I,L,R4,a8,b1,b2,b3,b8,bad62,c,c0,c6,d9,j,j7,n,p,plusaug70,r,score62,x,x1]
       ·linarith only[A,C,D,I,L,R4,a1,a8,b1,b2,b3,b8,bad62,c,c0,c6,d9,j,j7,n,p,plusaug70,r,score62,x,x1]
       ·rcases J7 with J7|J7
        ·linarith only[A,I,J7,L,a5,a8,b8,bad62,c,c6,d9,h,j,p,plusaug23,q,x,x1]
        ·linarith only[A,C,D,I,J7,M,R4,U4,a8,b1,b3,b8,bad62,c,c2,c6,d9,e5,h,j,j7,n,p,plusaug23,plusaug70,x1]
     ·rcases p0 with p0|p0
      ·rcases m4 with m4|m4
       ·rcases x1 with x1|x1
        ·rcases c with c|c|c
         ·linarith only[C,E,G,M,V,Xh,a5,bad62,c,d2,d9,e2,h,j,n,p0,q,x,x1]
         ·linarith only[C,E,G,M,V,Xh,a1,a5,bad62,c,d2,d9,e2,h,j,n,p0,q,x,x1]
         ·linarith only[C,E,G,M,Q9,U4,a5,bad62,c,d2,d9,e5,j,n,p0,q,r,score62,x,x1]
        ·rcases c with c|c|c
         ·linarith only[C,E,G,L,Xh,bad62,c,c6,d9,j,m4,n,old62,p,plusaug70,x,x1]
         ·linarith only[C,E,G,L,Xh,a1,bad62,c,c6,d9,j,m4,n,old62,p,plusaug70,x,x1]
         ·rcases E0 with E0|E0
          ·linarith only[C,E,E0,G,R4,bad62,c,c6,d9,j,m4,n,p,plusaug70,q,r,score62,x1]
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·rcases plusaug24 with plusaug24|plusaug24
            ·linarith only[A,C,D,E,E0,G,I,L,a5,a8,b8,bad62,c,c6,d9,j,n,p,plusaug24,plusaug70,plusord66,q,x,x1]
            ·linarith only[F,plusaug24,plusord66]
           ·linarith only[C,D,E,E0,G,a5,a8,b8,bad62,c,c2,c6,d9,h3,j,m4,n,p,plusaug23,plusaug70,plusord66,x,x1]
           ·linarith only[C,D,E,E0,G,L,a5,a8,b8,bad62,c,c0,c6,d9,j,m4,n,p,plusaug23,plusaug70,plusord66,x,x1]
           ·linarith only[A,C,D,E,G,I,L,M,U4,a5,a8,b8,bad62,c,c0,c2,e5,h,h3,j,n,plusord66,q,score62]
           ·linarith only[C,D,E,E0,G,I,L,a5,a8,b8,bad62,c,c0,c6,d9,j,n,p,plusaug23,plusaug70,plusord66,q,x1]
           ·linarith only[A,C,D,E,E0,G,a5,a8,b8,bad62,c,c2,c6,d9,h3,j,m4,n,p,plusaug23,plusaug70,plusord66,x,x1]
           ·rcases plusaug24 with plusaug24|plusaug24
            ·linarith only[A,C,E,E0,G,I,L,a5,a8,b8,bad62,c,c6,d9,j,m4,n,p,plusaug24,plusaug70,plusord66,x,x1]
            ·linarith only[C,D,E,E0,G,a5,a8,b8,bad62,c,c2,c6,d9,h3,j,m4,n,plusaug23,plusaug24,plusaug70,q,x1]
       ·rcases c with c|c|c
        ·linarith only[A,D,I,M,Q9,R4,U4,a0,bad62,c,c2,e2,e5,j,m4,p,p0,plusaug23,t]
        ·linarith only[A,D,I,M,Q9,R4,U4,a0,a1,bad62,c,c2,e2,e5,j,m4,p,plusaug23,plusaug70,t]
        ·linarith only[A,C,D,E,G,I,M,R4,U4,a0,a8,b8,bad62,c,c2,e2,e5,j,m4,n,p,plusaug23,t,x]
      ·rcases c with c|c|c
       ·rcases d8 with d8|d8
        ·linarith only[A,C,E,G,I,L,Q9,R4,Xh,a7,b2,bad62,c,c3,d8,d9,n,p,p0,v,x]
        ·rcases J7 with J7|J7
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[J7,L,M,a7,b2,bad62,c,c3,d8,d9,e2,h,plusaug24,q,x]
          ·linarith only[J7,M,Q9,R4,a7,b2,bad62,c,c3,d8,d9,e5,p0,plusaug23,plusaug24,q]
         ·linarith only[A,C,E,G,I,J7,L,M,R4,U4,a7,b2,bad62,c,d8,d9,e5,n,p,p0,plusaug23]
       ·linarith only[A,C,E,G,I,L,M,R4,U4,Xh,a1,b2,bad62,c,d9,e5,j,k1,n,p,p0]
       ·rcases x1 with x1|x1
        ·rcases d8 with d8|d8
         ·linarith only[C,E,G,L,Q9,R4,a7,b4,bad62,c,c3,d2,d8,d9,j7,n,p0,q,r,score62,v,x,x1]
         ·linarith only[C,E,G,M,a5,a7,b2,bad62,c,d2,d8,d9,n,p,q,r,score62,x,x1]
        ·linarith only[A,C,D,E,G,I,L,R4,a8,b2,b8,bad62,c,c2,c6,d9,h,j,n,p,p0,score62,x,x1]
   ·rcases m4 with m4|m4
    ·rcases x1 with x1|x1
     ·rcases c with c|c|c
      ·linarith only[L,Q9,U4,V,Xh,a7,a8,b2,b3,b8,bad62,c,c0,c3,d2,d4,d9,j7,n,q,r,score62,v,x,x1]
      ·linarith only[M,Q9,U4,V,Xh,a1,a7,b2,b3,bad62,c,c0,c3,d2,d4,d9,e2,j7,n,q,r,score62,v,x,x1]
      ·linarith only[D,L,Q9,U4,V,a7,a8,b2,b3,b8,bad62,c,c0,c2,c3,d2,d9,h,j7,n,q,score62,v,x,x1]
     ·rcases E0 with E0|E0
      ·rcases c with c|c|c
       ·linarith only[E0,Q9,R4,U4,Xh,a7,b3,bad62,c,c1,c6,d9,h,j7,m4,n,old62,p,q,r,t,v,x1]
       ·linarith only[E0,Q9,R4,U4,Xh,a1,a7,a8,b3,b8,bad62,c,c1,c6,d9,h,j7,m4,n,p,q,r,t,v,x1]
       ·rcases t7 with t7|t7
        ·linarith only[D,E0,R4,U4,a8,a9,b2,b8,bad62,c,c0,c1,c6,d9,h,j,n,old62,q,score62,t7,v,x1]
        ·rcases C with C|C
         ·linarith only[C,D,E0,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,e5,h,j7,m4,n,p,score62,t7,v,x,x1]
         ·linarith only[C,E,E0,G,R4,U4,a7,a8,b3,b8,bad62,c,c0,c6,d4,d9,e5,h,j7,m4,n,p,r,score62,t7,x,x1]
      ·rcases c with c|c|c
       ·linarith only[D,E0,L,Q9,U4,Xh,a7,a8,b3,b8,bad62,c,c0,c2,c6,d9,j7,m4,n,p,q,t,v,x1]
       ·linarith only[A,D,E0,I,L,R4,U4,Xh,a1,a7,a8,b3,b8,bad62,c,c0,c1,c6,d4,d9,j7,m4,n,p,q,t,v]
       ·rcases C with C|C
        ·rcases plusaug24 with plusaug24|plusaug24
         ·linarith only[C,D,E0,L,U4,a5,a7,a8,b3,b8,bad62,c,c0,c2,c6,d9,h,j,j7,n,p,plusaug24,q,v,x]
         ·linarith only[C,D,E0,U4,a5,a7,a8,b3,b8,bad62,c,c0,c2,c6,d9,h3,j,j7,n,p,plusaug23,plusaug24,q,v,x]
        ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
         ·linarith only[C,D,E,E0,G,L,R4,U4,Xh,a7,a8,b3,b8,bad62,c,c0,c6,d4,d9,h3,j7,n,p,plusord66,q,t,v]
         ·linarith only[C,D,E,E0,G,U4,a5,a7,a8,b3,b8,bad62,c,c0,c2,c3,c6,d9,h3,j7,n,p,plusaug23,plusord66,q,v,x]
         ·linarith only[C,D,E,E0,G,L,M,a5,a8,b8,bad62,c,c0,c6,d9,j,m4,n,p,plusaug23,plusord66,x,x1]
         ·linarith only[A,C,D,E,G,I,L,U4,V,a7,a8,b3,b8,bad62,c,c0,c6,d4,e5,h,h3,j7,n,p,plusord66,q,score62,v]
         ·linarith only[C,D,E,E0,G,I,L,M,U4,a5,a7,a8,b3,b8,bad62,c,c0,c6,d9,j,j7,n,p,plusaug23,plusord66,q,v,x1]
         ·linarith only[A,C,D,E,E0,G,U4,a5,a7,a8,b3,b8,bad62,c,c0,c2,c3,c6,d9,h3,j7,n,p,plusaug23,plusord66,q,v,x]
         ·linarith only[C,D,E,E0,G,L,U4,Xh,a5,a7,a8,b3,b8,bad62,c,c0,c6,d4,d9,j7,n,p,plusaug23,plusord66,v,x]
    ·rcases c with c|c|c
     ·linarith only[A,D,I,Q9,R4,Xh,a0,a7,a8,b2,b3,b8,bad62,c,c1,c2,c3,c6,e5,j7,m4,n,p,t,v,x]
     ·linarith only[A,D,I,Q9,R4,a0,a1,a7,a8,b3,b8,bad62,c,c0,c1,c2,c3,c6,e5,j7,m4,n,p,score62,t,v,x]
     ·linarith only[A,D,I,Q9,R4,U4,a0,a7,a8,b3,b8,bad62,c,c1,c2,c3,c6,e5,j7,m4,n,p,plusaug23,t,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part9 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases D with D|D
 ·rcases U4 with U4|U4
  ·rcases x1 with x1|x1
   ·rcases c with c|c|c
    ·linarith only[D,L,M,Q9,V,Xh,bad62,c,d2,d9,e2,h,j,n,q,v,x,x1]
    ·linarith only[D,M,Q9,V,Xh,a1,bad62,c,d2,d9,e2,h,j,n,old62,q,v,x,x1]
    ·linarith only[D,Q9,U4,V,W,Xh,a5,a8,b8,bad62,c,d2,d9,e7,h,j,n,q,r,v,x,x1]
   ·rcases plusaug70 with plusaug70|plusaug70
    ·rcases c with c|c|c
     ·linarith only[D,M,Xh,a9,bad62,c,c1,c6,h,h3,j,old62,plusaug70,q,t,x,x1]
     ·linarith only[D,M,V,Xh,a1,a9,bad62,c,c1,c6,h3,j,old62,plusaug70,q,t,x,x1]
     ·linarith only[D,F,U4,V,W,Xh,a8,a9,b8,bad62,c,c0,c1,c6,d9,h3,j,old62,plusaug70,q,t,x1]
    ·rcases c with c|c|c
     ·linarith only[D,L,Xh,a9,bad62,c,c6,d9,j,old62,p,q,t,x,x1]
     ·linarith only[D,L,Xh,a1,a9,bad62,c,c6,d9,j,old62,p,plusaug70,q,t,x,x1]
     ·linarith only[D,Q9,U4,W,Xh,a8,a9,b8,bad62,c,d9,j,n,old62,plusaug70,q,r,score62,t,v,x]
  ·rcases c with c|c|c
   ·linarith only[D,L,Q9,U4,Xh,a5,bad62,c,c1,d9,e2,h,j,n,old62,p,q,v,x]
   ·linarith only[D,L,Q9,U4,V,Xh,a1,a5,a9,bad62,c,c1,d9,h,j,n,old62,q,v,x]
   ·rcases E0 with E0|E0
    ·linarith only[D,E0,F,Q9,U4,a8,a9,b2,b8,bad62,c,c0,c1,d9,h,j,n,old62,q,score62,v,x]
    ·linarith only[D,E0,F,L,Q9,U4,V,Xh,a5,a8,a9,b8,bad62,c,c0,d9,j,n,q,t,v,x]
 ·exact tree67NqCross_part8 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part10 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases c0 with c0|c0
 ·exact tree67NqCross_part4 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·exact tree67NqCross_part9 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part11 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug24:0≤ -b)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases j7 with j7|j7
 ·rcases m4 with m4|m4
  ·rcases c with c|c|c
   ·rcases U4 with U4|U4
    ·rcases R4 with R4|R4
     ·linarith only[M,R4,V,Xh,bad62,c,c1,d9,h,h3,j,p,p0,t,x]
     ·linarith only[R4,U4,W,Xh,bad62,c,c6,d9,h,h3,j,m4,old62,p,plusaug24,t,x1]
    ·linarith only[L,U4,b2,bad62,c,c0,d9,j,m4,n,old62,plusaug24,q,v,x]
   ·rcases U4 with U4|U4
    ·rcases plusaug70 with plusaug70|plusaug70
     ·rcases C with C|C
      ·linarith only[C,M,a1,b1,b3,bad62,c,c1,d2,h,h3,j,j7,m4,n,p,plusaug24,plusaug70,q,r,x,x1]
      ·rcases E0 with E0|E0
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·rcases pluscross67 with pluscross67|pluscross67
         ·linarith only[C,E,F,G,M,V,Xh,a1,a9,bad62,c,c1,h,h3,j,m4,n,old62,plusaug41,plusaug70,pluscross67]
         ·linarith only[C,E,E0,F,G,M,V,Xh,a1,bad62,c,c1,h,h3,j,m4,n,old62,plusaug41,plusaug70,pluscross67]
        ·linarith only[C,E,E0,G,a1,a9,bad62,c,c0,c1,c6,h3,j,m4,n,old62,p,plusaug24,plusaug41,plusaug70,q,x1]
        ·linarith only[C,E,G,M,V,Xh,a1,bad62,c,c1,c6,d9,h,h3,j,m4,n,plusaug41,x,x1]
       ·linarith only[A,C,E,E0,G,I,M,U4,V,W,Xh,a1,a9,bad62,c,c0,c1,h3,j,m4,n,old62,q]
     ·linarith only[U4,W,Xh,a1,bad62,c,c6,d9,h,h3,j,m4,old62,p,p0,plusaug70,t,x,x1]
    ·linarith only[L,U4,V,Xh,a1,b2,bad62,c,c0,c1,d9,h,j,n,old62,p,v,x]
   ·rcases t7 with t7|t7
    ·linarith only[M,b1,b4,bad62,c,d2,d9,h,j,j7,m4,p0,plusaug20,plusaug24,q,r,t,t7,x,x1]
    ·rcases C with C|C
     ·linarith only[A,C,I,M,b1,bad62,c,c0,d2,h3,j,j7,n,p,p0,plusaug24,r,x,x1]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[A,I,L,Q9,V,Xh,a5,b1,b4,bad62,c,c0,c6,d9,h3,j,j7,n,pluscross67,score62,t7,v,x1]
      ·linarith only[A,C,E,G,I,L,b1,b4,bad62,c,c0,c6,d9,j,j7,n,old62,p,plusaug24,pluscross67,x1]
  ·rcases R4 with R4|R4
   ·rcases c with c|c|c
    ·linarith only[A,I,M,R4,b2,bad62,c,c1,d9,h,j,m4,p,p0,plusaug24,t,x]
    ·rcases C with C|C
     ·linarith only[A,C,I,M,Q9,R4,a1,b1,b3,bad62,c,c1,d2,d9,e5,h,j,j7,m4,n,p,p0,plusaug24,r,x]
     ·linarith only[A,C,E,G,I,M,Q9,R4,a1,bad62,c,c1,d9,e5,h,j,m4,n,p,p0,plusaug24,x]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[A,I,Q9,R4,V,Xh,b1,b4,bad62,c,c1,d2,d9,e7,h,j,j7,m4,n,p0,pluscross67,r,v,x]
     ·linarith only[A,I,Q9,R4,b1,b4,bad62,c,c0,d2,e5,h,j,j7,m4,n,p0,plusaug20,plusaug24,pluscross67,r,t,v,x]
   ·rcases c with c|c|c
    ·linarith only[A,I,Q9,R4,a0,b2,bad62,c,c0,j,m4,n,old62,p,plusaug24,v,x]
    ·linarith only[A,I,Q9,R4,a0,a1,a9,bad62,c,c0,c1,e5,j,m4,n,old62,p,plusaug24,t,v,x]
    ·linarith only[A,I,Q9,R4,b1,b4,bad62,c,c0,j,j7,m4,n,old62,p,p0,plusaug20,plusaug24,q,v,x,x1]
 ·rcases U4 with U4|U4
  ·rcases R4 with R4|R4
   ·rcases pluscross67 with pluscross67|pluscross67
    ·rcases C with C|C
     ·rcases m4 with m4|m4
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·rcases c with c|c|c
        ·linarith only[F,M,R4,V,Xh,a7,a9,b3,bad62,c,c1,c6,h3,j7,m4,p0,plusaug41,pluscross67,r,t,x,x1]
        ·linarith only[F,M,R4,V,Xh,a1,a9,bad62,c,c1,h3,j,old62,p0,plusaug41,pluscross67,t,x]
        ·linarith only[F,M,R4,V,Xh,a8,a9,b8,bad62,c,d9,e7,j,p0,plusaug41,pluscross67,r]
       ·linarith only[R4,plusaug41,x]
       ·rcases c with c|c|c
        ·linarith only[M,Q9,R4,V,Xh,bad62,c,c6,d9,j,m4,n,p0,plusaug41,pluscross67,v,x,x1]
        ·linarith only[C,M,Q9,V,Xh,a1,b3,bad62,c,c1,d9,h,h3,j,n,plusaug41,r,t,v,x]
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·linarith only[M,R4,V,W,Xh,a8,b8,bad62,c,c2,d9,h3,j,n,plusadv12,plusaug41,pluscross67,r,v,x]
         ·linarith only[F,R4,V,Xh,a7,a8,a9,b3,b8,bad62,c,c6,d9,j,j7,m4,p0,plusadv12,plusaug41,t,x,x1]
         ·linarith only[M,R4,V,W,Xh,a8,a9,b8,bad62,c,c2,d9,e7,h3,j,n,plusadv12,pluscross67,t,v]
         ·linarith only[F,Q9,R4,V,Xh,a9,bad62,c,c1,d9,e7,h,j,n,p0,plusadv12,pluscross67,r,v]
      ·rcases c with c|c|c
       ·linarith only[A,I,Q9,R4,U4,Xh,a9,bad62,c,c1,d9,h,j,m4,n,p0,pluscross67,t,v,x]
       ·linarith only[A,I,Q9,U4,V,Xh,a1,a9,bad62,c,c1,d9,h,j,m4,n,p0,pluscross67,t,v,x]
       ·linarith only[A,F,I,Q9,V,Xh,a8,a9,b8,bad62,c,c0,c1,d9,e7,j,m4,n,p0,pluscross67,r,v]
     ·rcases c with c|c|c
      ·linarith only[M,R4,Xh,a7,a9,b3,bad62,c,c1,c6,d9,h,h3,j7,p0,pluscross67,r,t,x]
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[F,M,R4,V,Xh,a1,a9,bad62,c,c1,h3,j,old62,p0,plusaug41,pluscross67,t,x]
       ·linarith only[R4,plusaug41,x]
       ·linarith only[A,C,E,G,I,M,Q9,V,Xh,a1,a7,b3,bad62,c,c1,c6,d9,h,h3,j,j7,n,plusaug41,r,v,x]
      ·linarith only[A,C,E,F,G,I,M,R4,Xh,a8,a9,b8,bad62,c,c1,d9,e7,j,n,p0,plusaug24,pluscross67,r,x]
    ·rcases c with c|c|c
     ·linarith only[A,I,M,Q9,R4,U4,Xh,bad62,c,c0,c1,d9,h,j,n,p0,pluscross67,t,v,x]
     ·linarith only[A,I,M,Q9,R4,V,Xh,a1,a7,b3,bad62,c,c0,c1,c6,d9,e7,h,j,j7,n,pluscross67,r,v,x]
     ·linarith only[A,F,I,Q9,R4,V,Xh,a8,a9,b8,bad62,c,c0,d9,e7,j,n,p0,plusaug20,pluscross67,r,v]
   ·rcases t7 with t7|t7
    ·rcases s8 with s8|s8
     ·rcases c with c|c|c
      ·linarith only[F,Q9,R4,a7,a8,a9,b3,b8,bad62,c,c6,d9,j,j7,n,p,plusaug24,r,s8,t,t7,v,x,x1]
      ·linarith only[F,Q9,R4,a1,a8,a9,b8,bad62,c,c0,c1,c6,d9,h3,j,n,old62,p,plusaug24,s8,t,t7,v,x1]
      ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
       ·linarith only[F,Q9,R4,a8,a9,b8,bad62,c,c0,d9,h3,j,n,old62,p,plusadv12,plusaug24,q,s8,t7,v]
       ·linarith only[F,Q9,a8,a9,b8,bad62,c,c6,d3,d9,j,n,old62,p,plusadv12,plusaug24,s8,t,t7,v,x,x1]
       ·linarith only[R4,U4,W,a8,b8,bad62,c,c0,c2,h3,j,n,old62,p,plusadv12,plusaug24,s8,t,v]
       ·linarith only[F,Q9,R4,U4,W,bad62,c,c0,h,j,n,old62,p,plusadv12,plusaug20,plusaug24,r,v]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases c with c|c|c
       ·linarith only[A,I,R4,U4,W,a7,b3,bad62,c,c6,d9,h3,j7,n,old62,p,plusaug24,pluspolar62,s8,t,t7,v,x,x1]
       ·linarith only[A,I,R4,U4,W,a1,a7,a8,a9,b3,bad62,c,c6,d3,d4,d9,h3,j7,old62,p,plusaug24,pluspolar62,s8,t,t7,x1]
       ·linarith only[A,I,R4,U4,W,a7,b3,bad62,c,c6,d9,h3,j7,n,old62,p,plusaug24,pluspolar62,s8,score62,t,t7,v,x1]
      ·rcases plusaug70 with plusaug70|plusaug70
       ·rcases C with C|C
        ·rcases E0 with E0|E0
         ·rcases e8 with e8|e8
          ·rcases c with c|c|c
           ·linarith only[E0,M,R4,a7,a9,b3,bad62,c,c1,c6,d9,h,h3,j7,p,plusaug24,plusaug70,q,s8,t,t7]
           ·linarith only[C,E0,M,R4,a1,a7,a9,b3,bad62,c,c1,c6,e8,h,h3,j7,n,old62,p,plusaug24,plusaug70,s8]
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[E0,F,M,R4,bad62,c,c1,h3,j,old62,p,plusadv12,plusaug24,plusaug41,plusaug70,s8,t]
             ·linarith only[F,a8,d3,plusadv12,plusaug41,plusaug70]
             ·linarith only[E0,L,R4,W,bad62,c,d9,h3,j,n,p,plusadv12,plusaug24,plusaug41,pluspolar62,s8,t,v]
             ·linarith only[E0,F,Q9,R4,U4,bad62,c,h,j,n,old62,p,plusadv12,plusaug24,plusaug41,pluspolar62,s8,v]
            ·linarith only[C,E0,R4,a7,a9,b3,bad62,c,c0,c6,e8,h3,j7,n,old62,plusaug24,plusaug41,plusaug70,pluspolar62,q,s8,t7]
            ·linarith only[E0,R4,V,W,Xh,bad62,c,c0,d9,h3,j,n,plusaug41,pluspolar62,r,s8,v]
          ·linarith only[C,E0,M,R4,U4,V,W,b3,bad62,c3,d9,e8,n,p,p0,score62,v]
         ·rcases c with c|c|c
          ·linarith only[A,E0,I,M,U4,V,W,Xh,a5,bad62,c,h3,j,old62,plusaug70,pluspolar62,q,t,t7]
          ·linarith only[E0,L,M,R4,U4,W,Xh,a1,a9,bad62,c,h3,j,old62,plusaug24,pluspolar62,q,t,t7]
          ·rcases pluscross67 with pluscross67|pluscross67
           ·linarith only[E0,M,R4,U4,W,Xh,a9,bad62,c,c0,h3,j,old62,pluscross67,pluspolar62,s8,t]
           ·linarith only[E0,M,R4,U4,W,Xh,a9,bad62,c,c0,h3,j,old62,pluscross67,pluspolar62,s8,t,t7]
        ·rcases c with c|c|c
         ·linarith only[M,R4,a9,bad62,c,c1,h,h3,j,plusaug24,plusaug70,q,t,t7]
         ·linarith only[C,E,G,M,R4,a1,a7,a9,b3,bad62,c,c1,c6,h,h3,j,j7,n,old62,p,plusaug24,plusaug70,q,s8,t7]
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[C,E,F,G,M,R4,U4,W,a9,bad62,c,c1,h,h3,j,n,old62,p,plusaug24,plusaug70,plusord66,s8,t7]
          ·linarith only[C,E,G,Q9,R4,a7,a9,b3,bad62,c,c0,c6,d9,h,h3,j7,n,p,plusaug24,plusord66,pluspolar62,q,s8,t7,v]
          ·linarith only[Q9,R4,U4,d9,plusord66]
          ·linarith only[A,C,E,G,I,M,R4,U4,W,a9,bad62,c,h3,j,n,old62,p,plusaug24,plusord66,pluspolar62,q,s8,t7]
          ·linarith only[C,E,G,I,M,R4,U4,W,bad62,c,c1,h,h3,j,n,old62,plusaug24,plusaug70,plusord66,q,s8]
          ·linarith only[A,C,E,G,Q9,R4,a7,a9,b3,bad62,c,c0,c6,h,h3,j7,n,p,plusaug24,plusord66,pluspolar62,q,s8,t7,v,x1]
          ·linarith only[C,E,G,M,R4,U4,W,a7,a9,b3,bad62,c,c1,c6,h3,j7,n,old62,plusaug24,plusaug70,plusord66,q,s8,t7,x1]
       ·linarith only[R4,U4,W,bad62,c0,c6,d9,e2,h3,old62,p0,plusaug24,plusaug70,pluspolar62,q,t7,x1]
    ·rcases C with C|C
     ·rcases c with c|c|c
      ·linarith only[A,C,I,R4,U4,W,a7,b3,bad62,c,c0,c6,d9,h3,j7,n,p,plusaug24,r,t7,v,x,x1]
      ·linarith only[A,C,I,R4,U4,W,a1,a7,b3,bad62,c,c0,c6,h3,j7,n,p,plusaug24,q,r,t7,v,x,x1]
      ·rcases e8 with e8|e8
       ·rcases D with D|D
        ·linarith only[D,a5,t7]
        ·rcases m4 with m4|m4
         ·rcases E0 with E0|E0
          ·rcases s8 with s8|s8
           ·rcases f5 with f5|f5
            ·rcases d8 with d8|d8
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[C,D,Q9,a7,a8,b3,b8,bad62,c,c0,c2,d8,e8,h3,m4,n,old62,plusadv12,plusaug24,q,s8,t7,v,x]
              ·linarith only[C,F,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,e8,m4,n,p,plusadv12,plusaug24,s8,t7,x,x1]
              ·linarith only[C,E0,R4,W,a8,b3,b8,bad62,c,c0,c2,d9,h3,j,m4,n,p,plusadv12,plusaug24,s8,t7,v]
              ·linarith only[D,F,Q9,R4,U4,bad62,c,c0,f5,h,j,m4,n,old62,plusadv12,plusaug24,r,s8,v]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[C,Q9,R4,W,a7,a8,b3,b8,bad62,c,c0,c2,d8,e8,f5,h3,m4,n,old62,plusadv12,plusaug24,s8,t7,v]
              ·linarith only[C,E0,F,a7,a8,b3,b8,bad62,c,c0,c6,d8,d9,e8,h3,j7,m4,n,p,plusadv12,plusaug24,s8,t7,x]
              ·linarith only[C,E0,R4,W,a8,b3,b8,bad62,c,c0,c2,d9,h3,j,m4,n,p,plusadv12,plusaug24,s8,t7,v]
              ·linarith only[D,F,Q9,R4,U4,bad62,c,c0,f5,h,j,m4,n,old62,plusadv12,plusaug24,r,s8,v]
            ·linarith only[E0,R4,W,bad62,c,c0,f5,h3,j,n,old62,p,p0,plusaug20,plusaug24,r,t7,v]
           ·linarith only[C,E0,M,R4,U4,W,b3,bad62,c,d9,h,j,m4,n,p,plusaug24,s8,t7,v]
          ·rcases pluscross67 with pluscross67|pluscross67
           ·linarith only[D,E0,M,U4,V,W,a8,b8,bad62,c,c0,c2,h3,j,m4,n,old62,pluscross67,score62,t7,v]
           ·linarith only[D,E0,R4,U4,W,a8,b8,bad62,c,c0,c2,h3,j,m4,n,old62,plusaug24,pluscross67,r,v]
         ·linarith only[A,D,I,M,Q9,R4,W,a0,a8,b8,bad62,c,c0,c2,j,m4,n,old62,p,p0,plusaug24,v]
       ·linarith only[C,M,R4,U4,V,W,b3,bad62,c,c0,c3,e8,h3,n,p,r,score62,v]
     ·rcases c with c|c|c
      ·linarith only[A,C,E,G,I,R4,U4,V,W,Xh,a7,b3,bad62,c,c6,d9,h,h3,j7,n,p,r,t,t7,x,x1]
      ·linarith only[A,C,E,G,I,R4,U4,V,W,a1,a7,b3,bad62,c,c0,c6,d9,h3,j7,n,p,r,score62,t7,x,x1]
      ·rcases E0 with E0|E0
       ·rcases m4 with m4|m4
        ·linarith only[C,E,E0,G,M,R4,a7,b3,bad62,c,c0,c6,d9,h3,j,j7,m4,n,p,plusaug24,r,t7,x1]
        ·linarith only[A,E0,I,Q9,R4,U4,bad62,c,c0,j,m4,n,old62,p,plusaug20,plusaug24,r,v]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·linarith only[A,C,E,E0,G,I,R4,U4,V,W,a7,a8,b3,b8,bad62,c,c0,c6,d4,h3,j7,n,pluspolar62,q,r,score62,x,x1]
        ·linarith only[A,C,E,E0,F,G,I,M,R4,U4,W,a8,b8,bad62,c,c0,h3,j,n,old62,plusaug24,pluspolar62,q,r]
  ·rcases c with c|c|c
   ·linarith only[L,U4,b2,bad62,c,c0,d9,j,n,old62,p,plusaug24,v,x]
   ·linarith only[L,U4,V,Xh,a1,b2,bad62,c,c0,c1,d9,h,j,n,old62,p,v,x]
   ·rcases D with D|D
    ·linarith only[D,F,L,Q9,U4,a8,a9,b8,bad62,c,c0,d9,j,n,old62,p0,plusaug24,q,v]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[F,L,Q9,U4,a8,a9,b2,b8,bad62,c,c0,d9,j,n,old62,p0,pluscross67,score62,t,v]
     ·rcases s8 with s8|s8
      ·linarith only[D,Q9,U4,a8,b8,bad62,c,c0,c2,d9,e5,j,n,old62,p,plusaug24,pluscross67,s8,t,v]
      ·rcases m4 with m4|m4
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·linarith only[L,U4,a5,bad62,c,c0,d9,e5,j,m4,n,p,p0,plusaug24,pluspolar62,q,s8,t,v]
        ·linarith only[L,U4,bad62,c,c0,d9,j,m4,n,old62,p,plusaug24,pluscross67,pluspolar62,s8,v]
       ·linarith only[A,D,I,U4,a0,b2,bad62,c,c0,c2,e5,j,m4,n,p,plusaug24,pluscross67,s8,t,v]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part12 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases plusaug24 with plusaug24|plusaug24
 ·exact tree67NqCross_part11 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C M Xh d2 c6 e5 W v f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62
 ·rcases m4 with m4|m4
  ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
   ·linarith only[F,plusaug24,plusaug42]
   ·rcases R4 with R4|R4
    ·rcases pluscross67 with pluscross67|pluscross67
     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
      ·linarith only[F,plusaug24,plusaug41]
      ·linarith only[plusaug41,plusaug42]
      ·rcases c with c|c|c
       ·linarith only[M,Q9,Xh,bad62,c,c6,d9,h,j,m4,n,plusaug24,plusaug41,pluscross67,t,v,x,x1]
       ·linarith only[M,Q9,Xh,a1,bad62,c,c1,d9,h,h3,j,n,plusaug24,plusaug41,pluscross67,t,v,x]
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·linarith only[M,Q9,Xh,a8,b8,bad62,c,c2,d9,h3,j,n,plusadv12,plusaug24,plusaug41,plusaug42,pluscross67,r,t,v,x]
        ·linarith only[F,Xh,a8,b8,bad62,c,c6,d9,j,m4,plusadv12,plusaug24,plusaug41,plusaug42,r,t,x,x1]
        ·linarith only[M,R4,W,Xh,a8,a9,b8,bad62,c,c2,d9,e7,h3,j,n,plusadv12,plusaug24,pluscross67,t,v]
        ·linarith only[F,Q9,V,Xh,a8,a9,b8,bad62,c,c0,c1,d9,e7,j,n,plusadv12,plusaug24,pluscross67,r,v]
     ·linarith only[R4,d9,e7,m4,pluscross67]
    ·rcases c with c|c|c
     ·linarith only[Q9,R4,Xh,bad62,c,c0,c6,d9,h,h3,j,m4,n,p,plusaug24,plusaug42,t,v,x1]
     ·linarith only[M,R4,Xh,a1,bad62,c,c1,d9,h,h3,j,old62,p,plusaug24,plusaug42,t]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·linarith only[F,Q9,R4,a8,b8,bad62,c,c0,h3,j,n,old62,p,p0,plusaug23,plusaug24,plusaug42,pluspolar62,v]
      ·linarith only[F,Q9,R4,a8,b8,bad62,c,c0,d9,h3,j,n,old62,p,plusaug23,plusaug24,pluspolar62,v]
   ·rcases c with c|c|c
    ·linarith only[M,W,Xh,bad62,c,c0,c6,d9,h,j,m4,n,p0,plusaug24,q,t,v,x,x1]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[F,Q9,Xh,a1,a8,a9,bad62,c,c1,c6,d3,d9,h3,j,m4,n,old62,plusaug24,plusaug42,pluscross67,v,x1]
     ·linarith only[F,Q9,Xh,a1,a8,a9,bad62,c,c0,c6,d3,d9,h3,j,m4,n,old62,plusaug23,plusaug24,pluscross67,v,x,x1]
    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
     ·linarith only[F,plusaug24,plusaug41]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases plusaug70 with plusaug70|plusaug70
       ·linarith only[F,a8,b8,bad62,c,c0,c6,d9,h3,j,m4,old62,p,plusaug23,plusaug24,plusaug41,plusaug70,pluspolar62,q,t,x1]
       ·rcases U4 with U4|U4
        ·rcases d8 with d8|d8
         ·rcases D with D|D
          ·linarith only[D,F,Q9,a5,a8,b8,bad62,c,d9,j,n,old62,plusaug24,plusaug42,plusaug70,pluspolar62,q,score62,t,v,x]
          ·rcases C with C|C
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[C,D,Q9,a7,a8,b3,b8,bad62,c,c2,c3,d8,d9,h3,n,old62,p,plusaug24,plusaug41,plusaug70,plusboost63,q,v,x]
            ·linarith only[C,F,Q9,a5,a7,a8,b3,b8,bad62,c,c3,d8,d9,n,old62,p,plusaug24,plusaug70,plusboost63,score62,v,x]
            ·linarith only[C,D,U4,W,a8,b3,b8,bad62,c,c0,d9,h3,j,n,p,plusaug23,plusaug24,plusaug41,plusaug70,plusboost63,q,v,x]
           ·linarith only[C,D,E,G,a7,a8,b8,bad62,c,c3,c6,d8,d9,h3,m4,n,p,plusaug23,plusaug24,plusaug70,pluspolar62,x,x1]
         ·linarith only[U4,W,a7,c3,d8,plusaug24,plusaug41,plusaug70]
        ·linarith only[F,U4,a5,a8,b8,bad62,c,c0,d9,e5,j,n,p,p0,plusaug23,plusaug24,pluspolar62,t,v,x]
      ·linarith only[F,Q9,a8,b8,bad62,c,c0,d9,h3,j,n,old62,p,plusaug23,plusaug24,plusaug41,pluspolar62,v,x]
     ·linarith only[plusaug41,plusaug42]
  ·rcases E0 with E0|E0
   ·rcases U4 with U4|U4
    ·rcases c with c|c|c
     ·linarith only[A,I,M,Q9,Xh,bad62,c,c0,c1,d9,h,j,m4,n,p,p0,plusaug24,t,v,x]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[A,I,Q9,V,Xh,a1,a9,bad62,c,c1,d9,h,j,m4,n,plusaug24,pluscross67,t,v,x]
      ·linarith only[A,I,Q9,U4,Xh,a1,bad62,c,c0,c1,d9,e5,h,j,m4,n,plusaug20,pluscross67,t,v,x]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[A,F,I,Q9,V,Xh,a8,a9,b8,bad62,c,c0,c1,d9,e7,j,m4,n,plusaug24,pluscross67,r,v]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·linarith only[A,F,I,Q9,U4,Xh,a8,b8,bad62,c,c0,e5,j,m4,n,old62,p0,plusaug20,plusaug23,pluscross67,pluspolar62,v,x]
       ·linarith only[A,F,I,Q9,U4,Xh,a8,b8,bad62,c,c0,d9,j,m4,n,plusaug24,pluscross67,pluspolar62,r,t,v]
    ·rcases D with D|D
     ·linarith only[D,E0,U4,a0,a9,e2,e5,m4]
     ·rcases t7 with t7|t7
      ·rcases c with c|c|c
       ·linarith only[Q9,U4,a9,b2,bad62,c,c1,e2,e5,j,m4,n,p,plusaug23,plusaug24,t,t7,v,x]
       ·linarith only[U4,a0,a1,a9,b2,bad62,c,c1,e5,j,m4,n,p,plusaug23,plusaug24,t,t7,v,x]
       ·rcases pluscross67 with pluscross67|pluscross67<;>linarith only[D,U4,a0,a8,a9,b2,b8,bad62,c,c0,c1,e5,j,m4,n,plusaug23,plusaug24,pluscross67,t,t7,v]
      ·linarith only[A,E0,I,U4,c0,e5,p,p0,plusaug20,t7]
   ·rcases c with c|c|c
    ·linarith only[E0,W,Xh,a5,bad62,c,c0,d9,h,j,n,p,plusaug24,t,v,x]
    ·linarith only[A,E0,I,W,a1,a9,bad62,c,c0,j,m4,n,p,plusaug23,plusaug24,q,t,v,x]
    ·rcases D with D|D
     ·linarith only[D,E0,F,M,Q9,a5,a8,a9,b8,bad62,c,j,m4,n,old62,plusaug23,plusaug24,q,t,v,x]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[A,D,E0,I,Q9,W,a8,a9,b8,bad62,c,c0,c2,j,m4,n,plusaug23,plusaug24,pluscross67,score62,t,v]
      ·linarith only[A,D,E0,I,W,a8,b8,bad62,c,c0,c2,j,m4,n,old62,p,plusaug23,plusaug24,pluscross67,t,v]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part13 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases x1 with x1|x1
 ·rcases c with c|c|c
  ·linarith only[M,Q9,V,W,Xh,bad62,c,c0,d2,d9,e2,h,h3,j,n,p0,q,v,x,x1]
  ·linarith only[M,Q9,Xh,a1,bad62,c,c0,d2,d9,e2,h,h3,j,n,old62,p0,plusaug20,q,v,x,x1]
  ·rcases pluspolar62 with pluspolar62|pluspolar62
   ·linarith only[F,Q9,a5,a8,b8,bad62,c,c0,d2,d9,h3,j,n,old62,p0,plusaug20,pluspolar62,q,r,score62,v,x,x1]
   ·linarith only[F,Q9,Xh,a8,b8,bad62,c,c0,d2,d9,h3,j,n,old62,p0,plusaug20,pluspolar62,q,r,score62,v,x,x1]
 ·exact tree67NqCross_part12 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C M Xh d2 c6 e5 W v f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part14 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases p0 with p0|p0
 ·exact tree67NqCross_part13 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C M Xh d2 c6 e5 W v f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·rcases pluscross67 with pluscross67|pluscross67
  ·rcases plusaug70 with plusaug70|plusaug70
   ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
    ·linarith only[plusaug23,plusboost63]
    ·rcases c with c|c|c
     ·linarith only[M,a9,bad62,c,c1,h,h3,j,plusaug70,plusboost63,pluscross67,t,x]
     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
      ·linarith only[F,M,V,Xh,a1,a9,bad62,c,c1,h,h3,j,old62,plusaug41,plusaug70,pluscross67,t]
      ·linarith only[p0,plusaug41,plusaug70]
      ·linarith only[M,V,Xh,a1,bad62,c,c1,d9,h,h3,j,old62,plusaug41,t,x]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·linarith only[F,M,Q9,Xh,a8,b8,bad62,c,d9,e7,j,n,p0,plusaug70,pluscross67,pluspolar62,r,t,v,x]
      ·linarith only[F,L,M,Q9,V,Xh,a8,a9,b2,b8,bad62,c,d9,j,n,p0,pluscross67,pluspolar62,r,v]
    ·linarith only[F,a8,d3,plusaug20,plusaug70,plusboost63]
    ·rcases c with c|c|c
     ·linarith only[F,M,Xh,a8,a9,bad62,c,c1,d3,d9,h3,j,plusaug70,plusboost63,pluscross67,t,x]
     ·linarith only[M,a1,a9,bad62,c,c1,h3,j,plusaug23,plusaug70,plusboost63,pluscross67,t,x]
     ·linarith only[F,L,V,W,Xh,a8,a9,b2,b8,bad62,c,c0,d9,e7,j,n,p0,plusboost63,pluscross67,v]
   ·rcases c with c|c|c
    ·linarith only[L,Q9,Xh,a9,bad62,c,d9,e2,h,j,n,old62,plusaug70,pluscross67,v,x]
    ·linarith only[L,Q9,Xh,a1,a9,bad62,c,d9,e2,h,j,n,old62,plusaug70,pluscross67,v,x]
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·linarith only[F,L,Q9,V,Xh,a8,b8,bad62,c,d9,e7,j,n,p0,pluscross67,pluspolar62,score62,v,x]
     ·linarith only[F,L,M,Q9,V,Xh,a8,b2,b8,bad62,c,d9,j,n,p0,plusaug70,pluscross67,pluspolar62,r,v,x]
  ·rcases J7 with J7|J7
   ·rcases C with C|C
    ·rcases c with c|c|c
     ·linarith only[C,J7,L,M,Q9,b3,bad62,c,d9,e2,h,j,n,p,p0,pluscross67,r,score62,v,x]
     ·linarith only[A,C,I,J7,L,M,Q9,a1,b2,b3,bad62,c,d9,e2,h,j,k1,n,p0,pluscross67,score62,v,x]
     ·rcases D with D|D
      ·linarith only[D,F,J7,L,W,a8,a9,b2,b8,bad62,c,c0,d9,j,n,p0,pluscross67,q,r,score62,v,x]
      ·rcases m4 with m4|m4
       ·rcases U4 with U4|U4
        ·rcases d8 with d8|d8
         ·linarith only[A,C,I,J7,M,U4,W,a7,b3,bad62,c,c3,d8,d9,h3,n,p0,pluscross67,r,score62,v,x]
         ·linarith only[A,I,J7,L,M,U4,W,a7,bad62,c,c3,d8,d9,h3,p0,pluscross67,r,score62,x]
        ·rcases d8 with d8|d8
         ·linarith only[D,J7,L,U4,a7,a8,b2,b8,bad62,c,c0,c2,d8,d9,m4,n,p,p0,pluscross67,q,r,score62,v]
         ·linarith only[D,J7,L,M,Q9,U4,a7,a8,b8,bad62,c,c0,c2,d8,d9,m4,n,p,p0,pluscross67,r,score62,v]
       ·linarith only[A,D,I,J7,Q9,a0,a8,b2,b8,bad62,c,c0,c2,j,m4,n,p,plusaug23,pluscross67,r,v,x]
    ·rcases c with c|c|c
     ·rcases d8 with d8|d8
      ·linarith only[J7,L,Q9,a7,bad62,c,c3,d8,d9,e2,h,p0,plusaug23,pluscross67,q,v,x]
      ·linarith only[J7,L,M,Q9,a7,bad62,c,c0,c3,d8,d9,e2,h,n,p,p0,plusaug23,pluscross67,v,x]
     ·linarith only[A,I,J7,L,M,Xh,a1,b2,bad62,c,d9,e2,h,j,k1,p0,pluscross67,x]
     ·rcases d8 with d8|d8
      ·rcases x1 with x1|x1
       ·linarith only[C,E,G,L,Q9,W,a5,a7,bad62,c,c0,c3,d2,d8,d9,n,plusaug23,q,r,v,x,x1]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·rcases D with D|D
         ·linarith only[D,J7,L,a5,a7,a8,b8,bad62,c,c4,c6,d4,d8,d9,p,pluspolar62,q,r,score62,x,x1]
         ·linarith only[A,D,I,J7,L,a7,a8,b8,bad62,c,c2,c4,c6,d8,d9,h3,p,pluscross67,pluspolar62,q,r,score62,x1]
        ·linarith only[A,I,J7,L,a7,a8,b2,b8,bad62,c,c0,c4,c6,d4,d8,d9,p,p0,pluscross67,pluspolar62,r,score62,x,x1]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases x1 with x1|x1
        ·linarith only[C,E,G,L,Q9,W,a7,bad62,c,c0,c3,d2,d8,d9,n,plusaug23,pluscross67,q,r,v,x,x1]
        ·rcases D with D|D
         ·linarith only[D,J7,L,a5,a7,a8,b2,b8,bad62,c,c6,d4,d8,d9,p,p0,pluspolar62,q,r,score62,x,x1]
         ·linarith only[A,D,I,J7,L,a7,a8,b8,bad62,c,c2,c6,d8,d9,h3,p,p0,plusaug23,pluscross67,r,score62,x1]
       ·linarith only[J7,L,M,a7,a8,b8,bad62,c,c0,c3,d4,d8,d9,p,p0,pluscross67,pluspolar62,r,score62,x]
   ·rcases c with c|c|c
    ·rcases U4 with U4|U4
     ·rcases C with C|C
      ·linarith only[A,C,I,J7,L,M,Q9,U4,W,Xh,b3,bad62,c,d9,j,n,p0,pluscross67,r,v,x]
      ·linarith only[A,C,E,G,I,J7,Q9,U4,V,Xh,bad62,c,c0,d9,j,n,p0,pluscross67,v,x]
     ·linarith only[L,U4,Xh,b2,bad62,c,c0,d9,e2,h,j,n,old62,p,v,x]
    ·linarith only[A,I,M,Q9,V,Xh,a1,b2,bad62,c,c0,d9,e5,j,k1,n,p0,pluscross67,v,x]
    ·rcases U4 with U4|U4
     ·rcases d8 with d8|d8
      ·rcases C with C|C
       ·rcases D with D|D
        ·linarith only[D,F,Q9,U4,W,a8,a9,b8,bad62,c,d9,e7,j,n,old62,p0,plusaug20,pluscross67,r,score62,v,x]
        ·rcases m4 with m4|m4
         ·rcases R4 with R4|R4
          ·linarith only[R4,d9,e7,m4,pluscross67]
          ·rcases s8 with s8|s8
           ·linarith only[C,D,Q9,R4,a8,b3,b8,bad62,c,c0,c2,d9,h3,j,n,p,p0,plusaug23,pluscross67,r,s8,v]
           ·linarith only[C,M,R4,U4,W,b3,bad62,c,h,h3,j,m4,n,p,p0,plusaug23,pluscross67,s8,score62,v]
         ·linarith only[A,C,D,I,Q9,Xh,a8,b2,b3,b8,bad62,c,c0,c2,d9,j,m4,n,p0,plusaug23,pluscross67,r,v]
       ·linarith only[A,C,E,G,I,M,Q9,U4,W,a7,bad62,c,c3,d8,d9,n,p0,plusaug20,plusaug23,pluscross67,r,v,x]
      ·rcases j7 with j7|j7
       ·rcases C with C|C
        ·linarith only[A,C,I,M,Q9,U4,W,b4,bad62,c,c0,d2,d8,d9,j,j7,n,p0,plusaug23,pluscross67,r,score62]
        ·linarith only[A,C,E,G,I,J7,L,M,Q9,U4,a7,b4,bad62,c,c0,d2,d8,d9,j7,n,p0,pluscross67,r,score62,x]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·rcases R4 with R4|R4
         ·linarith only[A,F,I,Q9,R4,U4,W,Xh,a7,a8,b8,bad62,c,c0,c3,d8,d9,e7,n,pluscross67,pluspolar62,t,v]
         ·rcases m4 with m4|m4
          ·rcases s8 with s8|s8
           ·linarith only[F,Q9,R4,a7,a8,b8,bad62,c,c0,c3,d8,d9,h3,m4,n,old62,plusaug23,pluscross67,pluspolar62,s8,t,v]
           ·rcases C with C|C
            ·linarith only[C,M,R4,U4,W,a7,b3,bad62,c,c6,d9,h,h3,j7,m4,n,p0,pluscross67,pluspolar62,r,s8,score62,v]
            ·linarith only[A,C,E,G,I,J7,M,R4,U4,W,a7,b3,bad62,c,c6,d9,h3,j7,m4,n,p,p0,pluspolar62,r,s8,score62]
          ·linarith only[A,F,I,Q9,R4,U4,W,a7,a8,b8,bad62,c,c0,c3,d8,m4,n,old62,p,plusaug23,pluspolar62,score62,v]
        ·rcases m4 with m4|m4
         ·rcases R4 with R4|R4
          ·linarith only[R4,d9,e7,m4,pluscross67]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases C with C|C
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[C,R4,U4,W,a7,a8,b3,b8,bad62,c,c2,c3,c6,d9,h3,j7,m4,n,p0,plusadv12,plusaug24,pluscross67,pluspolar62,r,v]
             ·linarith only[C,J7,Q9,R4,U4,a7,a8,b3,b8,bad62,c,d4,d8,d9,m4,n,p0,plusadv12,plusaug24,pluscross67,pluspolar62,r,score62,v]
             ·linarith only[C,R4,U4,W,a8,b3,b8,bad62,c,c2,d9,h3,j,m4,n,p0,plusadv12,plusaug24,pluscross67,pluspolar62,r,v]
             ·linarith only[C,F,Q9,R4,U4,W,b3,bad62,c,c0,h,j,m4,n,p0,plusadv12,plusaug24,pluscross67,pluspolar62,r,v]
            ·linarith only[A,C,E,G,I,J7,M,R4,U4,W,a7,a8,b3,b8,bad62,c,c6,d4,d9,j7,m4,n,p0,plusaug24,pluscross67,pluspolar62,r]
           ·linarith only[F,Q9,R4,a8,b8,bad62,c,c0,d9,h3,j,m4,n,old62,plusaug23,plusaug24,pluscross67,pluspolar62,v]
         ·linarith only[A,F,I,Q9,U4,V,Xh,a8,b8,bad62,c,c0,d9,j,m4,n,pluscross67,pluspolar62,r,v]
     ·rcases m4 with m4|m4
      ·rcases C with C|C
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·rcases t7 with t7|t7
         ·linarith only[F,J7,L,Q9,U4,V,Xh,a8,b2,b8,bad62,c,d9,j,n,p0,pluscross67,pluspolar62,score62,t7,v,x]
         ·rcases E0 with E0|E0
          ·rcases D with D|D
           ·linarith only[D,a5,t7]
           ·linarith only[C,D,E0,U4,a8,b2,b3,b8,bad62,c,c0,c2,d9,j,m4,n,p0,pluscross67,r,score62,v]
          ·rcases D with D|D
           ·linarith only[D,a5,t7]
           ·rcases plusaug24 with plusaug24|plusaug24
            ·rcases f5 with f5|f5
             ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
              ·linarith only[C,D,E0,L,U4,a8,b3,b8,bad62,c,c0,d9,f5,h3,j,n,p,p0,plusaug24,pluscross67,plusord66,v]
              ·linarith only[C,D,E0,U4,a8,b3,b8,bad62,c,c0,c2,d9,f5,h3,j,n,p,p0,plusaug24,pluscross67,plusord66,v]
              ·linarith only[C,D,E0,L,U4,a8,b3,b8,bad62,c,c0,c2,d9,f5,j,n,p,p0,plusaug24,pluscross67,plusord66,v]
              ·linarith only[A,C,D,I,L,U4,V,a8,b3,b8,bad62,c,c0,c2,f5,h3,j,n,p0,pluscross67,plusord66,score62,v]
              ·linarith only[C,D,E0,I,L,U4,a8,b3,b8,bad62,c,c0,c2,d9,f5,j,n,p0,plusaug24,pluscross67,plusord66,v]
              ·linarith only[A,C,D,E0,U4,a8,b3,b8,bad62,c,c0,c2,d9,f5,h3,j,n,p,p0,plusaug24,pluscross67,plusord66,v]
              ·linarith only[C,D,E0,L,Q9,U4,a8,b3,b8,bad62,c,c0,c2,d9,j,n,p,p0,plusaug24,plusord66,q,v,x]
             ·linarith only[C,D,L,W,a8,b3,b8,bad62,c,c0,c2,d9,f5,h3,j,n,p,plusaug24,pluscross67,pluspolar62,q,r,v]
            ·linarith only[C,D,E0,U4,a8,b3,b8,bad62,c,c0,c2,d9,h3,j,n,p,plusaug23,plusaug24,pluscross67,pluspolar62,q,score62,v]
        ·linarith only[C,F,L,Q9,U4,a8,b3,b8,bad62,c,c0,d9,j,m4,n,p,p0,pluscross67,pluspolar62,r,score62,v]
       ·linarith only[A,C,E,F,G,I,J7,L,M,a8,a9,b8,bad62,c,c0,d9,e7,j,m4,n,p0,plusaug23,pluscross67,r]
      ·rcases D with D|D
       ·linarith only[A,D,F,I,Q9,U4,a0,a8,a9,b8,bad62,c,e2,j,m4,n,old62,p,p0,score62,t,v,x]
       ·linarith only[A,D,I,U4,a0,a8,b2,b8,bad62,c,c0,c2,e5,j,m4,n,p,plusaug23,pluscross67,t,v]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part15 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases pluspolar62 with pluspolar62|pluspolar62
 ·rcases plusaug24 with plusaug24|plusaug24
  ·rcases R4 with R4|R4
   ·rcases c with c|c|c
    ·linarith only[A,I,M,Q9,R4,U4,Xh,bad62,c,c1,d9,h,j,p0,plusaug24,pluscross67,t,x]
    ·linarith only[A,I,M,Q9,R4,U4,Xh,a1,bad62,c,c1,d9,h,j,p0,plusaug24,pluscross67,t,x]
    ·rcases C with C|C
     ·linarith only[A,C,D,I,M,R4,a8,b3,b8,bad62,c,c2,d9,e7,j,n,p0,plusaug20,plusaug24,pluscross67,pluspolar62,r,x]
     ·linarith only[A,C,D,E,G,I,M,R4,a8,b8,bad62,c,c1,c2,d9,e7,j,n,p0,plusaug24,pluscross67,r,x]
   ·rcases j7 with j7|j7
    ·rcases t7 with t7|t7
     ·rcases c with c|c|c
      ·linarith only[A,I,R4,U4,W,bad62,c,c6,d9,h3,j,old62,p,plusaug24,pluspolar62,t,t7,x,x1]
      ·linarith only[A,F,I,L,R4,U4,W,a1,a8,bad62,c,c6,d3,d9,h3,j,old62,plusaug24,pluscross67,pluspolar62,t,t7,x1]
      ·linarith only[A,I,M,R4,Xh,b1,b4,bad62,c,c1,c6,d9,h,h3,j,j7,k1,pluscross67,pluspolar62,t,t7,x1]
     ·rcases C with C|C
      ·linarith only[C,d2,d8,j7]
      ·rcases plusaug70 with plusaug70|plusaug70
       ·rcases m4 with m4|m4
        ·rcases c with c|c|c
         ·linarith only[F,M,bad62,c,c0,c1,h,h3,j,m4,plusaug24,plusaug70,pluscross67,t]
         ·linarith only[C,E,F,G,M,R4,a1,bad62,c,c0,c1,h,h3,j,m4,n,old62,plusaug24,plusaug70,pluscross67]
         ·rcases s8 with s8|s8
          ·linarith only[C,E,F,G,M,a7,a8,b4,b8,bad62,c,c0,c1,c3,d2,d8,d9,h3,j7,m4,n,p,plusaug24,pluscross67,s8,x1]
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[C,E,F,G,M,R4,U4,W,bad62,c,c1,h,h3,j,m4,n,old62,plusaug24,plusaug70,pluscross67,plusord66,s8]
           ·linarith only[C,D,E,F,G,R4,a7,bad62,c,c0,c6,d8,d9,h,h3,m4,n,p,plusaug24,plusord66,pluspolar62,s8,x1]
           ·linarith only[Q9,R4,U4,d9,plusord66]
           ·linarith only[C,E,F,G,M,R4,U4,W,a7,b4,bad62,c,c0,d2,d4,d8,h3,j7,m4,n,old62,plusaug70,pluscross67,plusord66,s8,score62]
           ·linarith only[C,E,F,G,I,M,U4,V,W,a7,b4,bad62,c,c0,c1,d2,d8,h,h3,j7,n,old62,plusaug70,pluscross67,plusord66,s8,score62]
           ·linarith only[A,C,D,E,F,G,M,R4,a7,b4,bad62,c,c0,c6,d8,d9,h,h3,j7,m4,n,p,plusaug24,plusord66,s8,x1]
           ·linarith only[C,E,F,G,M,a7,bad62,c,c0,c1,d8,h,h3,m4,n,old62,p,plusaug24,plusaug70,pluscross67,plusord66,s8,t7]
        ·rcases c with c|c|c
         ·linarith only[A,D,I,Q9,R4,U4,a7,bad62,c,c0,c6,d8,h,m4,p,plusaug24,plusaug70,t,v,x,x1]
         ·linarith only[A,C,D,E,G,I,M,Q9,R4,U4,a1,a7,bad62,c,c0,c3,d8,m4,n,old62,p,plusaug24,t,v,x]
         ·linarith only[A,C,D,E,G,I,M,Q9,R4,U4,a7,a8,b8,bad62,c,c2,d8,m4,n,old62,p,plusaug20,plusaug24,v,x]
       ·rcases c with c|c|c
        ·linarith only[A,C,E,G,I,R4,U4,V,W,Xh,a7,bad62,c,c6,d8,d9,h,h3,p,plusaug70,t,t7,x,x1]
        ·linarith only[A,C,E,G,I,R4,U4,W,Xh,a1,a7,bad62,c,c6,d8,d9,h3,n,old62,p,plusaug70,t7,x,x1]
        ·linarith only[A,C,E,G,I,R4,U4,V,W,a7,b4,bad62,c,c3,c6,d8,d9,h3,j7,n,p,plusaug70,r,score62,x1]
    ·rcases t7 with t7|t7
     ·rcases c with c|c|c
      ·linarith only[A,I,R4,U4,W,bad62,c,c6,d9,h3,j,old62,p,plusaug24,pluspolar62,t,t7,x,x1]
      ·linarith only[A,F,I,R4,U4,W,a1,a7,a8,b3,b8,bad62,c,c6,d3,d4,d9,h3,j7,old62,p,plusaug24,pluspolar62,t,t7,x1]
      ·linarith only[A,F,I,R4,U4,W,a8,a9,b8,bad62,c,c6,d9,h3,j,old62,p,plusaug24,pluspolar62,t,t7,x1]
     ·rcases C with C|C
      ·rcases e8 with e8|e8
       ·rcases m4 with m4|m4
        ·rcases E0 with E0|E0
         ·rcases s8 with s8|s8
          ·rcases c with c|c|c
           ·linarith only[D,F,W,a7,a8,b3,b8,bad62,c,c6,d9,h3,j7,m4,n,p,plusaug24,pluscross67,r,s8,t,t7,v,x,x1]
           ·linarith only[C,D,a1,a7,a8,b3,b8,bad62,c,c0,c6,d9,e8,h3,j7,m4,n,p,plusaug24,pluscross67,pluspolar62,r,s8,t7,x]
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[C,D,a7,a8,b3,b8,bad62,c,c2,c6,d8,e8,h3,m4,n,old62,plusadv12,plusaug24,pluscross67,q,s8,t7,x1]
            ·linarith only[C,F,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,e8,m4,n,p,plusadv12,plusaug24,s8,t7,x,x1]
            ·linarith only[C,D,E0,R4,W,a7,a8,b3,b8,bad62,c,c2,c6,d9,e8,h3,j7,m4,n,p,plusadv12,plusaug24,pluspolar62,t7,v]
            ·linarith only[D,F,Q9,R4,U4,a7,b3,bad62,c6,e8,h,j7,m4,old62,p0,plusadv12,plusaug24,pluscross67,pluspolar62,r]
          ·rcases c with c|c|c
           ·linarith only[C,E0,R4,a7,b3,bad62,c,c6,d9,e8,h,j7,m4,n,p0,plusaug24,pluscross67,s8,t7,x]
           ·linarith only[C,E0,R4,a1,a7,b3,bad62,c,c1,c6,d9,e8,h,h3,j7,m4,n,plusaug24,pluscross67,pluspolar62,r,s8,t7]
           ·linarith only[C,E0,R4,a7,b3,bad62,c,c6,d9,e8,h,j7,m4,n,p0,plusaug24,pluscross67,pluspolar62,s8,t7]
         ·rcases c with c|c|c
          ·linarith only[A,E0,I,M,U4,V,W,Xh,a7,b3,bad62,c,c0,c6,d4,e8,h3,j7,n,pluspolar62,q,r,t,t7,v]
          ·linarith only[A,C,E0,I,U4,W,Xh,a1,a7,a8,b3,b8,bad62,c,c0,c6,d4,e8,h3,j7,m4,n,old62,pluspolar62,q,t7,x]
          ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
           ·linarith only[C,E0,F,R4,U4,V,W,a7,a8,b3,b8,bad62,c,c6,e8,h3,j7,m4,n,p0,plusaug42,pluscross67,pluspolar62,score62,v]
           ·linarith only[C,D,E0,R4,U4,W,a7,a8,b3,b8,bad62,c,c6,d4,e8,h3,j7,m4,n,p0,plusaug24,plusaug42,pluscross67,pluspolar62,r]
           ·linarith only[C,D,E0,U4,W,a7,a8,b3,b8,bad62,c,c2,c6,e8,h3,j7,m4,n,old62,p0,plusaug24,plusaug42,pluscross67,pluspolar62,v]
        ·rcases c with c|c|c
         ·linarith only[A,D,I,Q9,R4,U4,a7,b3,bad62,c,c0,c3,c6,d9,h,j7,m4,n,p,plusaug24,r,t,t7,v,x]
         ·linarith only[A,D,F,I,Q9,R4,U4,a1,a7,a8,b3,b8,bad62,c,c0,c3,c6,j7,m4,n,old62,p,plusaug24,t,t7,v,x]
         ·linarith only[A,C,D,I,Q9,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,e8,j7,m4,n,old62,p,plusaug24,pluscross67,pluspolar62,v]
       ·linarith only[A,C,I,M,R4,U4,V,W,a8,b3,b8,bad62,c3,c6,d4,e8,h3,n,p0,pluscross67,pluspolar62,r,score62,t7,x1]
      ·rcases e8 with e8|e8
       ·rcases c with c|c|c
        ·linarith only[A,C,E,G,I,R4,U4,W,a7,b3,bad62,c,c6,d9,e8,h,h3,j7,n,p,plusaug24,r,t,t7,x]
        ·linarith only[A,C,D,E,F,G,I,R4,U4,W,a1,a7,b3,bad62,c,c0,c6,e8,h3,j7,n,old62,p,plusaug24,r,t,t7,x]
        ·linarith only[A,C,D,E,G,I,R4,U4,W,a7,a8,b3,b8,bad62,c,c0,c6,d8,e8,h3,j7,n,old62,p,plusaug24,pluspolar62,r,t7]
       ·linarith only[A,C,E,G,I,M,R4,U4,V,W,a7,b3,bad62,c3,c6,e8,h3,j7,n,p,p0,pluscross67,score62,t7]
  ·rcases c with c|c|c
   ·linarith only[A,D,I,M,Q9,U4,a7,bad62,c,c2,c6,d8,d9,h,p,plusaug23,plusaug24,pluscross67,t,v,x,x1]
   ·rcases m4 with m4|m4
    ·linarith only[F,a1,bad62,c,c0,c6,d9,h,h3,j,m4,plusaug23,plusaug24,pluscross67,t,x1]
    ·linarith only[A,I,M,Q9,U4,Xh,a1,bad62,c,c1,d9,e5,h,j,m4,plusaug20,pluscross67,t,x]
   ·rcases j7 with j7|j7
    ·rcases C with C|C
     ·linarith only[C,d2,d8,j7]
     ·rcases m4 with m4|m4
      ·linarith only[C,E,F,G,M,a7,b4,bad62,c,c0,c1,c3,d2,d8,d9,h3,j7,m4,n,p,plusaug23,plusaug24,pluscross67,x1]
      ·linarith only[A,C,D,E,F,G,I,M,Q9,U4,a7,b4,bad62,c,c0,c1,c3,d2,d8,h,j7,m4,n,plusaug24,pluscross67,score62,x]
    ·rcases R4 with R4|R4
     ·linarith only[A,D,I,R4,V,Xh,a7,a8,b3,b8,bad62,c,c2,c3,c6,d9,e7,j7,p0,plusaug24,pluscross67,pluspolar62,t]
     ·rcases t7 with t7|t7
      ·linarith only[F,Q9,R4,a8,b8,bad62,c,c6,d3,d9,j,n,old62,plusaug24,pluscross67,pluspolar62,score62,t,t7,v,x,x1]
      ·rcases C with C|C
       ·rcases plusaug70 with plusaug70|plusaug70
        ·linarith only[C,D,F,R4,a7,a8,b3,b8,bad62,c,c0,c3,c6,h3,j7,n,old62,p,plusaug24,plusaug70,pluscross67,pluspolar62,r,score62]
        ·linarith only[C,D,Q9,R4,a7,a8,b3,b8,bad62,c,c2,c3,d8,h3,n,old62,p,p0,plusaug23,plusaug24,plusaug70,pluscross67,t7,v]
       ·linarith only[C,D,E,G,R4,a7,a8,b3,b8,bad62,c,c0,c2,c3,c6,d8,h3,j7,n,old62,p,plusaug24,pluspolar62,score62,t7,x]
 ·rcases j7 with j7|j7
  ·rcases C with C|C
   ·linarith only[C,d2,d8,j7]
   ·rcases m4 with m4|m4
    ·rcases R4 with R4|R4
     ·linarith only[R4,d9,e7,m4,pluscross67]
     ·rcases plusaug70 with plusaug70|plusaug70
      ·rcases c with c|c|c
       ·linarith only[F,M,Xh,bad62,c,c0,c1,c6,d9,h,h3,j,m4,p,plusaug70,pluscross67,t,x1]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[C,E,F,G,M,R4,a1,bad62,c,c0,c1,h,h3,j,m4,n,old62,plusaug24,plusaug70,pluscross67]
        ·linarith only[C,E,F,G,R4,a1,bad62,c,c0,c6,d9,h3,j,m4,n,old62,p,plusaug23,plusaug24,t,x1]
       ·linarith only[C,E,F,G,M,R4,Xh,b1,b4,bad62,c,c0,d2,h,h3,j,j7,m4,n,p,plusaug70,pluscross67,pluspolar62,t,x1]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,R4,U4,W,Xh,a7,bad62,c,c6,d8,d9,h3,m4,n,old62,p,plusaug70,pluspolar62,t,x1]
       ·linarith only[A,C,E,G,I,R4,U4,W,Xh,a1,a7,bad62,c,c6,d8,d9,h3,m4,n,old62,p,plusaug70,pluspolar62,t,x1]
       ·linarith only[A,C,E,G,I,R4,U4,W,Xh,a7,b4,bad62,c,c6,d8,d9,h,h3,j7,k1,m4,n,plusaug70,pluscross67,pluspolar62,x1]
    ·rcases c with c|c|c
     ·linarith only[A,C,D,E,G,I,Q9,U4,Xh,bad62,c,c1,c2,d9,h,j,m4,n,pluscross67,pluspolar62,t,v,x]
     ·linarith only[A,C,D,E,G,I,Q9,U4,a1,bad62,c,c1,c2,d9,h,j,m4,n,plusaug20,plusaug23,pluscross67,pluspolar62,v,x]
     ·linarith only[A,C,D,E,G,I,Q9,U4,b1,b4,bad62,c,c2,d2,d8,h,j,j7,m4,n,p,plusaug20,plusaug23,pluscross67,pluspolar62,v,x]
  ·rcases m4 with m4|m4
   ·rcases plusaug70 with plusaug70|plusaug70
    ·rcases s8 with s8|s8
     ·rcases R4 with R4|R4
      ·linarith only[R4,d9,e7,m4,pluscross67]
      ·rcases c with c|c|c
       ·linarith only[D,F,R4,Xh,a8,b8,bad62,c,c6,d9,h3,j,m4,p,q,r,s8,t,x1]
       ·linarith only[F,Q9,R4,Xh,a1,a7,a8,b3,b8,bad62,c,c0,c6,d9,h3,j7,m4,n,old62,p,plusaug70,pluspolar62,s8,t,v,x1]
       ·rcases t7 with t7|t7
        ·linarith only[F,Q9,R4,a8,a9,b8,bad62,c,c0,d9,h3,j,n,old62,pluscross67,pluspolar62,s8,score62,t,t7,v]
        ·rcases C with C|C
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[F,a8,b8,plusaug41,s8]
          ·linarith only[C,F,a7,a8,b3,b8,bad62,c,c0,c3,c6,h3,j7,m4,n,old62,p,plusaug23,plusaug41,plusaug70,pluscross67,pluspolar62,s8,t7]
          ·linarith only[C,D,Q9,R4,a8,b3,b8,bad62,c,c0,c2,h3,j,n,plusaug41,pluscross67,pluspolar62,r,s8,score62,t7,v]
         ·linarith only[C,D,E,G,M,a7,a8,b3,b8,bad62,c,c0,c6,h3,j7,m4,n,p,plusaug23,plusaug70,pluscross67,pluspolar62,r,s8,t7,x1]
     ·rcases C with C|C
      ·rcases e8 with e8|e8
       ·rcases E0 with E0|E0
        ·rcases R4 with R4|R4
         ·linarith only[R4,d9,e7,m4,pluscross67]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[E0,F,M,R4,bad62,c1,h3,m4,old62,p0,plusadv12,plusaug24,plusaug41,plusaug70,pluscross67]
            ·linarith only[C,E0,F,a7,a8,b3,bad62,c0,c6,d3,d8,e8,h3,j7,m4,old62,p,plusaug24,plusaug41,plusaug70,pluscross67,pluspolar62,s8]
            ·rcases c with c|c|c
             ·linarith only[D,M,R4,V,Xh,a7,a9,b3,bad62,c,c0,c1,c6,d9,h3,j7,m4,plusaug41,plusaug70,s8,t,x1]
             ·linarith only[F,M,Q9,R4,V,Xh,a1,a7,a9,b3,bad62,c,c0,c1,c6,d9,h3,j7,n,old62,plusaug41,plusaug70,s8,v]
             ·linarith only[E0,F,M,R4,V,W,Xh,a7,b3,bad62,c,c0,c6,h3,j7,n,old62,plusadv12,plusaug41,plusaug70,pluspolar62,s8,v]
           ·linarith only[F,a8,d3,plusadv12,plusaug20,plusaug70]
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·rcases c with c|c|c
             ·linarith only[E0,M,R4,a7,a8,a9,b3,bad62,c,c1,c6,d3,h3,j,j7,m4,plusadv12,plusaug24,plusaug41,plusaug70,pluscross67,s8,t]
             ·linarith only[E0,M,R4,a1,a7,a8,a9,b3,bad62,c,c1,c6,d3,h3,j,j7,m4,plusadv12,plusaug24,plusaug41,plusaug70,pluscross67,s8,t]
             ·linarith only[A,E0,I,L,R4,W,bad62,c,d9,h3,j,n,plusadv12,plusaug24,plusaug41,pluscross67,pluspolar62,s8,t,v]
            ·linarith only[C,E0,F,a7,a8,b3,bad62,c0,c6,d3,d8,e8,h3,j7,m4,old62,p,plusaug24,plusaug41,plusaug70,pluscross67,pluspolar62,s8]
            ·rcases c with c|c|c
             ·linarith only[M,R4,V,Xh,a7,a8,a9,b3,bad62,c,c0,c1,c6,d3,h3,j,j7,plusadv12,plusaug41,plusaug70,s8,t]
             ·linarith only[E0,M,R4,V,Xh,a1,a7,a8,a9,b3,bad62,c,c0,c1,c6,d3,h3,j7,plusadv12,plusaug41,plusaug70,s8,t]
             ·linarith only[C,E0,M,R4,V,W,Xh,b3,bad62,c,c2,d9,h,j,n,plusadv12,plusaug41,s8,v]
           ·linarith only[D,F,M,Q9,R4,U4,bad62,h,m4,old62,p0,plusadv12,plusaug24,pluscross67]
          ·rcases c with c|c|c
           ·linarith only[C,D,F,R4,Xh,a7,a9,b3,bad62,c,c0,c6,d9,h,j7,m4,n,p,plusaug24,pluspolar62,s8,x,x1]
           ·linarith only[C,F,Q9,R4,a1,a7,a9,b3,bad62,c,c0,c6,d9,e8,h,h3,j7,n,p,plusaug23,plusaug24,pluspolar62,s8,v]
           ·linarith only[C,D,M,R4,b3,bad62,c,c0,c2,d9,h,h3,j,n,p,plusaug23,plusaug24,pluscross67,pluspolar62,s8]
        ·rcases R4 with R4|R4
         ·linarith only[E0,R4,U4,W,e7,h3,m4,pluscross67]
         ·rcases c with c|c|c
          ·linarith only[A,E0,I,M,U4,V,W,Xh,a7,b3,bad62,c,c0,c6,d4,h,h3,j7,n,old62,plusaug70,q,r,t,v]
          ·linarith only[A,E0,F,I,M,U4,W,Xh,a1,a7,b3,bad62,c,c0,c6,h3,j,j7,n,old62,plusaug70,pluscross67,pluspolar62,q,r,v]
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·linarith only[C,E0,F,M,R4,U4,W,b3,bad62,c,c0,h3,j,m4,n,old62,plusadv12,plusaug70,pluscross67,s8,score62,v]
           ·linarith only[E0,F,M,U4,W,Xh,a5,a7,a8,b3,bad62,c,c6,d3,h3,j7,m4,n,plusadv12,plusaug70,q,s8,t,v,x]
           ·linarith only[C,E0,M,R4,U4,V,W,b3,bad62,c,c2,h3,j,m4,n,plusadv12,pluscross67,pluspolar62,s8,score62,v]
           ·linarith only[C,D,E0,F,M,Q9,U4,W,b3,bad62,h,j,m4,n,old62,p0,plusadv12,pluscross67,score62,v]
       ·linarith only[C,M,U4,V,W,b3,bad62,c3,d9,e7,e8,h3,m4,n,p0,pluscross67,score62,v]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases R4 with R4|R4
        ·linarith only[R4,d9,e7,m4,pluscross67]
        ·rcases c with c|c|c
         ·linarith only[F,M,R4,U4,W,Xh,a7,a9,b3,bad62,c,c0,c1,c6,h,h3,j7,m4,plusaug24,plusaug70,pluscross67,s8,t]
         ·linarith only[C,E,F,G,M,R4,a1,bad62,c,c0,c1,h,h3,j,m4,n,old62,plusaug24,plusaug70,pluscross67]
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[C,E,F,G,M,R4,U4,W,bad62,c,c0,c1,h3,j,m4,n,old62,plusadv12,plusaug24,plusaug70,pluscross67,s8]
          ·linarith only[F,a5,a7,a8,a9,b3,bad62,c,c6,d3,d9,j7,m4,old62,p,plusadv12,plusaug24,plusaug70,s8,t,x,x1]
          ·linarith only[A,C,E,G,I,M,U4,W,a8,b8,bad62,c,c0,c1,d9,h3,j,n,p,plusadv12,plusaug24,plusaug70,pluscross67,s8]
          ·linarith only[C,D,E,F,G,M,Q9,R4,U4,bad62,c,h,j,m4,n,old62,plusadv12,plusaug24,plusaug70,pluscross67,s8,score62]
       ·rcases c with c|c|c
        ·linarith only[C,D,E,G,Q9,Xh,a7,b3,bad62,c,c0,c6,d9,h,h3,j7,m4,n,p,plusaug24,pluscross67,s8,t,v,x,x1]
        ·linarith only[C,E,F,G,Xh,a1,a7,a9,b3,bad62,c,c0,c3,c6,d9,h,h3,j7,m4,n,old62,p,plusaug24,pluscross67,pluspolar62,s8]
        ·linarith only[C,D,E,F,G,M,a7,b3,bad62,c,c0,c3,c6,d9,h,h3,j7,m4,n,p,plusaug23,plusaug24,pluscross67,pluspolar62,s8]
    ·rcases e8 with e8|e8
     ·rcases C with C|C
      ·linarith only[C,U4,W,a7,a8,b3,b8,d4,d8,e8,p0,plusaug70,pluspolar62]
      ·linarith only[C,E,F,G,U4,W,a7,a8,b3,b8,bad62,c3,c6,d8,e2,e7,e8,h3,j7,m4,n,old62,p0,plusaug70,pluscross67,pluspolar62,score62]
     ·linarith only[U4,V,W,Xh,a7,b3,bad62,c3,c6,e8,h3,j7,m4,n,p0,plusaug70,pluscross67,pluspolar62,score62,t,v,x,x1]
   ·rcases c with c|c|c
    ·linarith only[A,D,I,Q9,U4,V,Xh,bad62,c,c2,d9,h,j,m4,n,pluscross67,pluspolar62,t,v,x]
    ·linarith only[A,D,I,Q9,U4,Xh,a1,bad62,c,c1,c2,d9,h,j,m4,n,plusaug20,pluscross67,pluspolar62,t,v,x]
    ·linarith only[A,D,I,Q9,U4,V,Xh,a8,b8,bad62,c,c2,d9,j,m4,n,pluscross67,pluspolar62,r,t,v]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part16 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases d8 with d8|d8
 ·exact tree67NqCross_part15 L V F c2 j c3 d4 d9 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C M Xh d2 c6 e5 W v j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 pluscross67 plusord66 pluspolar62 bad62
 ·rcases R4 with R4|R4
  ·rcases c with c|c|c
   ·linarith only[A,I,M,Q9,R4,U4,Xh,bad62,c,c1,d9,e5,h,j,p0,pluscross67,t,x]
   ·linarith only[A,I,M,Q9,R4,U4,Xh,a1,bad62,c,c1,d9,e5,h,j,p0,pluscross67,t,x]
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·rcases C with C|C
     ·linarith only[A,C,D,I,M,R4,a8,b3,b8,bad62,c,c2,d9,e7,j,n,p0,plusaug20,plusaug23,pluscross67,pluspolar62,r,x]
     ·linarith only[A,C,D,E,G,I,M,Q9,R4,U4,Xh,a8,b8,bad62,c,c1,c2,d9,j,n,p0,pluscross67,r,x]
    ·linarith only[A,D,I,Q9,R4,V,Xh,a8,b8,bad62,c,c1,c2,d9,e7,j,n,p0,pluscross67,pluspolar62,r,v]
  ·rcases j7 with j7|j7
   ·rcases plusaug70 with plusaug70|plusaug70
    ·rcases m4 with m4|m4
     ·rcases C with C|C
      ·rcases c with c|c|c
       ·linarith only[C,M,Xh,b1,b3,bad62,c,c1,d2,d9,h,h3,j,j7,m4,n,plusaug70,q,r,x,x1]
       ·linarith only[C,F,M,R4,a1,b1,b3,bad62,c,c0,c1,c6,h,h3,j,j7,m4,n,p,plusaug70,pluscross67,r,score62,x1]
       ·linarith only[C,D,F,M,R4,a8,b1,b3,b8,bad62,c,c0,d2,h3,j,j7,m4,n,p,plusaug23,plusaug70,pluscross67,r,x1]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases f5 with f5|f5
        ·rcases c with c|c|c
         ·linarith only[F,M,bad62,c,c0,c1,h,h3,j,m4,plusaug24,plusaug70,pluscross67,t]
         ·linarith only[C,E,F,G,M,R4,a1,bad62,c,c0,c1,h,h3,j,m4,n,old62,plusaug24,plusaug70,pluscross67]
         ·rcases s8 with s8|s8
          ·linarith only[C,D,E,F,G,a8,b8,bad62,c,c0,c6,d9,h3,j,m4,n,p,plusaug24,pluscross67,r,s8,x1]
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[C,E,F,G,M,R4,U4,W,bad62,c,c1,h,h3,j,m4,n,old62,plusaug24,plusaug70,pluscross67,plusord66,s8]
           ·linarith only[C,D,E,F,G,R4,bad62,c,c0,c6,d9,h,h3,j,m4,n,p,plusaug24,plusord66,s8,x1]
           ·linarith only[Q9,R4,U4,d9,plusord66]
           ·linarith only[C,D,E,F,G,M,R4,U4,W,bad62,c,c0,h3,j,m4,n,old62,plusaug70,pluscross67,plusord66,s8,score62]
           ·linarith only[C,E,F,G,I,M,U4,V,W,bad62,c,c0,c1,h,h3,j,n,old62,plusaug70,pluscross67,plusord66,s8,score62]
           ·linarith only[A,C,D,E,F,G,R4,bad62,c,c0,c6,d9,h,h3,j,m4,n,p,plusaug24,plusord66,s8,x1]
           ·linarith only[C,E,F,G,M,bad62,c,c0,c1,f5,h,h3,j,m4,n,old62,plusaug24,plusaug70,pluscross67,plusord66,s8]
        ·linarith only[M,U4,W,bad62,f5,h3,old62,p,p0,plusaug20,plusaug24,pluscross67]
       ·rcases c with c|c|c
        ·linarith only[C,E,F,G,R4,Xh,bad62,c,c0,c6,d9,h,h3,j,m4,n,p,plusaug24,t,x,x1]
        ·linarith only[C,E,F,G,R4,a1,bad62,c,c0,c6,d9,h3,j,m4,n,old62,p,plusaug23,plusaug24,t,x1]
        ·linarith only[C,D,E,F,G,R4,a8,b8,bad62,c,c0,c6,d9,h3,j,m4,n,p,plusaug23,plusaug24,r,x1]
     ·rcases c with c|c|c
      ·linarith only[A,D,I,Q9,R4,U4,Xh,a7,bad62,c,c0,c2,c6,d8,h,m4,p,plusaug23,t,x,x1]
      ·linarith only[A,D,I,M,Q9,R4,U4,a1,bad62,c,c2,c6,j,m4,old62,p,plusaug20,plusaug23,t,x,x1]
      ·rcases C with C|C
       ·linarith only[A,C,D,I,M,Q9,R4,U4,a8,b1,b3,b8,bad62,c,c2,d2,j,j7,m4,n,old62,p,plusaug20,plusaug23,plusaug70,v]
       ·linarith only[A,C,D,E,G,I,M,Q9,R4,U4,a8,b8,bad62,c,c2,j,m4,n,old62,p,plusaug20,plusaug23,plusaug70,x]
    ·rcases e8 with e8|e8
     ·linarith only[U4,W,a7,d8,e8,p0,plusaug70]
     ·rcases c with c|c|c
      ·linarith only[A,I,R4,U4,V,W,Xh,bad62,c,c6,d9,e8,h,h3,p,t,x,x1]
      ·linarith only[A,I,R4,U4,V,W,Xh,a1,bad62,c,c6,d9,e8,h,h3,p,plusaug70,t,x,x1]
      ·linarith only[A,I,M,U4,V,W,Xh,bad62,c,c3,c6,e8,h3,old62,p0,plusaug70,pluscross67,score62,x1]
   ·rcases e8 with e8|e8
    ·rcases plusaug70 with plusaug70|plusaug70
     ·rcases s8 with s8|s8
      ·rcases c with c|c|c
       ·linarith only[D,F,M,Q9,R4,Xh,a7,a8,b3,b8,bad62,c,c0,c6,d9,h3,j7,n,p,r,s8,t,v,x,x1]
       ·linarith only[F,Q9,R4,Xh,a1,a7,a8,b3,b8,bad62,c,c0,c6,d9,e8,h3,j7,n,old62,p,plusaug70,s8,t,v,x]
       ·rcases t7 with t7|t7
        ·linarith only[D,F,Q9,R4,Xh,a8,a9,b8,bad62,c,c0,d9,h3,j,n,old62,pluscross67,s8,score62,t7,v]
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·rcases C with C|C
          ·linarith only[C,D,F,R4,a7,a8,b3,b8,bad62,c,c0,c6,e8,h3,j7,n,old62,p,plusaug70,pluscross67,pluspolar62,r,s8,score62]
          ·linarith only[C,D,E,F,G,R4,a7,a8,b3,b8,bad62,c,c0,c6,e8,h3,j7,n,old62,p,plusaug70,pluspolar62,r,s8,score62,t7]
         ·rcases m4 with m4|m4
          ·rcases f5 with f5|f5
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[F,a8,b8,plusaug41,s8]
            ·linarith only[F,Q9,W,a7,a8,b3,b8,bad62,c,c0,c6,e8,f5,h3,j7,m4,n,old62,plusaug23,plusaug41,plusaug70,pluscross67,pluspolar62,t7,v]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[F,Q9,R4,W,Xh,a7,a8,b3,b8,bad62,c,c0,c6,h3,j7,m4,n,old62,plusadv12,plusaug41,plusaug70,pluspolar62,score62,t7,v]
             ·linarith only[F,Xh,a7,a8,b3,b8,bad62,c,c0,c3,c6,h3,j7,m4,old62,plusadv12,plusaug41,plusaug70,pluspolar62,t,t7,x,x1]
             ·linarith only[D,R4,W,Xh,a8,b8,bad62,c,c2,d9,h3,j,n,plusadv12,plusaug41,pluscross67,pluspolar62,s8,t,v]
             ·linarith only[D,F,Q9,R4,U4,bad62,c,h,j,n,old62,plusadv12,plusaug41,pluscross67,pluspolar62,r,s8,score62,v]
           ·linarith only[D,Q9,U4,a8,b8,bad62,c,c2,f5,h3,j,n,old62,p,plusaug23,pluscross67,pluspolar62,s8,v]
          ·linarith only[A,D,I,Q9,R4,a8,b8,bad62,c,c2,j,m4,n,old62,p,plusaug23,pluscross67,pluspolar62,s8,v]
      ·rcases C with C|C
       ·rcases m4 with m4|m4
        ·rcases c with c|c|c
         ·linarith only[F,M,U4,W,Xh,a7,a9,b3,bad62,c,c0,c1,c6,d9,h,h3,j7,m4,p,plusaug70,pluscross67,s8,t]
         ·rcases E0 with E0|E0
          ·linarith only[C,E0,F,M,R4,Xh,a1,a7,a9,b3,bad62,c,c0,c1,c6,h,h3,j7,m4,n,p,plusaug70,pluscross67,s8]
          ·linarith only[A,C,E0,F,I,M,U4,W,Xh,a1,a7,b3,bad62,c,c0,c6,h3,j7,n,old62,plusaug70,pluscross67,q,r,s8,v]
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·linarith only[F,M,R4,U4,W,Xh,bad62,c,c1,h3,j,m4,old62,plusadv12,plusaug41,plusaug70,pluscross67,s8,score62]
           ·linarith only[F,a8,d3,plusadv12,plusaug41,plusaug70]
           ·linarith only[A,C,I,L,M,R4,U4,W,b3,bad62,c,h3,j,n,old62,plusadv12,plusaug41,pluscross67,s8,score62,t,v]
           ·linarith only[C,D,F,M,Q9,R4,U4,b3,bad62,h,j,m4,n,old62,p0,plusadv12,plusaug41,pluscross67,score62,v]
          ·linarith only[C,F,M,U4,W,a7,a9,b3,bad62,c,c0,c6,h3,j,j7,m4,n,old62,p,plusaug41,plusaug70,pluscross67,s8,score62]
          ·linarith only[C,D,M,R4,U4,V,W,b3,bad62,c,c0,c2,h,h3,j,n,plusaug41,pluscross67,s8,score62,v]
        ·rcases c with c|c|c
         ·linarith only[A,C,D,I,Q9,R4,U4,Xh,a7,a9,b3,bad62,c,c0,c1,c3,c6,h,j7,m4,n,p,s8,v,x]
         ·linarith only[A,C,D,F,I,Q9,R4,U4,a1,a7,a9,b3,bad62,c,c0,c3,c6,j7,m4,n,old62,p,plusaug23,s8,v,x]
         ·linarith only[A,C,D,I,M,Q9,R4,U4,b3,bad62,c,c2,h,j,m4,n,old62,plusaug23,pluscross67,s8,score62,v]
       ·rcases E0 with E0|E0
        ·rcases m4 with m4|m4
         ·rcases c with c|c|c
          ·linarith only[E0,F,M,Xh,a7,a9,b3,bad62,c,c0,c1,c6,d9,h,h3,j7,m4,p,plusaug70,pluscross67,s8,t]
          ·linarith only[C,E,E0,F,G,M,R4,Xh,a1,a7,a9,b3,bad62,c,c0,c1,c6,e8,h,h3,j7,m4,n,plusaug70,pluscross67,s8]
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[C,E,E0,F,G,M,R4,bad62,c,c1,h,h3,j,m4,n,p,plusaug70,pluscross67,plusord66,s8,score62]
           ·linarith only[C,D,E,F,G,Q9,R4,a7,b3,bad62,c,c0,c6,d9,h,h3,j7,m4,n,p,plusaug23,plusaug70,plusord66,s8,v,x1]
           ·linarith only[Q9,R4,U4,d9,plusord66]
           ·linarith only[C,E,E0,F,G,M,R4,W,a7,b3,bad62,c,c0,c6,e8,h,h3,j7,m4,n,old62,pluscross67,plusord66,s8,score62,v]
           ·linarith only[C,E,E0,F,G,I,M,R4,bad62,c,c0,c1,d9,h,h3,j,n,plusaug70,pluscross67,plusord66,s8,score62]
           ·linarith only[A,C,D,E,F,G,Q9,R4,a7,b3,bad62,c,c0,c6,d9,h,h3,j7,m4,n,p,plusaug23,plusaug70,plusord66,s8,v,x1]
           ·linarith only[C,E,E0,F,G,Xh,a7,a9,b3,bad62,c,c0,c1,c6,e8,h3,j7,m4,n,old62,p,plusaug70,pluscross67,plusord66,s8]
         ·linarith only[A,E0,I,M,Q9,R4,U4,bad62,m4,old62,p,p0,plusaug20,plusaug23]
        ·rcases c with c|c|c
         ·linarith only[A,E0,I,M,U4,V,W,Xh,a7,b3,bad62,c,c0,c6,d4,h,h3,j7,n,old62,plusaug70,q,r,t,v]
         ·linarith only[A,C,E,E0,F,G,I,M,U4,W,Xh,a1,a7,b3,bad62,c,c0,c6,d4,h3,j7,n,old62,plusaug70,pluscross67,q,s8,v]
         ·linarith only[A,C,D,E,E0,F,G,I,M,U4,W,bad62,c,c0,h3,j,n,old62,p,plusaug70,pluscross67,s8,score62]
     ·linarith only[U4,W,a7,d8,e8,p0,plusaug70]
    ·rcases plusaug70 with plusaug70|plusaug70
     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
      ·linarith only[d4,e8,plusaug41]
      ·linarith only[A,I,M,R4,U4,W,a7,a8,b3,bad62,c0,c3,c6,d3,d4,e8,h3,j7,n,old62,plusaug41,plusaug70,pluscross67,score62,v]
      ·rcases c with c|c|c
       ·linarith only[A,D,I,M,R4,V,Xh,bad62,c,c0,c6,d4,d9,e8,h3,plusaug41,plusaug70,t,x1]
       ·linarith only[M,R4,V,Xh,a1,a8,bad62,c,c0,c3,d3,d4,d9,e8,h3,old62,plusaug41,plusaug70]
       ·linarith only[A,I,M,U4,V,W,Xh,bad62,c,c3,e8,h3,old62,p0,plusaug41,pluscross67,score62]
     ·linarith only[A,I,R4,U4,V,W,a7,b3,bad62,c3,c6,e8,h3,j7,n,p,p0,plusaug70,pluscross67,score62,v,x1]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part17 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases pluscross67 with pluscross67|pluscross67
 ·rcases plusaug24 with plusaug24|plusaug24
  ·rcases R4 with R4|R4
   ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
    ·rcases c with c|c|c
     ·linarith only[A,F,I,M,R4,Xh,a9,bad62,c,c1,c6,h,h3,j,p0,plusaug41,pluscross67,t,x,x1]
     ·linarith only[F,M,R4,V,Xh,a1,a9,bad62,c,c1,h3,j,old62,p0,plusaug41,pluscross67,t,x]
     ·linarith only[F,M,R4,V,Xh,a8,a9,b8,bad62,c,d9,e7,j,p0,plusaug41,pluscross67,r]
    ·linarith only[R4,plusaug41,x]
    ·rcases c with c|c|c
     ·linarith only[A,I,M,Q9,R4,V,Xh,bad62,c,c1,c6,d9,h,j,n,p0,plusaug41,pluscross67,v,x,x1]
     ·linarith only[M,V,Xh,a1,bad62,c,c1,d9,h,h3,j,old62,plusaug41,t,x]
     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
      ·linarith only[M,R4,V,W,Xh,a8,b8,bad62,c,c2,d9,h3,j,n,plusadv12,plusaug41,pluscross67,r,v,x]
      ·linarith only[A,F,I,Q9,R4,Xh,a8,b8,bad62,c,c1,c6,d9,j,n,p0,plusadv12,plusaug41,pluscross67,r,t,v,x,x1]
      ·linarith only[M,R4,V,W,Xh,a8,a9,b8,bad62,c,c2,d9,e7,h3,j,n,plusadv12,pluscross67,t,v]
      ·linarith only[F,Q9,R4,V,Xh,a9,bad62,c,c1,d9,e7,h,j,n,p0,plusadv12,pluscross67,r,v]
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·rcases c with c|c|c
     ·linarith only[A,I,R4,U4,W,a9,bad62,c,c6,d9,h3,j,old62,p,plusaug24,pluscross67,pluspolar62,t,x1]
     ·linarith only[A,F,I,R4,U4,W,a1,a8,bad62,c,c0,c1,c6,d3,d9,h3,j,old62,plusaug24,pluscross67,pluspolar62,t,x1]
     ·rcases j7 with j7|j7
      ·linarith only[A,D,I,M,Q9,R4,U4,V,Xh,b1,b4,bad62,c,c0,c1,c6,d9,h,j,j7,old62,pluscross67,t,x1]
      ·linarith only[A,D,F,I,R4,U4,W,a7,a8,b3,b8,bad62,c,c6,d9,h3,j7,n,old62,plusaug24,pluscross67,pluspolar62,t,v,x,x1]
    ·rcases plusaug70 with plusaug70|plusaug70
     ·rcases c with c|c|c
      ·linarith only[M,a9,bad62,c,c1,h,h3,j,plusaug24,plusaug70,pluscross67,t,x]
      ·linarith only[F,M,Q9,R4,a1,a9,bad62,c,c0,c1,h,h3,j,n,old62,plusaug24,plusaug70,pluscross67,t,v]
      ·rcases s8 with s8|s8
       ·linarith only[F,Q9,R4,a8,a9,b8,bad62,c,c0,d9,h3,j,n,old62,plusaug24,pluscross67,pluspolar62,s8,v]
       ·rcases m4 with m4|m4
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[F,M,R4,U4,W,a9,bad62,c,c1,h3,j,old62,plusadv12,plusaug24,plusaug41,plusaug70,pluscross67,s8,t]
          ·linarith only[F,M,Q9,U4,W,a9,bad62,c,c0,c1,h3,j,old62,plusaug24,plusaug41,plusaug70,pluscross67,s8,t]
          ·linarith only[F,M,R4,V,W,Xh,bad62,c,c0,h3,j,n,old62,plusadv12,plusaug41,plusaug70,pluscross67,pluspolar62,s8,v]
         ·linarith only[F,a8,a9,bad62,c,c0,c6,d3,d9,h3,j,m4,old62,plusadv12,plusaug24,plusaug70,pluscross67,s8,t,x,x1]
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[L,M,R4,U4,W,a9,bad62,c,h3,j,plusadv12,plusaug24,plusaug41,pluscross67,pluspolar62,s8,t]
          ·linarith only[M,U4,W,a8,a9,bad62,c,c0,d3,h3,j,old62,plusadv12,plusaug24,plusaug41,plusaug70,pluscross67,s8,score62,t]
          ·linarith only[M,R4,U4,V,W,Xh,bad62,c,c0,d9,j,plusadv12,plusaug41,pluscross67,pluspolar62,s8]
         ·linarith only[F,M,Q9,R4,U4,W,Xh,a9,bad62,c,c0,h,j,old62,plusadv12,pluscross67,pluspolar62,score62]
        ·linarith only[A,D,I,Q9,R4,U4,a9,bad62,c,c0,c1,d9,j,m4,n,old62,plusaug24,pluscross67,s8,v]
     ·linarith only[A,I,Q9,U4,W,bad62,c6,d9,e2,e7,h3,old62,p0,plusaug24,plusaug70,pluscross67,pluspolar62,x1]
  ·rcases c with c|c|c
   ·linarith only[F,Q9,Xh,a8,a9,bad62,c,c1,d3,d9,h,h3,j,n,plusaug24,pluscross67,t,v,x]
   ·linarith only[M,Q9,Xh,a1,a9,bad62,c,c1,d9,h,h3,j,n,plusaug24,pluscross67,t,v,x]
   ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
    ·linarith only[F,plusaug24,plusaug42]
    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
     ·linarith only[Q9,Xh,a8,a9,b8,bad62,c,c1,c2,d9,h3,j,n,plusadv12,plusaug24,plusaug42,pluscross67,r,t,v,x]
     ·linarith only[F,Q9,Xh,a8,a9,b8,bad62,c,d3,d9,j,n,plusadv12,plusaug24,plusaug42,pluscross67,r,t,v,x]
     ·linarith only[M,W,Xh,a8,a9,b8,bad62,c,c0,c2,d9,e7,h3,j,n,plusadv12,plusaug24,pluscross67,t,v]
     ·linarith only[F,Q9,U4,V,Xh,a9,bad62,c,c1,d9,e7,h,j,n,plusadv12,plusaug24,pluscross67,r,v]
    ·linarith only[F,Q9,a8,a9,b8,bad62,c,c0,c1,d9,h3,j,n,old62,plusaug24,plusaug42,pluscross67,score62,t,v]
 ·exact tree67NqCross_part16 L V F c2 j c3 d4 d9 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C M Xh d2 c6 e5 W v f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part18 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases x1 with x1|x1
 ·rcases R4 with R4|R4
  ·linarith only[M,R4,bad62,d2,d9,e7,old62,p0,plusaug20,plusaug23,q,x,x1]
  ·rcases pluscross67 with pluscross67|pluscross67
   ·rcases c with c|c|c
    ·linarith only[M,Q9,U4,V,W,Xh,bad62,c,d2,d9,e2,h,j,n,p0,pluscross67,q,v,x,x1]
    ·linarith only[M,Q9,V,Xh,a1,bad62,c,d2,d9,e2,h,j,n,old62,pluscross67,q,v,x,x1]
    ·linarith only[D,Q9,R4,U4,W,Xh,a8,b8,bad62,c,c0,d2,d9,e7,j,n,old62,pluscross67,q,r,v,x,x1]
   ·rcases f5 with f5|f5
    ·rcases plusaug70 with plusaug70|plusaug70
     ·linarith only[F,M,a8,bad62,c0,d2,d3,d9,e7,f5,h3,old62,plusaug20,plusaug23,plusaug70,pluscross67,x1]
     ·rcases d8 with d8|d8
      ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
       ·linarith only[F,U4,V,W,Xh,a7,bad62,c4,c8,d2,d4,d8,e7,f5,h3,old62,p0,plusaug42,pluscross67,v,x1]
       ·linarith only[p0,plusaug42,plusaug70]
       ·linarith only[Q9,U4,a7,bad62,c3,d2,d8,d9,h3,old62,p0,plusaug23,plusaug42,q,v,x1]
      ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
       ·linarith only[Q9,U4,a7,d2,d4,d8,d9,e7,f5,plusaug42,plusaug70,pluscross67,x1]
       ·linarith only[p0,plusaug42,plusaug70]
       ·linarith only[Q9,U4,a7,c3,d2,d8,d9,e2,f5,h,p0,plusaug42,q,x1]
    ·linarith only[M,Q9,U4,W,bad62,d2,f5,h3,old62,p0,plusaug20,plusaug23,pluscross67,q,x1]
 ·exact tree67NqCross_part17 L V F c2 j c3 d4 d9 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C M Xh d2 c6 e5 W v f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part19 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases p0 with p0|p0
 ·exact tree67NqCross_part18 L V F c2 j c3 d4 d9 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 pluscross67 plusord66 pluspolar62 bad62
 ·rcases pluscross67 with pluscross67|pluscross67
  ·rcases plusaug70 with plusaug70|plusaug70
   ·rcases c with c|c|c
    ·linarith only[M,Q9,Xh,a9,bad62,c,c1,d9,h,h3,j,n,plusaug70,pluscross67,t,v,x]
    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
     ·linarith only[F,M,V,Xh,a1,a9,bad62,c,c1,h,h3,j,old62,plusaug41,plusaug70,pluscross67,t]
     ·linarith only[p0,plusaug41,plusaug70]
     ·linarith only[M,V,Xh,a1,bad62,c,c1,d9,h,h3,j,old62,plusaug41,t,x]
    ·linarith only[F,L,U4,V,W,Xh,a8,a9,b2,b8,bad62,c,d9,e7,j,n,p0,pluscross67,r,v]
   ·rcases c with c|c|c
    ·linarith only[L,Q9,Xh,a9,bad62,c,d9,e2,h,j,n,old62,plusaug70,pluscross67,v,x]
    ·linarith only[L,Q9,Xh,a1,a9,bad62,c,d9,e2,h,j,n,old62,plusaug70,pluscross67,v,x]
    ·linarith only[F,U4,V,W,Xh,a8,a9,b2,b8,bad62,c,d9,e7,j,n,p0,plusaug70,pluscross67,r,v,x]
  ·rcases j7 with j7|j7
   ·rcases C with C|C
    ·rcases d8 with d8|d8
     ·linarith only[C,d2,d8,j7]
     ·rcases x1 with x1|x1
      ·linarith only[C,M,Q9,U4,V,W,a7,b3,bad62,c3,d2,d8,d9,e7,h3,j7,n,p0,pluscross67,score62,x1]
      ·rcases c with c|c|c
       ·linarith only[A,C,I,L,M,Q9,U4,V,Xh,b3,bad62,c,c6,d8,d9,j,j7,n,p0,pluscross67,r,x,x1]
       ·linarith only[A,C,I,M,Q9,U4,V,Xh,a1,b1,b3,bad62,c,c6,d8,d9,j,j7,n,p0,pluscross67,r,x,x1]
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·linarith only[A,C,I,L,U4,W,Xh,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,j7,n,p0,plusadv12,pluscross67,r,score62,x,x1]
        ·linarith only[A,C,F,I,L,Q9,U4,V,Xh,a7,a8,b3,b8,bad62,c,c6,d8,d9,j,j7,n,p0,plusadv12,pluscross67,x,x1]
        ·linarith only[A,C,D,I,M,U4,W,a8,b3,b8,bad62,c,c2,d2,d8,d9,e7,h3,j,j7,n,p0,plusadv12,plusaug23,pluscross67]
        ·linarith only[A,C,D,I,M,Q9,U4,b1,b3,bad62,c,d2,d8,d9,j,j7,n,p0,plusadv12,plusaug23,pluscross67,r,v,x]
    ·rcases c with c|c|c
     ·rcases d8 with d8|d8
      ·linarith only[A,C,E,G,I,L,M,Q9,U4,Xh,a7,bad62,c,c3,d8,d9,e2,h,n,p0,pluscross67,v,x]
      ·linarith only[A,C,E,G,I,L,M,Q9,U4,Xh,a7,bad62,c,c3,d8,d9,e2,h,n,p0,pluscross67,x]
     ·linarith only[A,C,E,G,I,M,Q9,U4,V,Xh,a1,bad62,c,d9,e5,j,k1,n,p0,pluscross67,x]
     ·rcases d8 with d8|d8
      ·linarith only[A,C,E,G,I,L,M,Q9,U4,a7,b4,bad62,c,c3,d2,d8,d9,j7,n,p0,pluscross67,r,score62,v,x]
      ·linarith only[A,C,D,E,G,I,M,Q9,U4,W,a7,a8,b8,bad62,c,c2,c3,d8,d9,n,p0,plusaug23,pluscross67,r,x]
   ·rcases c with c|c|c
    ·linarith only[A,I,Q9,U4,V,W,Xh,a7,b3,bad62,c,c3,c6,d9,h,j7,n,p0,pluscross67,r,score62,t,v,x]
    ·linarith only[A,I,L,M,Q9,U4,V,W,Xh,a1,a7,b3,bad62,c,c6,d9,j7,k1,n,p0,pluscross67,r,v,x]
    ·rcases t7 with t7|t7
     ·linarith only[A,D,I,Q9,U4,V,W,Xh,a8,a9,b8,bad62,c,d9,e7,j,n,p0,pluscross67,r,t7,v]
     ·rcases x1 with x1|x1
      ·linarith only[D,U4,W,Xh,a7,a8,b3,b8,bad62,c,c2,c3,d2,d9,h3,j7,n,old62,pluscross67,r,score62,t7,v,x,x1]
      ·rcases C with C|C
       ·rcases m4 with m4|m4
        ·rcases d8 with d8|d8
         ·rcases R4 with R4|R4
          ·linarith only[R4,d9,e7,m4,pluscross67]
          ·rcases s8 with s8|s8
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[C,D,Q9,R4,a7,a8,b3,b8,bad62,c,c2,c3,d8,d9,h3,n,old62,p,p0,plusadv12,q,s8,score62,v]
            ·linarith only[C,F,Q9,a5,a7,a8,b3,b8,bad62,c,c3,d8,d9,m4,n,old62,p0,plusadv12,q,s8,score62,v,x]
            ·linarith only[C,D,M,R4,W,a8,b3,b8,bad62,c,c2,d9,h3,j,n,p,p0,plusadv12,plusaug23,pluscross67,s8,v]
            ·linarith only[C,D,F,M,Q9,R4,U4,b3,bad62,c,h,j,m4,n,p0,plusadv12,plusaug23,pluscross67,r,s8,v]
           ·linarith only[C,M,R4,U4,W,b3,bad62,c,h,h3,j,m4,n,p,p0,plusaug23,pluscross67,s8,score62,v]
         ·rcases R4 with R4|R4
          ·linarith only[R4,d9,e7,m4,pluscross67]
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·linarith only[C,R4,U4,W,a7,a8,b3,b8,bad62,c,c2,c3,c6,d8,d9,h3,m4,n,p,p0,plusadv12,r,score62,v,x1]
           ·linarith only[C,R4,U4,V,W,a7,a8,b3,b8,bad62,c,c3,c6,d4,d8,d9,m4,n,p,p0,plusadv12,score62,t7,x,x1]
           ·linarith only[C,M,R4,U4,W,a8,b3,b8,bad62,c,c2,h3,j,m4,n,p,p0,plusadv12,plusaug23,pluscross67,score62,v]
           ·linarith only[C,D,F,M,Q9,R4,U4,W,b3,bad62,c,h,j,m4,n,p0,plusadv12,pluscross67,r,score62,v]
        ·linarith only[A,C,D,I,M,Q9,a0,a8,b2,b3,b8,bad62,c,c2,e7,j,m4,n,p0,plusaug23,pluscross67,r,v]
       ·linarith only[A,C,D,E,G,I,M,U4,W,a7,a8,b3,b8,bad62,c,c2,c6,d9,j,j7,n,p0,plusaug23,pluscross67,r,t7,x,x1]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part20 {k l s a d o z i b R H T w g e m π₀ xr yr uu y g₁ P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ d-2*g₁+P)
 (E0:0≤ -2+k-4*g₁)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases plusaug70 with plusaug70|plusaug70
 ·rcases pluspolar62 with pluspolar62|pluspolar62
  ·rcases pluscross67 with pluscross67|pluscross67
   ·linarith only[D,M,U4,a7,a8,b3,b8,bad62,c,c0,c1,c6,d9,h3,j7,n,old62,p,plusaug70,pluscross67,pluspolar62,score62,t,t7,v]
   ·linarith only[A,C,D,E0,I,L,M,U4,a7,a8,b3,b8,bad62,c,c0,c6,d4,e5,h3,j7,n,p,plusaug70,pluscross67,pluspolar62,score62]
  ·rcases s8 with s8|s8
   ·rcases pluscross67 with pluscross67|pluscross67
    ·linarith only[D,E0,Q9,U4,a8,b8,bad62,c,c0,d9,j,n,old62,p,pluscross67,pluspolar62,s8,score62,t,t7,v]
    ·linarith only[C,D,E0,Q9,U4,a8,b3,b8,bad62,c,c0,c2,h3,j,n,p,plusaug23,pluscross67,pluspolar62,s8,score62,v]
   ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[D,L,Q9,U4,a8,b8,bad62,c,d9,j,n,old62,p,plusaug41,pluscross67,pluspolar62,score62,t,t7,v]
     ·linarith only[C,D,L,U4,V,b3,bad62,c,d9,j,n,p,plusaug41,pluscross67,pluspolar62,r,s8,score62,t7,v]
    ·linarith only[A,C,D,I,L,U4,b3,bad62,c,c0,e5,h3,j,n,p,plusaug41,plusaug70,pluspolar62,q,s8,score62,t7,v]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[C,D,E0,L,Q9,U4,V,Xh,a8,b3,b8,bad62,c,c0,d9,j,n,plusaug41,pluscross67,pluspolar62,t7,v]
     ·rcases p0 with p0|p0
      ·linarith only[C,D,L,R4,U4,V,b3,bad62,c,c0,h3,j,n,p0,plusaug41,pluscross67,pluspolar62,s8,score62,t7,v]
      ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
       ·linarith only[E0,L,R4,U4,Xh,a8,b8,bad62,c,c2,d9,h3,j,n,p0,plusadv12,plusaug41,plusaug70,pluspolar62,t,v]
       ·linarith only[A,E0,F,I,R4,U4,a8,b8,bad62,c,d9,j,m4,n,p0,plusadv12,plusaug23,plusaug41,plusaug70,pluspolar62,t,t7,v]
       ·linarith only[C,D,L,U4,a8,b3,b8,bad62,c,c2,d9,j,n,p0,plusadv12,plusaug41,pluscross67,pluspolar62,r,score62,v]
       ·linarith only[D,E0,L,Q9,U4,V,a0,bad62,c,h,j,n,plusadv12,plusaug41,pluscross67,pluspolar62,r,score62,v]
 ·rcases e8 with e8|e8
  ·rcases pluspolar62 with pluspolar62|pluspolar62
   ·rcases d8 with d8|d8
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[D,L,Q9,U4,a5,a8,b8,bad62,c,c0,d9,j,m4,n,old62,p,plusaug70,pluscross67,score62,t,t7,v]
     ·rcases f5 with f5|f5
      ·rcases s8 with s8|s8
       ·linarith only[C,D,E0,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,f5,h3,j,j7,n,p,plusaug23,plusaug70,pluscross67,q,s8,v]
       ·rcases p0 with p0|p0
        ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
         ·linarith only[C,D,E0,L,U4,a7,b3,bad62,c,c6,d9,f5,h3,j,j7,n,p,plusaug70,pluscross67,plusord66,s8,score62,v]
         ·linarith only[C,D,E0,U4,a7,b3,bad62,c,c2,c6,d9,f5,h3,j,j7,n,p,plusaug23,plusaug70,pluscross67,plusord66,q,s8,v]
         ·linarith only[C,D,E0,L,R4,a7,b3,bad62,c,c0,c6,d9,e8,j7,n,p,p0,plusaug23,plusaug70,pluscross67,plusord66,s8,t7]
         ·linarith only[A,C,D,I,L,U4,a7,a8,b3,b8,bad62,c,c2,c6,e5,f5,h3,j,j7,n,plusaug70,pluscross67,plusord66,score62,v]
         ·linarith only[C,D,E0,I,L,U4,a7,b3,bad62,c,c0,c6,d9,f5,j,j7,n,p0,plusaug70,pluscross67,plusord66,s8,score62,t7,v]
         ·linarith only[A,C,D,E0,U4,a7,b3,bad62,c,c2,c6,d9,f5,h3,j,j7,n,p,plusaug23,plusaug70,pluscross67,plusord66,q,s8,v]
         ·linarith only[C,E0,L,a5,a7,b3,bad62,c,c6,d9,e8,j7,m4,n,p,p0,plusord66,s8,score62,t7,x]
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·linarith only[C,D,E0,L,U4,a7,b3,bad62,c,c6,d9,f5,h3,j7,n,p,p0,plusaug23,plusaug41,pluscross67,pluspolar62,s8,v]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[C,D,E0,L,U4,a7,b3,bad62,c,d8,d9,f5,h3,n,p,p0,plusaug24,plusaug41,pluscross67,plusord66,s8,v]
           ·linarith only[C,D,E0,U4,a7,b3,bad62,c,c2,d8,d9,f5,h3,n,p,p0,plusaug24,plusaug41,pluscross67,plusord66,s8,v]
           ·linarith only[C,D,E0,L,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,f5,j,j7,n,p,p0,plusaug24,plusaug41,pluscross67,plusord66,v]
           ·linarith only[A,C,D,I,L,U4,a7,a8,b3,b8,bad62,c,c2,d8,e5,e8,f5,h3,n,p0,plusaug41,pluscross67,plusord66,score62,v]
           ·linarith only[C,D,E0,I,L,U4,a7,a8,b3,b8,bad62,c,c2,d8,d9,f5,n,p,p0,plusaug24,plusaug41,pluscross67,plusord66,v]
           ·linarith only[A,C,D,E0,U4,a7,b3,bad62,c,c2,d8,d9,f5,h3,n,p,p0,plusaug24,plusaug41,pluscross67,plusord66,s8,v]
           ·linarith only[C,D,E0,L,Q9,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,j,j7,n,p,p0,plusaug24,plusord66,q,v,x]
          ·linarith only[C,D,E0,U4,a7,b3,bad62,c,c2,d8,d9,f5,h3,n,p,p0,plusaug23,plusaug24,plusaug41,pluscross67,s8,v]
         ·linarith only[C,D,E0,L,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,e8,j7,n,p0,plusaug41,pluscross67,pluspolar62,r,score62,v]
      ·linarith only[C,D,L,U4,a7,a8,b3,b8,bad62,c,c2,c6,f5,h3,j,j7,n,p,plusaug23,pluscross67,pluspolar62,r,score62,v,x1]
    ·rcases p0 with p0|p0
     ·rcases f5 with f5|f5
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases s8 with s8|s8
        ·linarith only[C,D,E0,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,f5,h3,j,j7,n,p,plusaug24,plusaug70,q,s8,v]
        ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
         ·linarith only[C,D,E0,L,R4,U4,a7,b3,bad62,c,c6,d9,f5,h3,j,j7,n,p,plusaug24,plusaug70,plusord66,q,s8,v]
         ·linarith only[C,D,E0,R4,U4,a7,b3,bad62,c,c2,c6,d9,f5,h3,j,j7,n,p,plusaug24,plusaug70,plusord66,q,s8,v]
         ·linarith only[C,D,E0,L,R4,a7,b3,bad62,c,c0,c6,d9,e8,f5,j7,n,p,p0,plusaug24,plusaug70,plusord66,s8,t7]
         ·linarith only[A,C,D,I,L,R4,U4,a7,a8,b3,b8,bad62,c,c0,c2,c6,e5,f5,h3,j,j7,n,plusaug24,plusaug70,plusord66,v]
         ·linarith only[C,D,E0,I,L,R4,U4,a7,b3,bad62,c,c0,c6,d9,f5,h3,j,j7,n,p0,plusaug24,plusaug70,plusord66,s8,v]
         ·linarith only[A,C,D,E0,R4,U4,a7,b3,bad62,c,c2,c6,d9,f5,h3,j,j7,n,p,plusaug24,plusaug70,plusord66,q,s8,v]
         ·linarith only[C,E0,L,a5,a7,b3,bad62,c,c6,d9,e8,j7,m4,n,p,p0,plusaug24,plusord66,s8,t7,x]
       ·linarith only[C,D,E0,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,f5,h3,j,j7,n,p,plusaug23,plusaug24,plusaug70,q,v]
      ·linarith only[C,D,L,a7,a8,b3,b8,bad62,c,c0,c6,e8,f5,h3,j7,n,p,p0,plusaug70,pluspolar62,q,r,score62,x1]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[D,E0,L,Q9,U4,V,Xh,a7,a8,b8,bad62,c,c2,d8,d9,e8,m4,n,p0,pluscross67,pluspolar62,t7,v]
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[C,D,E0,L,U4,a7,a8,b3,b8,bad62,c,c6,d9,e8,h3,j7,n,p,p0,plusaug41,pluscross67,pluspolar62,r,score62,v]
       ·linarith only[C,D,L,Q9,W,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,e8,n,p,p0,plusaug23,plusaug41,pluscross67,pluspolar62,v,x1]
       ·linarith only[C,D,E0,L,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,e8,j7,n,p0,plusaug41,pluscross67,pluspolar62,r,score62,v]
   ·rcases s8 with s8|s8
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[D,E0,Q9,U4,a5,a8,b8,bad62,c,c0,d9,j,n,old62,p,plusaug70,pluscross67,s8,score62,t,t7,v]
     ·linarith only[C,D,E0,Q9,U4,a8,b3,b8,bad62,c,c2,c6,h3,j,n,p,plusaug23,plusaug70,pluscross67,pluspolar62,s8,score62,v,x1]
    ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[D,L,Q9,U4,a8,b8,bad62,c,d9,j,n,old62,p,pluscross67,plusord66,pluspolar62,score62,t,t7,v]
      ·linarith only[C,D,L,U4,V,b3,bad62,c,d9,j,n,p,pluscross67,plusord66,pluspolar62,r,s8,score62,t7,v]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[D,E0,Q9,U4,bad62,c,c0,d9,j,n,p,plusaug23,pluscross67,plusord66,pluspolar62,s8,score62,t,t7,v]
      ·linarith only[C,D,E0,U4,b3,bad62,c,c2,c6,d9,h,h3,j,n,p,plusaug23,plusaug70,pluscross67,plusord66,s8,v,x1]
     ·rcases p0 with p0|p0
      ·linarith only[D,c2,p,p0,plusord66,pluspolar62,t7]
      ·rcases pluscross67 with pluscross67|pluscross67
       ·linarith only[C,D,E0,L,Q9,U4,Xh,a8,b3,b8,bad62,c,c0,d9,j,m4,n,p0,pluscross67,pluspolar62,t7,v]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·linarith only[C,D,E0,L,Q9,U4,b3,bad62,c,d9,j,n,p,p0,plusaug24,plusaug41,pluscross67,plusord66,pluspolar62,s8,v]
         ·linarith only[C,D,E0,L,a7,a8,b3,b8,bad62,c,c2,c6,d9,e8,j7,n,p,p0,plusaug24,plusaug41,pluscross67,pluspolar62,r,x1]
         ·linarith only[C,D,E0,L,Q9,U4,a8,b3,b8,bad62,c,c2,d9,j,n,p0,plusaug24,plusaug41,pluscross67,plusord66,pluspolar62,v]
        ·linarith only[C,D,E0,M,Q9,b3,bad62,c,c2,d9,j,n,p,p0,plusaug23,plusaug24,pluscross67,plusord66,s8,v]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[A,D,I,L,U4,V,a5,a8,b8,bad62,c,c0,h3,j,n,plusaug70,pluscross67,plusord66,pluspolar62,score62,t,t7,v]
      ·linarith only[C,D,L,U4,a8,b3,b8,bad62,c,c0,c2,e5,h3,j,n,p,pluscross67,plusord66,pluspolar62,r,score62,v]
     ·rcases f5 with f5|f5
      ·rcases p0 with p0|p0
       ·linarith only[C,D,E0,I,L,R4,U4,b3,bad62,c,c0,d9,f5,j,n,p0,plusord66,pluspolar62,s8,score62,t7,v]
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·linarith only[C,D,E0,I,L,R4,U4,b3,bad62,c,d9,f5,j,n,p0,plusaug23,plusaug41,plusord66,pluspolar62,s8,score62,v]
        ·linarith only[C,D,E0,I,L,a7,a8,b3,b8,bad62,c,c2,c6,d9,e8,f5,j7,n,p,p0,plusaug41,plusord66,pluspolar62,q,score62]
        ·linarith only[C,D,E0,L,R4,U4,a8,b3,b8,bad62,c,c2,d9,f5,j,n,p0,plusaug41,pluspolar62,r,score62,v]
      ·rcases pluscross67 with pluscross67|pluscross67
       ·linarith only[D,L,Q9,a8,b8,bad62,c,c0,d9,f5,h3,j,n,old62,p,pluscross67,pluspolar62,score62,t,t7,v]
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·linarith only[C,D,L,Q9,U4,b3,bad62,c,c6,d9,f5,j,n,p,plusaug41,plusaug70,pluscross67,pluspolar62,r,s8,score62,v,x1]
        ·linarith only[C,D,L,a7,a8,b3,b8,bad62,c,c0,c6,f5,h3,j,j7,n,p,plusaug41,pluscross67,pluspolar62,r,s8,score62,x1]
        ·linarith only[C,D,L,W,a8,b3,b8,bad62,c,c0,c2,d9,f5,h3,j,n,plusaug41,pluscross67,pluspolar62,r,score62,v]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[A,D,E0,Q9,U4,bad62,c,c0,d9,j,n,p,plusaug23,pluscross67,plusord66,pluspolar62,s8,score62,t,t7,v]
      ·linarith only[A,C,D,E0,U4,b3,bad62,c,c2,c6,d9,h,h3,j,n,p,plusaug23,plusaug70,pluscross67,plusord66,s8,v,x1]
     ·linarith only[C,D,E0,L,a5,a7,a8,b3,b8,bad62,c,c6,d9,e8,j7,m4,n,p,plusaug23,plusord66,pluspolar62,s8,t7,x]
  ·rcases p0 with p0|p0
   ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
    ·linarith only[d4,e8,plusord66]
    ·linarith only[c3,e8,plusord66]
    ·linarith only[C,D,E0,M,R4,a8,b3,b8,bad62,c,c0,c3,d4,d9,e8,n,p,p0,plusaug23,plusord66,t7]
    ·linarith only[C,D,L,M,U4,a8,b3,b8,bad62,c,c2,e5,e8,h3,n,p,p0,plusaug70,plusord66,q,r,score62,v]
    ·linarith only[C,I,U4,a8,b3,b8,bad62,c,c0,c3,c6,d4,d9,e8,h3,n,p,p0,plusaug70,plusord66,q,r,score62,v,x1]
    ·linarith only[A,c3,e8,plusord66]
    ·linarith only[C,E0,L,U4,a5,a8,b3,b8,bad62,c,c0,c6,d4,d9,e8,m4,n,p,p0,plusord66,score62,v,x,x1]
   ·rcases pluscross67 with pluscross67|pluscross67
    ·linarith only[D,E0,L,Q9,U4,V,Xh,a8,b8,bad62,c,c2,d9,e8,m4,n,p0,pluscross67,score62,t7,v]
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases f5 with f5|f5
       ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
        ·linarith only[d4,e8,plusord66]
        ·linarith only[c3,e8,plusord66]
        ·linarith only[C,D,E0,L,M,U4,a8,b3,b8,bad62,c,c2,d9,e8,f5,n,p,p0,plusaug24,pluscross67,plusord66,v]
        ·linarith only[A,C,D,I,L,M,U4,a8,b3,b8,bad62,c,c2,e5,e8,f5,h3,n,p0,plusaug24,pluscross67,plusord66,v]
        ·linarith only[C,D,E0,I,L,M,U4,a8,b3,b8,bad62,c,c2,d9,e8,f5,n,p0,plusaug24,pluscross67,plusord66,r,v]
        ·linarith only[A,c3,e8,plusord66]
        ·linarith only[C,D,E0,L,Q9,U4,a8,b3,b8,bad62,c,c2,c6,d9,e8,n,p,p0,plusaug24,plusord66,q,v,x,x1]
       ·linarith only[C,D,L,M,U4,a8,b3,b8,bad62,c,c2,c6,e8,f5,h3,n,p,p0,plusaug24,pluscross67,pluspolar62,r,v,x1]
      ·linarith only[c3,e8,plusaug24]
     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
      ·linarith only[d4,e8,plusaug41]
      ·rcases J7 with J7|J7
       ·linarith only[A,D,I,J7,L,a8,b8,bad62,c,c2,c6,d9,e8,h3,p,pluscross67,q,r,score62,x1]
       ·linarith only[C,D,J7,a8,b3,b8,c2,n,p,p0,plusaug41,pluspolar62]
      ·linarith only[C,D,E0,L,Q9,U4,a8,b3,b8,bad62,c,c2,d9,e8,n,p0,plusaug41,pluscross67,pluspolar62,r,score62,v]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part21 {k l s a d o z i b R H T w g e m π₀ xr yr uu y g₁ P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ d-2*g₁+P)
 (E0:0≤ -2+k-4*g₁)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases t7 with t7|t7
 ·rcases pluspolar62 with pluspolar62|pluspolar62
  ·linarith only[D,E0,L,U4,Xh,a5,a8,b8,bad62,c,c1,c6,d9,j,n,plusaug23,pluspolar62,q,t,t7,v,x,x1]
  ·rcases pluscross67 with pluscross67|pluscross67
   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
    ·linarith only[D,E0,L,U4,Xh,a8,a9,b8,bad62,c,c0,c6,d9,j,n,plusadv12,pluscross67,pluspolar62,q,t,t7,v,x1]
    ·linarith only[D,E0,L,U4,a5,a8,a9,b8,bad62,c,c1,c6,d9,j,n,plusadv12,plusaug23,q,t,t7,v,x,x1]
    ·linarith only[F,L,M,U4,Xh,a8,a9,b8,bad62,c,c0,d9,j,n,plusadv12,plusaug23,pluscross67,pluspolar62,t,v]
    ·linarith only[E0,F,L,Q9,a0,c0,e5,plusadv12,pluscross67,pluspolar62]
   ·linarith only[D,E0,L,Q9,U4,a8,a9,b8,bad62,c,c0,d9,j,n,p,pluscross67,pluspolar62,score62,t,t7,v]
 ·exact tree67NqCross_part20 L V F c2 j c3 d4 d9 a0 h3 h p I a5 A q x r b8 a8 t c1 c c0 D a7 n b3 d8 C M Xh c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part22 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ d-2*g₁+P)
 (E0:0≤ -2+k-4*g₁)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases C with C|C
 ·exact tree67NqCross_part21 L V F c2 j c3 d4 d9 a0 h3 a9 h p I a5 A q x r b8 a8 t c1 c c0 D a7 n b3 d8 C M Xh c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62
 ·rcases plusaug70 with plusaug70|plusaug70
  ·linarith only[C,D,E,E0,F,G,L,M,R4,U4,a8,b8,bad62,c,c0,c1,e5,h3,j,n,p,plusaug70,score62]
  ·rcases plusaug24 with plusaug24|plusaug24
   ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
    ·linarith only[C,D,E,E0,G,L,M,R4,U4,a7,a8,b3,b8,bad62,c,c6,d9,h3,j,j7,n,p,plusaug24,plusaug70,plusord66,q,v]
    ·linarith only[C,D,E,E0,G,M,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,h3,j,j7,n,p,plusaug24,plusaug70,plusord66,q,v]
    ·linarith only[C,D,E,E0,G,L,R4,a8,b8,bad62,c,c0,c6,d9,j,m4,n,p,plusaug24,plusord66,x1]
    ·linarith only[A,C,D,E,G,I,L,M,U4,a7,a8,b3,b8,bad62,c,c2,c6,e5,h3,j,j7,n,p,plusaug24,plusaug70,plusord66,q,v]
    ·rcases J7 with J7|J7
     ·linarith only[D,I,J7,L,R4,a8,b8,bad62,c,c2,c6,d9,h3,j,p,plusaug24,plusord66,q,r,x1]
     ·linarith only[C,D,E,E0,G,I,J7,L,M,R4,a8,b8,bad62,c,c0,d9,j,n,p,plusaug24,plusaug70,plusord66,q]
    ·linarith only[A,C,D,E,E0,G,M,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,h3,j,j7,n,p,plusaug24,plusaug70,plusord66,q,v]
    ·linarith only[C,D,E,E0,G,L,U4,a5,a7,a8,b3,b8,bad62,c,c0,c6,d9,j7,m4,n,p,plusaug24,plusaug70,plusord66,q,v,x1]
   ·linarith only[C,D,E,E0,G,M,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,h3,j,j7,n,p,plusaug23,plusaug24,plusaug70,q,v]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part23 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ d-2*g₁+P)
 (E0:0≤ -2+k-4*g₁)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases c with c|c|c
 ·linarith only[D,E0,L,Q9,R4,U4,Xh,a7,a8,b3,b8,bad62,c,c0,c2,c6,d9,j7,m4,n,p,q,t,v,x1]
 ·linarith only[A,D,E0,I,L,R4,U4,Xh,a1,a7,a8,b3,b8,bad62,c,c0,c1,c6,d4,d9,j7,m4,n,p,q,t,v]
 ·exact tree67NqCross_part22 L V F c2 j c3 d4 d9 a0 h3 a9 h p I a5 A G q x r b8 a8 t c1 c c0 D a7 n b3 E d8 C M Xh c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part24 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases E0 with E0|E0
 ·rcases c with c|c|c
  ·linarith only[E0,Q9,R4,U4,Xh,a7,b3,bad62,c,c1,c6,d9,h,j7,m4,n,old62,p,q,r,t,v,x1]
  ·linarith only[D,E0,Q9,R4,U4,Xh,a1,a7,b3,bad62,c,c0,c1,c6,d9,h,j7,m4,n,p,q,r,t,v,x1]
  ·rcases t7 with t7|t7
   ·rcases s8 with s8|s8
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[E0,F,Q9,R4,U4,a8,a9,b8,bad62,c,c0,d9,j,n,old62,pluscross67,r,s8,score62,v]
     ·linarith only[D,F,Q9,U4,a8,b8,bad62,c,c0,c1,d9,e5,j,n,p,plusaug23,pluscross67,s8,t,t7,v]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[E0,F,Q9,R4,U4,Xh,a9,bad62,c,c0,c1,d9,h,j,n,old62,pluscross67,s8,v]
     ·linarith only[D,E0,Q9,R4,U4,a9,bad62,c,c0,c1,d9,h,j,n,old62,pluscross67,s8,score62,t7,v]
   ·rcases C with C|C
    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
     ·linarith only[C,D,E0,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,e5,j7,m4,n,plusadv12,q,r,score62,t7,v,x1]
     ·linarith only[C,D,E0,Q9,R4,U4,a7,a8,b3,b8,bad62,c,c6,d9,j7,m4,n,plusadv12,q,r,score62,t7,v,x,x1]
     ·linarith only[C,E0,M,R4,U4,a8,b3,b8,bad62,c,c2,d9,e5,j,m4,n,p,plusadv12,plusaug23,t7,v]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·linarith only[D,M,Q9,U4,V,Xh,bad62,c,d9,e5,j,m4,n,old62,plusadv12,pluscross67,score62,t7,v]
      ·linarith only[C,D,E0,M,Q9,R4,b3,bad62,c,d9,j,n,p,plusadv12,pluscross67,r,score62,t7,v]
    ·linarith only[C,D,E,E0,G,M,R4,U4,a7,a8,b3,b8,bad62,c,c0,c1,c6,d9,e5,j7,m4,n,p,r,score62,t7,x1]
 ·exact tree67NqCross_part23 L V F c2 j c3 d4 d9 a0 h3 a9 h p I a5 A a1 G q x r b8 a8 t c1 c c0 D a7 n b3 E d8 C M Xh c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part25 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases x1 with x1|x1
 ·rcases c with c|c|c
  ·linarith only[L,Q9,U4,V,Xh,a7,a8,b2,b3,b8,bad62,c,c0,c3,d2,d4,d9,j7,n,q,r,score62,v,x,x1]
  ·linarith only[L,Q9,U4,V,Xh,a1,a7,a8,b2,b3,b8,bad62,c,c0,d2,d4,d9,j7,k1,n,q,r,score62,v,x,x1]
  ·rcases pluscross67 with pluscross67|pluscross67
   ·linarith only[D,L,Q9,U4,V,a8,b2,b8,bad62,c,c0,c2,d2,d9,e7,j,n,pluscross67,q,r,score62,v,x1]
   ·rcases J7 with J7|J7
    ·linarith only[D,J7,L,M,Q9,U4,a7,a8,b3,b8,bad62,c,c2,c3,d2,d9,j7,n,p,pluscross67,q,r,score62,v,x1]
    ·rcases f5 with f5|f5
     ·linarith only[D,J7,L,Q9,U4,V,Xh,a7,a8,b3,b8,bad62,c,c2,c3,d2,d9,f5,j7,n,pluscross67,q,score62,v,x1]
     ·rcases p0 with p0|p0
      ·linarith only[D,Q9,U4,a7,a8,b3,b8,bad62,c,c0,c3,d2,d4,d9,h3,j7,n,old62,p0,pluscross67,q,r,score62,v,x1]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases C with C|C
        ·rcases e8 with e8|e8
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[C,D,J7,Q9,W,a7,a8,b3,b8,bad62,c,c2,d9,e8,f5,j7,n,plusaug24,pluscross67,pluspolar62,q,r,v,x1]
          ·linarith only[C,D,L,Q9,a7,a8,b3,b8,bad62,c,c0,d2,d9,e7,e8,h3,j7,n,p0,plusaug24,pluscross67,pluspolar62,r,v,x1]
         ·linarith only[C,D,J7,Q9,W,a8,b3,b8,bad62,c,c2,d2,d9,e8,f5,n,plusaug24,pluscross67,q,r,v,x1]
        ·linarith only[C,E,G,J7,M,Q9,a7,b3,bad62,c,d2,d9,f5,j,j7,n,p,p0,plusaug24,pluscross67,r,v,x1]
       ·linarith only[D,Q9,U4,a7,a8,b3,b8,bad62,c,c2,c3,d2,d9,h3,j7,n,old62,p,p0,plusaug24,pluscross67,r,score62,v,x1]
 ·exact tree67NqCross_part24 L V F c2 j c3 d4 d9 a0 h3 a9 h p I a5 A a1 G q x r b8 a8 t c1 c c0 D a7 n b3 E d8 C M Xh c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part26 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases m4 with m4|m4
 ·exact tree67NqCross_part25 L V F c2 j c3 d4 b2 d9 a0 h3 a9 h p e7 I a5 A k1 a1 G q x r b8 a8 t c1 c c0 D a7 n b3 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62
 ·rcases c with c|c|c
  ·linarith only[A,D,I,Q9,R4,Xh,a0,a7,a8,b2,b3,b8,bad62,c,c2,c3,c6,d3,e5,j7,m4,n,p,t,v,x]
  ·linarith only[A,D,I,Q9,R4,U4,a0,a1,a7,a8,b3,b8,bad62,c,c0,c3,c6,d3,e5,j7,m4,n,p,score62,t,v,x]
  ·rcases C with C|C
   ·linarith only[A,C,D,I,M,Q9,R4,U4,a0,a8,b3,b8,bad62,c,c1,c2,e5,j,m4,n,p,plusaug23,v]
   ·linarith only[A,C,D,E,G,I,Q9,R4,U4,a0,a7,a8,b3,b8,bad62,c,c1,c2,c3,c6,e5,j7,m4,n,p,plusaug23,t,v]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part27 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases j7 with j7|j7
 ·rcases plusaug70 with plusaug70|plusaug70
  ·rcases c with c|c|c
   ·linarith only[D,L,M,R4,U4,V,Xh,bad62,c,c0,c1,d9,e5,j,p,plusaug70,q,t]
   ·linarith only[L,M,R4,U4,Xh,a1,bad62,c,c0,c1,d4,d9,e5,h,j,p,plusaug70,t]
   ·rcases C with C|C
    ·linarith only[C,D,M,R4,U4,a8,b1,b3,b8,bad62,c,c0,d2,d9,e5,h3,j,j7,n,p,plusaug23,plusaug70,q,r,score62]
    ·linarith only[C,D,E,F,G,L,M,R4,U4,a8,b8,bad62,c,c0,c1,d9,e5,h3,j,n,p,plusaug70,score62]
  ·rcases C with C|C
   ·rcases x1 with x1|x1
    ·rcases c with c|c|c
     ·linarith only[C,L,M,Q9,b3,bad62,c,d2,d9,e2,h,j,n,p,q,r,score62,v,x,x1]
     ·linarith only[C,D,M,Q9,U4,V,a1,b3,bad62,c,c0,c1,d2,d9,e2,h,j,n,q,r,score62,v,x,x1]
     ·rcases d8 with d8|d8
      ·linarith only[C,d2,d8,j7]
      ·rcases J7 with J7|J7
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases E0 with E0|E0
         ·linarith only[C,E0,J7,M,R4,U4,a7,b2,b3,bad62,c,c3,d2,d8,d9,n,plusaug24,q,r,v,x,x1]
         ·rcases e8 with e8|e8
          ·linarith only[D,J7,L,M,R4,a7,a8,b8,bad62,c,c2,d8,d9,e8,plusaug24,q,r]
          ·rcases pluscross67 with pluscross67|pluscross67
           ·linarith only[C,E0,L,M,Q9,Xh,a5,b1,b4,bad62,c,d2,d9,e7,e8,j7,n,pluscross67,score62,v]
           ·linarith only[C,D,E0,L,M,a7,a8,b3,b8,bad62,c,c2,d2,d8,d9,e8,j7,n,p,plusaug24,pluscross67,q,r,x1]
        ·linarith only[D,J7,M,R4,a7,a8,b8,bad62,c,c2,c3,d8,d9,plusaug23,plusaug24,q,r]
       ·rcases pluscross67 with pluscross67|pluscross67
        ·linarith only[C,D,J7,Q9,R4,U4,V,Xh,a8,b1,b8,bad62,c,c0,d2,d8,d9,e5,j,j7,n,plusaug70,pluscross67,v,x1]
        ·linarith only[C,D,J7,M,Q9,a7,a8,b3,b8,bad62,c,c0,c2,d2,d8,d9,j7,n,plusaug23,pluscross67,q,r,v,x1]
    ·rcases c with c|c|c
     ·linarith only[A,C,D,I,L,R4,a8,b1,b2,b3,b8,bad62,c,c0,c6,d9,j,j7,n,p,plusaug70,r,score62,x,x1]
     ·linarith only[A,C,D,I,L,R4,a1,a8,b1,b2,b3,b8,bad62,c,c0,c6,d9,j,j7,n,p,plusaug70,r,score62,x,x1]
     ·rcases m4 with m4|m4
      ·rcases E0 with E0|E0
       ·linarith only[C,D,E0,M,R4,U4,a8,b1,b3,b8,bad62,c,c2,c6,d9,e5,j,j7,m4,n,p,plusaug23,r,x1]
       ·rcases J7 with J7|J7
        ·rcases plusaug24 with plusaug24|plusaug24
         ·linarith only[A,D,I,J7,L,R4,a8,b8,bad62,c,c2,c6,d9,h3,j,p,plusaug24,q,r,x1]
         ·linarith only[D,E0,J7,R4,a8,b8,bad62,c,c2,c6,h3,j,p,plusaug23,plusaug24,q,r,x1]
        ·rcases p0 with p0|p0
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[C,D,J7,U4,a8,b1,b3,b8,d2,e5,j,j7,n,p,p0,plusaug70,plusord66]
          ·linarith only[C,D,E0,U4,a8,b1,b3,b8,bad62,c,c2,c6,e5,h3,j,j7,n,p,p0,plusaug23,plusaug70,plusord66,q,v,x1]
          ·linarith only[C,D,E0,J7,M,R4,a8,b1,b3,b8,bad62,c,c0,d2,d9,j,j7,n,p,p0,plusaug23,plusaug70,plusord66,q]
          ·rcases f5 with f5|f5
           ·linarith only[A,C,D,I,L,M,R4,U4,a8,b3,b8,bad62,c,c0,c2,e5,f5,h3,j,n,plusaug23,plusord66,v]
           ·linarith only[C,D,M,a8,b1,b3,b8,bad62,c,c0,c2,d2,f5,h3,j,j7,n,p,p0,plusaug70,q,r,score62,x1]
          ·rcases f5 with f5|f5
           ·linarith only[C,D,I,J7,a8,b1,b3,b8,c2,f5,j,j7,n,p0,plusaug70,plusord66,x1]
           ·linarith only[C,D,M,a8,b1,b3,b8,bad62,c,c0,c2,d2,f5,h3,j,j7,n,p,p0,plusaug70,q,r,score62,x1]
          ·linarith only[A,C,D,E0,U4,a8,b1,b3,b8,bad62,c,c2,c6,e5,h3,j,j7,n,p,p0,plusaug23,plusaug70,plusord66,q,v,x1]
          ·linarith only[C,D,E0,J7,M,U4,a8,b1,b3,b8,bad62,c,d2,d9,j,j7,m4,n,p,plusaug23,plusaug70,plusord66,q,v,x1]
         ·rcases d8 with d8|d8
          ·linarith only[C,d2,d8,j7]
          ·rcases s8 with s8|s8
           ·rcases pluscross67 with pluscross67|pluscross67
            ·linarith only[D,E0,F,M,Q9,U4,a8,b1,b4,b8,bad62,c,d8,d9,j,j7,m4,n,p0,plusaug23,pluscross67,s8,t,v,x1]
            ·linarith only[C,D,E0,M,U4,a8,b1,b3,b8,bad62,c,c2,c6,e5,h3,j,j7,n,p,p0,plusaug23,pluscross67,s8,v,x1]
           ·rcases pluscross67 with pluscross67|pluscross67
            ·linarith only[C,D,E0,L,M,Q9,U4,Xh,a8,b1,b4,b8,bad62,c,c0,d8,d9,j,j7,m4,n,p0,pluscross67,v,x1]
            ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
             ·linarith only[C,D,E0,L,M,U4,b1,b3,bad62,c,c6,e5,h3,j,j7,n,p,p0,plusaug23,plusaug41,pluscross67,s8,v,x1]
             ·linarith only[C,D,J7,a8,b3,b8,c2,d2,d8,j7,n,p,p0,plusaug41]
             ·linarith only[C,D,L,M,R4,U4,a8,b1,b3,b8,bad62,c,c2,c6,e5,h3,j,j7,n,plusaug23,plusaug41,pluscross67,r,x1]
      ·linarith only[A,C,D,I,Q9,R4,U4,a0,a8,b3,b8,bad62,c,c2,c6,e5,j,m4,n,p,plusaug23,plusaug70,v,x1]
   ·rcases p0 with p0|p0
    ·rcases m4 with m4|m4
     ·rcases x1 with x1|x1
      ·rcases c with c|c|c
       ·linarith only[C,E,G,M,V,Xh,a5,bad62,c,d2,d9,e2,h,j,n,p0,q,x,x1]
       ·linarith only[C,E,G,M,V,Xh,a1,a5,bad62,c,d2,d9,e2,h,j,n,p0,q,x,x1]
       ·linarith only[C,E,G,M,Q9,U4,a5,bad62,c,d2,d9,e5,j,n,p0,q,r,score62,x,x1]
      ·rcases c with c|c|c
       ·linarith only[C,E,G,L,Xh,bad62,c,c6,d9,j,m4,n,old62,p,plusaug70,x,x1]
       ·linarith only[C,E,G,L,Xh,a1,bad62,c,c6,d9,j,m4,n,old62,p,plusaug70,x,x1]
       ·rcases E0 with E0|E0
        ·linarith only[C,E,E0,G,R4,bad62,c,c6,d9,j,m4,n,p,plusaug70,q,r,score62,x1]
        ·rcases s8 with s8|s8
         ·linarith only[C,D,E,E0,F,G,M,a8,b8,bad62,c,c6,h3,j,m4,n,p,plusaug23,plusaug70,q,s8,x1]
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[A,C,D,E,E0,G,I,L,M,bad62,c,c6,h3,j,n,p,plusaug24,plusaug70,plusord66,q,s8,x1]
           ·linarith only[F,plusaug24,plusord66]
          ·linarith only[C,D,E,E0,G,M,bad62,c,c2,c6,h3,j,m4,n,p,plusaug23,plusaug70,plusord66,q,s8,x1]
          ·linarith only[C,D,E,E0,G,L,R4,bad62,c,c0,c6,d9,j,m4,n,p,p0,plusaug23,plusord66,s8,x1]
          ·linarith only[A,C,D,E,G,I,L,M,U4,a5,a8,b8,bad62,c,c2,e5,h3,j,n,p,plusaug70,plusord66,q,score62]
          ·rcases J7 with J7|J7
           ·linarith only[D,I,J7,L,M,a8,b8,bad62,c,c0,c6,d9,h3,j,p0,plusaug70,plusord66,q,r,score62,x1]
           ·linarith only[C,D,E,E0,G,I,J7,L,M,bad62,c,c0,d9,j,n,p,p0,plusaug23,plusaug70,plusord66,q,s8]
          ·linarith only[A,C,D,E,E0,G,M,bad62,c,c2,c6,h3,j,m4,n,p,plusaug23,plusaug70,plusord66,q,s8,x1]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[C,E,E0,G,L,a5,bad62,c,c6,d9,j,m4,n,plusaug24,plusaug70,plusord66,q,s8,x,x1]
           ·linarith only[C,D,E,E0,G,M,bad62,c,c2,c6,h3,j,m4,n,p,plusaug23,plusaug24,plusaug70,q,s8,x1]
     ·rcases c with c|c|c
      ·linarith only[A,D,I,M,Q9,R4,U4,a0,bad62,c,c2,e2,e5,j,m4,p,p0,plusaug23,t]
      ·linarith only[A,D,I,M,Q9,R4,U4,a0,a1,bad62,c,c2,e2,e5,j,m4,p,plusaug23,plusaug70,t]
      ·linarith only[A,C,D,E,G,I,M,R4,U4,a0,a8,b8,bad62,c,c2,e5,j,m4,n,p,p0,plusaug23,t,x]
    ·rcases c with c|c|c
     ·rcases J7 with J7|J7
      ·rcases x1 with x1|x1
       ·rcases d8 with d8|d8
        ·linarith only[J7,L,Q9,U4,Xh,a7,b2,bad62,c,c3,d2,d8,d9,e2,h,p0,q,v,x,x1]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·linarith only[J7,L,M,a7,b2,bad62,c,c3,d8,d9,e2,h,plusaug24,q,x]
         ·linarith only[J7,M,R4,U4,a7,b2,bad62,c,c3,d8,d9,e5,p0,plusaug23,plusaug24,q]
       ·linarith only[A,I,J7,L,b2,bad62,c,c6,d9,e2,h,j,p,plusaug23,x,x1]
      ·linarith only[A,C,E,G,I,J7,L,M,R4,U4,b2,bad62,c,d9,e5,j,n,p,p0,plusaug23]
     ·linarith only[A,C,E,G,I,L,M,R4,U4,Xh,a1,b2,bad62,c,d9,e5,j,k1,n,p,p0]
     ·rcases J7 with J7|J7
      ·rcases d8 with d8|d8
       ·linarith only[C,E,G,J7,L,M,Q9,a5,a7,b4,bad62,c,c3,c4,d2,d8,d9,j7,p0,q,score62,v,x]
       ·rcases x1 with x1|x1
        ·linarith only[C,E,G,M,a5,a7,b2,bad62,c,d2,d8,d9,n,p,q,r,score62,x,x1]
        ·linarith only[C,D,E,G,J7,L,M,R4,a7,a8,b8,bad62,c,c2,c6,d8,d9,h3,n,p,p0,plusaug23,r,x1]
      ·linarith only[A,C,D,E,G,I,J7,M,Q9,R4,a8,b2,b8,bad62,c,c2,d9,e5,j,n,p,p0,plusaug23,r]
 ·exact tree67NqCross_part26 L V F c2 j c3 d4 b2 d9 a0 h3 a9 h p e7 I a5 A k1 a1 G q x r d3 b8 a8 t c1 c c0 D a7 n b3 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part28 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases R4 with R4|R4
 ·rcases p0 with p0|p0
  ·rcases pluscross67 with pluscross67|pluscross67
   ·rcases c with c|c|c
    ·linarith only[L,M,R4,U4,V,Xh,a9,bad62,c,c1,d9,h,j,n,p0,pluscross67,v,x]
    ·linarith only[M,R4,U4,V,Xh,a1,a9,bad62,c,c1,d9,e5,h,j,n,p0,pluscross67,v,x]
    ·linarith only[F,R4,U4,Xh,a8,a9,b2,b8,bad62,c,c1,d9,e5,e7,j,n,p0,pluscross67,t,v]
   ·rcases c with c|c|c
    ·linarith only[A,D,I,M,R4,U4,V,Xh,b2,bad62,c,c0,d9,e5,j,p0,pluscross67,t,x]
    ·linarith only[A,D,I,M,R4,U4,V,Xh,a1,bad62,c,c0,c1,d9,e5,j,p0,pluscross67,t,x]
    ·linarith only[A,D,I,M,R4,U4,Xh,a8,b8,bad62,c,c0,c1,d9,e5,e7,j,p0,pluscross67,t]
  ·rcases C with C|C
   ·rcases m4 with m4|m4
    ·rcases pluscross67 with pluscross67|pluscross67
     ·rcases c with c|c|c
      ·linarith only[L,R4,U4,Xh,a9,b2,bad62,c,c1,d9,e5,j,n,p0,pluscross67,t,v,x]
      ·linarith only[L,R4,U4,Xh,a1,a9,b2,bad62,c,c1,d9,e5,j,n,p0,pluscross67,t,v,x]
      ·linarith only[F,L,R4,U4,V,Xh,a8,a9,b2,b8,bad62,c,d9,e5,e7,j,n,p0,pluscross67,v]
     ·linarith only[R4,d9,e7,m4,pluscross67]
    ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
     ·linarith only[A,F,I,a0,m4,plusaug41]
     ·linarith only[R4,plusaug41,x]
     ·rcases c with c|c|c
      ·linarith only[A,C,I,M,R4,U4,Xh,a0,b2,b3,bad62,c,e5,j,m4,n,p0,plusaug41,r,v,x]
      ·linarith only[A,C,D,I,M,R4,U4,Xh,a0,a1,a8,b2,b3,b8,bad62,c,c2,e5,j,m4,n,p0,plusaug41,v,x]
      ·rcases pluscross67 with pluscross67|pluscross67
       ·linarith only[A,D,I,R4,U4,V,Xh,a0,a8,a9,b2,b8,bad62,c,c2,e5,j,m4,n,p0,pluscross67,v]
       ·linarith only[A,C,D,I,M,U4,a0,a8,b2,b3,b8,bad62,c,c2,e5,j,m4,n,p0,plusaug23,plusaug41,pluscross67,v]
   ·rcases c with c|c|c
    ·linarith only[A,C,E,G,I,L,M,R4,U4,b2,bad62,c,d9,e5,j,n,p,p0,plusaug23,x]
    ·linarith only[A,C,E,G,I,L,M,R4,U4,a1,b2,bad62,c,d9,e5,j,n,p,p0,plusaug23,x]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[C,D,E,F,G,L,R4,U4,Xh,a8,a9,b2,b8,bad62,c,d9,e5,e7,j,n,p0,pluscross67,v,x]
     ·linarith only[A,C,D,E,G,I,M,R4,U4,a8,b2,b8,bad62,c,c2,d9,e5,e7,j,n,p0,plusaug23,pluscross67,x]
 ·exact tree67NqCross_part27 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part29 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases U4 with U4|U4
 ·exact tree67NqCross_part19 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 pluscross67 plusord66 pluspolar62 bad62
 ·exact tree67NqCross_part28 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part30 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases D with D|D
 ·rcases U4 with U4|U4
  ·rcases x1 with x1|x1
   ·rcases c with c|c|c
    ·linarith only[D,L,M,Q9,V,Xh,bad62,c,d2,d9,e2,h,j,n,q,v,x,x1]
    ·linarith only[D,M,Q9,V,Xh,a1,bad62,c,d2,d9,e2,h,j,n,old62,q,v,x,x1]
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·linarith only[D,F,Q9,U4,W,Xh,a5,a8,b8,bad62,c,d2,d9,e7,j,n,old62,pluspolar62,q,r,v,x,x1]
     ·linarith only[D,F,Q9,U4,V,Xh,a5,a8,b8,bad62,c,d2,d9,e7,j,n,old62,pluspolar62,q,r,v,x,x1]
   ·rcases plusaug70 with plusaug70|plusaug70
    ·rcases c with c|c|c
     ·linarith only[D,M,Xh,a9,bad62,c,c1,c6,h,h3,j,old62,plusaug70,q,t,x,x1]
     ·linarith only[D,M,V,Xh,a1,a9,bad62,c,c1,c6,h3,j,old62,plusaug70,q,t,x,x1]
     ·rcases R4 with R4|R4
      ·rcases f5 with f5|f5
       ·linarith only[D,F,M,R4,V,Xh,a8,a9,b8,bad62,c,c6,d9,e7,f5,j,plusaug70,q,t,x1]
       ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
        ·linarith only[plusaug23,plusboost63]
        ·rcases p0 with p0|p0
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[L,M,R4,Xh,a8,b8,bad62,c,c2,f5,h3,j,old62,p,p0,plusadv12,q,r,t]
          ·linarith only[F,R4,a8,b8,bad62,c,c1,c6,d9,f5,h3,j,p,p0,plusadv12,plusboost63,q,r,t,x1]
          ·linarith only[D,M,R4,V,W,Xh,a8,a9,b8,bad62,c,c2,d9,e7,h3,j,n,plusadv12,q,t,v]
          ·linarith only[D,F,Q9,R4,V,Xh,a9,bad62,c,c1,d9,e7,h,j,n,p0,plusadv12,q,r,v]
         ·linarith only[D,F,L,U4,V,W,Xh,a8,a9,b2,b8,bad62,c,d9,e7,j,n,p0,q,r,v]
        ·linarith only[F,R4,a8,b8,bad62,c,c1,c6,d9,f5,h3,j,p,plusaug70,plusboost63,q,r,score62,t,x1]
        ·linarith only[D,F,M,Q9,R4,U4,W,Xh,a8,a9,b8,bad62,c,d9,e7,j,n,plusboost63,q,t,v]
      ·rcases f5 with f5|f5
       ·linarith only[D,F,M,R4,Xh,a8,a9,b8,bad62,c,c0,c1,c6,f5,h3,j,old62,plusaug70,score62,t,x1]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·linarith only[D,F,Q9,U4,a8,b8,bad62,c,c1,c6,d9,f5,h3,j,old62,p,plusaug70,pluspolar62,q,score62,t,x1]
        ·rcases s8 with s8|s8
         ·linarith only[D,F,Q9,R4,a8,a9,b8,bad62,c,c0,d9,h3,j,n,old62,pluspolar62,q,s8,score62,t,v]
         ·rcases C with C|C
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[D,L,M,U4,W,a8,b8,bad62,c,c6,f5,h3,j,n,old62,p,plusadv12,plusaug41,q,score62,t,v,x1]
            ·linarith only[F,Q9,U4,a8,b8,bad62,c,c1,c6,f5,h3,j,old62,p,plusadv12,plusaug70,q,s8,score62,t,x1]
            ·linarith only[D,L,M,R4,U4,W,a9,bad62,c,h3,j,p,plusadv12,plusaug41,pluspolar62,q,s8,score62,t]
            ·linarith only[D,F,M,Q9,R4,U4,W,Xh,a9,bad62,c,c0,h,j,old62,plusadv12,pluspolar62,q,score62]
           ·linarith only[D,F,M,Q9,U4,W,bad62,c,c0,f5,h3,j,n,old62,p,plusaug41,pluspolar62,q,s8,score62,v]
           ·linarith only[C,D,F,M,R4,U4,V,W,Xh,b3,bad62,c,c0,d9,h,j,n,plusaug41,pluspolar62,q,s8]
          ·linarith only[C,D,E,G,M,U4,W,a9,bad62,c,c1,d9,f5,h,h3,j,n,p,q,r,s8,score62]
    ·rcases c with c|c|c
     ·linarith only[D,L,Xh,a9,bad62,c,c6,d9,j,old62,p,q,t,x,x1]
     ·linarith only[D,L,Xh,a1,a9,bad62,c,c6,d9,j,old62,p,plusaug70,q,t,x,x1]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·linarith only[D,F,Q9,U4,W,a8,b8,bad62,c,c6,d9,j,n,p,plusaug70,pluspolar62,q,r,score62,t,v,x,x1]
      ·linarith only[D,F,L,Q9,U4,Xh,a8,a9,b2,b8,bad62,c,c6,d9,j,plusaug70,pluspolar62,q,r,t,x,x1]
  ·rcases c with c|c|c
   ·linarith only[D,L,Q9,U4,Xh,a5,bad62,c,c1,d9,e2,h,j,n,old62,p,q,v,x]
   ·linarith only[D,L,Q9,U4,V,Xh,a1,a5,a9,bad62,c,c1,d9,h,j,n,old62,q,v,x]
   ·rcases s8 with s8|s8
    ·linarith only[D,F,Q9,U4,Xh,a8,a9,b2,b8,bad62,c,c0,d9,e7,j,n,old62,q,s8,score62,v]
    ·rcases j7 with j7|j7
     ·linarith only[D,F,M,Q9,U4,V,Xh,a5,b1,b4,bad62,c,c0,c1,d2,d9,h,j,j7,n,q,score62,v,x]
     ·rcases R4 with R4|R4
      ·linarith only[D,L,R4,U4,V,Xh,a9,b2,bad62,c,c1,d9,e5,e7,j,n,q,s8,v]
      ·rcases E0 with E0|E0
       ·linarith only[D,E0,F,Q9,R4,U4,Xh,a9,bad62,c,c0,c1,d9,h,j,n,old62,q,s8,v]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·linarith only[D,E0,F,L,Q9,U4,Xh,a5,a7,b3,bad62,c,c0,c6,d9,j,j7,n,pluspolar62,q,s8,t,v,x]
        ·linarith only[D,E0,F,L,M,Q9,U4,Xh,a9,bad62,c,c0,d9,j,n,pluspolar62,q,s8,t,v]
 ·exact tree67NqCross_part29 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part31 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases c0 with c0|c0
 ·exact tree67NqCross_part14 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·exact tree67NqCross_part30 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part32 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases a8 with a8|a8
 ·exact tree67NqCross_part10 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·exact tree67NqCross_part31 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part33 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases a8 with a8|a8
 ·rcases R4 with R4|R4
  ·linarith only[A,E,G,I,L,R4,U,V,Xh,a8,b8,bad62,c,d9,h,j,n,p,r,v,x]
  ·rcases t7 with t7|t7
   ·linarith only[A,E,I,L,R4,a8,a9,b8,bad62,c,d9,j,m4,m7,n,q,r,score62,t,t7,v]
   ·rcases U4 with U4|U4
    ·rcases E0 with E0|E0
     ·rcases C with C|C
      ·rcases s8 with s8|s8
       ·linarith only[C,E,a5,a7,a8,b3,b8,bad62,c,c3,d8,e2,h3,m4,m7,n,plusaug23,q,s8,score62,t7,v,x]
       ·linarith only[C,E,E0,G,R4,U,a7,b3,bad62,c,d8,d9,h,m4,m7,n,p,q,r,s8,score62,v]
      ·linarith only[C,E,E0,G,R4,a7,a8,b3,b8,bad62,c,c0,c3,c6,d9,h,h3,j7,m4,n,p,q,r,score62,t7]
     ·linarith only[A,E,E0,G,I,U,U4,W,a7,a8,b8,bad62,c,d8,h,h3,j,m4,m7,n,old62,q,score62,v,x]
    ·rcases x1 with x1|x1
     ·rcases C with C|C
      ·rcases E0 with E0|E0
       ·rcases s8 with s8|s8
        ·linarith only[C,E,U4,a5,a7,a8,b3,b8,bad62,c,c3,d8,d9,e2,e5,m4,m7,n,plusaug23,q,s8,t7,v,x]
        ·linarith only[C,E,E0,G,R4,U,a7,b3,bad62,c,d8,d9,h,m4,m7,n,p,q,r,s8,score62,v]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases D with D|D
         ·linarith only[D,a5,t7]
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[A,C,D,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,d8,h3,m7,n,p,plusaug24,plusord66,q,v]
           ·linarith only[C,D,E,E0,G,U,a5,a8,b3,b8,bad62,c,c2,h3,j,m4,m7,n,p,plusaug24,plusord66,q,v,x]
           ·linarith only[C,D,E,E0,L,a5,a7,a8,b3,b8,bad62,c,c2,d8,d9,m7,n,p,plusaug24,plusord66,q,v,x]
           ·linarith only[A,C,D,E,G,I,L,U,U4,a5,a7,a8,b3,b8,bad62,c,c2,d8,e5,h3,n,plusaug24,plusord66,pluspolar62,q,v,x]
           ·linarith only[C,D,E,E0,G,I,L,U,a5,a7,a8,b3,b8,bad62,c,c2,d8,d9,h,n,plusaug24,plusord66,pluspolar62,q,v,x]
           ·linarith only[A,C,D,E,E0,G,U,a5,a8,b3,b8,bad62,c,c2,h3,j,m4,m7,n,p,plusaug24,plusord66,q,v,x]
           ·linarith only[A,C,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,d8,d9,m7,n,p,plusaug24,plusord66,q,v,x]
          ·linarith only[C,E,E0,G,L,U,a5,a7,a8,b3,b8,bad62,c,c0,c3,d2,d9,h3,j7,n,plusaug24,pluspolar62,q,v,x,x1]
        ·linarith only[C,E,E0,G,U,a5,a8,b3,b8,bad62,c,d9,h,h3,j,m4,m7,n,plusaug23,plusaug24,q,v,x]
      ·linarith only[C,E,G,L,U,U4,a5,a7,a8,b8,bad62,c,d2,d8,d9,e5,h,m4,m7,n,q,r,score62,v,x,x1]
     ·rcases C with C|C
      ·rcases D with D|D
       ·linarith only[D,a5,t7]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·rcases E0 with E0|E0
         ·linarith only[C,D,E0,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,e5,h,m4,n,p,q,score62,t7,x1]
         ·rcases e8 with e8|e8
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·rcases plusaug24 with plusaug24|plusaug24
            ·linarith only[A,C,D,E,E0,I,L,a5,a8,b3,b8,bad62,c,c6,h3,j,m7,n,p,plusaug24,plusord66,q,v,x1]
            ·linarith only[F,plusaug24,plusord66]
           ·linarith only[C,D,E,E0,G,U,a5,a8,b3,b8,bad62,c,c2,h3,j,m4,m7,n,p,plusaug23,plusord66,q,v,x]
           ·linarith only[C,D,E0,L,R4,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,m4,n,p,plusaug23,plusord66,t7,x,x1]
           ·linarith only[A,C,D,E,G,I,L,U,U4,a5,a7,a8,b3,b8,bad62,c,c2,d8,e5,h3,n,plusord66,pluspolar62,q,score62,v,x]
           ·linarith only[C,D,I,L,a5,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,e8,n,plusaug23,plusord66,pluspolar62,q,t7,x,x1]
           ·linarith only[A,C,D,E,E0,G,U,a5,a8,b3,b8,bad62,c,c2,h3,j,m4,m7,n,p,plusaug23,plusord66,q,v,x]
           ·rcases plusaug24 with plusaug24|plusaug24
            ·linarith only[A,C,E,E0,I,L,a5,a8,b3,b8,bad62,c,c6,d9,j,m7,n,p,plusaug24,plusord66,q,v,x,x1]
            ·linarith only[C,D,E,E0,G,U,a5,a8,b3,b8,bad62,c,c2,h3,j,m4,m7,n,p,plusaug23,plusaug24,q,v,x]
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[d4,e8,plusord66]
           ·linarith only[c3,e8,plusord66]
           ·linarith only[C,D,E0,L,a8,b3,b8,bad62,c,c2,c6,d9,e8,m4,n,p,plusaug23,plusord66,t7,x,x1]
           ·linarith only[A,C,D,E,G,I,L,U,U4,a5,a8,b3,b8,bad62,c,c2,e5,e8,h3,n,plusord66,pluspolar62,q,score62,v,x]
           ·linarith only[C,D,E0,I,L,a5,a8,b3,b8,bad62,c,c2,c6,d9,e8,h,n,plusord66,pluspolar62,q,score62,x,x1]
           ·linarith only[A,c3,e8,plusord66]
           ·linarith only[A,C,E,E0,I,L,a5,a8,b3,b8,bad62,c,c6,d9,e8,m4,m7,n,p,plusord66,score62,v,x,x1]
        ·linarith only[C,E,L,U4,a5,a7,a8,b3,b8,bad62,c,c0,c6,d9,e5,j7,m4,m7,n,p,plusaug23,pluspolar62,q,t7,v,x1]
      ·rcases D with D|D
       ·linarith only[D,a5,t7]
       ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
        ·linarith only[A,C,D,E,G,I,L,U4,a5,a7,a8,b3,b8,bad62,c,c0,c6,d4,d9,e5,h3,j7,n,p,plusord66,q,score62,t7]
        ·linarith only[C,D,E,G,U4,a5,a7,a8,b3,b8,bad62,c,c0,c2,c6,d9,e5,j7,m4,m7,n,p,plusaug23,plusord66,t7,v,x,x1]
        ·linarith only[C,D,E,G,L,R4,a7,a8,b8,bad62,c,c0,c2,c6,d8,d9,h,m4,n,p,plusord66,score62,t7,x,x1]
        ·linarith only[A,C,D,E,G,I,L,U,U4,a5,a8,b8,bad62,c,c0,c2,e5,h,h3,j,m7,n,plusord66,q,score62,v]
        ·linarith only[C,D,E,G,I,L,a7,a8,b3,b8,bad62,c,c0,c2,c6,d8,d9,h,j7,n,p,plusaug23,plusord66,q,t7,x1]
        ·linarith only[A,C,D,E,G,U4,a5,a7,a8,b3,b8,bad62,c,c0,c2,c6,d9,e5,j7,m4,m7,n,p,plusaug23,plusord66,t7,v,x,x1]
        ·linarith only[C,E,G,L,U4,a5,a7,a8,b3,b8,bad62,c,c0,c6,d9,e5,j7,m4,m7,n,p,plusaug23,plusord66,t7,v,x,x1]
 ·rcases R4 with R4|R4
  ·rcases pluscross67 with pluscross67|pluscross67
   ·linarith only[E,F,L,R4,V,Xh,a8,a9,b8,bad62,c,d9,e7,j,m4,m7,n,pluscross67,r,v,x]
   ·linarith only[R4,d9,e7,m4,pluscross67]
  ·rcases t7 with t7|t7
   ·linarith only[E,F,R4,V,a8,a9,b8,bad62,c,d9,j,m4,m7,n,old62,p,q,r,score62,t7,v]
   ·rcases E0 with E0|E0
    ·rcases D with D|D
     ·linarith only[D,a5,t7]
     ·rcases J7 with J7|J7
      ·linarith only[E,E0,G,J7,R4,U,a7,bad62,c,d8,d9,m4,m7,n,p,r,score62,v,x]
      ·rcases U4 with U4|U4
       ·rcases e8 with e8|e8
        ·rcases C with C|C
         ·rcases s8 with s8|s8
          ·rcases f5 with f5|f5
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[F,a8,b8,plusaug42,s8]
             ·linarith only[C,D,E,F,G,R4,U,a8,b3,b8,bad62,c,d9,h3,j,m4,n,p,plusaug23,plusaug42,pluspolar62,r,s8,v]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[C,D,E,a7,a8,b3,b8,bad62,c,c2,d8,e8,f5,h3,m4,m7,n,plusadv12,plusaug23,plusaug42,q,s8,t7,v]
              ·linarith only[C,E,E0,F,a5,a7,a8,b3,b8,bad62,c,d8,d9,e8,m4,m7,n,p,plusadv12,plusaug23,t7,v,x]
              ·linarith only[C,E,E0,G,R4,U,a8,b3,b8,bad62,c,c2,d9,h3,j,m4,m7,n,p,plusadv12,plusaug23,s8,v,x]
              ·linarith only[F,Q9,R4,U4,f5,h,m4,plusadv12,plusaug42]
            ·linarith only[C,E,F,G,R4,U,a7,a8,b3,b8,bad62,c,c0,c6,d9,e8,h3,j7,m4,n,p,plusaug23,pluspolar62,r,s8,t7,v]
           ·linarith only[E,E0,G,R4,U,bad62,c,d9,f5,j,n,old62,p,plusaug20,q,r,score62,v]
          ·linarith only[C,E,E0,G,R4,U,a7,b3,bad62,c,d8,d9,e8,h,m4,n,p,plusaug23,s8,t7,v]
         ·linarith only[C,E,E0,G,R4,U,a7,b3,bad62,c,c0,c6,d8,d9,e8,h3,j7,m4,n,p,plusaug23,r,t7,v]
        ·linarith only[E,E0,G,J7,R4,U,V,bad62,c,c3,d9,e8,k1,m4,n,p,score62,v]
       ·rcases C with C|C
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases s8 with s8|s8
          ·linarith only[C,D,E,G,R4,U,U4,a8,b2,b3,b8,bad62,c,c2,d9,e5,j,n,old62,p,plusaug24,q,s8,t7,v]
          ·linarith only[C,E,E0,G,J7,R4,U,a7,b3,bad62,c,d8,d9,h,m4,m7,n,p,plusaug24,s8,t7,v]
         ·linarith only[C,D,E,G,R4,U,U4,a8,b2,b3,b8,bad62,c,c2,d9,e5,j,n,p,plusaug23,plusaug24,q,score62,t7,v]
        ·linarith only[C,E,E0,G,J7,R4,U,U4,a7,bad62,c,c0,d8,d9,e5,m4,n,p,r,score62,t7,v]
    ·rcases e8 with e8|e8
     ·rcases D with D|D
      ·linarith only[D,a5,t7]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases p0 with p0|p0
        ·rcases s8 with s8|s8
         ·linarith only[D,E,E0,F,G,U,a8,b8,bad62,c,c0,h3,j,m4,n,old62,p,p0,plusaug23,pluspolar62,q,s8,t,v]
         ·rcases C with C|C
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[A,C,D,E0,I,L,R4,a7,b3,bad62,c,c6,e8,h3,j7,n,p,p0,plusord66,pluspolar62,q,s8,score62,t7]
           ·linarith only[C,D,E,E0,G,U,a7,b3,bad62,c,c2,d8,h,h3,m4,n,p,plusaug23,plusord66,pluspolar62,q,s8,v]
           ·linarith only[c0,d9,m4,p,p0,plusord66,t7]
           ·linarith only[A,E,G,I,U,V,a5,a7,b3,bad62,c,c0,c6,h3,j,j7,m4,n,p0,plusord66,pluspolar62,q,s8,score62,v,x]
           ·linarith only[C,E,E0,I,L,a5,a7,b3,bad62,c,c0,c6,e8,h3,j7,m7,n,p,p0,plusord66,pluspolar62,q,s8,score62,v]
           ·linarith only[A,C,D,E,E0,G,U,a7,b3,bad62,c,c2,d8,h,h3,m4,n,p,plusaug23,plusord66,pluspolar62,q,s8,v]
           ·linarith only[C,E0,L,a5,a7,b3,bad62,c,c6,d9,e8,j7,m4,n,p,p0,plusord66,s8,score62,t7,x]
          ·linarith only[A,C,E,E0,G,I,L,a5,a7,b3,bad62,c,c0,c6,d9,e8,j7,n,p0,pluspolar62,q,s8,score62,x]
        ·rcases C with C|C
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·rcases s8 with s8|s8
           ·linarith only[F,a8,b8,plusord66,s8]
           ·rcases f5 with f5|f5
            ·rcases plusaug24 with plusaug24|plusaug24
             ·linarith only[A,C,D,E,E0,G,I,L,U,b3,bad62,c,f5,h3,j,n,plusaug24,plusord66,pluspolar62,q,s8,v]
             ·linarith only[F,plusaug24,plusord66]
            ·linarith only[C,D,E,G,L,R4,U,b3,bad62,c,d9,f5,h3,j,n,p,plusord66,pluspolar62,q,r,s8,score62,v]
          ·linarith only[C,D,E,E0,G,R4,U,a8,b3,b8,bad62,c,c2,h3,j,m4,n,old62,p,plusord66,pluspolar62,q,score62,v]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[C,D,E,E0,G,L,R4,U,a8,b3,b8,bad62,c,c2,d9,j,n,p,plusaug24,plusord66,pluspolar62,q,t7,v]
           ·linarith only[C,D,E,E0,G,R4,U,a8,b3,b8,bad62,c,c2,d9,j,m7,n,p,plusaug23,plusaug24,plusord66,pluspolar62,q,v]
          ·rcases U4 with U4|U4
           ·linarith only[D,E,G,R4,U,U4,W,a7,a8,b8,bad62,c,c2,d8,h3,j,m4,n,old62,plusord66,pluspolar62,q,r,score62,v]
           ·linarith only[A,C,D,E,G,I,L,R4,U,U4,a8,b3,b8,bad62,c,c2,e5,h3,j,n,p,plusord66,pluspolar62,q,score62,v]
          ·rcases f5 with f5|f5
           ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
            ·linarith only[C,D,E,E0,G,I,L,R4,U,a7,a8,b3,b8,bad62,c,d8,d9,e8,f5,h3,m7,n,plusaug42,plusord66,score62,v]
            ·linarith only[C,D,E,E0,G,I,L,R4,U,a8,b3,b8,bad62,c,c2,d9,f5,j,n,plusaug42,plusord66,pluspolar62,r,score62,v]
            ·rcases plusaug24 with plusaug24|plusaug24
             ·linarith only[C,D,E,E0,G,I,L,R4,U,a8,b3,b8,bad62,c,c2,d9,f5,j,m7,n,plusaug24,plusaug42,plusord66,q,v]
             ·linarith only[C,D,E,E0,G,I,U,a8,b3,b8,bad62,c,c2,f5,h3,j,n,plusaug23,plusaug24,plusord66,pluspolar62,q,v]
           ·linarith only[C,D,E,G,L,R4,U,a8,b3,b8,bad62,c,c2,d9,f5,h3,j,n,p,pluspolar62,q,r,score62,v]
          ·linarith only[A,C,D,E,E0,G,R4,U,a8,b3,b8,bad62,c,c2,h3,j,m4,n,old62,p,plusord66,pluspolar62,q,score62,v]
          ·rcases s8 with s8|s8
           ·linarith only[C,D,E,E0,F,G,U,a5,a8,b3,b8,bad62,c,h3,j,m4,m7,n,p,plusaug23,plusord66,q,s8,v]
           ·rcases plusaug24 with plusaug24|plusaug24
            ·linarith only[C,E,E0,G,L,U,a5,b3,bad62,c,d9,j,m4,m7,n,p,plusaug24,plusord66,s8,v,x]
            ·linarith only[C,D,E,E0,a7,b3,bad62,c,c2,d8,h3,m4,m7,n,p,plusaug23,plusaug24,plusord66,q,s8,v]
         ·linarith only[A,C,D,E,G,I,L,R4,a7,a8,b8,bad62,c,d8,d9,e8,m4,m7,n,p,p0,plusaug23,pluspolar62,v]
       ·rcases s8 with s8|s8
        ·linarith only[E,E0,F,G,R4,U,a8,b8,bad62,c,c0,h3,j,m4,n,p,plusaug23,pluspolar62,q,s8,score62,t,v]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases C with C|C
          ·linarith only[A,C,E,E0,G,I,L,R4,U,b3,bad62,c,c0,h3,j,n,old62,p,plusaug24,pluspolar62,q,s8,t7,v]
          ·linarith only[A,C,E,E0,G,I,L,R4,U,a7,b3,bad62,c,c0,c6,h3,j,j7,n,p,plusaug24,pluspolar62,q,s8,t7,v]
         ·linarith only[E,E0,G,R4,U,Xh,bad62,c,c0,h3,j,m4,n,p,plusaug23,plusaug24,pluspolar62,q,s8,t,v]
     ·rcases D with D|D
      ·linarith only[D,a5,t7]
      ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
       ·linarith only[d4,e8,plusord66]
       ·linarith only[c3,e8,plusord66]
       ·linarith only[D,E,E0,G,L,R4,U,Xh,a8,b8,bad62,c,c2,d9,e8,n,p,plusord66,q,score62,t,v]
       ·linarith only[A,D,E,G,I,R4,U,V,a8,b8,bad62,c,c2,e8,h3,m4,n,p,plusord66,q,r,score62,v]
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·linarith only[d4,e8,plusaug42]
        ·linarith only[D,E,G,I,L,R4,U,V,a8,b8,bad62,c,c2,d9,e8,h3,n,p,plusaug42,plusord66,r,score62,v]
        ·rcases f5 with f5|f5
         ·linarith only[D,E,E0,G,I,L,R4,U,Xh,a8,b8,bad62,c,c2,d9,e8,f5,n,plusaug42,plusord66,q,t,v]
         ·linarith only[D,E,G,L,R4,U,V,a8,b8,bad62,c,c2,d9,e8,f5,h3,n,p,q,r,score62,v]
       ·linarith only[A,c3,e8,plusord66]
       ·linarith only[E,E0,G,L,U,Xh,a5,a8,b8,bad62,c,d4,d9,e8,m4,n,p,plusord66,t,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part34 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases m4 with m4|m4
 ·exact tree67NqCross_part33 L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A k1 G q x r b8 a8 t c c0 D a7 n b3 E d8 C Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug42 pluscross67 plusord66 pluspolar62 bad62
 ·rcases a8 with a8|a8
  ·rcases D with D|D
   ·linarith only[A,D,E,I,Q9,a0,a5,a7,a8,a9,b8,bad62,c,d8,e2,e5,m4,m7,n,old62,p,score62,v,x]
   ·linarith only[A,D,E,G,I,Q9,U,Xh,a8,b2,b8,bad62,c,c2,d9,e5,h,j,m4,n,p,t,v,x]
  ·rcases D with D|D
   ·linarith only[A,D,E,F,I,Q9,a0,a5,a7,a8,a9,b8,bad62,c,d8,e2,e5,m4,m7,n,old62,p,score62,v,x]
   ·rcases pluscross67 with pluscross67|pluscross67
    ·linarith only[A,D,E,I,Q9,Xh,a8,a9,b2,b8,bad62,c,c2,d9,e5,j,m4,m7,n,pluscross67,r,t,v,x]
    ·linarith only[A,D,E,G,I,Q9,U,Xh,a0,a8,b2,b8,bad62,c,c2,e5,j,m4,n,plusaug23,pluscross67,t,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part35 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases j7 with j7|j7
 ·rcases C with C|C
  ·linarith only[C,d2,d8,j7]
  ·rcases x1 with x1|x1
   ·linarith only[C,E,G,L,U,a5,a7,b4,bad62,c,c3,d2,d8,d9,e2,h,j7,n,q,r,score62,v,x,x1]
   ·rcases pluscross67 with pluscross67|pluscross67
    ·linarith only[A,E,I,V,Xh,b1,b2,b4,bad62,c,c0,c1,d8,d9,h,j,j7,k1,m7,n,pluscross67,t,v,x,x1]
    ·linarith only[A,C,E,G,I,L,U,Xh,b1,b4,bad62,c,c0,d8,d9,h,h3,j,j7,m7,n,p,pluscross67,t,v,x1]
 ·exact tree67NqCross_part34 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 G q x r b8 a8 t c c0 D a7 n b3 E d8 C Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug42 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part36 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases U4 with U4|U4
 ·rcases pluscross67 with pluscross67|pluscross67
  ·rcases s8 with s8|s8
   ·rcases t7 with t7|t7
    ·rcases a8 with a8|a8
     ·linarith only[A,E,I,Q9,U4,a8,a9,b8,bad62,c,d9,e2,j,m7,n,pluscross67,r,s8,score62,t,t7,v,x]
     ·linarith only[A,E,F,I,Q9,U4,V,Xh,a8,a9,b8,bad62,c,d9,j,m7,n,pluscross67,r,s8,t,t7,v,x]
    ·linarith only[A,E,G,I,Q9,U,U4,W,a7,bad62,c,c0,c3,d8,e7,h3,n,old62,plusaug20,pluscross67,r,score62,t7,v]
   ·linarith only[A,E,I,U4,V,W,Xh,a9,bad62,c,d9,h,h3,j,m7,n,old62,pluscross67,s8,score62,v,x]
  ·rcases x1 with x1|x1
   ·linarith only[E,G,Q9,U,U4,V,W,a7,bad62,c,c0,c3,d2,d8,d9,m7,n,pluscross67,q,r,score62,v,x,x1]
   ·rcases j7 with j7|j7
    ·rcases C with C|C
     ·linarith only[A,C,I,M,Q9,U4,W,b1,b4,bad62,c,c0,d2,d8,d9,j,j7,n,p,pluscross67,r,score62,x1]
     ·linarith only[A,C,E,G,I,L,U,b1,b4,bad62,c,c0,c6,d9,h,h3,j,j7,n,old62,p,pluscross67,score62,t,v,x1]
    ·rcases e8 with e8|e8
     ·rcases a8 with a8|a8
      ·rcases m4 with m4|m4
       ·rcases plusaug70 with plusaug70|plusaug70
        ·linarith only[E,U4,W,a8,a9,b8,bad62,c,c0,c1,h,h3,j,m4,m7,n,old62,p,plusaug70,pluscross67,q,score62,v]
        ·linarith only[E,G,U,U4,V,W,Xh,a7,a8,b3,b8,bad62,c,c6,d8,d9,e8,h,h3,j7,m4,m7,n,plusaug70,pluscross67,v,x]
       ·linarith only[A,E,G,I,Q9,U,U4,Xh,a8,b8,bad62,c,e5,h,j,m4,n,old62,plusaug20,plusaug23,pluscross67,v,x]
      ·rcases t7 with t7|t7
       ·linarith only[A,E,F,I,Q9,U4,V,W,Xh,a8,a9,b8,bad62,c,d9,j,m7,n,pluscross67,r,t,t7,v,x]
       ·rcases C with C|C
        ·rcases m4 with m4|m4
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·rcases s8 with s8|s8
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[C,E,F,G,U,a7,a8,b3,b8,bad62,c,c0,d8,d9,e8,h3,m4,n,p,plusboost63,pluscross67,pluspolar62,r,s8,t7,v]
            ·linarith only[C,E,F,G,U,a7,a8,b3,b8,bad62,c,c0,c6,d9,e8,h3,j7,m4,n,p,plusboost63,pluscross67,pluspolar62,r,s8,t7,v]
           ·linarith only[C,E,G,U,U4,W,a7,b3,bad62,c,c6,d8,h,h3,j,j7,m4,n,plusboost63,pluscross67,r,s8,score62,t7,v,x]
          ·linarith only[C,F,U4,W,a7,a8,b3,b8,bad62,c,c0,c6,d8,d9,e8,h3,j7,m4,n,old62,p,plusboost63,score62,t7,x]
          ·linarith only[C,E,F,G,U,U4,W,a7,a8,b3,b8,bad62,c,c0,d8,h3,m4,n,plusaug20,plusaug23,plusboost63,pluscross67,t7,v,x]
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[A,C,E,F,G,I,Q9,U,U4,a7,a8,b3,b8,bad62,c,c0,c3,d8,d9,m4,n,plusaug20,plusaug23,pluscross67,pluspolar62,r,v,x]
          ·linarith only[A,C,E,F,G,I,Q9,U,U4,a8,b3,b8,bad62,c,c0,d9,j,m4,n,plusaug20,plusaug23,pluscross67,pluspolar62,r,t7,v,x]
        ·rcases m4 with m4|m4
         ·linarith only[C,E,G,U,U4,W,a7,b3,bad62,c,c0,c6,h3,j,j7,m4,n,plusaug23,pluscross67,r,score62,t7,v,x,x1]
         ·linarith only[A,C,E,G,I,Q9,U,U4,W,bad62,c,c0,j,m4,n,plusaug20,plusaug23,pluscross67,r,t7,v,x]
     ·linarith only[A,E,G,I,U,U4,V,W,bad62,c,c3,c6,d9,e8,h3,n,pluscross67,r,score62,v,x,x1]
 ·rcases m4 with m4|m4
  ·rcases a8 with a8|a8
   ·rcases t7 with t7|t7
    ·linarith only[E,L,U4,Xh,a8,a9,b8,bad62,c,d9,e5,h,j,m4,m7,n,old62,q,score62,t7,v,x]
    ·rcases R4 with R4|R4
     ·linarith only[E,G,L,R4,U,U4,V,Xh,a8,b2,b8,bad62,c,d9,e5,h,j,m4,n,q,v,x]
     ·rcases j7 with j7|j7
      ·linarith only[A,E,G,I,L,R4,U,U4,V,Xh,a7,b4,bad62,c,c0,d2,d8,d9,e5,j7,m4,m7,n,p,v,x]
      ·rcases f5 with f5|f5
       ·rcases C with C|C
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·rcases E0 with E0|E0
          ·linarith only[C,E0,R4,U4,a7,a8,b3,b8,bad62,c,c0,c3,c6,d8,d9,e5,h,j7,m4,n,p,r,score62,t7]
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[A,C,E0,I,L,a5,a7,a8,b3,b8,bad62,c,c6,d4,d8,d9,j7,m4,n,plusord66,pluspolar62,q,score62,t7,x]
           ·linarith only[C,E,E0,G,U,a5,a7,a8,b3,b8,bad62,c,c0,c3,d8,d9,h3,m4,n,plusaug23,plusord66,pluspolar62,q,v,x]
           ·linarith only[C,E,E0,G,L,U,a5,a7,a8,b3,b8,bad62,c,c0,d8,d9,h,m4,n,plusaug23,plusord66,pluspolar62,q,v,x]
           ·linarith only[A,C,E,G,I,L,U,U4,a5,a7,a8,b3,b8,bad62,c,c0,d8,e5,h,h3,n,plusord66,pluspolar62,q,score62,v,x]
           ·linarith only[C,E,E0,G,I,L,U,a5,a7,a8,b3,b8,bad62,c,c0,d8,d9,h,n,plusaug23,plusord66,pluspolar62,q,v,x]
           ·linarith only[A,C,E,E0,G,U,a5,a7,a8,b3,b8,bad62,c,c0,c3,d8,d9,h3,m4,n,plusaug23,plusord66,pluspolar62,q,v,x]
           ·linarith only[A,C,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,j7,m4,m7,n,plusaug23,plusord66,q,t7,v,x]
         ·rcases x1 with x1|x1
          ·linarith only[C,E,L,a5,a7,a8,b3,b8,bad62,c,c0,c3,d9,e2,f5,j7,m7,n,pluspolar62,q,r,score62,t7,v,x1]
          ·linarith only[C,E,L,U4,a5,a7,a8,b3,b8,bad62,c,c0,c6,d9,e5,j7,m4,m7,n,p,plusaug23,pluspolar62,q,t7,v,x1]
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·rcases x1 with x1|x1
          ·linarith only[C,E,G,L,a5,a7,a8,b2,b3,b8,bad62,c,c3,d2,d8,d9,h,j7,m7,n,q,score62,t7,v,x,x1]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[C,E,G,L,U4,a5,a7,a8,b3,b8,bad62,c,c0,c6,d9,e5,j7,m4,m7,n,p,plusaug24,pluspolar62,t7,v,x,x1]
           ·linarith only[C,E,G,U4,a5,a7,a8,b8,bad62,c,c0,c6,d8,d9,e5,m4,m7,n,p,plusaug23,plusaug24,pluspolar62,t7,v,x,x1]
         ·linarith only[C,E,G,L,U4,a5,a7,a8,b3,b8,bad62,c,c0,c3,c6,d9,e5,j7,m4,m7,n,p,pluspolar62,q,score62,t7,v]
       ·linarith only[E,G,L,U,V,Xh,a5,a7,a8,b8,bad62,c,c0,d8,d9,f5,h,h3,m7,n,p,q,score62,v]
   ·rcases x1 with x1|x1
    ·rcases C with C|C
     ·rcases J7 with J7|J7
      ·linarith only[E,G,J7,L,U,a5,a7,b2,bad62,c,c3,d2,d8,d9,e7,n,q,r,score62,v,x,x1]
      ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
       ·linarith only[C,E,J7,V,a5,a7,a8,b2,b3,b8,bad62,c,c2,c3,d2,d8,d9,m7,n,plusadv12,q,r,score62,v,x,x1]
       ·linarith only[C,E,J7,Q9,a5,a7,a8,b3,b8,bad62,c,c3,d2,d4,d8,d9,e5,m4,m7,n,p,plusadv12,r,score62,v,x,x1]
       ·linarith only[E,G,L,U,V,Xh,a5,a7,a8,b8,bad62,c,c2,c3,d2,d8,d9,e7,n,plusadv12,q,score62,v,x,x1]
       ·linarith only[E,G,U,V,Xh,a7,b2,bad62,c,c0,c3,d2,d4,d8,d9,e7,h,m7,n,plusadv12,q,r,score62,v,x1]
     ·linarith only[C,E,G,U,a5,a7,b2,bad62,c,d2,d8,d9,m4,n,q,r,score62,v,x,x1]
    ·rcases C with C|C
     ·rcases E0 with E0|E0
      ·rcases p0 with p0|p0
       ·rcases pluscross67 with pluscross67|pluscross67
        ·linarith only[E,E0,F,U4,V,a8,a9,b8,bad62,c,c0,d9,e5,j,m4,m7,n,old62,p0,pluscross67,r,score62,v,x]
        ·linarith only[E,E0,F,U4,a7,a8,a9,b8,bad62,c,c0,d8,d9,e5,m4,m7,n,old62,p,p0,pluscross67,q,r,score62,v]
       ·rcases pluscross67 with pluscross67|pluscross67
        ·linarith only[E,E0,F,V,Xh,a7,a8,a9,b2,b8,bad62,c,d8,d9,e7,j,m4,m7,n,p0,pluscross67,r,v,x]
        ·rcases R4 with R4|R4
         ·linarith only[R4,d9,e7,m4,pluscross67]
         ·rcases e8 with e8|e8
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·linarith only[C,E,E0,F,G,R4,U,a7,a8,b2,b3,b8,bad62,c,c0,d8,d9,e8,m4,n,p0,pluscross67,pluspolar62,r,score62,v]
           ·linarith only[C,E,E0,F,G,R4,U,a7,a8,b2,b3,b8,bad62,c,c0,d8,d9,e8,m4,n,p,p0,pluspolar62,r,score62,v]
          ·linarith only[C,E,E0,G,R4,U,b3,bad62,c,c3,c6,d9,e8,m4,m7,n,pluscross67,r,score62,v,x1]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases j7 with j7|j7
        ·linarith only[A,C,E,E0,G,I,L,U,b1,b4,bad62,c,c0,d2,d8,d9,h3,j,j7,n,p,plusaug23,q,v]
        ·rcases e8 with e8|e8
         ·rcases D with D|D
          ·linarith only[D,E,E0,F,L,a5,a8,b8,bad62,c,d9,j,m7,n,p,pluspolar62,q,score62,t,v,x]
          ·rcases s8 with s8|s8
           ·linarith only[C,D,E,E0,F,G,U,U4,a8,b3,b8,bad62,c,e5,h3,j,m4,n,p,plusaug23,pluspolar62,q,s8,v]
           ·rcases t7 with t7|t7
            ·linarith only[E,E0,L,Xh,a5,a9,bad62,c,d9,j,m7,n,pluspolar62,q,s8,t,t7,v,x]
            ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
             ·rcases pluscross67 with pluscross67|pluscross67
              ·linarith only[A,D,E,I,L,V,a7,b3,bad62,c,c6,d8,d9,h3,j7,m7,n,old62,p,pluscross67,plusord66,pluspolar62,s8,score62,t7,v]
              ·linarith only[C,D,E,E0,G,L,U,U4,a7,b3,bad62,c,c6,d8,e5,e8,h3,j7,n,p,plusaug23,pluscross67,plusord66,s8,t7,v]
             ·linarith only[C,D,E,E0,G,U,U4,a7,b3,bad62,c,c0,c2,d8,e5,h3,m4,n,p,plusaug23,plusord66,pluspolar62,q,s8,v]
             ·linarith only[C,E,E0,G,L,U,a7,b3,bad62,c,c0,d8,d9,e8,m4,n,p,plusaug23,plusord66,pluspolar62,s8,v,x]
             ·linarith only[A,C,E,G,I,L,U,U4,a7,b3,bad62,c,c0,d8,e5,e8,h3,n,p,plusaug23,plusord66,pluspolar62,q,s8,v]
             ·linarith only[C,E,E0,G,I,L,U,a7,b3,bad62,c,c0,d8,d9,e8,h3,n,p,plusaug23,plusord66,pluspolar62,q,s8,v]
             ·linarith only[A,C,D,E,E0,G,U,U4,a7,b3,bad62,c,c0,c2,d8,e5,h3,m4,n,p,plusaug23,plusord66,pluspolar62,q,s8,v]
             ·linarith only[C,L,a5,a7,b3,bad62,c,c0,c6,d8,d9,e8,j7,m4,n,p,plusaug23,plusord66,s8,score62,t7,x]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases D with D|D
           ·linarith only[D,E,E0,L,a5,a8,b8,bad62,c,d4,d9,e8,m7,n,plusaug24,pluspolar62,q,t,v,x]
           ·rcases f5 with f5|f5
            ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
             ·linarith only[d4,e8,plusord66]
             ·linarith only[c3,e8,plusord66]
             ·linarith only[C,D,E,E0,G,L,U,a8,b3,b8,bad62,c,c2,d9,e8,n,p,plusaug24,plusord66,pluspolar62,q,v,x]
             ·linarith only[A,C,D,E,G,I,L,U,U4,a8,b3,b8,bad62,c,c2,e5,e8,f5,h3,n,plusaug24,plusord66,pluspolar62,q,v]
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·linarith only[d4,e8,plusaug42]
              ·rcases pluscross67 with pluscross67|pluscross67
               ·linarith only[E,E0,G,L,U,Xh,a8,b8,bad62,c,d4,d9,e7,e8,m4,m7,n,plusaug42,pluscross67,pluspolar62,t,v]
               ·linarith only[C,D,E,E0,G,I,L,U,a8,b3,b8,bad62,c,c2,d9,e8,h3,n,plusaug42,pluscross67,plusord66,pluspolar62,r,score62,v]
              ·linarith only[C,D,E,E0,G,I,L,U,a8,b3,b8,bad62,c,c2,d9,e8,f5,n,plusaug24,plusaug42,plusord66,pluspolar62,q,v]
             ·linarith only[A,c3,e8,plusord66]
             ·linarith only[C,E,E0,L,a5,a8,b3,b8,bad62,c,c6,d4,d9,e8,m4,m7,n,p,plusaug24,plusord66,v,x,x1]
            ·linarith only[C,D,E,G,L,U,a7,a8,b3,b8,bad62,c,c0,d4,d8,d9,f5,h3,n,p,plusaug24,pluspolar62,q,r,v]
          ·linarith only[c3,e8,plusaug24]
       ·rcases j7 with j7|j7
        ·linarith only[A,C,E,E0,G,I,L,U,b1,b4,bad62,c,c0,d2,d8,d9,h3,j,j7,n,p,plusaug23,q,v]
        ·rcases pluscross67 with pluscross67|pluscross67
         ·linarith only[A,E,E0,F,I,L,a5,a8,a9,b8,bad62,c,c0,d9,h3,j,m7,n,p,pluscross67,pluspolar62,score62,t,v]
         ·rcases s8 with s8|s8
          ·linarith only[C,E,E0,F,a7,a8,b3,b8,bad62,c,c0,c6,h3,j,j7,m4,m7,n,p,plusaug23,pluscross67,pluspolar62,q,s8,v]
          ·linarith only[A,C,E,E0,I,L,a7,b3,bad62,c,c0,c6,h3,j,j7,m7,n,p,plusaug23,pluscross67,pluspolar62,q,s8,v]
     ·rcases E0 with E0|E0
      ·rcases pluscross67 with pluscross67|pluscross67
       ·linarith only[C,E,E0,F,G,U4,a8,a9,b8,bad62,c,c0,c1,d9,e5,j,m4,m7,n,old62,pluscross67,r,score62,v,x]
       ·linarith only[C,E,E0,G,U4,a7,bad62,c,c0,c6,d8,d9,e5,m4,m7,n,pluscross67,q,r,score62,v,x,x1]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases j7 with j7|j7
        ·linarith only[A,C,E,E0,G,I,L,U,b1,b4,bad62,c,c0,d2,d8,d9,h3,j,j7,m7,n,p,plusaug23,q,v]
        ·rcases e8 with e8|e8
         ·rcases s8 with s8|s8
          ·linarith only[C,E,E0,F,G,a7,a8,b8,bad62,c,c0,c6,d8,d9,h3,m4,n,p,plusaug23,pluspolar62,s8,x,x1]
          ·linarith only[A,C,E,E0,G,I,L,a5,a7,b3,bad62,c,c0,c6,d8,d9,e8,j7,n,p,pluspolar62,q,s8,score62,x]
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[d4,e8,plusord66]
          ·linarith only[c3,e8,plusord66]
          ·linarith only[C,E,E0,G,L,a8,b8,bad62,c,c0,c6,d4,d9,e8,m4,n,p,plusaug23,plusord66,pluspolar62,r,x,x1]
          ·linarith only[A,C,E,G,I,L,U4,a8,b8,bad62,c,c0,c6,d4,e5,e8,h3,n,plusaug23,plusord66,pluspolar62,q,r,x1]
          ·linarith only[C,E,E0,G,I,L,a8,b8,bad62,c,c0,c6,d4,d9,e8,n,p,plusaug23,plusord66,pluspolar62,q,r,x,x1]
          ·linarith only[A,c3,e8,plusord66]
          ·linarith only[A,C,E,E0,G,I,L,a5,a8,b8,bad62,c,c0,c6,d4,d9,e8,m7,n,p,plusord66,score62,v,x,x1]
       ·rcases pluscross67 with pluscross67|pluscross67
        ·linarith only[A,E,E0,F,I,L,a5,a8,a9,b8,bad62,c,c0,d9,h3,j,m7,n,p,pluscross67,pluspolar62,score62,t,v]
        ·rcases t7 with t7|t7
         ·linarith only[E,E0,F,L,Xh,a8,a9,b8,bad62,c,c0,d9,h3,j,m7,n,pluscross67,pluspolar62,q,score62,t,t7,v]
         ·rcases s8 with s8|s8
          ·linarith only[C,E,E0,F,G,U,a8,b8,bad62,c,c0,h3,j,m4,m7,n,p,plusaug23,pluscross67,pluspolar62,q,s8,v,x]
          ·rcases j7 with j7|j7
           ·linarith only[A,C,E,E0,G,I,L,U,b4,bad62,c,c0,d2,d8,d9,h3,j,j7,m7,n,p,plusaug23,pluscross67,q,v]
           ·linarith only[A,C,E,E0,G,I,L,a7,b3,bad62,c,c0,c6,d9,h3,j7,m7,n,p,plusaug23,pluscross67,pluspolar62,q,s8,t7,v]
  ·rcases a8 with a8|a8
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·linarith only[A,E,G,I,U,U4,a0,a7,a8,b2,b8,bad62,c,c0,c3,d8,e5,m4,m7,n,p,plusaug23,pluspolar62,t,v,x]
    ·linarith only[A,E,G,I,U,U4,a0,a7,a8,b2,b8,bad62,c,c0,d8,e2,e5,m4,m7,n,p,plusaug23,pluspolar62,t,v,x]
   ·rcases D with D|D
    ·linarith only[A,D,E,F,I,U4,a0,a5,a8,a9,b8,bad62,c,e2,e5,j,m4,m7,n,p,score62,t,v,x]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[A,D,E,I,U4,a0,a8,a9,b2,b8,bad62,c,c2,e2,e5,j,m4,m7,n,p,plusaug23,pluscross67,t,v]
     ·linarith only[A,D,E,G,I,U,U4,a0,a8,b2,b8,bad62,c,c2,e5,j,m4,n,p,plusaug23,pluscross67,t,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part37 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases d8 with d8|d8
 ·exact tree67NqCross_part35 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 G q x r b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug42 pluscross67 plusord66 pluspolar62 bad62
 ·exact tree67NqCross_part36 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A G q x r b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part38 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases c with c|c|c
 ·rcases m4 with m4|m4
  ·rcases d8 with d8|d8
   ·rcases plusaug70 with plusaug70|plusaug70
    ·linarith only[E,G,M,U,Xh,bad62,c,c1,h,h3,j,m4,n,p,plusaug70,q,t,v,x]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[E,L,Xh,a7,bad62,c,d8,d9,e2,h,m4,m7,n,old62,pluscross67,q,v,x]
     ·rcases t7 with t7|t7
      ·linarith only[E,L,Xh,a7,bad62,c,d8,d9,e2,h,m4,m7,n,old62,pluscross67,q,t7,v,x]
      ·rcases C with C|C
       ·linarith only[C,E,G,L,U,a7,b3,bad62,c,d8,d9,e2,h,m4,m7,n,q,r,score62,v,x]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases x1 with x1|x1
         ·linarith only[C,E,G,L,U,a7,bad62,c,d2,d8,d9,e2,h,m4,m7,n,p,plusaug24,v,x,x1]
         ·linarith only[A,C,E,G,I,L,V,Xh,a7,bad62,c,c0,c6,d8,d9,m4,n,p,plusaug70,t7,x,x1]
        ·linarith only[C,E,G,a5,a7,bad62,c,c3,d8,d9,m4,m7,n,plusaug23,plusaug24,plusaug70,q,t7,v,x]
   ·rcases pluscross67 with pluscross67|pluscross67
    ·linarith only[E,L,Xh,a7,a9,bad62,c,c1,d8,d9,e2,h,m4,m7,n,old62,pluscross67,v,x]
    ·rcases plusaug70 with plusaug70|plusaug70
     ·linarith only[E,M,V,Xh,bad62,c,c0,c1,h,h3,j,m4,m7,n,old62,plusaug70,pluscross67,q,t,v]
     ·rcases t7 with t7|t7
      ·linarith only[E,L,Xh,a7,bad62,c,c1,d8,d9,e2,h,m4,m7,n,old62,p,pluscross67,t7,v,x]
      ·rcases C with C|C
       ·linarith only[C,E,L,M,a7,b2,b3,bad62,c,c0,d8,d9,e2,h,m4,m7,n,p,r,score62,t7,v,x]
       ·rcases x1 with x1|x1
        ·rcases plusaug24 with plusaug24|plusaug24
         ·linarith only[C,E,G,L,U,a7,bad62,c,c0,d2,d8,d9,e2,h,m4,m7,n,p,plusaug24,pluscross67,v,x,x1]
         ·linarith only[C,E,G,Q9,a7,bad62,c,c0,c3,d2,d8,d9,e5,m7,n,p,plusaug23,plusaug24,plusaug70,pluscross67,t7,v,x1]
        ·linarith only[C,E,G,L,V,Xh,a7,bad62,c,c0,c6,d8,d9,m4,n,p,plusaug70,pluscross67,t7,x,x1]
  ·linarith only[A,E,G,I,Q9,U,Xh,a0,b2,bad62,c,e5,h,j,m4,n,p,t,v,x]
 ·rcases x1 with x1|x1
  ·linarith only[E,G,U,V,Xh,a1,bad62,c,d2,d9,e2,h,j,k1,n,q,v,x,x1]
  ·rcases m4 with m4|m4
   ·rcases E0 with E0|E0
    ·rcases pluscross67 with pluscross67|pluscross67
     ·rcases plusaug70 with plusaug70|plusaug70
      ·linarith only[E,Xh,a1,a9,bad62,c,c1,c6,d9,h,h3,j,m4,m7,n,old62,plusaug70,pluscross67,v,x,x1]
      ·linarith only[E,L,Xh,a1,a9,bad62,c,c6,d9,e2,j,m4,m7,n,old62,plusaug70,pluscross67,v,x,x1]
     ·rcases plusaug70 with plusaug70|plusaug70
      ·linarith only[E,E0,Xh,a1,bad62,c,c0,c1,c6,h,h3,j,m4,m7,n,old62,p,plusaug70,pluscross67,q,v,x1]
      ·linarith only[E0,V,Xh,a1,bad62,c,c6,d9,h,j,m4,old62,plusaug70,pluscross67,t,x,x1]
    ·linarith only[A,E,E0,I,L,V,Xh,a1,a5,a9,bad62,c,c0,d9,h3,j,m7,n,p,q,t,v]
   ·linarith only[A,E,G,I,Q9,U,Xh,a1,b2,bad62,c,c1,d9,e5,h,j,m4,n,p,t,v,x]
 ·exact tree67NqCross_part37 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 G q x r b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part39 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases d8 with d8|d8
 ·rcases R4 with R4|R4
  ·linarith only[A,E,G,I,L,R4,U,V,Xh,a8,b8,bad62,c,d9,h,j,n,p,r,v,x]
  ·rcases j7 with j7|j7
   ·rcases C with C|C
    ·linarith only[C,d2,d8,j7]
    ·rcases x1 with x1|x1
     ·linarith only[C,E,G,L,U,a5,a7,b4,bad62,c,c3,d2,d8,d9,e2,h,j7,n,q,r,score62,v,x,x1]
     ·rcases U4 with U4|U4
      ·rcases plusaug70 with plusaug70|plusaug70
       ·rcases f5 with f5|f5
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·linarith only[E,F,G,M,R4,U,U4,W,a8,b8,bad62,c,c1,f5,h,h3,j,m4,n,old62,plusaug41,plusaug70,score62,v]
         ·linarith only[F,M,a7,a8,b4,b8,bad62,c,c0,c1,c4,c6,d8,f5,h3,j7,m4,old62,plusaug41,plusaug70,q,score62,t,x1]
         ·linarith only[E,F,G,M,R4,U,Xh,a8,b8,bad62,c,c0,c6,d9,h3,j,m4,n,old62,plusaug41,plusaug70,t,v,x1]
        ·linarith only[C,E,G,L,Q9,U,U4,a8,b8,bad62,c,c1,c6,f5,h,h3,j,n,old62,p,q,score62,v,x1]
       ·linarith only[C,E,G,R4,U4,V,W,a7,b4,bad62,c,c3,c6,d8,d9,h3,j7,m4,n,p,plusaug70,r,score62,x1]
      ·rcases plusaug70 with plusaug70|plusaug70
       ·linarith only[A,C,D,E,F,G,I,L,R4,U,U4,Xh,a8,b8,bad62,c,c0,c1,e5,h3,j,n,p,plusaug70,v]
       ·rcases E0 with E0|E0
        ·linarith only[C,E,E0,G,R4,V,a7,b4,bad62,c,c3,c6,d8,d9,j7,m4,n,p,plusaug70,r,score62,x1]
        ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
         ·linarith only[C,E,G,L,M,a5,a7,b4,bad62,c,d2,d4,d8,d9,j7,m4,n,p,plusaug23,plusaug70,plusord66,x,x1]
         ·linarith only[C,D,E,E0,G,a5,a7,a8,b4,b8,bad62,c,c2,c6,d8,d9,h3,j7,m4,n,p,plusaug23,plusaug70,plusord66,x,x1]
         ·linarith only[C,D,E,E0,G,L,a5,a7,a8,b4,b8,bad62,c,c0,c6,d8,d9,j7,m4,n,p,plusaug23,plusaug70,plusord66,x,x1]
         ·linarith only[A,C,D,E,G,I,L,M,U4,a5,a7,a8,b4,b8,bad62,c,c0,d2,d8,e5,h3,j7,n,plusaug70,plusord66,q,score62,x]
         ·linarith only[C,D,E,E0,G,I,L,a5,a7,a8,b4,b8,bad62,c,c0,c6,d8,d9,j7,n,p,plusaug23,plusaug70,plusord66,q,x,x1]
         ·linarith only[A,C,D,E,E0,G,a5,a7,a8,b4,b8,bad62,c,c2,c6,d8,d9,h3,j7,m4,n,p,plusaug23,plusaug70,plusord66,x,x1]
         ·linarith only[A,C,E,E0,G,I,L,a5,a7,a8,b4,b8,bad62,c,c6,d8,d9,j7,m4,n,p,plusaug23,plusaug70,plusord66,x,x1]
   ·rcases t7 with t7|t7
    ·linarith only[A,E,I,L,R4,a8,a9,b8,bad62,c,d9,j,m7,n,p,q,r,score62,t,t7,v,x]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[A,D,E,I,V,Xh,a5,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,m4,m7,n,pluscross67,score62,t7,v]
     ·rcases x1 with x1|x1
      ·rcases E0 with E0|E0
       ·rcases C with C|C
        ·rcases s8 with s8|s8
         ·linarith only[C,E,a5,a7,a8,b3,b8,bad62,c,c3,d8,e2,h3,m4,m7,n,plusaug23,q,s8,score62,t7,v,x]
         ·linarith only[C,E,E0,G,R4,U,a7,b3,bad62,c,d8,d9,h,m4,m7,n,pluscross67,r,s8,score62,v,x]
        ·linarith only[C,E,E0,G,R4,U,a7,b3,bad62,c,c3,d2,d8,d9,j7,m4,n,p,r,score62,t7,v,x1]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·rcases e8 with e8|e8
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·rcases C with C|C
            ·linarith only[A,C,D,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,d8,h3,m7,n,p,plusaug24,plusord66,q,v]
            ·linarith only[C,E,G,a5,a7,d2,d8,e8,t7,x1]
           ·linarith only[D,E,E0,G,U,a5,a8,b8,bad62,c,c2,h3,j,m4,n,old62,p,plusaug24,plusord66,q,t,v]
           ·linarith only[D,E,E0,G,L,U,a5,a8,b8,bad62,c,c2,d9,j,n,p,plusaug24,plusord66,q,t,v,x]
           ·linarith only[A,D,E,G,I,U,a5,a8,b8,bad62,c,c2,h,h3,j,n,old62,plusaug24,plusord66,q,score62,v,x]
           ·rcases C with C|C
            ·linarith only[C,D,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,c2,d8,d9,e8,m7,n,plusaug24,plusord66,pluspolar62,q,v,x]
            ·linarith only[C,E,G,a5,a7,d2,d8,e8,t7,x1]
           ·linarith only[A,D,E,E0,G,U,a5,a8,b8,bad62,c,c2,h3,j,m4,n,old62,p,plusaug24,plusord66,q,t,v]
           ·rcases C with C|C
            ·linarith only[A,C,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,d8,d9,m4,m7,n,plusaug24,plusord66,q,v,x]
            ·linarith only[C,E,G,a5,a7,d2,d8,e8,t7,x1]
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[d4,e8,plusord66]
           ·linarith only[c3,e8,plusord66]
           ·linarith only[D,E,E0,G,L,U,a5,a8,b8,bad62,c,c2,d9,e8,n,p,plusaug24,plusord66,q,t,v,x]
           ·linarith only[A,D,E,G,I,U,V,a5,a8,b8,bad62,c,c2,e8,h,h3,m4,n,plusord66,q,score62,v,x]
           ·linarith only[D,E,E0,G,I,L,U,V,Xh,a5,a8,b8,bad62,c,c2,d9,e8,n,p,plusord66,q,score62,v]
           ·linarith only[A,c3,e8,plusord66]
           ·linarith only[A,E,E0,G,I,L,U,a5,a8,b8,bad62,c,d9,e8,n,p,plusaug24,plusord66,q,t,v,x]
         ·linarith only[D,E,E0,G,L,U,V,Xh,a5,a7,a8,b3,b8,bad62,c,c2,c3,d2,d9,j7,n,pluspolar62,q,score62,v,x,x1]
        ·linarith only[D,E,E0,G,U,a5,a8,b8,bad62,c,c2,h3,j,m4,n,old62,p,plusaug23,plusaug24,q,t,v]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases U4 with U4|U4
        ·rcases e8 with e8|e8
         ·rcases C with C|C
          ·linarith only[C,U4,W,a5,a7,a8,b3,b8,bad62,c,c6,d8,e8,h3,m4,n,old62,pluspolar62,q,score62,t7,x,x1]
          ·linarith only[C,D,E,G,R4,U4,W,a7,a8,b3,b8,bad62,c,c0,c6,d9,e8,h,h3,j7,m4,n,old62,q,score62,t7,x]
         ·linarith only[E,G,R4,U,U4,V,W,a8,b8,bad62,c,c3,c6,d9,e8,h,h3,m4,n,p,score62,v,x1]
        ·rcases C with C|C
         ·rcases E0 with E0|E0
          ·linarith only[C,D,E0,R4,U4,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,e5,h,m4,n,p,q,score62,t7,x1]
          ·rcases e8 with e8|e8
           ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
            ·rcases plusaug24 with plusaug24|plusaug24
             ·linarith only[A,C,D,E,E0,I,L,a5,a8,b3,b8,bad62,c,c6,h3,j,m7,n,p,plusaug24,plusord66,q,v,x1]
             ·linarith only[F,plusaug24,plusord66]
            ·linarith only[C,D,E,E0,G,U,a5,a8,b3,b8,bad62,c,c2,h3,j,m4,m7,n,p,plusaug23,plusord66,q,v,x]
            ·linarith only[C,D,E0,L,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,m4,n,p,plusaug23,pluscross67,plusord66,t7,x,x1]
            ·linarith only[A,C,D,E,G,I,L,U,U4,a5,a7,a8,b3,b8,bad62,c,c2,d8,e5,h3,n,plusord66,pluspolar62,q,score62,v,x]
            ·linarith only[C,D,I,L,a5,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,e8,n,plusaug23,plusord66,pluspolar62,q,t7,x,x1]
            ·linarith only[A,C,D,E,E0,G,U,a5,a8,b3,b8,bad62,c,c2,h3,j,m4,m7,n,p,plusaug23,plusord66,q,v,x]
            ·rcases plusaug24 with plusaug24|plusaug24
             ·linarith only[A,C,E,E0,I,L,a5,a8,b3,b8,bad62,c,c6,d9,j,m4,m7,n,plusaug24,plusord66,q,v,x,x1]
             ·linarith only[C,D,E,E0,G,U,a5,a8,b3,b8,bad62,c,c2,d9,h3,j,m4,m7,n,p,plusaug23,plusaug24,q,v]
           ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
            ·linarith only[d4,e8,plusord66]
            ·linarith only[c3,e8,plusord66]
            ·linarith only[C,D,E0,L,a8,b3,b8,bad62,c,c2,c6,d9,e8,m4,n,p,plusaug23,plusord66,t7,x,x1]
            ·linarith only[A,C,D,E,G,I,L,U,U4,a5,a8,b3,b8,bad62,c,c2,e5,e8,h3,n,plusord66,pluspolar62,q,score62,v,x]
            ·linarith only[C,D,E0,I,L,a5,a8,b3,b8,bad62,c,c2,c6,d9,e8,h,n,plusord66,pluspolar62,q,score62,x,x1]
            ·linarith only[A,c3,e8,plusord66]
            ·linarith only[A,C,E,E0,I,L,a5,a8,b3,b8,bad62,c,c6,d9,e8,m4,m7,n,p,plusord66,score62,v,x,x1]
         ·rcases E0 with E0|E0
          ·linarith only[C,E,E0,G,R4,U4,a7,a8,b3,b8,bad62,c,c0,c6,d4,d9,e5,h,j7,m4,n,p,r,score62,t7,x,x1]
          ·rcases plusaug70 with plusaug70|plusaug70
           ·linarith only[C,E,E0,F,G,U4,Xh,a7,a8,b3,b8,bad62,c,c0,c6,d4,e5,h3,j7,m4,n,p,plusaug70,pluscross67,pluspolar62,t,t7]
           ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
            ·linarith only[A,C,D,E,E0,G,I,L,a5,a7,a8,b3,b8,bad62,c,c6,d4,d9,h3,j7,n,p,plusaug70,plusord66,q,score62,t7]
            ·linarith only[C,D,E,E0,G,U,a5,a7,a8,b3,b8,bad62,c,c2,c6,h3,j7,m4,m7,n,p,plusaug23,plusaug70,plusord66,q,v,x]
            ·linarith only[C,D,E,E0,G,L,a5,a7,a8,b3,b8,bad62,c,c0,c6,d9,j7,m4,m7,n,p,plusaug23,plusord66,t7,v,x,x1]
            ·linarith only[A,C,D,E,G,I,L,U,U4,a5,a7,a8,b3,b8,bad62,c,c0,c6,e5,h3,j7,n,plusord66,pluspolar62,q,score62,v,x,x1]
            ·linarith only[C,D,E,E0,G,I,L,a7,a8,b3,b8,bad62,c,c0,c6,d9,j7,n,p,plusaug70,pluscross67,plusord66,pluspolar62,q,score62,t7,x1]
            ·linarith only[A,C,D,E,E0,G,U,a5,a7,a8,b3,b8,bad62,c,c2,c6,h3,j7,m4,m7,n,p,plusaug23,plusaug70,plusord66,q,v,x]
            ·linarith only[A,C,E,E0,G,I,L,U,a5,a7,a8,b3,b8,bad62,c,c6,d9,j7,m4,m7,n,p,plusaug23,plusaug70,plusord66,v,x]
       ·rcases e8 with e8|e8
        ·rcases C with C|C
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[A,C,D,I,L,a7,a8,b3,b8,bad62,c,c6,d8,e8,h,h3,j7,n,p,pluscross67,plusord66,pluspolar62,q,score62,t7]
          ·linarith only[C,D,a7,a8,b3,b8,bad62,c,c2,c6,d8,e8,h,h3,j7,m4,n,p,plusaug23,pluscross67,plusord66,pluspolar62,q,t7]
          ·linarith only[C,D,L,R4,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,e8,j7,m4,n,p,plusord66,pluspolar62,score62,t7,x]
          ·linarith only[A,C,I,a7,a8,b3,b8,bad62,c,c0,c6,d4,e8,h3,j7,m4,n,old62,pluscross67,plusord66,pluspolar62,q,score62,t7,x]
          ·linarith only[C,D,I,L,a7,a8,b3,b8,bad62,c,c0,c6,d8,d9,e8,h,j7,n,p,pluscross67,plusord66,pluspolar62,q,score62,t7]
          ·linarith only[A,C,D,a7,a8,b3,b8,bad62,c,c0,c2,c6,d8,e8,h3,j7,m4,n,p,plusaug23,pluscross67,plusord66,pluspolar62,q,t7]
          ·linarith only[A,C,I,L,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,e8,j7,m4,n,p,plusord66,pluspolar62,score62,t7,x]
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[A,C,D,E,G,I,L,a7,a8,b3,b8,bad62,c,c6,d8,e8,h,h3,j7,n,p,pluscross67,plusord66,pluspolar62,q,score62,t7]
          ·linarith only[C,D,E,G,R4,a7,a8,b3,b8,bad62,c,c0,c6,d8,e8,h3,j7,m4,n,p,plusaug23,pluscross67,plusord66,pluspolar62,t7,x]
          ·linarith only[C,D,E,G,L,R4,a7,a8,b3,b8,bad62,c,c0,c2,c6,d8,d9,e8,j7,m4,n,p,plusord66,score62,t7,x]
          ·linarith only[A,C,E,G,I,R4,a7,a8,b3,b8,bad62,c,c0,c6,d4,e8,h3,j7,m4,n,old62,pluscross67,plusord66,pluspolar62,q,score62,t7]
          ·linarith only[C,D,E,G,I,L,a7,a8,b3,b8,bad62,c,c0,c6,d8,d9,e8,h,j7,n,p,pluscross67,plusord66,pluspolar62,q,score62,t7]
          ·linarith only[A,C,D,E,G,R4,a7,a8,b3,b8,bad62,c,c0,c6,d8,e8,h3,j7,m4,n,p,plusaug23,pluscross67,plusord66,pluspolar62,t7,x]
          ·linarith only[A,C,E,G,I,L,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,e8,j7,m4,n,p,plusord66,pluspolar62,score62,t7,x]
        ·rcases E0 with E0|E0
         ·linarith only[E,E0,G,R4,U,V,a8,b8,bad62,c,c3,c6,d9,e8,h,h3,m4,n,p,score62,v,x1]
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[d4,e8,plusord66]
          ·linarith only[c3,e8,plusord66]
          ·linarith only[D,E,E0,G,L,U,Xh,a5,a8,b8,bad62,c,c2,d9,e8,n,p,plusord66,q,t,v,x]
          ·linarith only[A,D,E,G,I,U,V,a5,a8,b8,bad62,c,c2,e8,h,h3,m4,n,plusord66,q,score62,v,x]
          ·linarith only[D,E,E0,G,I,L,U,V,Xh,a5,a8,b8,bad62,c,c2,d9,e8,n,p,plusord66,q,score62,v]
          ·linarith only[A,c3,e8,plusord66]
          ·linarith only[A,E,E0,G,I,L,U,Xh,a5,a8,b8,bad62,c,d9,e8,n,p,plusord66,q,t,v,x]
 ·rcases x1 with x1|x1
  ·rcases C with C|C
   ·rcases J7 with J7|J7
    ·linarith only[E,G,J7,L,U,a5,a7,a8,b2,b8,bad62,c,c3,d2,d8,d9,h,n,q,r,score62,v,x,x1]
    ·linarith only[C,E,J7,V,a5,a7,a8,b2,b3,b8,bad62,c,c3,d2,d8,d9,h,m7,n,q,r,score62,v,x,x1]
   ·linarith only[C,E,G,M,a5,a7,b2,bad62,c,d2,d8,d9,m4,n,q,r,score62,x,x1]
  ·rcases U4 with U4|U4
   ·rcases R4 with R4|R4
    ·linarith only[A,E,G,I,L,R4,U,V,Xh,a8,b8,bad62,c,d9,h,j,m4,n,q,r,v,x]
    ·rcases C with C|C
     ·rcases s8 with s8|s8
      ·linarith only[C,E,a5,a8,b3,b8,bad62,c,c6,d9,h3,j,m4,m7,n,old62,p,plusaug23,s8,score62,v,x,x1]
      ·rcases j7 with j7|j7
       ·linarith only[C,M,R4,U4,W,a8,b1,b3,b8,bad62,c,c6,h,h3,j,j7,m4,n,p,q,r,s8,score62,x1]
       ·linarith only[C,E,R4,U4,W,a7,a8,b3,b8,bad62,c,c6,d8,h,h3,j,j7,m4,m7,n,old62,p,q,s8,score62,v]
     ·rcases plusaug70 with plusaug70|plusaug70
      ·rcases s8 with s8|s8
       ·linarith only[C,E,F,G,R4,a8,b8,bad62,c,c0,c1,c6,h3,j,m4,n,old62,p,plusaug70,s8,score62,t,x1]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·linarith only[E,F,G,M,R4,U,U4,W,a8,b8,bad62,c,c1,h,h3,j,m4,n,old62,p,plusaug24,plusaug41,plusaug70,v]
         ·linarith only[F,M,U4,W,bad62,c,c0,c1,h3,j,m4,old62,p,plusaug24,plusaug41,plusaug70,q,s8,t]
         ·linarith only[D,E,F,G,M,R4,U,V,Xh,a8,b8,bad62,c,c0,h,h3,j,n,old62,plusaug41,plusaug70,s8,v]
        ·linarith only[C,D,E,F,G,R4,bad62,c,c0,c6,d9,h,h3,j,m4,n,p,plusaug23,plusaug24,s8,x1]
      ·linarith only[C,E,G,R4,U4,W,a7,bad62,c,c6,d8,d9,h3,m4,n,p,plusaug70,q,r,score62,x1]
   ·rcases R4 with R4|R4
    ·linarith only[E,G,L,R4,U,U4,V,Xh,a8,b2,b8,bad62,c,d9,e5,h,j,m4,n,p,v,x]
    ·rcases C with C|C
     ·rcases s8 with s8|s8
      ·linarith only[D,Q9,U4,a5,a8,b8,bad62,c,c2,c6,d9,e5,j,m4,p,plusaug23,s8,t,x,x1]
      ·rcases E0 with E0|E0
       ·linarith only[C,D,E,E0,R4,U4,a8,b3,b8,bad62,c,c2,c6,d9,e5,h,j,m4,m7,n,p,s8,score62,v,x1]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·rcases j7 with j7|j7
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[A,C,D,E0,I,L,M,a5,a8,b1,b3,b8,bad62,c,d8,h3,j,j7,n,p,plusaug23,plusord66,q,x1]
          ·linarith only[C,D,E,E0,G,M,R4,U,U4,b1,b3,bad62,c,c2,d2,d8,e5,h3,j,j7,n,p,plusaug23,plusord66,q,s8,v]
          ·linarith only[C,D,E0,L,R4,a8,b1,b3,b8,bad62,c,c0,c2,c6,d9,j,j7,m4,n,p,plusaug23,plusord66,x,x1]
          ·linarith only[A,C,D,I,L,M,U4,a7,a8,b3,b8,bad62,c,c0,d2,d8,e5,h,h3,j7,n,p,plusord66,pluspolar62,q,score62]
          ·linarith only[C,D,E0,I,L,M,R4,a8,b1,b3,b8,bad62,c,c0,c6,d9,h,j,j7,n,p,plusaug23,plusord66,q,x1]
          ·linarith only[A,C,D,E,E0,G,M,U,U4,a8,b1,b3,b8,bad62,c,c2,d2,d8,e5,h3,j,j7,n,p,plusaug23,plusord66,q,s8,v]
          ·linarith only[A,C,E0,I,L,M,a5,a8,b1,b3,b8,bad62,c,d8,d9,j,j7,n,p,plusaug23,plusord66,q,x,x1]
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[A,C,D,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,h3,j7,m7,n,p,plusaug23,plusord66,pluspolar62,q,v]
          ·linarith only[C,D,E,E0,G,R4,U,U4,a7,b3,bad62,c,c2,c6,d8,e5,h3,j7,m4,n,p,plusaug23,plusord66,pluspolar62,q,s8,v]
          ·linarith only[C,D,E,E0,L,a5,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,j7,m7,n,p,plusaug23,plusord66,pluspolar62,q,v,x]
          ·linarith only[A,C,D,E,G,I,L,U,U4,a5,a7,a8,b3,b8,bad62,c,c2,c6,d8,e5,h3,j7,n,plusord66,pluspolar62,q,score62,v,x]
          ·linarith only[C,D,E0,I,L,a5,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,j7,n,plusaug23,plusord66,pluspolar62,q,score62,x,x1]
          ·linarith only[A,C,D,E,E0,G,U,U4,a7,a8,b3,b8,bad62,c,c2,c6,d8,e5,h3,j7,m4,n,p,plusaug23,plusord66,pluspolar62,q,s8,v]
          ·linarith only[A,C,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,j7,m7,n,p,plusaug23,plusord66,pluspolar62,q,v,x]
        ·rcases j7 with j7|j7
         ·linarith only[C,D,E,G,L,M,R4,U,b1,b4,bad62,c,c2,d2,d8,d9,h,h3,j,j7,n,p,plusaug23,pluspolar62,q,v]
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[A,C,D,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,c6,d9,h3,j,j7,m7,n,p,plusaug23,plusord66,pluspolar62,q,v]
          ·linarith only[C,D,E,E0,G,R4,U,U4,a7,a8,b3,b8,bad62,c,c0,c2,c6,e5,h3,j7,n,p,plusaug23,plusord66,pluspolar62,q,s8,v]
          ·linarith only[C,D,E,E0,L,a5,a7,a8,b3,b8,bad62,c,c0,c2,c6,d9,j7,m4,m7,n,p,plusaug23,plusord66,pluspolar62,q,v]
          ·linarith only[A,C,D,E,I,L,M,U4,a5,a7,a8,b3,b8,bad62,c,c0,c6,e5,h3,j7,m7,n,p,plusord66,pluspolar62,q,score62,v]
          ·linarith only[C,D,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,c0,c6,d9,h,j7,m7,n,p,plusord66,pluspolar62,q,score62,v,x1]
          ·linarith only[A,C,D,E,E0,G,R4,U,a7,a8,b3,b8,bad62,c,c0,c2,c6,h3,j7,m4,n,p,plusaug23,plusord66,pluspolar62,q,s8,v]
          ·linarith only[A,C,E,E0,I,L,a5,a7,a8,b3,b8,bad62,c,c6,d9,j,j7,m4,m7,n,plusaug23,plusord66,pluspolar62,q,v,x]
     ·rcases s8 with s8|s8
      ·linarith only[C,D,E,G,Q9,U4,a5,a8,b8,bad62,c,c0,c6,d9,e5,j,m4,n,p,plusaug23,s8,t,x,x1]
      ·rcases E0 with E0|E0
       ·linarith only[C,D,E,E0,G,R4,U4,a8,b8,bad62,c,c0,c1,c6,d9,e5,h,j,m4,n,p,s8,score62,x1]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·linarith only[A,C,D,E,F,G,I,L,M,R4,U4,Xh,a8,b8,bad62,c,c0,c1,e5,h3,j,n,p,plusaug70]
        ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[A,C,D,E,E0,G,I,L,a5,a7,a8,b8,bad62,c,c6,d8,d9,n,p,plusaug24,plusaug70,plusord66,q,x,x1]
          ·linarith only[F,plusaug24,plusord66]
         ·linarith only[C,D,E,E0,G,U,a7,bad62,c,c2,d8,h3,m4,n,p,plusaug23,plusaug70,plusord66,q,s8,v,x]
         ·linarith only[C,D,E,E0,G,L,U,a5,a8,b8,bad62,c,c0,c6,d9,j,m4,n,p,plusaug23,plusord66,v,x,x1]
         ·linarith only[A,C,D,E,G,I,L,U,U4,a5,a7,a8,b8,bad62,c,c0,d8,e5,h3,n,p,plusaug70,plusord66,q,score62,v]
         ·linarith only[C,D,E,E0,G,I,L,a5,a8,b8,bad62,c,c0,c6,d9,j,n,p,plusaug23,plusaug70,plusord66,q,x1]
         ·linarith only[A,C,D,E,E0,G,U,a7,bad62,c,c2,d8,h3,m4,n,p,plusaug23,plusaug70,plusord66,q,s8,v,x]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[A,C,E,E0,G,I,L,U,a5,a8,b8,bad62,c,d9,j,n,p,plusaug24,plusaug70,plusord66,v,x]
          ·linarith only[C,D,E,E0,G,U,a7,bad62,c,c2,d8,h3,m4,n,p,plusaug23,plusaug24,plusaug70,q,s8,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part40 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases m4 with m4|m4
 ·exact tree67NqCross_part39 L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p I a5 A G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 Q9 R4 E0 U4 old62 score62 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62
 ·linarith only[A,D,E,G,I,Q9,U,Xh,a8,b2,b8,bad62,c,c2,d9,e5,h,j,m4,n,p,t,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part41 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases E0 with E0|E0
 ·rcases x1 with x1|x1
  ·rcases pluscross67 with pluscross67|pluscross67
   ·linarith only[D,E,E0,Xh,a8,a9,b8,bad62,c,c2,d9,h3,j,m4,m7,n,old62,pluscross67,r,score62,v,x]
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases R4 with R4|R4
      ·linarith only[R4,d9,e7,m4,pluscross67]
      ·rcases t7 with t7|t7
       ·linarith only[E,E0,F,R4,a7,a8,b8,bad62,c,d8,d9,m4,m7,n,old62,p,plusaug24,pluspolar62,r,t7,v,x]
       ·rcases C with C|C
        ·rcases s8 with s8|s8
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[C,D,E,a7,a8,b3,b8,bad62,c,c2,c3,d8,h3,m4,m7,n,old62,plusadv12,plusaug24,q,s8,t7,v,x]
          ·linarith only[C,E,F,a5,a7,a8,b3,b8,bad62,c,c3,d8,d9,m4,m7,n,plusadv12,plusaug24,q,s8,t7,v,x]
          ·linarith only[C,E,E0,G,U,a8,b3,b8,bad62,c,c2,d9,h3,j,m4,m7,n,plusadv12,plusaug24,pluscross67,s8,v,x]
          ·linarith only[D,E,F,G,Q9,R4,U,a7,a8,b8,bad62,c,c3,d8,e5,m4,m7,n,old62,plusadv12,plusaug24,pluscross67,r,s8,v]
         ·linarith only[C,E,E0,R4,a7,b3,bad62,c,d8,d9,h,m4,m7,n,p,plusaug24,r,s8,v]
        ·linarith only[C,E,E0,G,R4,a7,b3,bad62,c,c3,d8,d9,j7,m4,m7,n,p,plusaug24,r,t7,v,x1]
     ·rcases U4 with U4|U4
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[F,plusaug24,plusaug41]
       ·rcases f5 with f5|f5
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·linarith only[F,plusaug24,plusaug42]
         ·linarith only[plusaug41,plusaug42]
         ·rcases t7 with t7|t7
          ·linarith only[E,F,a7,a8,b8,bad62,c,c3,d8,d9,m4,m7,n,old62,p,plusaug24,pluscross67,pluspolar62,score62,t7,v,x]
          ·rcases C with C|C
           ·linarith only[C,D,E,a7,a8,b3,b8,bad62,c,c2,c3,d8,f5,h3,m4,m7,n,plusaug23,plusaug24,plusaug41,plusaug42,pluscross67,t7,v]
           ·linarith only[C,E,G,a5,a7,c3,d2,d8,plusaug24,t7,x1]
        ·linarith only[E,E0,F,G,Q9,U,U4,a7,a8,b8,bad62,c,c3,d8,f5,h3,m7,n,old62,p,pluscross67,pluspolar62,q,score62,v]
       ·linarith only[D,E,G,U,Xh,a8,b8,bad62,c,c2,d9,h3,j,m4,n,old62,plusaug24,plusaug41,pluscross67,r,v,x]
      ·linarith only[D,E,G,U,U4,a7,a8,b2,b8,bad62,c,c2,d8,d9,e5,m7,n,p,plusaug23,plusaug24,pluscross67,q,t,v,x]
    ·linarith only[D,E,E0,V,a7,a8,b2,b3,b8,bad62,c,c3,d2,d4,d9,j7,m7,n,pluscross67,pluspolar62,q,r,score62,v,x,x1]
  ·rcases pluscross67 with pluscross67|pluscross67
   ·linarith only[D,E,E0,Xh,a8,a9,b8,bad62,c,c2,d9,h3,j,m4,m7,n,old62,pluscross67,r,score62,v,x]
   ·rcases e8 with e8|e8
    ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
     ·linarith only[plusaug23,plusboost63]
     ·rcases R4 with R4|R4
      ·linarith only[R4,d9,e7,m4,pluscross67]
      ·rcases t7 with t7|t7
       ·linarith only[E,E0,F,R4,a8,a9,b8,bad62,c,c6,d9,j,m4,m7,n,old62,plusboost63,pluscross67,r,t7,v,x1]
       ·rcases p0 with p0|p0
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·rcases U4 with U4|U4
          ·rcases plusaug70 with plusaug70|plusaug70
           ·linarith only[E,E0,F,a7,a8,b3,b8,bad62,c,c0,c6,e8,h3,j7,m4,m7,n,old62,p,plusadv12,plusaug70,plusboost63,pluscross67,t,t7,v]
           ·rcases C with C|C
            ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
             ·linarith only[C,E0,F,a7,b3,d8,d9,e8,m4,p0,plusaug70,plusord66,r,t7]
             ·linarith only[C,D,a7,a8,b3,b8,bad62,c,c2,c6,d8,e8,h3,m4,n,old62,plusadv12,plusboost63,plusord66,q,t7,x,x1]
             ·linarith only[Q9,R4,U4,d9,plusord66]
             ·linarith only[E,E0,G,R4,U,a8,b8,bad62,c,c2,c6,h3,j,m4,n,old62,plusadv12,plusaug20,plusboost63,pluscross67,plusord66,v,x1]
             ·linarith only[C,E0,I,R4,a7,a8,b3,b8,bad62,c,c2,c6,d8,e8,h3,n,old62,plusadv12,plusboost63,pluscross67,plusord66,t7,x,x1]
             ·linarith only[A,C,D,a7,a8,b3,b8,bad62,c,c2,c6,d8,e8,h3,m4,n,old62,plusadv12,plusboost63,plusord66,q,t7,x,x1]
             ·linarith only[C,D,E0,a7,a8,b3,b8,bad62,c,c6,d8,d9,e8,h3,j7,m4,n,p,p0,plusboost63,plusord66,t7,x,x1]
            ·linarith only[C,E,E0,G,a7,d8,d9,e8,m4,p0,plusaug70,t7]
          ·linarith only[D,E0,U4,a7,a8,b3,b8,bad62,c,c2,c6,d9,e5,e8,j7,m4,old62,p,p0,plusadv12,plusboost63,t,t7,x]
         ·linarith only[E0,F,a5,a7,a8,b3,b8,bad62,c,c4,c6,d8,d9,e8,j7,m4,p,p0,plusadv12,plusboost63,t,t7,x]
         ·linarith only[E,E0,G,R4,U,a7,a8,b3,b8,bad62,c,c2,c6,d9,e8,h3,j7,m4,m7,n,p,p0,plusadv12,plusboost63,t,t7,v]
         ·linarith only[D,E,E0,G,R4,U,a7,b3,bad62,c,c6,d9,e8,j7,n,old62,p,p0,plusadv12,pluscross67,r,score62,t7,v]
        ·rcases C with C|C
         ·rcases s8 with s8|s8
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·linarith only[C,D,a7,a8,b3,b8,bad62,c,c2,c6,d8,e8,h3,m4,n,old62,plusadv12,plusboost63,q,s8,t7,x,x1]
           ·linarith only[C,F,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,e8,m4,n,p,plusadv12,plusboost63,s8,t7,x,x1]
           ·linarith only[C,E,E0,G,R4,U,a8,b3,b8,bad62,c,c2,d9,h3,j,m4,m7,n,p,plusadv12,plusboost63,s8,v,x]
           ·linarith only[D,E,F,G,Q9,R4,U,a7,a8,b8,bad62,c,c6,d8,e5,m4,n,old62,plusadv12,plusboost63,pluscross67,r,s8,t7,v,x1]
          ·linarith only[C,E,E0,G,R4,U,a7,b3,bad62,c,d8,d9,e8,h,m4,n,p,plusboost63,s8,t7,v]
         ·linarith only[C,E,E0,G,R4,U,a7,b3,bad62,c,c6,d8,d9,j7,m4,n,p,p0,plusboost63,r,t7,v,x1]
     ·linarith only[E0,F,a8,b8,bad62,c,c6,d9,j,m4,old62,p,plusboost63,pluscross67,score62,t,x,x1]
     ·linarith only[D,E,E0,F,G,U,a8,b8,bad62,c,d9,h3,j,m4,n,p,plusaug23,plusboost63,pluscross67,t,v,x]
    ·linarith only[E,E0,G,U,V,bad62,c,c3,c6,d9,e8,m4,n,pluscross67,r,score62,v,x,x1]
 ·rcases pluscross67 with pluscross67|pluscross67
  ·linarith only[A,D,E,E0,I,L,V,Xh,a5,a8,a9,b8,bad62,c,c2,d9,h3,j,m7,n,pluscross67,score62,v]
  ·rcases s8 with s8|s8
   ·linarith only[D,E,E0,G,U,a8,b8,bad62,c,c2,h3,j,m4,n,old62,p,plusaug23,pluscross67,q,s8,t,v]
   ·rcases e8 with e8|e8
    ·rcases J7 with J7|J7
     ·linarith only[A,D,E,I,J7,L,a7,a8,a9,b8,bad62,c,c2,c4,d8,e8,h3,m7,p,plusaug23,pluscross67,q,score62,v]
     ·rcases t7 with t7|t7
      ·linarith only[E,E0,L,V,a9,bad62,c,d9,j,m7,n,pluscross67,s8,score62,t7,v,x]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases U4 with U4|U4
        ·linarith only[E,E0,G,U,U4,W,a7,bad62,c,d8,e8,h,h3,m4,n,old62,pluscross67,pluspolar62,q,s8,score62,v,x]
        ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
         ·rcases C with C|C
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[A,C,D,E,E0,G,I,L,U,U4,b3,bad62,c,e5,h3,j,m7,n,p,plusaug24,pluscross67,plusord66,q,s8,v]
           ·linarith only[F,plusaug24,plusord66]
          ·linarith only[A,C,D,E,E0,G,I,L,U4,Xh,a7,b3,bad62,c,c0,c6,e5,e8,h3,j7,n,p,pluscross67,plusord66,pluspolar62,s8,t7]
         ·linarith only[D,E,E0,G,U,U4,bad62,c,c2,e5,h3,j,m4,n,p,plusaug23,pluscross67,plusord66,q,s8,t,v]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases C with C|C
           ·linarith only[C,D,E,E0,G,L,U,a8,b3,b8,bad62,c,c2,d9,j,m7,n,p,plusaug24,pluscross67,plusord66,q,v,x]
           ·linarith only[C,D,E,E0,G,J7,L,a7,a8,b3,b8,bad62,c,c0,c6,d9,e8,j7,m4,n,p,plusaug24,pluscross67,plusord66,pluspolar62,t7]
          ·linarith only[D,E,E0,G,U,bad62,c,c2,d9,j,n,p,plusaug23,plusaug24,pluscross67,plusord66,q,s8,t,v,x]
         ·linarith only[A,D,E,G,I,L,U,U4,a8,b8,bad62,c,c2,e5,h3,j,n,old62,p,pluscross67,plusord66,q,score62,v]
         ·rcases f5 with f5|f5
          ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
           ·linarith only[D,E,E0,G,I,L,U,Xh,bad62,c,d9,f5,h3,j,n,plusaug42,pluscross67,plusord66,q,s8,t,v]
           ·linarith only[D,E,E0,G,I,L,U,V,a8,b8,bad62,c,c2,d9,f5,j,n,plusaug42,pluscross67,plusord66,score62,v]
           ·rcases C with C|C
            ·rcases plusaug24 with plusaug24|plusaug24
             ·linarith only[C,D,E,E0,G,I,L,U,a8,b3,b8,bad62,c,c2,d9,f5,j,m7,n,plusaug24,plusaug42,pluscross67,plusord66,q,v]
             ·linarith only[C,D,E,E0,G,I,U,b3,bad62,c,c2,f5,h3,j,n,plusaug23,plusaug24,plusord66,pluspolar62,q,s8,v]
            ·linarith only[C,D,E,E0,G,I,J7,L,a7,a8,b3,b8,bad62,c,c0,c6,d9,e8,f5,j7,n,plusaug23,pluscross67,plusord66,pluspolar62,s8,t7]
          ·linarith only[D,E,G,L,U,V,a8,b8,bad62,c,c2,d9,f5,h3,j,n,p,pluscross67,q,r,score62,v]
         ·linarith only[A,D,E,E0,G,U,U4,bad62,c,c2,e5,h3,j,m4,n,p,plusaug23,pluscross67,plusord66,q,s8,t,v]
         ·rcases C with C|C
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[C,E,E0,G,L,U,a5,b3,bad62,c,d9,j,m4,m7,n,p,plusaug24,plusord66,s8,v,x]
           ·linarith only[C,D,E,E0,a7,b3,bad62,c,c2,d8,h3,m4,m7,n,p,plusaug23,plusaug24,plusord66,q,s8,v]
          ·linarith only[A,C,D,E,E0,G,I,L,Xh,a5,a7,b3,bad62,c,c0,c6,d9,e8,j7,m4,n,p,plusord66,s8,t7,x]
       ·rcases plusaug70 with plusaug70|plusaug70
        ·linarith only[A,D,E,E0,G,I,L,U,V,bad62,c,c0,d9,h3,j,n,p,plusaug70,pluscross67,pluspolar62,s8,score62,t7,v]
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·rcases C with C|C
          ·linarith only[C,D,E,E0,G,L,U,a7,b3,bad62,c,c6,d9,e8,h3,j7,m7,n,p,plusaug42,plusaug70,pluscross67,pluspolar62,s8,score62,v]
          ·linarith only[A,C,D,E,E0,G,I,L,a7,b3,bad62,c,c6,d9,e8,j7,n,p,plusaug42,plusaug70,pluscross67,pluspolar62,q,s8,score62,x]
         ·linarith only[A,D,E,E0,G,I,U,V,a8,b8,bad62,c,c2,d9,j,m4,n,plusaug42,pluscross67,r,score62,v]
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·rcases C with C|C
           ·linarith only[C,D,E,E0,G,L,U,a7,b3,bad62,c,c6,d9,e8,h3,j7,m7,n,p,plusaug70,pluscross67,plusord66,pluspolar62,s8,score62,v]
           ·linarith only[A,C,D,E,E0,G,I,L,a7,b3,bad62,c,c6,d9,e8,j7,n,p,plusaug70,pluscross67,plusord66,pluspolar62,q,s8,score62,t7]
          ·linarith only[D,E,E0,G,U,bad62,c,c2,h3,j,m4,n,old62,p,plusaug23,pluscross67,plusord66,q,s8,t,v]
          ·rcases C with C|C
           ·linarith only[C,D,E,E0,G,L,U,a7,a8,b3,b8,bad62,c,c2,c6,d9,e8,j7,n,p,plusaug23,pluscross67,plusord66,pluspolar62,score62,t7,v]
           ·linarith only[C,D,E,E0,G,J7,L,U,a8,b8,bad62,c,c2,d9,j,m4,n,p,plusaug23,pluscross67,plusord66,pluspolar62,t7,v]
          ·rcases U4 with U4|U4
           ·linarith only[D,E,G,U,U4,W,a7,b3,bad62,c,c2,c6,e8,h,h3,j7,m4,n,old62,plusaug42,plusaug70,pluscross67,plusord66,pluspolar62,s8,score62,v]
           ·linarith only[A,D,E,G,I,L,U,U4,a8,b8,bad62,c,c2,e5,h3,j,n,old62,p,pluscross67,plusord66,q,score62,v]
          ·rcases f5 with f5|f5
           ·rcases C with C|C
            ·linarith only[C,D,E,E0,G,I,L,U,a7,a8,b3,b8,bad62,c,c2,c6,d9,e8,f5,j7,n,plusaug23,plusaug42,pluscross67,plusord66,pluspolar62,t7,v]
            ·linarith only[C,D,E,E0,G,I,J7,L,U,a8,b8,bad62,c,c0,d9,f5,j,n,plusaug23,plusaug42,pluscross67,plusord66,pluspolar62,t7,v]
           ·linarith only[D,E,G,L,U,V,a8,b8,bad62,c,c2,d9,f5,h3,j,n,p,pluscross67,q,r,score62,v]
          ·linarith only[A,D,E,E0,G,U,Xh,bad62,c,c2,h3,j,m4,n,old62,p,pluscross67,plusord66,q,s8,t,v]
          ·rcases C with C|C
           ·linarith only[C,D,E0,L,a5,a7,a8,b3,b8,bad62,c,c6,d9,e8,j7,m4,n,p,plusaug23,plusord66,pluspolar62,s8,t7,x]
           ·linarith only[C,E,E0,G,L,a5,a7,b3,bad62,c,c6,d9,e8,j7,m4,n,p,plusaug70,plusord66,s8,score62,t7,x]
    ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
     ·linarith only[d4,e8,plusord66]
     ·linarith only[c3,e8,plusord66]
     ·linarith only[D,E,E0,G,L,U,Xh,a8,b8,bad62,c,c2,d9,e8,n,p,pluscross67,plusord66,q,t,v,x]
     ·linarith only[A,D,E,G,I,U,V,a8,b8,bad62,c,c2,e8,h3,m4,n,pluscross67,plusord66,q,r,score62,v,x]
     ·rcases f5 with f5|f5
      ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
       ·linarith only[d4,e8,plusaug42]
       ·linarith only[D,E,E0,G,I,L,U,V,a8,b8,bad62,c,c2,d9,e8,n,p,plusaug42,pluscross67,plusord66,r,score62,v]
       ·linarith only[D,E,E0,G,I,L,U,Xh,a8,b8,bad62,c,c2,d9,e8,f5,n,plusaug42,pluscross67,plusord66,q,t,v]
      ·linarith only[D,E,G,L,U,V,a8,b8,bad62,c,c2,d9,e8,f5,h3,n,p,pluscross67,q,r,score62,v]
     ·linarith only[A,c3,e8,plusord66]
     ·linarith only[E,E0,G,L,U,Xh,a5,a8,b8,bad62,c,d4,d9,e8,m4,n,p,plusord66,t,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part42 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases m4 with m4|m4
 ·exact tree67NqCross_part41 L V F c2 j c3 d4 b2 d9 h3 a9 h p e7 I a5 A G q x r b8 a8 t c c0 D a7 c4 n b3 E d8 C Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·rcases pluscross67 with pluscross67|pluscross67
  ·linarith only[A,D,E,I,Q9,Xh,a8,a9,b2,b8,bad62,c,c2,d9,e5,j,m4,m7,n,pluscross67,r,t,v,x]
  ·linarith only[A,D,E,G,I,Q9,U,Xh,a0,a8,b2,b8,bad62,c,c2,e5,j,m4,n,plusaug23,pluscross67,t,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part43 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases j7 with j7|j7
 ·rcases t7 with t7|t7
  ·linarith only[E,G,U,Xh,b1,b4,bad62,c,d2,d8,d9,h,j,j7,k1,n,p,q,r,t,t7,v,x]
  ·rcases C with C|C
   ·linarith only[C,d2,d8,j7]
   ·rcases x1 with x1|x1
    ·linarith only[C,E,G,L,U,a5,a7,b4,bad62,c,c3,d2,d8,d9,e2,h,j7,n,q,r,score62,v,x,x1]
    ·rcases m4 with m4|m4
     ·rcases U4 with U4|U4
      ·rcases pluscross67 with pluscross67|pluscross67
       ·linarith only[D,E,M,Q9,U4,V,Xh,a8,b1,b4,b8,bad62,c,c0,d8,d9,h3,j,j7,m4,m7,old62,pluscross67,t,t7,v,x1]
       ·rcases e8 with e8|e8
        ·rcases plusaug70 with plusaug70|plusaug70
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[E,F,G,M,U,U4,V,W,Xh,bad62,c,c1,h,h3,j,m4,n,plusaug41,plusaug70,pluscross67,r,score62,v]
          ·linarith only[E,F,G,M,U,U4,W,a7,b4,bad62,c,c0,c4,d2,d8,e8,h3,j7,m4,old62,p,plusaug41,plusaug70,pluscross67,score62,t,v]
          ·linarith only[C,E,F,G,U,U4,V,W,Xh,a7,b4,bad62,c,c0,c1,d2,d8,d9,e8,h3,j7,m4,n,plusaug41,pluscross67,v,x]
         ·linarith only[A,C,E,G,I,L,M,U4,W,Xh,a7,b4,bad62,c,c6,d8,d9,e8,j7,m4,n,plusaug70,pluscross67,x,x1]
        ·linarith only[E,G,U,U4,V,W,bad62,c,c3,c6,d9,e8,h3,m4,n,pluscross67,r,score62,v,x,x1]
      ·rcases E0 with E0|E0
       ·rcases pluscross67 with pluscross67|pluscross67
        ·linarith only[D,E,E0,M,U4,V,Xh,a8,b1,b4,b8,bad62,c,c0,d8,d9,e5,j,j7,m4,m7,n,old62,pluscross67,t7,v,x1]
        ·linarith only[C,E,E0,G,L,U,U4,a7,a8,b4,b8,bad62,c,c0,c1,c6,d4,d8,d9,e5,j7,m4,n,pluscross67,r,score62,v,x1]
       ·rcases e8 with e8|e8
        ·rcases s8 with s8|s8
         ·linarith only[C,D,E,E0,F,G,M,U4,a8,b8,bad62,c,c0,e5,h3,j,m4,n,p,plusaug23,q,s8]
         ·rcases plusaug70 with plusaug70|plusaug70
          ·rcases pluscross67 with pluscross67|pluscross67
           ·linarith only[A,D,E0,I,M,b1,b4,bad62,c,c0,c1,d2,h3,j,j7,m4,old62,p,plusaug70,pluscross67,score62,t,t7]
           ·linarith only[A,C,D,E,E0,G,I,L,U,U4,bad62,c,c0,c1,e5,h3,j,n,p,plusaug70,pluscross67,s8,score62,v]
          ·linarith only[C,E,G,L,M,a5,a7,b4,bad62,c,d2,d8,d9,e8,j7,m4,n,p,plusaug23,plusaug70,x,x1]
        ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
         ·linarith only[d4,e8,plusord66]
         ·linarith only[c3,e8,plusord66]
         ·linarith only[C,D,E,E0,G,L,U,a8,b8,bad62,c,c0,c2,d9,e8,n,p,plusaug23,plusord66,q,v,x]
         ·linarith only[A,C,E,G,I,L,U,U4,a7,a8,b4,b8,bad62,c,c0,c3,d2,d4,d8,e5,h3,j7,n,p,plusaug23,plusord66,q,v]
         ·linarith only[C,D,E,E0,G,I,L,U,a7,a8,b4,b8,bad62,c,c0,c3,d2,d4,d8,d9,j7,n,p,plusaug23,plusord66,q,v]
         ·linarith only[A,c3,e8,plusord66]
         ·linarith only[A,C,E,E0,G,I,L,U,a5,a8,b8,bad62,c,c0,d4,d9,e8,m4,n,p,plusord66,score62,v,x]
     ·linarith only[A,C,D,E,G,I,M,a0,a7,b4,bad62,c,c0,c1,c2,c3,d2,d8,h,j7,m4,n,p,plusaug23,x]
 ·exact tree67NqCross_part42 L V F c2 j c3 d4 b2 d9 a0 h3 a9 h p e7 I a5 A G q x r b8 a8 t c c0 D a7 c4 n b3 E d8 C Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part44 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases U4 with U4|U4
 ·rcases pluscross67 with pluscross67|pluscross67
  ·linarith only[D,E,U4,W,Xh,a7,a8,a9,b8,bad62,c,c0,d8,d9,h3,j,m4,m7,n,old62,pluscross67,r,score62,v,x]
  ·rcases e8 with e8|e8
   ·rcases C with C|C
    ·rcases E0 with E0|E0
     ·rcases R4 with R4|R4
      ·linarith only[R4,d9,e7,m4,pluscross67]
      ·rcases s8 with s8|s8
       ·rcases j7 with j7|j7
        ·linarith only[C,D,E,G,M,U,a8,b1,b3,b8,bad62,c,c0,c6,d9,h3,j,j7,m4,n,p,plusaug23,pluscross67,r,s8,v,x1]
        ·rcases t7 with t7|t7
         ·linarith only[E,F,R4,a8,a9,b8,bad62,c,c6,d9,j,m7,n,old62,p,pluscross67,q,s8,score62,t7,v,x1]
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[C,E,a5,a7,a8,b3,b8,bad62,c,c0,c2,c6,d8,e8,h3,j7,m4,m7,n,old62,plusadv12,plusaug23,q,s8,t7,v]
          ·linarith only[C,F,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c6,d8,d9,e8,j7,m4,n,old62,p,plusadv12,s8,score62,t7,x]
          ·linarith only[C,E,E0,R4,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,h3,j,j7,m4,m7,n,plusadv12,plusaug23,pluscross67,s8,t7,v]
          ·linarith only[D,E,F,G,Q9,R4,U,U4,bad62,c,c6,h,j,m4,n,old62,plusadv12,pluscross67,r,s8,score62,v,x1]
       ·linarith only[C,E,E0,G,R4,U,b3,bad62,c,c6,d9,h,j,m4,m7,n,p,r,s8,score62,v,x1]
     ·linarith only[D,E,E0,G,U,U4,W,a7,a8,b8,bad62,c,c0,d8,h3,j,m4,n,old62,pluscross67,q,r,score62,v,x]
    ·rcases plusaug70 with plusaug70|plusaug70
     ·rcases s8 with s8|s8
      ·linarith only[C,D,E,F,G,a8,b8,bad62,c,c0,c6,d9,h3,j,m4,n,p,plusaug23,pluscross67,r,s8,x1]
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·linarith only[E,F,G,M,U,U4,V,W,Xh,bad62,c,c1,h,h3,j,m4,n,plusaug41,plusaug70,pluscross67,s8,score62,v]
       ·linarith only[E,F,G,M,U,U4,W,bad62,c,c0,h3,j,m4,n,old62,p,plusaug41,plusaug70,pluscross67,s8,score62,t,v]
       ·linarith only[D,E,G,M,U,U4,V,W,Xh,bad62,c,c0,d9,h,h3,j,m4,n,plusaug41,plusaug70,pluscross67,s8,v]
     ·linarith only[C,E,G,U,U4,W,a7,bad62,c,c6,d8,d9,h3,m4,n,plusaug70,pluscross67,r,score62,v,x,x1]
   ·linarith only[E,G,U,U4,V,W,bad62,c,c3,c6,d9,e8,h3,m4,n,pluscross67,r,score62,v,x,x1]
 ·rcases pluscross67 with pluscross67|pluscross67
  ·linarith only[D,E,L,U4,V,a5,a7,a8,a9,b8,bad62,c,c0,d8,d9,e5,j,m4,m7,n,pluscross67,r,score62,v,x]
  ·rcases C with C|C
   ·rcases t7 with t7|t7
    ·linarith only[D,E,F,U4,V,a8,a9,b8,bad62,c,d9,e5,j,m4,m7,n,old62,pluscross67,r,score62,t7,v,x]
    ·rcases j7 with j7|j7
     ·rcases plusaug70 with plusaug70|plusaug70
      ·linarith only[A,C,D,I,L,M,U4,a8,b1,b3,b8,bad62,c,c0,d2,d9,e5,j,j7,m4,n,p,plusaug70,pluscross67,r,score62]
      ·rcases E0 with E0|E0
       ·linarith only[C,D,E,E0,G,U,U4,a8,b1,b3,b8,bad62,c,c0,c2,c6,d9,e5,j,j7,m4,n,pluscross67,r,score62,v,x,x1]
       ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
        ·linarith only[C,D,E0,L,M,U4,a8,b1,b3,b8,bad62,c,d8,e5,h3,j,j7,n,p,plusaug23,plusaug70,pluscross67,plusord66,x1]
        ·linarith only[C,D,E,E0,G,U,U4,a8,b3,b8,bad62,c,c2,d2,d8,e5,h3,j,j7,m4,n,p,plusaug23,plusaug70,pluscross67,plusord66,q,v]
        ·linarith only[C,D,E0,L,M,a8,b1,b3,b8,bad62,c,c2,c6,d9,j,j7,m4,n,p,plusaug23,pluscross67,plusord66,x1]
        ·linarith only[A,C,D,E,G,I,L,U,U4,a8,b3,b8,bad62,c,c2,d2,d8,e5,h3,j,j7,n,p,plusaug70,pluscross67,plusord66,q,score62,v]
        ·rcases J7 with J7|J7
         ·linarith only[D,I,J7,L,a7,a8,b8,bad62,c,c0,c2,c6,d8,d9,h3,j,p,pluscross67,plusord66,r,score62,x1]
         ·rcases p0 with p0|p0
          ·linarith only[C,D,E,G,I,J7,U,a8,b1,b3,b8,bad62,c,c0,c2,h3,j,j7,n,p,p0,plusaug70,pluscross67,plusord66,r,score62,v,x1]
          ·linarith only[C,D,E,E0,G,I,J7,L,U,a7,a8,b3,b8,bad62,c,c2,d8,d9,j7,n,p,p0,pluscross67,plusord66,r,score62,v,x1]
        ·linarith only[A,C,D,E,E0,G,U,U4,a8,b3,b8,bad62,c,c2,d2,d8,e5,h3,j,j7,m4,n,p,plusaug23,plusaug70,pluscross67,plusord66,q,v]
        ·linarith only[C,D,E0,L,M,a5,a8,b1,b3,b8,bad62,c,d8,d9,j,j7,m4,n,plusaug23,plusaug70,plusord66,q,x,x1]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases E0 with E0|E0
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·linarith only[C,E0,U4,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,e5,j7,m4,n,p,plusadv12,pluscross67,r,score62,t7,x,x1]
        ·linarith only[C,D,E0,U4,a7,a8,b3,b8,bad62,c,c6,d4,d8,d9,e5,j7,m4,n,p,plusadv12,r,score62,t7,x,x1]
        ·linarith only[C,E,E0,G,U,U4,Xh,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,e5,e7,j7,m4,n,plusadv12,pluscross67,t7,v,x]
        ·linarith only[C,D,E,G,U,a7,b2,b3,bad62,c,c6,d4,d8,d9,h,j7,m4,n,p,plusadv12,pluscross67,r,score62,t7,v,x1]
       ·rcases e8 with e8|e8
        ·rcases p0 with p0|p0
         ·rcases s8 with s8|s8
          ·linarith only[C,D,E,E0,G,U,U4,a8,b3,b8,bad62,c,e5,h3,j,m4,m7,n,p,plusaug23,pluscross67,pluspolar62,q,s8,v]
          ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
           ·linarith only[C,D,E,L,U4,a7,b3,bad62,c,c6,e5,e8,h3,j7,m7,n,p,p0,plusaug23,pluscross67,plusord66,pluspolar62,s8,score62,t7,v]
           ·linarith only[C,D,E,E0,G,U,U4,a7,b3,bad62,c,c2,c6,d8,e5,h3,j7,m4,n,p,plusaug23,pluscross67,plusord66,pluspolar62,q,s8,v]
           ·linarith only[C,D,E,E0,G,L,U,a7,b3,bad62,c,c0,c6,d9,e8,j7,m4,n,p,p0,plusaug23,pluscross67,plusord66,s8,t7,v]
           ·linarith only[A,C,D,E,G,I,L,U,U4,a8,b3,b8,bad62,c,c2,e5,h3,j,n,p,pluscross67,plusord66,pluspolar62,q,score62,v]
           ·rcases f5 with f5|f5
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·linarith only[C,D,E,E0,G,I,L,U,U4,a7,b3,bad62,c,c6,e5,e8,f5,h3,j7,n,p0,plusaug42,pluscross67,plusord66,s8,score62,t7,v]
             ·linarith only[C,D,E,E0,G,I,L,U,a7,a8,b3,b8,bad62,c,c0,c6,d9,h3,j7,n,p0,plusaug42,pluscross67,plusord66,pluspolar62,r,score62,v]
             ·linarith only[C,D,E0,I,L,a7,b3,bad62,c,c0,c6,d9,e8,f5,j7,n,p0,plusaug23,plusaug42,pluscross67,plusord66,pluspolar62,s8,t7]
            ·linarith only[D,E,G,U,V,a8,b8,bad62,c,c0,d9,f5,h3,j,n,p,p0,pluscross67,q,r,s8,score62,v]
           ·linarith only[A,C,D,E,E0,G,U,U4,a7,b3,bad62,c,c2,c6,d8,e5,h3,j7,m4,n,p,plusaug23,pluscross67,plusord66,pluspolar62,q,s8,v]
           ·linarith only[C,E0,L,a5,a7,b3,bad62,c,c6,d9,e8,j7,m4,n,p,p0,plusord66,s8,score62,t7,x]
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[A,C,D,E,E0,G,I,L,U,a7,a8,b3,b8,bad62,c,d8,d9,e8,h3,n,p,p0,pluscross67,plusord66,pluspolar62,score62,v]
          ·linarith only[C,D,E,E0,G,U,a7,a8,b3,b8,bad62,c,c2,d8,d9,e8,h3,m4,n,p,p0,plusaug23,pluscross67,plusord66,pluspolar62,v]
          ·linarith only[C,D,E,E0,G,L,U,a7,a8,b3,b8,bad62,c,c2,d8,d9,e8,m4,n,p,p0,plusaug23,pluscross67,plusord66,pluspolar62,v]
          ·linarith only[A,C,D,E,G,I,L,U,a7,a8,b3,b8,bad62,c,c2,d8,e8,h3,n,p,p0,pluscross67,plusord66,pluspolar62,r,score62,v]
          ·linarith only[C,D,E,E0,G,I,L,U,a7,a8,b3,b8,bad62,c,c2,d8,d9,e8,n,p,p0,pluscross67,plusord66,pluspolar62,r,score62,v]
          ·linarith only[A,C,D,E,E0,G,U,a7,a8,b3,b8,bad62,c,c2,d8,d9,e8,h3,m4,n,p,p0,plusaug23,pluscross67,plusord66,pluspolar62,v]
          ·linarith only[C,D,E,E0,G,L,U,a7,a8,b2,b3,b8,bad62,c,d8,d9,e8,m4,n,p0,plusaug23,pluscross67,plusord66,t7,v,x]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·linarith only[d4,e8,plusaug42]
          ·linarith only[A,C,D,E,E0,G,I,L,U,a8,b3,b8,bad62,c,c2,d9,e8,h3,n,plusaug24,plusaug42,pluscross67,pluspolar62,r,v]
          ·rcases f5 with f5|f5
           ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
            ·linarith only[d4,e8,plusord66]
            ·linarith only[c3,e8,plusord66]
            ·linarith only[C,D,E,E0,G,L,U,a8,b3,b8,bad62,c,c2,d9,e8,m7,n,p,plusaug24,pluscross67,plusord66,q,v,x]
            ·linarith only[f5,h3,m4,plusaug42,plusord66]
            ·linarith only[C,D,E,E0,G,I,L,U,a8,b3,b8,bad62,c,c2,d9,e8,f5,m7,n,plusaug24,plusaug42,pluscross67,plusord66,q,v]
            ·linarith only[A,c3,e8,plusord66]
            ·linarith only[C,E,E0,L,a5,a8,b3,b8,bad62,c,c6,d4,d9,e8,m4,m7,n,p,plusaug24,plusord66,v,x,x1]
           ·linarith only[D,E,G,L,U,V,a8,b8,bad62,c,c2,d9,e8,f5,h3,n,p,pluscross67,q,r,score62,v]
         ·linarith only[c3,e8,plusaug24]
      ·rcases s8 with s8|s8
       ·linarith only[C,D,E,G,U,U4,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,e5,j7,m4,m7,n,p,plusaug23,pluscross67,s8,t7,v]
       ·rcases E0 with E0|E0
        ·rcases R4 with R4|R4
         ·linarith only[R4,d9,e7,m4,pluscross67]
         ·linarith only[C,D,E,E0,G,R4,U,a7,b2,b3,bad62,c,c2,c6,d9,h,j7,m4,n,pluscross67,pluspolar62,s8,score62,t7,v,x1]
        ·rcases plusaug70 with plusaug70|plusaug70
         ·linarith only[A,C,D,E,E0,G,I,L,U,U4,b3,bad62,c,c0,e5,h3,j,n,p,plusaug70,pluscross67,pluspolar62,s8,score62,t7,v]
         ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
          ·linarith only[C,D,E,E0,G,L,U,a7,b3,bad62,c,c6,d4,d9,h3,j7,m7,n,p,plusaug70,pluscross67,plusord66,pluspolar62,s8,score62,v]
          ·linarith only[C,D,E,E0,G,U,U4,a7,b3,bad62,c,c2,c6,e5,h3,j7,n,p,plusaug23,plusaug70,pluscross67,plusord66,pluspolar62,q,s8,v]
          ·linarith only[C,D,E,E0,G,L,U,a7,a8,b3,b8,bad62,c,c2,c6,d9,j7,m7,n,p,plusaug23,pluscross67,plusord66,pluspolar62,t7,v]
          ·linarith only[A,C,D,E,G,I,L,U,U4,a8,b3,b8,bad62,c,c2,e5,h3,j,n,p,plusaug70,pluscross67,plusord66,pluspolar62,q,score62,v]
          ·rcases p0 with p0|p0
           ·rcases e8 with e8|e8
            ·rcases f5 with f5|f5
             ·linarith only[C,D,E0,I,L,a7,b3,bad62,c,c0,c6,d9,e8,f5,j7,n,p0,plusaug70,pluscross67,plusord66,pluspolar62,s8,score62,t7]
             ·linarith only[D,E,G,U,V,a8,b8,bad62,c,c0,d9,f5,h3,j,n,p,p0,pluscross67,q,r,s8,score62,v]
            ·linarith only[E,E0,G,I,U,V,bad62,c,c0,c3,d4,d9,e8,h,n,p,p0,pluscross67,plusord66,q,s8,score62,v]
           ·rcases plusaug24 with plusaug24|plusaug24
            ·linarith only[C,D,E,E0,G,I,L,U,a7,a8,b3,b8,bad62,c,c2,c6,d8,d9,n,p,p0,plusaug24,pluscross67,plusord66,pluspolar62,r,v,x1]
            ·linarith only[C,D,E,E0,G,U,U4,a7,b3,bad62,c,c2,c3,c6,d8,e5,h3,j7,n,p,p0,plusaug23,plusaug24,pluscross67,pluspolar62,s8,v]
          ·linarith only[A,C,D,E,E0,G,U,U4,a7,b3,bad62,c,c2,c6,e5,h3,j7,n,p,plusaug23,plusaug70,pluscross67,plusord66,pluspolar62,q,s8,v]
          ·linarith only[C,D,E,E0,L,a5,a7,a8,b3,b8,bad62,c,c6,d9,j7,m4,m7,n,p,plusaug23,plusord66,pluspolar62,s8,t7,v,x]
   ·rcases E0 with E0|E0
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases R4 with R4|R4
      ·linarith only[R4,d9,e7,m4,pluscross67]
      ·linarith only[C,D,E,E0,G,R4,U4,a8,b8,bad62,c,c0,c1,c6,d9,e5,j,m4,n,plusaug24,pluscross67,r,x1]
     ·linarith only[C,D,E,E0,G,U4,a8,b8,bad62,c,c0,c6,d9,e5,j,m4,n,p,plusaug23,plusaug24,pluscross67,x1]
    ·rcases s8 with s8|s8
     ·linarith only[C,D,E,E0,F,G,U,U4,a8,b8,bad62,c,c0,e5,h3,j,m4,n,p,plusaug23,q,s8,v]
     ·rcases plusaug70 with plusaug70|plusaug70
      ·linarith only[A,C,D,E,E0,G,I,L,M,U4,bad62,c,c0,c1,e5,h3,j,n,p,plusaug70,pluscross67,s8,score62]
      ·rcases f5 with f5|f5
       ·rcases J7 with J7|J7
        ·rcases plusaug24 with plusaug24|plusaug24
         ·linarith only[A,D,I,J7,L,M,a7,a8,b8,bad62,c,c2,c6,d8,d9,h3,plusaug24,pluscross67,q,r,x,x1]
         ·linarith only[D,E0,J7,M,U4,a7,bad62,c,c2,c6,d8,e5,h3,p,plusaug23,plusaug24,plusaug70,pluscross67,q,s8,x1]
        ·rcases plusord66 with plusord66|plusord66|plusord66|plusord66|plusord66|plusord66|plusord66
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[A,C,D,E,E0,G,I,L,U,a7,bad62,c,d8,d9,h3,n,p,plusaug24,plusaug70,plusord66,q,s8,v]
          ·linarith only[F,plusaug24,plusord66]
         ·linarith only[C,D,E,E0,G,U,a7,bad62,c,c2,d8,h3,m4,n,p,plusaug23,plusaug70,plusord66,q,s8,v,x]
         ·linarith only[C,D,E,E0,G,J7,L,U,bad62,c,c0,c6,d9,j,m4,n,p,plusaug23,pluscross67,plusord66,s8,v,x1]
         ·linarith only[C,E,G,J7,h3,m4,n,plusaug70,plusord66]
         ·linarith only[C,D,E,E0,G,I,J7,L,U,bad62,c,c0,c6,d9,f5,j,n,plusaug23,pluscross67,plusord66,s8,v,x1]
         ·linarith only[A,C,D,E,E0,G,U,a7,bad62,c,c2,d8,h3,m4,n,p,plusaug23,plusaug70,plusord66,q,s8,v,x]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[C,E,E0,G,L,U,a5,bad62,c,d9,j,m4,n,p,plusaug24,plusaug70,plusord66,s8,v,x]
          ·linarith only[C,D,E,E0,G,U,a7,bad62,c,c2,d8,h3,m4,n,p,plusaug23,plusaug24,plusaug70,q,s8,v,x]
       ·linarith only[C,D,E,G,L,a8,b8,bad62,c,c0,c6,d9,f5,h3,j,n,p,plusaug70,pluscross67,q,r,score62,x1]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part45 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases x1 with x1|x1
 ·rcases C with C|C
  ·rcases E0 with E0|E0
   ·linarith only[C,D,E,E0,G,U,a5,a7,a8,b2,b3,b8,bad62,c,c2,c3,d2,d8,d9,m7,n,q,r,score62,v,x,x1]
   ·linarith only[D,E,E0,G,L,U,V,a5,a7,a8,b8,bad62,c,c2,c3,d2,d8,d9,n,p,q,r,score62,v,x1]
  ·linarith only[C,E,G,M,a5,a7,b2,bad62,c,d2,d8,d9,m4,n,q,r,score62,x,x1]
 ·exact tree67NqCross_part44 L V F c2 j c3 d4 b2 d9 h3 a9 h p e7 I a5 A G q x r b8 a8 t c1 c c0 D b1 a7 n b3 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part46 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases m4 with m4|m4
 ·exact tree67NqCross_part45 L V F c2 j c3 d4 b2 d9 h3 a9 h p e7 I a5 A G q x r b8 a8 t c1 c c0 D b1 a7 n b3 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 pluscross67 plusord66 pluspolar62 bad62
 ·rcases R4 with R4|R4
  ·rcases pluscross67 with pluscross67|pluscross67
   ·linarith only[A,D,E,I,R4,V,Xh,a8,a9,b2,b8,bad62,c,c2,d9,j,m7,n,plusaug8,pluscross67,r,v,x]
   ·linarith only[A,D,E,G,I,R4,U,V,Xh,a8,b2,b8,bad62,c,c2,d9,j,n,plusaug8,pluscross67,r,v,x]
  ·linarith only[A,D,E,G,I,Q9,R4,U,a0,a8,b8,bad62,c,c2,e5,j,m4,n,old62,p,plusaug23,t,v,x]

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part47 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases d8 with d8|d8
 ·exact tree67NqCross_part43 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·exact tree67NqCross_part46 L V F c2 j c3 d4 b2 d9 a0 h3 a9 h p e7 I a5 A G q x r b8 a8 t c1 c c0 D b1 a7 n b3 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusaug8 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part48 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases a8 with a8|a8
 ·exact tree67NqCross_part40 L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p I a5 A G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 Q9 R4 E0 U4 old62 score62 plusaug23 plusaug24 plusaug41 plusaug70 pluscross67 plusord66 pluspolar62 bad62
 ·exact tree67NqCross_part47 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusaug8 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part49 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases c with c|c|c
 ·rcases m4 with m4|m4
  ·rcases d8 with d8|d8
   ·rcases plusaug70 with plusaug70|plusaug70
    ·linarith only[E,G,M,U,Xh,bad62,c,c1,h,h3,j,m4,n,p,plusaug70,q,t,v,x]
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases J7 with J7|J7
      ·linarith only[E,G,J7,L,U,a7,bad62,c,d8,d9,e2,h,m4,m7,n,p,plusaug24,v,x]
      ·rcases C with C|C
       ·linarith only[C,E,J7,L,a7,b3,bad62,c,d8,d9,m4,m7,n,old62,p,r,score62,v,x]
       ·rcases x1 with x1|x1
        ·linarith only[C,E,G,J7,a7,bad62,c,c3,d2,d8,d9,e2,h,m4,m7,n,p,plusaug24,v,x,x1]
        ·linarith only[C,E,G,L,Xh,bad62,c,c6,d9,j,m4,n,old62,p,plusaug70,x,x1]
     ·linarith only[E,G,U,Xh,a7,bad62,c,c3,d8,d9,h,m4,m7,n,plusaug24,q,t,v,x]
   ·rcases plusaug70 with plusaug70|plusaug70
    ·linarith only[E,G,M,U,Xh,bad62,c,c1,d9,h,h3,j,m4,n,plusaug70,q,t,v,x]
    ·rcases x1 with x1|x1
     ·rcases e8 with e8|e8
      ·linarith only[E,G,M,Q9,U,V,Xh,a7,b2,bad62,c,d2,d8,d9,e5,e8,n,q,v,x,x1]
      ·rcases C with C|C
       ·linarith only[C,E,L,M,a7,b2,b3,bad62,c,d8,d9,e2,e8,h,m4,m7,n,q,r,score62,v,x]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[C,E,G,L,U,bad62,c,d2,d9,e2,e8,h,m4,n,p,plusaug24,v,x,x1]
        ·linarith only[c3,e8,plusaug24]
     ·rcases C with C|C
      ·linarith only[C,E,L,Xh,b3,bad62,c,c6,d9,j,m4,m7,n,old62,p,r,v,x,x1]
      ·linarith only[C,E,G,L,Xh,bad62,c,c6,d9,j,m4,n,old62,plusaug70,q,x,x1]
  ·linarith only[A,E,G,I,Q9,U,Xh,a0,b2,bad62,c,e5,h,j,m4,n,p,t,v,x]
 ·rcases x1 with x1|x1
  ·linarith only[E,G,U,V,Xh,a1,bad62,c,d2,d9,e2,h,j,k1,n,q,v,x,x1]
  ·rcases m4 with m4|m4
   ·rcases E0 with E0|E0
    ·rcases pluscross67 with pluscross67|pluscross67
     ·rcases plusaug70 with plusaug70|plusaug70
      ·linarith only[E,Xh,a1,a9,bad62,c,c1,c6,d9,h,h3,j,m4,m7,n,old62,plusaug70,pluscross67,v,x,x1]
      ·linarith only[E,L,Xh,a1,a9,bad62,c,c6,d9,e2,j,m4,m7,n,old62,plusaug70,pluscross67,v,x,x1]
     ·rcases R4 with R4|R4
      ·linarith only[R4,d9,e7,m4,pluscross67]
      ·rcases plusaug70 with plusaug70|plusaug70
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[E,F,G,M,R4,U,a1,bad62,c,c0,c1,h,h3,j,m4,n,old62,plusaug24,plusaug70,pluscross67,v]
        ·linarith only[E,F,G,U,Xh,a1,bad62,c,c0,c6,d9,h,h3,j,m4,n,old62,p,plusaug24,pluscross67,t,v,x1]
       ·linarith only[E0,R4,Xh,a1,bad62,c,c6,d9,h,j,m4,old62,p,plusaug70,t,x,x1]
    ·linarith only[A,D,E,E0,G,I,L,M,U,Xh,a1,a5,bad62,c,c0,d9,h3,j,n,p,q,t,v]
   ·linarith only[A,E,G,I,Q9,U,Xh,a1,b2,bad62,c,c1,d9,e5,h,j,m4,n,p,t,v,x]
 ·exact tree67NqCross_part48 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusaug8 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part50 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases D with D|D
 ·rcases a8 with a8|a8
  ·rcases c with c|c|c
   ·linarith only[D,E,L,Xh,a9,bad62,c,d9,e2,h,j,m7,n,old62,p,v,x]
   ·rcases plusaug70 with plusaug70|plusaug70
    ·linarith only[D,E,M,a1,a9,bad62,c,c1,h,h3,j,m7,n,old62,p,plusaug23,plusaug70,q,v,x]
    ·linarith only[D,E,L,Xh,a1,a9,bad62,c,d9,e2,h,j,m7,n,old62,p,plusaug70,v,x]
   ·linarith only[A,D,E,I,L,a5,a8,a9,b8,bad62,c,d9,j,m7,n,p,q,r,score62,t,v,x]
  ·rcases c with c|c|c
   ·linarith only[D,E,L,Xh,a9,bad62,c,d9,e2,h,j,m7,n,old62,p,v,x]
   ·rcases x1 with x1|x1
    ·linarith only[D,E,V,Xh,a1,bad62,c,d2,d9,e2,h,j,k1,m7,n,q,v,x,x1]
    ·linarith only[D,E,F,L,Xh,a1,a8,a9,bad62,c,c1,c6,d3,d9,h3,j,m7,n,old62,q,v,x,x1]
   ·linarith only[D,E,F,V,a5,a8,a9,b8,bad62,c,d9,j,m7,n,old62,p,q,r,score62,v,x]
 ·exact tree67NqCross_part49 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusaug8 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part51 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases c0 with c0|c0
 ·exact tree67NqCross_part38 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r b8 a8 t c1 c c0 D b1 a7 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·exact tree67NqCross_part50 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusaug8 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part52 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases v with v|v
 ·exact tree67NqCross_part32 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W v J7 f5 j7 e8 x1 m4 s8 t7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·exact tree67NqCross_part51 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusaug8 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NqCross_part53 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 rcases Q9 with Q9|Q9
 ·exact tree67NqCross_part1 L V F c2 j c3 d4 b2 d9 a0 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh d2 c6 W U v f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusaug20 plusaug23 plusaug41 plusaug70 plusaug8 plusboost63 pluscross67 pluspolar62 bad62
 ·exact tree67NqCross_part52 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusaug8 plusboost63 pluscross67 plusord66 pluspolar62 bad62

set_option maxHeartbeats 140000000 in
private theorem tree67NqCross {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC∨0≤ -2-yy-g+rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w:=by
 by_contra! bad62
 rcases m7 with m7|m7
 ·exact tree67NqCross_part53 L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 k1 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 C M Xh d2 c6 e5 W U v J7 f5 j7 e8 x1 m4 s8 t7 m7 p0 Q9 R4 E0 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug42 plusaug70 plusaug8 plusboost63 pluscross67 plusord66 pluspolar62 bad62
 ·linarith only[G,U,c8,m7]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67NqCross (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc)
 (common67:d+2*min g g₁≤P)
 (pole66:e=1→i=0→a=1→h=0→m≤1):
 0≤5*k-3*l-6*s+4*a+3*o-4*(a%2)+20*i-1*b+6*P-4*R+2*H+4*w:=by
 have old62:=row_q r pr
 simp only[grade] at old62
 have score62:=row62q r pr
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
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine tree67NqCross (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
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
 ·clear * - tx;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex r45;omega
 ·clear * - r45;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - common67;omega
 ·clear * - pole66 r0 r7;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
