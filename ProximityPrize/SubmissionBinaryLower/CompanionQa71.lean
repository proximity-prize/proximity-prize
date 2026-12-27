import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree71qa {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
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
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (a9:0≤ -2*l+4*i+3*m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (D:0≤ a-o-yy+R-g+zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (f8:0≤ -xr∨0≤ -yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (x:0≤ 1+w)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (B:0≤ -k∨0≤ -2+k)
 (rowX63:0≤ -d∨0≤ -1+d)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusqhero28:0≤ (0)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(2))
 (plusqhero29:0≤ (2)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(4))
 (plusqhero30:0≤ (4)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(6))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA):
 0≤8*k-4*l-3*s+5*d-1*o+45*i-18*b+4*yy-3*R+9*H+1*T+2*v+3*w:=by
 by_contra! bad62
 rcases f8 with f8|f8
 ·rcases P with P|P
  ·rcases E with E|E
   ·rcases plusaug30 with plusaug30|plusaug30
    ·rcases A with A|A
     ·linarith only[A,E,P,a0,a2,a9,b6,bad62,c2,d1,d6,f,f0,f8,h,h2,j,old62,plusaug30,plusv1,q,score62]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusqhero28 with plusqhero28|plusqhero28
       ·linarith only[P,b6,bad62,d1,d6,f,f8,h,h2,old62,plusaug24,plusaug30,plusqhero28,plusv1,q,score62,vb65,x]
       ·rcases a7 with a7|a7
        ·linarith only[E,F,P,a2,a7,b6,bad62,c2,c6,d1,d6,f,j,old62,plusaug24,plusaug30,plusqhero28,plusv1,q,vb65,x]
        ·linarith only[E,F,P,a2,a7,b6,bad62,c2,c6,d1,d6,f,f8,j,old62,plusaug24,plusaug30,plusqhero28,plusv1,q,vb65]
      ·rcases plusqhero28 with plusqhero28|plusqhero28
       ·rcases plusintA with plusintA|plusintA
        ·rcases K with K|K|K
         ·rcases b1 with b1|b1
          ·linarith only[A,E,K,M,a2,a4,b1,b9,bad62,c6,d1,h1,plusaug24,plusaug30,plusintA,plusqhero28,plusv1,q,u,vb65,x]
          ·linarith only[A,K,P,a4,b1,bad62,d6,f,h0,h2,plusaug24,plusaug30,plusv1,q,r,score62,u,vb65,x]
         ·linarith only[A,K,P,b6,bad62,f,f8,h0,h2,plusaug24,plusaug30,plusintA,plusv1,q,r,score62,u,vb65,x]
         ·linarith only[A,K,M,b6,bad62,f,f8,h1,h2,plusaug24,plusaug30,plusintA,plusqhero28,plusv1,q,score62,u,vb65,x]
        ·linarith only[A,F,P,a0,b6,bad62,d1,f,f8,old62,plusaug30,plusintA,plusqhero28,plusv1,q,score62,vb65,x]
       ·rcases B with B|B
        ·linarith only[B,E,F,P,a0,a2,bad62,c2,d1,d6,f,h2,j,plusaug30,plusqhero28,plusv1,q,score62,u,vb65]
        ·rcases plusaug42 with plusaug42|plusaug42
         ·linarith only[A,B,E,a0,a2,b6,bad62,d1,d6,f,f8,h2,j,plusaug30,plusaug42,plusqhero28,plusv1,q,score62,u,vb65]
         ·rcases K with K|K|K
          ·linarith only[A,B,E,K,P,a2,bad62,c2,d6,f,h2,j,plusaug24,plusaug30,plusv1,q,score62,u,vb65,x]
          ·linarith only[A,E,F,K,P,a2,b6,bad62,c2,f,f8,j,plusaug24,plusaug30,plusqhero28,plusv1,q,u,vb65,x]
          ·linarith only[A,E,F,K,P,a0,a2,b6,bad62,d1,f,f8,h2,j,plusaug30,plusaug42,plusv1,q,score62,u,vb65]
    ·rcases K with K|K|K
     ·linarith only[E,K,P,a0,a2,bad62,c2,d6,f,h,h0,h2,j,old62,plusaug29,plusaug30,plusv1,q,r,score62,x]
     ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
      ·linarith only[plusaug29,plusboost62]
      ·linarith only[K,P,a0,b6,bad62,d1,d6,f,f8,h,h2,old62,plusaug30,plusboost62,plusv1,q,score62,x]
      ·linarith only[K,P,a0,b6,bad62,d1,f,f8,h,h2,old62,plusaug29,plusaug30,plusboost62,plusv1,q,score62,x]
      ·linarith only[K,P,a0,a9,bad62,d6,f,h,h0,h2,plusaug29,plusaug30,plusboost62,plusv1,q,score62,x]
     ·linarith only[E,K,M,P,a0,a2,a9,b6,bad62,d1,f,f0,f8,h2,j,old62,plusaug29,plusaug30,plusv1,q,score62,u]
   ·rcases plusaug30 with plusaug30|plusaug30
    ·rcases A with A|A
     ·linarith only[A,D,E,P,a0,a9,bad62,c2,d1,d6,f,f0,h,h2,j,old62,plusaug30,plusv1,q,score62]
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases a7 with a7|a7
       ·linarith only[A,D,E,P,a7,b6,bad62,c2,d1,d6,f,h2,j,old62,plusaug24,plusaug30,plusv1,q,score62,vb65]
       ·linarith only[A,D,E,P,a7,b6,bad62,c2,d1,d6,f,f8,h2,j,old62,plusaug24,plusaug30,plusv1,q,score62,vb65]
      ·rcases B with B|B
       ·rcases plusintA with plusintA|plusintA
        ·linarith only[A,D,E,P,bad62,c2,d1,f,h0,h2,j,plusaug24,plusaug30,plusintA,plusv1,q,r,score62,u,vb65]
        ·linarith only[A,B,D,E,F,P,a0,bad62,c2,d1,f,j,old62,plusaug30,plusintA,plusv1,q,score62,vb65]
       ·linarith only[A,B,D,E,F,P,bad62,c2,d1,f,j,old62,plusaug24,plusaug30,plusv1,q,score62,u,vb65]
    ·rcases A with A|A
     ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
      ·linarith only[plusaug29,plusboost62]
      ·linarith only[D,E,P,a0,a9,bad62,c2,d1,d6,f,f0,h,h2,j,old62,plusaug30,plusboost62,plusv1,q,score62]
      ·linarith only[A,a0,h,plusaug26,plusboost62]
      ·linarith only[D,E,P,a0,a9,bad62,c2,d1,d6,f,h,h0,h2,j,plusaug29,plusaug30,plusboost62,plusv1,q,score62]
     ·linarith only[A,D,E,P,a0,bad62,c2,d1,f,h0,h2,j,old62,plusaug29,plusaug30,plusv1,q,r,score62,u]
  ·rcases plusred with plusred|plusred
   ·rcases A with A|A
    ·linarith only[A,a0,f0,h0,plusred]
    ·rcases E with E|E
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases e1 with e1|e1
       ·rcases B with B|B
        ·rcases plusaug24 with plusaug24|plusaug24
         ·linarith only[B,M,P,bad62,c2,c6,d1,d6,e1,f,f0,h0,old62,plusaug24,plusaug30,plusv1,vb65]
         ·rcases plusqhero30 with plusqhero30|plusqhero30
          ·linarith only[A,M,P,a0,bad62,c2,c6,d1,d6,f,h0,old62,plusaug30,plusqhero30,plusv1,r,u,vb65,x]
          ·rcases K with K|K|K
           ·rcases b1 with b1|b1
            ·linarith only[A,B,E,K,M,P,a2,a4,b1,b9,bad62,c2,d1,plusaug24,plusaug30,plusv1,score62,u,vb65,x]
            ·linarith only[A,K,M,a4,b1,bad62,c2,d6,f,h0,h2,plusaug24,plusaug30,plusqhero30,plusv1,r,score62,u,vb65,x]
           ·linarith only[A,F,K,M,b6,bad62,c2,f,f8,h0,old62,plusaug24,plusaug30,plusqhero30,plusv1,r,u,vb65,x]
           ·rcases b1 with b1|b1
            ·linarith only[A,B,E,F,K,M,P,a2,a4,b1,b9,bad62,c2,d1,plusaug24,plusaug30,plusv1,score62,u,vb65,x]
            ·linarith only[A,B,F,K,M,a4,b1,bad62,c2,f,h2,plusaug24,plusaug30,plusqhero30,plusv1,score62,u,vb65,x]
        ·linarith only[A,B,E,P,a0,a2,b6,bad62,c2,c6,d1,d6,e1,f,f8,j,plusaug30,plusv1,u,vb65]
       ·linarith only[A,M,P,a0,bad62,c2,c6,d1,d6,e1,f,h0,old62,plusaug30,plusv1,r,u,vb65,x]
      ·linarith only[A,E,M,P,a2,b6,bad62,c2,d1,d6,f,f8,h2,j,old62,plusaug29,plusaug30,plusv1,score62,u,x]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[A,D,E,F,M,P,bad62,c2,d1,f,h0,h2,j,old62,plusaug30,plusv1,r,score62,u,vb65]
      ·linarith only[A,D,E,F,M,P,bad62,c2,d1,f,h0,h2,j,old62,plusaug29,plusaug30,plusv1,r,score62,u]
   ·linarith only[M,P,c2,plusred]
 ·rcases P with P|P
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases b1 with b1|b1
    ·rcases e1 with e1|e1
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusqhero28 with plusqhero28|plusqhero28
       ·linarith only[b9,bad62,c6,d1,d6,e1,f,f8,h,old62,plusaug24,plusaug30,plusqhero28,plusv1,q,score62,vb65,x]
       ·rcases K with K|K|K
        ·linarith only[K,P,a4,b1,b9,bad62,d1,d6,e1,f,h,h2,old62,plusaug24,plusaug30,plusv1,q,score62,vb65]
        ·linarith only[K,P,c2,e1,plusqhero28,u]
        ·rcases plusaug42 with plusaug42|plusaug42
         ·rcases E with E|E
          ·linarith only[E,a2,a9,bad62,c6,d1,d6,e1,f,f0,j,old62,plusaug24,plusaug30,plusaug42,plusv1,q,u,vb65,x]
          ·linarith only[D,E,M,a9,bad62,c6,d1,d6,e1,f,f0,j,old62,plusaug24,plusaug30,plusaug42,plusv1,q,score62,vb65]
         ·rcases plusqhero29 with plusqhero29|plusqhero29
          ·linarith only[K,b9,bad62,d6,f,f8,h,h2,old62,plusaug24,plusaug30,plusaug42,plusqhero29,plusv1,q,score62,vb65]
          ·rcases rowX63 with rowX63|rowX63
           ·rcases plusred with plusred|plusred
            ·linarith only[P,plusaug42,plusred,q]
            ·rcases a7 with a7|a7
             ·linarith only[K,P,rowX63,a7,b6,bad62,d6,e1,f,h2,j,old62,plusaug24,plusaug30,plusaug42,plusv1,q,score62,vb65]
             ·linarith only[K,rowX63,a7,a9,bad62,c2,c6,d1,d6,e1,f,f0,j,old62,plusaug24,plusaug30,plusqhero29,plusred,plusv1]
           ·rcases plusqhero30 with plusqhero30|plusqhero30
            ·linarith only[F,K,rowX63,b9,bad62,d3,f,f8,old62,plusaug30,plusaug42,plusqhero30,plusv1,q,u,vb65,x]
            ·rcases plusred with plusred|plusred
             ·linarith only[P,plusaug42,plusred,q]
             ·rcases E with E|E
              ·rcases plusqrr with plusqrr|plusqrr
               ·linarith only[E,F,rowX63,a2,bad62,c2,c6,d1,d3,e1,f,j,plusaug30,plusqhero30,plusqrr,plusred,plusv1,u,vb65]
               ·linarith only[E,I,a2,a9,bad62,c2,c6,d1,d6,e1,f,j,plusaug24,plusaug30,plusqhero30,plusqrr,plusred,plusv1,u,vb65,x]
              ·linarith only[D,E,F,K,P,rowX63,a9,bad62,d3,f,j,plusaug30,plusaug42,plusv1,q,r,u,vb65]
      ·rcases A with A|A
       ·rcases E with E|E
        ·linarith only[A,E,a0,a2,a9,bad62,c2,c6,d1,d6,e1,f,f0,h,j,old62,plusaug30,plusv1,q,x]
        ·linarith only[A,D,E,P,a0,a9,bad62,c2,d1,d6,f,f0,h,h2,j,old62,plusaug30,plusv1,q,score62]
       ·rcases B with B|B
        ·linarith only[A,B,M,P,a0,a4,b1,b9,bad62,d1,d6,h2,old62,plusaug30,plusv1,q,score62,u,vb65]
        ·rcases K with K|K|K
         ·linarith only[A,B,K,P,a0,a4,b1,b9,bad62,d6,e1,f,old62,plusaug30,plusv1,q,u,vb65]
         ·linarith only[A,B,K,P,a0,a9,b9,bad62,d1,e1,f,f0,f8,old62,plusaug30,plusv1,q,score62,u,vb65]
         ·rcases E with E|E
          ·rcases plusqhero28 with plusqhero28|plusqhero28
           ·linarith only[A,F,K,b9,bad62,f,f8,h1,old62,plusaug24,plusaug30,plusqhero28,plusv1,q,u,vb65,x]
           ·rcases plusred with plusred|plusred
            ·rcases plusqrr with plusqrr|plusqrr
             ·linarith only[A,B,E,P,a2,bad62,c6,d1,e1,f,j,plusaug24,plusaug30,plusqhero28,plusqrr,plusred,plusv1,q,u,vb65]
             ·linarith only[B,E,I,P,a2,a9,bad62,c6,d1,d6,e1,f,j,plusaug24,plusaug30,plusqrr,plusred,plusv1,q,u,vb65]
            ·rcases plusaug42 with plusaug42|plusaug42
             ·rcases plusqrr with plusqrr|plusqrr
              ·linarith only[A,E,a2,bad62,c6,d1,d6,e1,f,j,plusaug24,plusaug30,plusaug42,plusqhero28,plusqrr,plusred,plusv1,u,vb65]
              ·linarith only[E,I,a0,a2,a9,bad62,c6,d1,d6,e1,f,j,plusaug30,plusaug42,plusqhero28,plusqrr,plusred,plusv1,u,vb65,x]
             ·rcases plusqhero29 with plusqhero29|plusqhero29
              ·linarith only[A,F,K,b9,bad62,f,f8,old62,plusaug24,plusaug30,plusaug42,plusqhero29,plusv1,q,u,vb65,x]
              ·rcases plusqrr with plusqrr|plusqrr
               ·rcases a7 with a7|a7
                ·linarith only[E,F,K,P,a0,a2,a7,b6,bad62,c2,d6,f,j,plusaug30,plusqhero29,plusqrr,plusv1,q,u,vb65]
                ·linarith only[E,F,K,a2,a7,bad62,c2,e1,f,j,old62,plusaug24,plusaug30,plusqhero29,plusqrr,plusred,plusv1,vb65]
               ·rcases a7 with a7|a7
                ·linarith only[E,F,K,P,a0,a2,a7,b6,bad62,d6,f,j,plusaug30,plusqhero29,plusv1,q,u,vb65,x]
                ·rcases rowX63 with rowX63|rowX63
                 ·linarith only[I,K,rowX63,a0,a7,a9,bad62,c2,c6,d1,d6,e1,f,j,old62,plusaug30,plusqhero29,plusqrr,plusred,plusv1]
                 ·rcases plusqhero30 with plusqhero30|plusqhero30
                  ·linarith only[E,F,I,K,rowX63,a2,a9,bad62,f,j,plusaug24,plusaug30,plusaug42,plusqhero30,plusqrr,plusv1,q,u,vb65,x]
                  ·linarith only[E,F,I,K,a0,a2,a7,a9,bad62,c2,d6,f,j,plusaug30,plusqhero30,plusqrr,plusred,plusv1,u,vb65]
          ·linarith only[A,D,E,F,K,P,a9,bad62,d1,f,j,old62,plusaug24,plusaug30,plusv1,q,r,score62,u,vb65]
     ·rcases A with A|A
      ·linarith only[A,P,a0,b9,bad62,c2,c6,d1,d6,e1,f,f8,h,old62,plusaug30,plusv1,q,score62,x]
      ·rcases K with K|K|K
       ·linarith only[A,K,M,P,a4,b1,b9,bad62,c6,d1,d6,e1,f,f8,old62,plusaug30,plusv1,q,u,vb65]
       ·linarith only[A,F,K,M,P,a4,b1,b9,bad62,d1,e1,f,f8,old62,plusaug30,plusv1,q,score62,u,vb65]
       ·linarith only[A,F,K,M,P,a4,b1,b9,bad62,d1,e1,f,f8,old62,plusaug30,plusv1,q,score62,u,vb65]
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases plusqhero28 with plusqhero28|plusqhero28
      ·linarith only[b9,bad62,c6,d1,d6,f,f8,h,h1,old62,plusaug24,plusaug30,plusqhero28,plusv1,q,score62,vb65,x]
      ·rcases B with B|B
       ·linarith only[B,P,a4,b1,bad62,d1,d6,h,h2,old62,plusaug24,plusaug30,plusqhero28,plusv1,q,score62,u,x]
       ·rcases e1 with e1|e1
        ·rcases plusaug42 with plusaug42|plusaug42
         ·rcases E with E|E
          ·linarith only[E,a2,a9,bad62,c6,d1,d6,e1,f,f0,j,old62,plusaug24,plusaug30,plusaug42,plusv1,q,u,vb65,x]
          ·linarith only[D,E,F,P,a4,a9,b1,bad62,c6,d1,e1,f,f0,j,plusaug24,plusaug30,plusaug42,plusqhero28,plusv1,q,u,vb65]
         ·rcases K with K|K|K
          ·linarith only[B,K,P,a4,b1,bad62,c2,d6,e1,f,h,plusaug24,plusaug30,plusqhero28,plusv1,u,vb65,x]
          ·linarith only[K,P,c2,e1,plusqhero28,u]
          ·rcases plusqhero29 with plusqhero29|plusqhero29
           ·linarith only[K,b9,bad62,d6,f,f8,h,h2,old62,plusaug24,plusaug30,plusaug42,plusqhero29,plusv1,q,score62,vb65]
           ·rcases a7 with a7|a7
            ·linarith only[F,K,P,a7,b1,b6,bad62,d6,f,j,plusaug24,plusaug30,plusqhero29,plusv1,q,u,vb65,x]
            ·rcases plusred with plusred|plusred
             ·linarith only[P,plusaug42,plusred,q]
             ·rcases plusqrr with plusqrr|plusqrr
              ·linarith only[F,K,a7,bad62,c2,d3,e1,f,j,old62,plusaug30,plusqhero29,plusqrr,plusred,plusv1,vb65,x]
              ·rcases rowX63 with rowX63|rowX63
               ·linarith only[K,rowX63,a7,a9,bad62,c2,c6,d1,d6,e1,f,f0,j,old62,plusaug24,plusaug30,plusqhero29,plusred,plusv1]
               ·rcases plusqhero30 with plusqhero30|plusqhero30
                ·linarith only[F,K,rowX63,b9,bad62,d3,f,f8,old62,plusaug30,plusaug42,plusqhero30,plusv1,q,u,vb65,x]
                ·linarith only[I,a7,a9,bad62,c2,c6,d1,d6,e1,f,j,plusaug24,plusaug30,plusqhero30,plusqrr,plusred,plusv1,u,vb65,x]
        ·linarith only[P,c2,e1,plusqhero28]
     ·rcases B with B|B
      ·rcases A with A|A
       ·linarith only[A,B,P,a0,a4,b1,bad62,d1,d6,f,h,h2,old62,plusaug30,plusv1,q,score62,x]
       ·linarith only[A,B,M,P,a4,b1,b9,bad62,d1,f8,old62,plusaug24,plusaug30,plusv1,q,score62,u,vb65,x]
      ·rcases K with K|K|K
       ·linarith only[B,K,P,a0,a4,b1,bad62,d6,f,h,h2,plusaug30,plusv1,q,score62,u,vb65,x]
       ·linarith only[B,F,K,P,a0,a9,b9,bad62,f,f0,f8,h,old62,plusaug30,plusv1,q,u,vb65,x]
       ·rcases a7 with a7|a7
        ·linarith only[B,F,K,P,a0,a7,b1,b6,bad62,d6,f,j,plusaug30,plusv1,q,u,vb65,x]
        ·rcases A with A|A
         ·linarith only[A,K,a0,a7,a9,bad62,c2,d6,f,f0,h,h2,j,old62,plusaug30,plusv1,q,score62,x]
         ·rcases plusqhero28 with plusqhero28|plusqhero28
          ·linarith only[A,F,K,b9,bad62,f,f8,h1,old62,plusaug24,plusaug30,plusqhero28,plusv1,q,u,vb65,x]
          ·rcases e1 with e1|e1
           ·rcases plusred with plusred|plusred
            ·rcases plusqrr with plusqrr|plusqrr
             ·linarith only[F,K,P,a7,bad62,e1,f,j,old62,plusaug24,plusaug30,plusqhero28,plusqrr,plusred,plusv1,q,vb65,x]
             ·linarith only[B,I,P,a7,a9,bad62,c6,d1,d6,e1,f,j,plusaug24,plusaug30,plusqrr,plusred,plusv1,q,u,vb65,x]
            ·rcases rowX63 with rowX63|rowX63
             ·rcases plusaug42 with plusaug42|plusaug42
              ·linarith only[rowX63,a0,a7,a9,bad62,c6,d1,d6,e1,f,f0,j,plusaug30,plusaug42,plusqhero28,plusred,plusv1,u,x]
              ·rcases plusqhero29 with plusqhero29|plusqhero29
               ·linarith only[A,F,K,b9,bad62,f,f8,old62,plusaug24,plusaug30,plusaug42,plusqhero29,plusv1,q,u,vb65,x]
               ·rcases plusqrr with plusqrr|plusqrr
                ·linarith only[rowX63,a7,c2,e1,j,plusqhero29,plusqrr,plusred]
                ·linarith only[I,K,rowX63,a0,a7,a9,bad62,c2,c6,d1,d6,e1,f,j,old62,plusaug30,plusqhero29,plusqrr,plusred,plusv1]
             ·rcases plusaug42 with plusaug42|plusaug42
              ·linarith only[F,rowX63,a7,bad62,c6,d1,e1,f,j,plusaug24,plusaug30,plusaug42,plusv1,q,u,vb65,x]
              ·rcases plusqhero30 with plusqhero30|plusqhero30
               ·linarith only[F,K,rowX63,b9,bad62,f,f8,old62,plusaug24,plusaug30,plusaug42,plusqhero30,plusv1,q,u,vb65,x]
               ·rcases plusqrr with plusqrr|plusqrr
                ·linarith only[F,K,a7,bad62,c2,e1,f,j,old62,plusaug24,plusaug30,plusqhero30,plusqrr,plusred,plusv1,vb65,x]
                ·linarith only[F,I,K,a0,a7,a9,bad62,c2,d6,f,j,plusaug30,plusqhero30,plusqrr,plusred,plusv1,u,vb65,x]
           ·linarith only[P,c2,e1,plusqhero28]
   ·rcases plusqrr with plusqrr|plusqrr
    ·rcases A with A|A
     ·rcases E with E|E
      ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
       ·linarith only[plusaug29,plusboost62]
       ·linarith only[E,a0,a2,a9,bad62,c2,d1,d6,f,f0,h2,j,old62,plusaug30,plusboost62,plusqrr,plusv1,q,score62,x]
       ·linarith only[A,a0,h,plusaug26,plusboost62]
       ·linarith only[A,E,a0,a2,a9,bad62,c2,d1,d6,f,h2,j,plusaug29,plusaug30,plusboost62,plusqrr,plusv1,q,score62,x]
      ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
       ·linarith only[plusaug29,plusboost62]
       ·linarith only[D,E,P,a0,a9,bad62,c2,d1,d6,f,f0,h,h2,j,old62,plusaug30,plusboost62,plusv1,q,score62]
       ·linarith only[A,a0,h,plusaug26,plusboost62]
       ·linarith only[D,E,P,a0,a9,bad62,c2,d1,d6,f,h,h0,h2,j,plusaug29,plusaug30,plusboost62,plusv1,q,score62]
     ·rcases plusqhero28 with plusqhero28|plusqhero28
      ·linarith only[A,a0,b9,bad62,d1,d6,f,f8,h2,old62,plusaug29,plusaug30,plusqhero28,plusqrr,plusv1,q,score62,x]
      ·rcases E with E|E
       ·rcases plusaug42 with plusaug42|plusaug42
        ·linarith only[A,E,F,a2,a9,bad62,d1,f,f0,h2,j,old62,plusaug29,plusaug30,plusaug42,plusqhero28,plusqrr,plusv1,score62,u]
        ·rcases K with K|K|K
         ·linarith only[A,E,K,P,a2,bad62,c2,d6,f,h0,h2,j,plusaug29,plusaug30,plusqhero28,plusv1,q,r,score62,u]
         ·linarith only[A,F,K,P,b9,bad62,f,f8,h,h2,plusaug29,plusaug30,plusaug42,plusqhero28,plusv1,q,score62,u,x]
         ·rcases a7 with a7|a7
          ·linarith only[A,E,F,K,P,a0,a2,a7,b6,bad62,f,h2,j,plusaug29,plusaug30,plusaug42,plusv1,q,score62,u,x]
          ·linarith only[A,E,F,K,a2,a7,bad62,c2,d1,f,h2,j,old62,plusaug29,plusaug30,plusqrr,plusv1,q,score62]
       ·linarith only[A,D,E,P,a0,bad62,c2,d1,f,h0,h2,j,old62,plusaug29,plusaug30,plusv1,q,r,score62,u]
    ·rcases a7 with a7|a7
     ·rcases A with A|A
      ·rcases b1 with b1|b1
       ·rcases plusaug42 with plusaug42|plusaug42
        ·rcases E with E|E
         ·linarith only[A,E,a0,a2,a7,b6,bad62,d1,d6,f,f0,h0,h2,j,old62,plusaug29,plusaug30,plusaug42,plusv1,q,score62,x]
         ·linarith only[A,D,E,a0,a4,a9,b1,bad62,d1,d6,f,f0,h2,j,old62,plusaug29,plusaug30,plusaug42,plusv1,q,score62]
        ·rcases K with K|K|K
         ·linarith only[K,P,a0,a4,b1,b9,bad62,d6,h,h0,h2,old62,plusaug29,plusaug30,plusaug42,plusv1,q,r,score62,u]
         ·linarith only[K,P,a0,a4,b1,b9,bad62,d6,f8,h,h0,h2,old62,plusaug29,plusaug30,plusaug42,plusv1,q,r,score62,u]
         ·rcases E with E|E
          ·linarith only[A,E,K,P,a0,a2,a7,b6,bad62,f,h,h2,j,plusaug29,plusaug30,plusaug42,plusv1,q,score62,u,x]
          ·linarith only[A,D,E,K,P,a0,a7,b6,bad62,f,h,h2,j,plusaug29,plusaug30,plusaug42,plusv1,q,score62,u]
       ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
        ·linarith only[plusaug29,plusboost62]
        ·linarith only[P,a0,a7,b1,b6,bad62,c2,d1,d6,f,h,h2,j,old62,plusaug30,plusboost62,plusv1,q,score62,x]
        ·linarith only[A,a0,h,plusaug26,plusboost62]
        ·linarith only[A,P,a0,a7,a9,b1,b6,bad62,c2,d1,d6,f,h2,j,plusaug29,plusaug30,plusboost62,plusv1,q,score62,x]
      ·rcases plusqhero28 with plusqhero28|plusqhero28
       ·linarith only[A,a0,b9,bad62,c6,d1,d6,f,f8,h1,old62,plusaug29,plusaug30,plusqhero28,plusv1,q,score62,x]
       ·rcases E with E|E
        ·rcases K with K|K|K
         ·linarith only[A,E,K,P,a2,bad62,c2,d6,f,h0,h2,j,plusaug29,plusaug30,plusqhero28,plusv1,q,r,score62,u]
         ·linarith only[A,F,K,P,a7,b6,bad62,f,f8,h,h2,plusaug29,plusaug30,plusqhero28,plusv1,q,score62,u,x]
         ·linarith only[E,F,I,K,P,a0,a2,a7,a9,b6,bad62,f,h2,j,plusaug29,plusaug30,plusqhero28,plusqrr,plusv1,q,score62,u,x]
        ·linarith only[A,D,E,P,a0,bad62,c2,d1,f,h0,h2,j,old62,plusaug29,plusaug30,plusv1,q,r,score62,u]
     ·rcases plusaug42 with plusaug42|plusaug42
      ·linarith only[I,a0,a7,a9,bad62,d1,d6,f,f0,h2,j,old62,plusaug29,plusaug30,plusaug42,plusqrr,plusv1,q,score62,x]
      ·rcases K with K|K|K
       ·linarith only[K,P,a0,a7,bad62,c2,d6,f,h,h0,h2,j,old62,plusaug29,plusaug30,plusv1,q,r,score62,x]
       ·linarith only[K,P,a0,b9,bad62,d6,f,f8,h,h0,h2,old62,plusaug29,plusaug30,plusaug42,plusv1,q,r,score62,u]
       ·rcases plusqhero29 with plusqhero29|plusqhero29
        ·linarith only[K,a0,b9,bad62,f,f8,h,h2,old62,plusaug29,plusaug30,plusaug42,plusqhero29,plusv1,q,score62,u,x]
        ·rcases plusintA with plusintA|plusintA
         ·linarith only[I,K,a7,a9,bad62,c2,d3,f,h2,j,plusaug29,plusaug30,plusintA,plusqrr,plusv1,q,score62,u,x]
         ·rcases e1 with e1|e1
          ·rcases rowX63 with rowX63|rowX63
           ·rcases plusred with plusred|plusred
            ·linarith only[I,P,rowX63,a0,a7,a9,e1,j,plusaug26,plusintA,plusqhero29,plusqrr,plusred]
            ·linarith only[I,rowX63,a0,a7,a9,c2,e1,j,plusaug26,plusintA,plusqhero29,plusqrr,plusred]
           ·linarith only[F,I,K,rowX63,a7,a9,bad62,c2,f,j,old62,plusaug29,plusaug30,plusintA,plusqrr,plusv1,q,u,x]
          ·linarith only[P,c2,e1,plusqhero29]
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases e1 with e1|e1
    ·rcases plusred with plusred|plusred
     ·rcases A with A|A
      ·linarith only[A,a0,f0,h0,plusred]
      ·rcases E with E|E
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[E,M,P,a2,a9,bad62,c2,c6,d1,d6,e1,f,f0,j,old62,plusaug24,plusaug30,plusv1,u,vb65,x]
        ·rcases B with B|B
         ·rcases b1 with b1|b1
          ·linarith only[A,B,E,M,P,a2,a4,b1,b9,bad62,c2,d1,old62,plusaug24,plusaug30,plusv1,score62,u,vb65,x]
          ·linarith only[A,B,M,P,a4,b1,b9,bad62,c2,d1,f8,old62,plusaug24,plusaug30,plusv1,score62,u,vb65,x]
         ·rcases plusqrr with plusqrr|plusqrr
          ·linarith only[A,B,E,M,P,a0,a2,bad62,c2,c6,d1,e1,f,j,old62,plusaug30,plusqrr,plusv1,u,vb65]
          ·linarith only[B,E,I,P,a2,a9,bad62,c2,c6,d1,d6,e1,f,j,plusaug24,plusaug30,plusqrr,plusred,plusv1,u,vb65]
       ·linarith only[A,D,E,F,M,P,bad62,c2,d1,f,h0,h2,j,old62,plusaug30,plusv1,r,score62,u,vb65]
     ·linarith only[M,P,c2,plusred]
    ·rcases plusqhero30 with plusqhero30|plusqhero30
     ·linarith only[M,P,a0,b9,bad62,c2,c6,d1,d6,f,f0,f8,h0,old62,plusaug30,plusqhero30,plusv1,r,vb65,x]
     ·linarith only[M,a0,b9,bad62,c2,c6,d1,d6,e1,f,f0,f8,h0,old62,plusaug30,plusqhero30,plusv1,r,vb65,x]
   ·rcases plusred with plusred|plusred
    ·rcases A with A|A
     ·linarith only[A,a0,f0,h0,plusred]
     ·rcases E with E|E
      ·linarith only[A,E,M,P,a2,a9,bad62,c2,d1,d6,f,f0,h2,j,old62,plusaug29,plusaug30,plusv1,score62,u,x]
      ·linarith only[A,D,E,F,M,P,bad62,c2,d1,f,h0,h2,j,old62,plusaug29,plusaug30,plusv1,r,score62,u]
    ·linarith only[M,P,c2,plusred]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r71qa (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤8*k-4*l-3*s+5*d-1*o+45*i-18*b+4*yy-3*R+9*H+1*T+2*v+3*w:=by
 have old62:=row_c r pr
 simp only[grade] at old62
 have score62:=row62c r pr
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
 refine tree71qa (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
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
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - nb;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - ;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - red;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
