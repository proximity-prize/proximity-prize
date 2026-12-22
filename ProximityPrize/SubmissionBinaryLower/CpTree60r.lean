import ProximityPrize.SubmissionBinaryLower.CpTree60qPart2
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 168850000 in
theorem tree_r {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (h:0≤ i-b)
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
 (a7:0≤ k+2*i)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (f3:0≤ y)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (s2:0≤ s)
 (a1:0≤ zd)
 (n:0≤ yy)
 (c3:0≤ -g∨0≤ -yy)
 (x:0≤ -d+P)
 (X:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (D:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a-2*o+2*i+2*m-π₀-y)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (f9:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (b5:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (a6:0≤ -s∨0≤ -4*s+π₀-4*zd∨0≤ -4*s+2*d-o-4*T)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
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
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (g3:0≤ -uu+zz∨0≤ -yr+zz)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (s4:0≤ rA)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (h1:0≤ rB)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (p7:0≤ rC)
 (h9:0≤ 1-rC)
 (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (p8:0≤ -xr+rB∨0≤ -2+xr-rB)
 (t:0≤ -k+2*o+2*R∨0≤ -4+k-2*o-2*R)
 (l5:0≤ -k+2*z-2*rB∨0≤ -4+k-2*z+2*rB)
 (j5:0≤ -xr∨0≤ -1+xr)
 (G:0≤ -R+T∨0≤ -2+R-T)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (q0:0≤ -2-xr+rB∨0≤ xr-rB)
 (k6:0≤ -yr-rC∨0≤ -2+yr+rC)
 (h2:0≤ -uu-rB∨0≤ -2+uu+rB)
 (e4:0≤ -k+2*o+2*T∨0≤ -4+k-2*o-2*T)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (b6:0≤ -uu∨0≤ -1+uu)
 (f5:0≤ -zz∨0≤ -1+zz)
 (q5:0≤ -1-d+g∨0≤ d-g)
 (j9:0≤ -g-P∨0≤ -1+g+P)
 (f0:0≤ -1-d+2*g∨0≤ d-2*g)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (e5:0≤ -m∨0≤ -1+m)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (n8:0≤ -a-z∨0≤ -2+a+z)
 (j1:0≤ -i∨0≤ -1+i)
 (n9:0≤ -H∨0≤ -1+H)
 (p0:0≤ -e∨0≤ -1+e)
 (q9:0≤ -rA∨0≤ -1+rA)
 (f1:0≤ -2-k+l-2*d+o∨0≤ k-l+2*d-o)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R)
 (f2:0≤ -2-R+T∨0≤ R-T)
 (r1:0≤ -d-P∨0≤ -2+d+P)
 (l8:0≤ -2-4*d-uu+rB∨0≤ 4*d+uu-rB)
 (p3:0≤ -1+2*H-T∨0≤ -2*H+T)
 (k1:0≤ -3*k-6*l-2*T∨0≤ -4+3*k+6*l+2*T)
 (g6:0≤ 2*l+2*z+2*T-2*rB∨0≤ -4-2*l-2*z-2*T+2*rB)
 (c2:0≤ -d∨0≤ -1+d)
 (k2:0≤ -k+2*o-4*i+2*R∨0≤ -4+k-2*o+4*i-2*R)
 (h4:0≤ -2-k-2*T∨0≤ k+2*T)
 (h8:0≤ -2-k+a-3*z∨0≤ k-a+3*z)
 (n2:0≤ -k-2*o-2*R∨0≤ -4+k+2*o+2*R)
 (p5:0≤ -k+yr+rC∨0≤ -2+k-yr-rC)
 (p6:0≤ -2-k-l-a-T+rB∨0≤ k+l+a+T-rB)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (j0:0≤ 3*yy+g-rA∨0≤ -2-3*yy-g+rA)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (n5:0≤ -k-2*z-8*i+2*rB∨0≤ -4+k+2*z+8*i-2*rB)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (f7:0≤ -H+g∨0≤ -1+H-g)
 (d3:0≤ -k+2*a-2*xr-8*zz∨0≤ -4+k-2*a+2*xr+8*zz)
 (d8:0≤ -2*R+2*T-2*P∨0≤ -2+2*R-2*T+2*P)
 (g2:0≤ -k-uu-rB∨0≤ -2+k+uu+rB)
 (g9:0≤ -2-uu+4*zz+rB∨0≤ uu-4*zz-rB)
 (r5:0≤ -b-g∨0≤ -1+b+g)
 (e3:0≤ -1+b-uu∨0≤ -b+uu)
 (j3:0≤ -d-2*H-P∨0≤ -2+d+2*H+P)
 (g7:0≤ -d-4*g₁-P∨0≤ -2+d+4*g₁+P)
 (r8:0≤ -d-2*R-2*T-2*xr-2*uu-P∨0≤ -2+d+2*R+2*T+2*xr+2*uu+P)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (m2:0≤ -2+4*b-R+T∨0≤ -4*b+R-T)
 (m3:0≤ -d-2*g-P∨0≤ -2+d+2*g+P)
 (l4:0≤ 2*R-2*T-2*yr∨0≤ -2-2*R+2*T+2*yr)
 (d5:0≤ -d+4*z-P∨0≤ -2+d-4*z+P)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (k9:0≤ 2*z-H∨0≤ -1-2*z+H)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (p2:0≤ -l-o+2*b-R-T∨0≤ -2+l+o-2*b+R+T)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (h7:0≤ -d-g₁∨0≤ -1+d+g₁)
 (r3:0≤ -k-2*a+4*o-2*rB∨0≤ -4+k+2*a-4*o+2*rB)
 (n1:0≤ -R+T-yr+rC∨0≤ -2+R-T+yr-rC)
 (k3:0≤ -k+4*e∨0≤ -2+k-4*e)
 (e8:0≤ -1-d+z∨0≤ d-z)
 (s1:0≤ -2+k-2*d∨0≤ -k+2*d)
 (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (f8:0≤ -H+y∨0≤ -1+H-y)
 (k5:0≤ -2-2*m-yr+rC∨0≤ 2*m+yr-rC)
 (j7:0≤ -4+k-2*o-2*T-4*uu∨0≤ -k+2*o+2*T+4*uu)
 (l6:0≤ -k+2*z-2*uu∨0≤ -4+k-2*z+2*uu)
 (m7:0≤ -2-2*k-3*l+3*o-xr+rB∨0≤ 2*k+3*l-3*o+xr-rB)
 (q7:0≤ -4-k+2*z-2*uu∨0≤ k-2*z+2*uu)
 (m8:0≤ -1-d+y∨0≤ d-y)
 (n0:0≤ -4-k+2*a+4*g+2*rB∨0≤ k-2*a-4*g-2*rB)
 (p4:0≤ -uu+rB∨0≤ -2+uu-rB)
 (e7:0≤ d-2*xr+P∨0≤ -2-d+2*xr-P)
 (h6:0≤ -2*k-2*l+2*o∨0≤ -4+2*k+2*l-2*o)
 (g0:0≤ -d+xr-uu-P∨0≤ -2+d-xr+uu+P)
 (l2:0≤ -2+2*yy-yr+rC∨0≤ -2*yy+yr-rC)
 (s0:0≤ -k+2*l-2*o-2*z-2*rB∨0≤ -4+k-2*l+2*o+2*z+2*rB)
 (p9:0≤ -2-R+T+yr-uu-rB+rC∨0≤ R-T-yr+uu+rB-rC)
 (q3:0≤ 2*H-xr-uu∨0≤ -2-2*H+xr+uu)
 (k4:0≤ 2*m-xr-rB∨0≤ -2-2*m+xr+rB)
 (q1:0≤ -4-k-2*z+2*uu∨0≤ k+2*z-2*uu)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (k8:0≤ -2*k+4*o+4*R-4*H∨0≤ -4+2*k-4*o-4*R+4*H)
 (q6:0≤ -2*a-xr+rB∨0≤ -2+2*a+xr-rB)
 (q8:0≤ -1-R+g∨0≤ R-g)
 (r6:0≤ -xr+yr+2*rA-rB-rC∨0≤ -2+xr-yr-2*rA+rB+rC)
 (l1:0≤ -2-d-2*i+R-T-P∨0≤ d+2*i-R+T+P)
 (m0:0≤ -2-4*b-uu+rB∨0≤ 4*b+uu-rB)
 (l3:0≤ -a+z-2*g₁∨0≤ -2+a-z+2*g₁)
 (m1:0≤ -2*H-g₁∨0≤ -1+2*H+g₁)
 (g4:0≤ -H+2*yr∨0≤ -1+H-2*yr)
 (k7:0≤ -2*yr-rA∨0≤ -1+2*yr+rA)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (l7:0≤ -1-o+rA∨0≤ o-rA)
 (k0:0≤ -k-2*o-2*yy-2*R+2*g-2*rA∨0≤ -4+k+2*o+2*yy+2*R-2*g+2*rA)
 (j2:0≤ -k+xr+5*uu∨0≤ -2+k-xr-5*uu)
 (r0:0≤ k-2*o-2*yy+2*R-2*g-2*rA∨0≤ -4-k+2*o+2*yy-2*R+2*g+2*rA)
 (r2:0≤ -2-k+xr+uu+2*rA∨0≤ k-xr-uu-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (r4:0≤ -i-g₁∨0≤ -1+i+g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (m5:0≤ -2*d-rA∨0≤ -1+2*d+rA)
 (n6:0≤ -k+2*d+xr+rB∨0≤ -2+k-2*d-xr-rB)
 (n7:0≤ -1-2*R-P∨0≤ 2*R+P)
 (p1:0≤ -2-k+yr+4*g₁-rC∨0≤ k-yr-4*g₁+rC)
 (m9:0≤ -k+2*zz∨0≤ -2+k-2*zz):0≤4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P:=by
 by_contra! he
 have f:4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P≤ -1:=by clear * - he;omega
 rcases t with t|t
 ·rcases b6 with b6|b6
  ·rcases C with C|C
   ·rcases c3 with c3|c3
    ·rcases f0 with f0|f0
     ·linarith only[a9,c3,d4,e2,f0]
     ·rcases e5 with e5|e5
      ·rcases G with G|G
       ·rcases f1 with f1|f1
        {rcases S with S|S|S;{linarith only[B,C,J,S,U,a3,b3,e2,e5,f0,f1,p]};{rcases c with c|c|c;{linarith only[B,C,F,G,J,X,a3,a7,a9,c,f,f0,f1,h,j,n,q,x]};{rcases E with E|E|E;{linarith only[B,C,E,J,U,a3,b3,e2,e5,f0,f1,p]};{rcases l8 with l8|l8;{linarith only[B,C,E,G,J,K,S,W,X,a1,a7,a9,b1,b7,c,c0,d4,e0,f,f0,h,j,l8,r]};{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[B,C,E,G,J,K,N,S,W,a0,a1,a3,a5,a7,a9,b1,b3,b6,b7,b8,c,c0,c9,e5,f,f1,h,j,l8,p,r,t,w,x]}};{linarith only[E,F,J,K,N,W,X,a1,b2,b3,b6,b7,c,c0,f,f0,h,n,p,q,r,t]}};{rcases p3 with p3|p3;{rcases E with E|E|E;{linarith only[E,U,a3,d9,e2,e5,f1,p,p3]};{rcases k1 with k1|k1;{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[B,C,E,G,J,K,N,Q,W,X,a5,a9,b0,b2,b3,b6,b7,b8,c,c0,d4,f,f0,f1,h,j,k1,n,p,p3,q,r,t,x]};{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[B,C,E,G,J,K,N,Q,W,X,a3,a5,a9,b0,b2,b3,b7,b8,c,c0,e5,f,f0,f1,h,j,k1,n,p,q,r,t,x]}};{linarith only[E,F,G,K,N,W,X,a9,b2,b7,b8,c,c0,f,f0,h,j,n,p,q,r]}};{linarith only[B,C,G,J,X,a4,a7,a9,b0,b3,b6,b7,c,c0,d4,f,f0,f1,h,j,p3,r]}}};{linarith only[S,c3]}}
        {rcases g6 with g6|g6;{rcases c with c|c|c;{linarith only[B,C,F,J,M,a7,b3,c,c9,f,f1,g6,h,j,r,t,w]};{rcases S with S|S|S<;>linarith only[B,C,F,J,K,N,S,U,a1,a3,a7,b1,b3,b6,b7,c,c0,c9,d9,e5,f,f0,f1,g6,h,j,p,r,t,w,x]};{linarith only[B,C,F,J,a3,b0,b3,c,c9,e5,f,f1,g6,h,j,p,r,t,w,x]}};{rcases k2 with k2|k2;{rcases h4 with h4|h4;{rcases c with c|c|c<;>linarith only[G,J,W,a1,a7,a9,b0,b2,b3,b6,b7,c,c0,d4,e0,f,f1,g6,h,h4,j,k2,n,p,q,r,x]};{rcases h8 with h8|h8;{rcases c with c|c|c<;>linarith only[J,K,M,X,a1,a7,b0,b3,b6,c,d1,e0,f,g6,h,h4,h8,k2,p,r,t]};{rcases S with S|S|S;{rcases c with c|c|c<;>linarith only[G,M,Q,S,X,a0,a1,a7,a9,b0,b2,b7,b8,c,c0,d9,e0,f,g6,h,h4,h8,p,r]};{rcases k6 with k6|k6<;>rcases c with c|c|c<;>linarith only[B,G,J,K,M,Q,S,X,a0,a1,a7,a9,b0,b1,b2,b3,b6,b8,c,c9,d4,e0,f,f0,g6,h,h4,h8,h9,j,k6,n,p7,q,r,s2,x]};{linarith only[S,c3]}}}};{rcases c with c|c|c<;>linarith only[G,J,N,W,X,a0,a1,a7,a9,b0,b1,b2,b6,b7,b8,b9,c,c0,e5,f,f0,f1,h,j,k2,p,r,t,w,x]}}}
       {rcases a2 with a2|a2;{linarith only[G,a2,a8,c3,c8,n]};{rcases c with c|c|c;{linarith only[F,G,K,M,a0,a2,a7,a8,b2,c,f,f0,h,j,p,r,w,x]};{linarith only[G,K,W,X,a0,a1,a2,a3,a4,a8,b2,c,e5,f,f0,h,j,n,p,q,r,x]};{rcases E with E|E|E;{linarith only[E,F,G,U,a0,a2,a3,a8,b0,b2,b7,c,c0,c3,d9,e2,e5,f,h,j,p,r,x]};{rcases c1 with c1|c1|c1;{linarith only[E,G,K,a0,a2,a3,a8,b0,b2,c,c1,c3,e5,f,j,p,r,x]};{rcases p6 with p6|p6<;>linarith only[E,G,U,W,X,a2,a3,a4,a8,b0,b2,b7,c,c0,c1,c3,c9,d0,e0,e5,f,f0,h,j,p,p6,r,x]};{linarith only[E,W,a0,a2,a3,a8,b0,b2,b7,c,c0,c1,c3,e5,f,h,j,n,q,r,x]}};{linarith only[E,F,K,W,a0,a2,a3,a4,a8,b2,c,e5,f,f0,h,j,n,p,q,r,x]}}}}
      ·rcases c with c|c|c
       ·linarith only[F,K,M,Q,a0,a3,a9,c,e5,f,h,j,n,q,r,t,x]
       ·linarith only[F,J,N,Q,W,a1,a3,a4,b3,b6,c,e5,f,h,j,n,p,q,t,x]
       ·rcases h2 with h2|h2
        ·rcases a6 with a6|a6|a6
         ·linarith only[F,K,M,Q,a0,a6,a9,e5,f,f0,h,j,n,q,r,w,x]
         {rcases f6 with f6|f6;{linarith only[Q,e5,f6]};{rcases D with D|D|D;{linarith only[B,C,D,F,J,K,L,W,a1,a4,a6,a9,e5,f,f0,f6,h,j,n,q,r,t,x]};{rcases j0 with j0|j0;{rcases u with u|u;{linarith only[B,C,D,J,K,Q,U,W,a0,a1,a4,a6,c3,d2,e2,f,f6,h,j,j0,p,q,r,u,x]};{rcases n5 with n5|n5;{linarith only[D,J,L,M,U,d1,f6,h2,n5,u]};{rcases b5 with b5|b5;{linarith only[B,C,D,F,J,N,Q,W,a1,a4,a6,b5,c3,d0,d2,f,f6,h,j0,p,q,t,u,x]};{rcases c4 with c4|c4;{linarith only[B,D,Q,U,a0,a1,a4,a6,c3,c4,c7,d0,d2,e2,f,f6,h,j,j0,q,t,u,x]};{rcases b4 with b4|b4;{linarith only[B,D,L,Q,U,a9,b4,b5,c,c3,c4,d2,f,f6,h,j,j0,p,q,t,w,x]};{rcases E with E|E|E<;>linarith only[B,D,E,F,L,U,W,a0,a4,b4,b5,c,c3,c4,d2,f,f6,h,h1,j,j0,n5,p,q,t,u,w,x]}}}}}};{linarith only[b3,d7,j0,n]}};{linarith only[B,C,D,F,J,K,L,N,Q,W,a1,a4,a6,a9,b1,f,f0,f3,f6,h,r,t,x]}}}
         {rcases a2 with a2|a2;{linarith only[B,C,N,Q,a2,a6,a8,c8,c9,e5,f,f0,h,h1,h2,n,p,t,w,x]};{rcases V with V|V;{linarith only[Q,V,W,a0,a2,a6,a8,b0,b2,b7,c,c0,c3,e5,f,h,j,n,q,r,x]};{rcases c2 with c2|c2;{rcases u with u|u;{linarith only[c2,c3,e2,e5,u]};{rcases E with E|E|E<;>linarith only[E,F,U,V,W,a0,a2,a4,a6,a8,a9,b2,c,c2,c3,c9,d1,e5,f,f0,h,h2,j,n,p,q,r,t,u]}};{rcases c4 with c4|c4;{rcases I with I|I|I<;>linarith only[B,I,K,M,U,V,a0,a2,a4,a6,a8,b2,c2,c3,c4,c7,d0,e5,f,h,j,n,p,q,r,w,x]};{rcases b4 with b4|b4;{linarith only[B,N,W,a2,a4,a8,b3,b4,c,c2,c4,f,h,j,n,p,q,t,w,x]};{rcases E with E|E|E<;>linarith only[B,E,F,M,Q,U,V,W,a0,a2,a4,a6,a8,b2,b4,c,c2,c3,c4,f,h,j,n,p,q,t,w,x]}}}}}}
        ·linarith only[b6,e0,h2]
    ·rcases d3 with d3|d3
     ·rcases G with G|G
      ·rcases d8 with d8|d8
       {rcases g2 with g2|g2;{rcases g9 with g9|g9;{linarith only[J,X,b3,b6,c3,d8,e0,g9,r,x]};{rcases c with c|c|c;{linarith only[B,C,F,G,J,K,X,a7,a9,c,c9,d4,d8,f,g2,g9,h,j,n,r,w]};{rcases S with S|S|S;{linarith only[F,J,S,U,a1,a7,b3,c,c9,d8,f,g2,h,j,p,r,t,x]};{rcases E with E|E|E;{linarith only[E,F,J,S,U,a1,a7,b1,b3,b6,c,c9,f,g2,g9,h,j,n,p,t,w,x]};{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[B,C,E,F,G,J,N,Q,S,W,X,a1,a3,a5,a7,a9,b1,b3,b6,b7,b8,c,c0,c8,c9,d4,d8,f,g2,g9,h,j,n,p,x]};{linarith only[E,F,J,K,N,S,W,X,a1,a7,b1,b2,b3,b6,b7,c,c0,d8,f,h,p,r]}};{linarith only[B,C,J,N,S,W,X,a1,a7,b6,b7,c,c0,c9,d8,f,g2,h,p,r,t,w]}};{rcases S with S|S|S;{linarith only[F,G,J,S,U,a7,b0,b3,c,c9,d8,f,g2,h,j,p,r,t,x]};{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[B,C,F,G,J,K,N,S,W,X,a3,a4,a5,a7,a8,a9,b0,b1,b3,b7,c,c0,c8,c9,d4,d8,f,g2,g9,h,j,n,p,w,x]};{linarith only[B,C,G,J,N,S,W,X,a7,b0,b1,b6,b7,b9,c,c0,c9,f,g2,h,p,r]}}}};{rcases c with c|c|c<;>linarith only[B,C,F,G,J,K,M,N,X,a0,a1,b0,b3,b6,c,c0,c8,d3,d8,e0,f,g2,h,j,n,q,t,x]}}
       ·rcases e3 with e3|e3
        {rcases c with c|c|c;{linarith only[B,C,F,G,J,K,M,a3,a7,a9,b1,b9,c,d4,d8,e3,f,h,j,r]};{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[B,C,F,G,J,K,M,N,Q,W,a1,a3,a5,a7,a9,b3,b7,c,c0,d4,d8,e3,f,h,j,p,r,t]};{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[B,C,F,G,J,K,M,N,Q,W,a3,a4,a5,a7,a9,b0,b3,b7,c,c0,d4,d8,e3,f,h,j,n,p,q,r,t]}}
        ·rcases b4 with b4|b4
         {rcases j8 with j8|j8;{rcases f2 with f2|f2;{rcases c with c|c|c<;>linarith only[B,C,F,J,K,M,N,Q,a1,a3,a7,a9,b0,b1,b3,b6,b9,c,d4,d8,e2,e3,f,f2,h,j,p,r,t]};{rcases g1 with g1|g1;{rcases g7 with g7|g7;{linarith only[a8,b0,b4,d8,e3,g7,j4,j8]};{rcases c with c|c|c<;>linarith only[B,C,G,M,Q,a0,a1,a3,a7,a9,b0,b6,c,d4,e3,f,f2,g1,g7,h,j,j8,n,p,q,t]}};{rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[F,K,a0,a7,a8,c,d8,e1,e2,e3,f,f2,j,j4,j8,r,t]};{rcases r8 with r8|r8<;>linarith only[B,C,G,J,K,M,Q,a3,a4,a7,a9,c,c0,c7,c8,d3,d4,d8,e1,e3,f,h,j,j4,n,p,r,r8,t,w]}};{rcases r1 with r1|r1<;>linarith only[G,Q,a1,a3,a7,a8,a9,b8,c,d4,d8,e2,e3,f,f2,h,j,j8,n,p,q,r1,t]};{linarith only[B,C,F,G,Q,a4,a8,b6,b8,c,c7,c8,d3,d8,e3,f,g1,j,n,p,q,s2,t]}}}};{rcases c with c|c|c<;>linarith only[B,C,F,G,J,K,M,N,a0,a1,a7,b0,b1,b4,b6,b9,c,d8,e2,e3,f,h,j,j8,p,r]}}
         {rcases n3 with n3|n3;{rcases m2 with m2|m2;{rcases c with c|c|c<;>linarith only[B,C,J,K,N,U,a1,a7,a9,b0,b3,b4,b6,c,d4,d8,e2,e3,f,h,j,m2,n,p,q,r,t]};{rcases e1 with e1|e1;{linarith only[C,W,a0,a7,b1,b7,b9,e1,e2,e3,j4,n3,t]};{rcases m3 with m3|m3;{linarith only[G,b3,d8,e1,m3]};{rcases c with c|c|c<;>linarith only[B,C,G,J,K,M,Q,a0,a1,a3,a7,b0,b3,b6,c,f,h,j,m2,m3,n,p,q,r,t]}}}};{rcases l4 with l4|l4;{rcases e1 with e1|e1;{linarith only[W,a0,a7,b1,b7,b9,e1,e2,n3,t]};{rcases f4 with f4|f4;{linarith only[e0,e3,f4,j4]};{rcases c with c|c|c<;>linarith only[B,C,G,J,M,Q,a0,a1,a3,a4,a7,a8,b0,b3,b6,b8,c,c7,c9,d3,d8,e1,e3,f,f4,h,j,l4,n,n3,p,r,t,w]}}};{rcases c with c|c|c<;>linarith only[B,J,K,M,a1,a7,a9,b0,b3,b4,b6,b7,c,c0,c8,d3,d4,d8,d9,e2,e3,f,h,j,l4,n,p,r,t]}}}
      ·rcases d5 with d5|d5
       ·rcases c with c|c|c
        ·linarith only[G,K,M,Q,X,a3,a7,c,d5,f,h,j,p,r]
        ·linarith only[F,G,K,W,X,a1,a3,a4,a9,c,d5,f,h,j,n,p,q,r,t,w]
        ·rcases d6 with d6|d6
         {rcases c1 with c1|c1|c1;{rcases n2 with n2|n2;{linarith only[B,C,G,J,K,L,Q,X,a3,a9,b0,b1,b9,c,c1,d5,d6,f,j,n2,r]};{rcases g5 with g5|g5;{linarith only[B,C,J,K,L,Q,X,a9,b0,b1,b9,c,c1,d5,d6,f,g5,j,n2,p,r]};{rcases a6 with a6|a6|a6;{linarith only[B,C,F,J,K,M,a6,a7,b3,d5,f,h,j,n2,p,r,x]};{linarith only[B,C,F,G,J,K,L,M,Q,a1,a6,a9,c1,d5,d6,f,g5,j,r,w,x]};{rcases u with u|u<;>linarith only[B,C,F,G,J,K,L,M,Q,a6,c0,c1,c8,d3,d5,d6,f,g5,h,j,n,n2,p,q,r,u,w,x]}}}};{rcases a2 with a2|a2;{linarith only[B,C,G,L,Q,W,X,a2,a8,b0,b1,b7,b9,c,c0,c1,c8,d6,f,h,j,n,q]};{rcases c4 with c4|c4;{rcases I with I|I|I;{linarith only[B,C,G,I,J,K,L,Q,X,a4,b0,c,c1,c4,c7,d6,f,h,j,p,r]};{rcases S with S|S|S;{linarith only[G,I,K,L,S,U,X,a3,b0,c,c1,d6,f,h,j,p,r]};{rcases p5 with p5|p5<;>linarith only[B,F,G,I,K,L,S,W,a2,a3,a4,a8,b0,b2,b7,c,c0,c1,d6,f,h,h0,h9,j,p,p5,r,x]};{linarith only[B,C,G,I,J,K,L,N,S,W,X,b0,b1,b7,b9,c,c0,c1,d6,f,h,p,r]}};{linarith only[B,C,G,I,J,K,L,U,X,a3,a4,b0,c,c1,c4,c7,d0,d6,f,h,j,r]}};{linarith only[B,G,L,Q,W,X,a2,a8,b0,b7,c,c0,c1,c4,c8,d3,d6,f,h,j,n,q,t]}}};{linarith only[B,C,G,J,K,L,W,X,a3,a4,a9,b0,c,c1,d5,d6,f,h,j,r]}}
         ·rcases a2 with a2|a2
          ·linarith only[B,C,G,W,X,a2,a8,b0,b1,b6,b7,b9,c,c0,c8,d3,f,h,j,n,p,q]
          ·rcases b5 with b5|b5
           ·rcases g8 with g8|g8
            ·linarith only[G,L,b1,b5,b9,d0,d6,g8,p]
            {rcases u with u|u;{rcases g5 with g5|g5;{linarith only[L,b1,b5,b9,d0,d6,g5,p]};{rcases c1 with c1|c1|c1;{rcases a6 with a6|a6|a6;{linarith only[F,G,K,X,a0,a6,b0,c,f,h,j,p,r,w]};{rcases S with S|S|S<;>linarith only[B,C,F,G,J,K,N,Q,S,X,a1,a6,b5,c1,d5,d6,f,g5,g8,h,j,n,p,q,r,u,x]};{rcases S with S|S|S;{linarith only[B,C,J,K,L,S,a6,b5,c1,d6,f,g8,h,j,p,r,u,w,x]};{linarith only[B,C,F,G,J,K,L,S,a3,a6,b5,c1,d5,d6,f,h,j,p,r,u,x]};{rcases q5 with q5|q5<;>linarith only[B,C,J,K,L,M,N,S,a6,b5,c1,d0,d6,f,g5,j,n,p,q,q5,r,u,w,x]}}};{rcases a6 with a6|a6|a6;{linarith only[F,G,K,X,a6,b0,c,c1,f,h,j,p,r,w]};{rcases I with I|I|I;{rcases S with S|S|S<;>linarith only[B,C,F,G,I,J,K,M,N,Q,S,X,a1,a6,b0,b5,c,c1,d6,f,g5,g8,h,j,n,p,q,r,u,x]};{linarith only[F,G,I,K,N,Q,U,W,a1,a4,a6,c1,d6,f,g5,h,p,r,w,x]};{linarith only[B,C,G,I,J,K,L,N,W,X,a1,a4,a6,b5,c1,d6,f,g5,h,n,q,r,u]}};{rcases p2 with p2|p2;{rcases I with I|I|I;{linarith only[G,I,a2,a6,a8,b2,f,g5,h,j,n,p,p2,q,w,x]};{rcases r3 with r3|r3<;>linarith only[C,G,I,J,K,L,N,U,W,a3,a4,a6,b0,b3,b7,c,c0,c1,c9,d6,e0,f,g5,g8,h,j,p,p2,r,r3,x]};{linarith only[B,C,I,J,K,L,N,W,a4,a6,b5,c1,d0,d6,f,g8,h,r,u,w,x]}};{linarith only[B,C,J,K,L,N,a6,b0,b5,c,c1,d6,f,h,p,p2,r,u,x]}}};{linarith only[B,C,G,J,K,L,N,W,X,a4,b0,b5,c,c1,d0,d6,f,h,j,r,u]}}};{linarith only[B,C,J,L,N,U,W,X,a4,b0,c,c0,c7,c8,d3,d6,f,g8,h,n,p,q,u]}}
           {rcases u with u|u;{rcases A with A|A;{linarith only[A,B,C,J,K,L,U,W,a4,b0,b5,c,d5,d6,e2,f,h,j,n,p,q,r,u,x]};{rcases I with I|I|I;{rcases V with V|V;{linarith only[A,I,K,V,X,a0,a2,a8,b2,b5,c,f,h,j,n,p,q,r,w,x]};{rcases n1 with n1|n1;{linarith only[A,I,K,M,V,b2,b5,c,d5,f,h9,j,n1,p,r,u,x]};{rcases E with E|E|E;{linarith only[A,E,I,K,M,V,X,a2,a8,b2,b7,c,d9,f,h0,j,n,n1,p,q,r,t,u,w,x]};{rcases c4 with c4|c4<;>linarith only[A,B,E,I,L,M,N,Q,U,V,a2,a8,b5,c,c0,c4,c8,d0,d3,d6,f,h0,j,n,n1,p,q,r,t,u,w,x]};{linarith only[A,E,I,K,L,V,X,c,d0,d5,d6,f,h,j,n,p,q,r,u,x]}}}};{linarith only[I,U,a0,b5]};{linarith only[A,B,C,I,J,K,L,U,W,X,a0,a4,b5,c,d6,f,h,j,n,q,r,u,w,x]}}};{linarith only[B,C,J,L,U,W,X,a4,b0,b1,b5,b9,c,c0,c7,c8,d3,d5,d6,f,h,j,n,p,u]}}
       ·rcases c with c|c|c
        ·linarith only[G,K,M,Q,a3,a7,c,d1,d5,f,h,j,p,r]
        ·linarith only[G,K,Q,W,X,a0,a1,a3,a4,a9,c,d5,f,h,n,p,q,r,t]
        ·rcases a6 with a6|a6|a6
         ·linarith only[G,K,M,Q,a3,a6,a7,d1,d5,f,h,j,p,r]
         {rcases D with D|D|D;{linarith only[D,G,K,L,Q,W,a0,a1,a3,a4,a6,a7,d1,d5,f,h,r]};{rcases b5 with b5|b5;{linarith only[D,G,K,L,Q,a1,a3,a6,a9,b5,d0,d1,d5,f,h,n,q,r,t]};{rcases u with u|u;{rcases A with A|A;{linarith only[A,B,C,D,J,K,L,Q,U,W,a1,a4,a6,b5,d1,e2,f,h,j,n,q,r,u,x]};{rcases c1 with c1|c1|c1<;>linarith only[A,B,C,D,J,K,L,U,W,a1,a4,a6,b5,c,c1,d1,d5,f,h,j,n,p,q,r,u,w,x]}};{linarith only[B,C,D,J,Q,U,W,a0,a1,a4,a6,b1,b5,b9,c0,c8,d1,d3,d5,f,h,n,p,t,u]}}};{linarith only[B,C,D,G,J,K,L,Q,W,a0,a1,a3,a4,a6,a9,b1,d1,d5,f,h,r]}}
         ·rcases k3 with k3|k3
          {rcases a2 with a2|a2;{linarith only[B,C,G,W,a2,a6,a8,b1,b7,b9,c0,c8,d1,d3,d5,f,h,j,n,p,t,w]};{rcases p0 with p0|p0;{linarith only[G,K,Q,U,a3,a6,d1,d5,f,h,j,k3,p,p0,r,w]};{rcases c4 with c4|c4;{rcases A with A|A;{rcases c1 with c1|c1|c1;{linarith only[A,B,K,M,a4,a6,c1,c4,c7,d1,d5,f,j,n,p,q,r,w]};{linarith only[A,B,K,W,a4,a6,c1,c4,c7,d1,d5,f,h,n,p,q,r,w]};{rcases D with D|D|D<;>linarith only[A,B,D,G,K,L,U,W,a3,a4,a6,a9,c1,c4,c7,d1,d4,d5,f,f3,h,j,n,q,r,w]}};{rcases D with D|D|D;{rcases c1 with c1|c1|c1<;>linarith only[A,D,G,K,L,Q,W,a0,a3,a6,a9,b0,b2,b3,b7,c,c0,c1,d0,d1,d4,d5,f,h,p,r,w]};{rcases I with I|I|I;{rcases s1 with s1|s1<;>linarith only[A,B,C,D,I,J,K,L,M,Q,a0,a4,a6,c,c4,c7,d0,d1,d5,f,j,n,p,p0,q,r,s1,w,x]};{rcases c1 with c1|c1|c1<;>linarith only[A,D,G,I,K,L,U,W,a0,a3,a4,a6,b0,b2,b3,b7,c,c0,c1,d1,d5,f,h,p,p0,r,w]};{linarith only[A,B,C,D,I,J,K,L,U,W,a0,a4,a6,c,c4,c7,d1,d5,f,h,n,q,r,w,x]}};{linarith only[A,D,G,K,L,Q,a3,b1,c,d0,d1,d5,f,f3,h,p,r,w]}}};{linarith only[B,G,W,a0,a2,a4,a6,a8,b7,c0,c4,c8,d1,d3,d5,f,h,n,p,t,w]}}}}
          {rcases D with D|D|D;{linarith only[D,F,G,K,L,M,U,X,a6,d1,f,h,j,k3,r,w]};{rcases u with u|u;{rcases A with A|A;{linarith only[A,B,C,D,J,K,L,M,U,a6,b0,c,d1,f,h,j,k3,n,p,q,r,u,x]};{rcases V with V|V<;>linarith only[A,D,K,L,M,U,V,a0,c,d1,d5,f,h,j,k3,n,p,q,r,u,w,x]}};{linarith only[B,C,D,G,J,L,M,U,a6,b7,c0,c8,d1,d3,d5,d9,f,h,k3,n,p,t,u,w]}};{linarith only[B,C,D,J,K,L,M,Q,U,a0,a6,a9,b1,d1,d5,f,f3,h,k3,r,t,w]}}
     ·rcases G with G|G
      {rcases c6 with c6|c6;{rcases c with c|c|c<;>linarith only[B,C,F,G,J,M,a0,a1,a4,b0,b3,b6,c,c3,c6,c7,d3,f,h,j,q,r,x]};{rcases h2 with h2|h2;{rcases c with c|c|c<;>linarith only[F,G,J,M,Q,W,a0,a1,a3,a7,a9,b0,b2,b3,b7,b8,c,c3,c6,c9,d3,d4,f,h,h2,j,p,r,t,w,x]};{linarith only[b6,e0,h2]}}}
      ·rcases c with c|c|c
       ·linarith only[F,G,M,W,X,a0,b7,c,d3,f,h,j,p,q,r,w]
       ·linarith only[F,G,U,W,X,a0,a1,a3,a9,b7,c,d0,d3,f,h,j,n,p,q,r,t,w]
       ·rcases D with D|D|D
        ·linarith only[B,C,D,G,J,L,W,a0,b0,b3,b7,c,c0,c3,d3,e2,f,h,j,p,q,r,x]
        ·rcases e6 with e6|e6
         ·rcases I with I|I|I
          ·rcases a6 with a6|a6|a6
           ·linarith only[F,G,I,M,W,X,a0,a6,b7,d3,f,j,p,q,r,w]
           {rcases j1 with j1|j1;{rcases A with A|A;{linarith only[A,B,C,D,F,G,J,Q,W,a0,a1,a6,b7,c3,d3,d7,d9,e6,f,h,j,j1,p,q,r,x]};{rcases g1 with g1|g1;{rcases c4 with c4|c4<;>linarith only[A,B,C,D,G,I,J,M,Q,a1,a4,a6,c3,c4,c7,d0,d3,d7,e6,f,g1,h,j,j1,n,p,q,r,t,w,x]};{linarith only[A,B,C,D,I,J,L,Q,X,a0,b7,c,c3,d3,d7,d9,e6,f,g1,j,j1,p,q,r,t,w]}}};{rcases A with A|A;{rcases E with E|E|E;{linarith only[E,U,j1]};{rcases u with u|u<;>linarith only[A,B,C,D,E,G,I,J,L,Q,U,W,a0,a1,a6,b3,b7,d3,d7,e6,f,j,j1,n,p,q,r,t,u,x]};{linarith only[A,D,E,F,I,L,U,W,a0,a4,a9,b7,c,c3,d3,d7,e6,f,j,p,q,r,x]}};{rcases u with u|u<;>linarith only[A,B,C,D,I,J,L,Q,U,W,X,a0,a1,a3,a6,b7,c,d3,f,j,j1,n,q,r,t,u,w,x]}}}
           {rcases A with A|A;{rcases E with E|E|E;{linarith only[A,B,C,E,G,I,J,U,a0,a6,b7,c3,d3,d7,d9,e6,f,j,p,q,r,w,x]};{rcases f5 with f5|f5;{linarith only[A,D,G,L,W,a0,a9,b7,c3,c8,d3,d7,d9,e6,f5,p]};{rcases u with u|u;{linarith only[A,B,C,D,G,I,J,L,U,a0,a6,b0,c,c3,d7,e6,f,f5,j,p,q,r,u,x]};{rcases b4 with b4|b4<;>linarith only[A,B,C,D,E,G,I,J,L,U,a0,a3,a4,a6,b4,c,c3,d7,d9,e6,f,j,p,q,u,w,x]}}};{linarith only[A,D,E,F,I,L,U,W,a0,a4,a9,b7,c,c3,d3,d7,e6,f,j,p,q,r,x]}};{rcases n9 with n9|n9;{rcases f5 with f5|f5;{linarith only[A,D,G,I,L,U,a0,a3,a9,b7,c,c3,c8,d3,d7,e6,f,f5,j,n9,q,t,w,x]};{rcases V with V|V;{linarith only[A,D,G,I,L,M,V,a0,c,c3,d0,d7,e6,f,f5,j,p,q,r,t,w,x]};{rcases b5 with b5|b5;{linarith only[D,G,I,L,N,V,a6,b0,b5,c,c3,d0,d7,e6,f,f5,h,p,q,r,t,x]};{rcases a2 with a2|a2;{linarith only[a2,b6,f5]};{rcases u with u|u;{linarith only[A,I,M,V,a0,a2,a8,b2,b5,c,d0,f,f5,j,n,p,q,r,t,u,w,x]};{rcases E with E|E|E<;>linarith only[A,D,E,F,I,L,Q,U,V,W,a0,a2,a4,a8,b2,b3,b5,c,c3,d2,d7,e2,e6,f,j,n,p,q,t,u,w,x]}}}}}};{rcases c4 with c4|c4;{linarith only[A,B,C,D,G,I,J,L,X,a0,c,c4,c7,d0,d3,f,h,j,n,n9,p,q,r,w,x]};{rcases b5 with b5|b5<;>linarith only[A,B,C,D,G,I,J,L,Q,W,a0,a6,b0,b5,c,c3,c4,d0,d7,d9,e6,f,h,j,n,n9,p,q,t,w,x]}}}}
          ·linarith only[B,C,D,G,I,J,L,U,W,a0,b0,b3,b7,c,c0,c3,d3,e2,f,h,j,p,q,r,x]
          {rcases E with E|E|E;{linarith only[B,C,D,E,I,J,L,U,X,a0,b0,b1,b7,b9,c,c3,d3,d7,d9,e6,f,h,j,q,r,t]};{rcases A with A|A<;>rcases u with u|u<;>linarith only[A,B,C,D,E,G,I,J,L,U,W,a0,a4,b0,b3,b7,c,d3,d7,d9,e6,f,h,j,n,q,r,t,u,w,x]};{rcases A with A|A<;>linarith only[A,B,C,D,E,F,I,J,L,U,W,X,a0,a4,a9,b7,c,c3,d3,d7,e6,f,h,j,q,r,t]}}
         {rcases a2 with a2|a2;{linarith only[B,C,G,M,N,X,a2,a8,b0,b6,c,c8,d2,e6,f,h,n,p,s4,t]};{rcases c4 with c4|c4;{rcases A with A|A<;>linarith only[A,B,D,L,M,a0,a2,a4,a8,b0,c,c4,c7,d0,d2,d3,e2,e6,f,h,j,n,p,q,r,x]};{rcases b4 with b4|b4;{linarith only[B,M,a0,a2,a8,b3,b4,c,c4,d2,e6,f,h,j,n,p,q,t,w,x]};{rcases A with A|A<;>linarith only[A,B,D,L,M,U,a0,a2,a8,b4,c,c4,d2,e6,f,h,j,n,p,q,t,w,x]}}}}
        ·linarith only[B,C,D,G,J,K,L,Q,W,X,a0,b0,b1,b7,c,c3,d3,f,f3,h,j,q,r,t]
   ·rcases e4 with e4|e4
    ·rcases f8 with f8|f8
     ·rcases G with G|G
      ·rcases e8 with e8|e8
       ·rcases c with c|c|c
        ·linarith only[F,K,M,X,a7,c,e8,f,h,j,r,t]
        {rcases f2 with f2|f2;{linarith only[F,J,K,N,Q,U,a1,a3,a7,a9,b1,b3,b6,b9,c,d0,f,f2,h,r,x]};{rcases S with S|S|S;{linarith only[F,K,N,S,U,a1,b2,b3,b7,c,c0,d9,e8,f,f2,h,j,n,p,q,r,t]};{rcases I with I|I|I;{linarith only[B,C,F,I,K,Q,X,a1,a3,b3,c,e8,f,f2,j,n,p,q,r,t]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[F,I,J,S,X,a1,a3,a5,a9,b2,b3,b6,b7,c,c0,e8,f,f2,f8,j,p,r,t]};{linarith only[S,a5,a9,d4,e2,e8,j]};{linarith only[F,I,J,N,S,W,a1,a3,a5,b2,b3,b6,b7,c,c0,f,f2,f8,h,p,r,t,x]};{rcases E with E|E|E;{linarith only[E,F,J,K,N,S,U,a1,b2,b3,b6,b7,c,c0,e8,f,f2,f8,h,j,p,r,t]};{linarith only[B,C,E,K,N,S,a1,a5,b1,c,e8,f,h,j,n,t,x]};{rcases c1 with c1|c1|c1<;>linarith only[E,F,I,J,N,S,X,a1,a3,a5,a9,b2,b3,b6,b7,b8,c,c0,c1,d4,e4,f,f2,f8,h,j,n,p,q,r,t]}};{linarith only[F,K,S,a1,a5,a7,b1,b2,b3,b7,c,c0,e2,e8,f,f2,f8,h,j,p,r]}};{linarith only[G,I,J,N,X,a1,a3,b3,b6,c,d4,f,h,n,q,t]}};{linarith only[C,F,J,K,N,S,W,X,a1,a7,b1,b6,b7,b9,c,c0,e4,f,h,n,r,w]}}}
        {rcases a5 with a5|a5|a5|a5|a5;{linarith only[B,C,F,K,Q,X,a3,a5,b0,b3,c,e4,e8,f,j,n,p,q,r,t]};{linarith only[F,G,J,K,X,a5,a7,a9,b0,b6,c,d4,e2,e4,e8,f,h,j,r]};{linarith only[F,K,N,W,a4,a5,b0,b2,b3,b7,c,c0,e4,e8,f,h,n,p,q,r,t]};{rcases r5 with r5|r5<;>linarith only[B,C,F,G,J,K,N,X,a5,a7,b0,b3,b6,c,e4,e8,f,h,j,n,p,r,r5,t]};{linarith only[F,G,K,X,a5,a7,b0,c,e4,e8,f,h,j,p,r]}}
       {rcases l0 with l0|l0;{rcases q0 with q0|q0;{linarith only[c7,e0,l0,q0]};{rcases m6 with m6|m6;{linarith only[J,N,W,b3,b6,b7,e0,e4,e8,m6,p,q0,w]};{rcases c with c|c|c<;>linarith only[F,G,J,M,Q,X,a0,a1,a7,a9,b0,b6,b8,c,c9,d1,d4,f,h,m6,p,r,w]}}};{rcases f7 with f7|f7;{rcases j7 with j7|j7;{rcases c with c|c|c<;>linarith only[B,C,G,J,K,M,X,a1,a3,a7,a9,b0,b1,b9,c,d4,e4,e8,f,h,j7,n,p,r,w,x]};{rcases l6 with l6|l6;{rcases f6 with f6|f6;{rcases k9 with k9|k9;{rcases j3 with j3|j3;{rcases m7 with m7|m7;{rcases c with c|c|c<;>linarith only[B,C,F,M,X,a1,a7,a8,a9,b0,b2,c,c0,c7,c8,d4,e0,e8,f,f6,f7,h,j3,j7,l0,m7,n,r,s2,x]};{rcases q7 with q7|q7<;>linarith only[B,C,F,J,U,W,a7,a9,b1,b3,b6,b7,b9,c8,c9,d0,d4,e4,e8,f,f6,j,j3,j4,j7,k9,l0,m7,n,q7,t,w,x]}};{rcases c with c|c|c<;>linarith only[B,C,G,J,K,M,Q,a0,a1,a3,a7,b0,b6,b8,c,e4,e8,f,f7,h,j3,k9,n,p,q,r,w]}};{rcases c with c|c|c<;>linarith only[B,C,G,J,K,Q,X,a0,a1,a3,a7,b0,b6,c,d1,e4,e8,f,f7,h,j7,k9,l6,n,r,w]}};{rcases c with c|c|c<;>linarith only[B,C,F,G,J,K,U,a1,a4,b0,b6,c,c8,d0,e4,e8,f,f6,f7,h,j,j7,l6,n,p,q,t,x]}};{rcases c with c|c|c<;>linarith only[B,C,F,G,J,K,M,X,a0,a1,a3,a4,a9,b0,b6,c,c8,d1,e4,f,f7,h,l6,n,q,t,x]}}};{rcases S with S|S|S<;>linarith only[M,S,W,b3,d9,f7,f8]}}}
      ·rcases c with c|c|c<;>linarith only[B,C,G,K,M,W,X,a0,a1,a7,b0,b3,b7,c,c0,c8,d1,e2,e4,f,h,j,n,p,q,x]
     {rcases S with S|S|S;{linarith only[S,d9,f3,f8]};{rcases m8 with m8|m8;{linarith only[S,W,a0,b1,e2,f8,m8]};{rcases g7 with g7|g7;{rcases E with E|E|E;{linarith only[E,d9,f3,f8]};{rcases n0 with n0|n0;{linarith only[E,S,W,a7,b0,b1,e0,f3,f8,g7,n0,x]};{rcases c with c|c|c<;>linarith only[B,C,E,F,J,M,X,a0,a1,a7,a9,b0,b3,b6,b8,c,c9,e4,f,g7,h,j,n,n0,p,r,x]}};{linarith only[E,X,g7]}};{rcases E with E|E|E;{linarith only[E,d9,f3,f8]};{rcases c with c|c|c<;>linarith only[B,C,E,J,K,M,Q,W,a0,a1,a3,a7,a9,b0,b1,b3,b6,c,e4,f,f3,f8,g7,h,j,m8,n,p,q,r,w]};{rcases c with c|c|c<;>linarith only[B,C,E,F,J,K,M,N,W,X,a0,a1,a7,b1,b3,b6,c,c8,e4,f,f3,f8,h,j,m8,n,p,q,r]}}}};{linarith only[M,S,W,f8]}}
    {rcases c with c|c|c;{linarith only[B,C,K,M,X,a0,b1,b9,c,e4,f,h,j,n,p,t]};{linarith only[B,C,K,W,X,a0,a1,a3,a4,a9,c,c8,e4,f,h,j,n,p,q,t]};{rcases a2 with a2|a2<;>linarith only[B,C,W,X,a2,a8,b0,b1,b6,b7,b9,c,c0,c8,e4,f,h,j,n,p,q,t]}}
  ·rcases G with G|G
   ·rcases e7 with e7|e7
    ·rcases V with V|V
     ·rcases h6 with h6|h6
      ·rcases g0 with g0|g0
       ·linarith only[X,b6,e7,g0]
       ·rcases C with C|C
        ·rcases c with c|c|c<;>linarith only[B,C,G,J,M,N,Q,W,a0,a1,a7,b0,b3,b6,b7,b8,c,c0,f,g0,h,j,n,p,q,r,t]
        ·rcases h3 with h3|h3
         ·rcases c with c|c|c<;>linarith only[B,C,F,G,K,M,N,Q,U,X,a0,a1,a7,b0,b3,b8,c,c8,d0,e2,f,h,h3,j,n,p,q,x]
         ·rcases c3 with c3|c3
          {rcases c with c|c|c;{rcases s0 with s0|s0<;>linarith only[C,F,K,M,X,a3,a7,a9,b2,b3,b8,c,c0,c3,c9,d1,e0,e7,f,h,h3,h6,j,n,r,s0,x]};{rcases p4 with p4|p4;{rcases p9 with p9|p9;{linarith only[B,J,N,Q,a1,b3,b8,c,c0,c9,d4,f,g0,h,h9,p,p4,p9,r,t]};{rcases q3 with q3|q3<;>linarith only[K,N,Q,V,a1,a4,a7,a8,a9,b2,b3,b6,b7,b8,c,c3,c7,d4,e0,f,g0,h,h0,h3,n,p4,p9,q,q3,r,t]}};{rcases g3 with g3|g3;{linarith only[B,C,J,N,Q,a1,a7,b8,c,c0,c9,f,g0,g3,h,p,p4,r]};{rcases k4 with k4|k4;{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[B,C,F,M,N,Q,U,V,a1,a4,a5,a7,a9,b8,c,c3,c7,c9,d0,e7,f,h,h6,j,k4,n,r,t,w,x]};{linarith only[N,W,a1,a3,a7,b2,b3,b7,b8,c,d4,e0,e7,f,g3,h,j,k4,q,r,t]}}}};{linarith only[N,Q,V,a4,a7,a8,b0,b6,b8,c,c3,c7,f,g0,h,h3,n,q]}}
          {rcases l5 with l5|l5;{rcases c with c|c|c;{linarith only[F,M,Q,a3,b2,b3,c,c0,c9,d4,e7,f,h,j,l5,r,t,x]};{rcases l2 with l2|l2;{linarith only[C,N,V,X,a1,a7,a9,b2,b3,c,c3,c9,d4,e0,f,h,h9,l2,t]};{rcases g3 with g3|g3;{linarith only[B,C,G,J,N,Q,a1,a4,b6,b8,c,c3,c7,f,g0,g3,h,h3,p,q,r]};{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[F,M,N,Q,V,W,a1,a3,a4,a5,a7,b2,b7,b8,c,c3,e7,f,g3,h,h0,h3,j,l2,n,r,x]}}};{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[C,F,G,N,Q,V,W,a4,a5,a7,a8,b0,b2,b7,b8,c,c0,c7,c9,d2,d4,d7,f,g0,h,h6,j,l5,n,p,q,r,t,w]}};{rcases c with c|c|c<;>linarith only[C,G,K,M,Q,V,X,a0,a1,a4,a8,b0,b2,b3,b8,c,c0,c7,d1,e0,e7,f,g0,h,h6,l5,n,q,r,t]}}
      ·rcases c with c|c|c<;>linarith only[G,K,M,N,U,V,W,X,a0,a1,a4,a8,b0,b1,b2,b6,b7,b9,c,c0,d0,f,h,h6,j,n,q,r,t]
     {rcases c with c|c|c;{rcases q1 with q1|q1;{rcases g3 with g3|g3;{linarith only[F,Q,X,a0,a7,b8,c,d1,f,g3,h,q,q1,r,w]};{rcases n4 with n4|n4;{linarith only[M,Q,V,a0,a7,b3,b8,c,c9,f,h,j,n4,r,w,x]};{rcases S with S|S|S<;>linarith only[F,K,M,Q,S,V,X,a0,a7,a9,b1,b2,b7,b9,c,c0,c9,d4,d9,e0,e2,e7,f,g3,h,j,n4,q,r,t]}}};{linarith only[F,M,Q,V,a7,b3,b6,c,c9,e0,f,h,j,q1,r,t,x]}};{rcases j5 with j5|j5;{rcases l9 with l9|l9;{rcases k5 with k5|k5;{linarith only[K,N,V,X,a1,a7,a9,b2,c,d4,f,h,h9,k5,r]};{rcases a5 with a5|a5|a5|a5|a5<;>linarith only[F,M,N,Q,U,V,a1,a3,a4,a5,a7,a9,b3,b8,c,c7,d0,e7,f,h,h0,j5,k5,l9,n,q,r,t,x]}};{linarith only[F,N,V,a1,a4,a9,b3,c,c7,e7,f,h,j,j5,l9,n,q,t,w]}};{linarith only[K,N,Q,V,W,a1,a7,b3,b7,b8,c,e7,f,h,j,j5,r,t]}};{linarith only[G,Q,V,W,a0,a4,a8,b0,b2,b6,b8,c,c0,c7,e7,f,h,j,n,q,r,t]}}
    {rcases c6 with c6|c6;{linarith only[X,c6,e7]};{rcases C with C|C;{linarith only[C,b6,c6]};{rcases S with S|S|S;{linarith only[C,S,X,b3,b7,c6,c8,d9,e7,n,t]};{rcases E with E|E|E;{linarith only[C,E,X,b3,b7,c6,c8,d9,e7,n,t]};{rcases k8 with k8|k8;{linarith only[C,E,M,W,a0,a7,b3,b7,c6,c8,e7,k8,n,x]};{rcases f2 with f2|f2;{rcases c with c|c|c;{rcases q6 with q6|q6<;>linarith only[B,C,E,K,M,Q,S,W,X,a0,a3,b1,b2,b3,b7,c,c6,c7,c9,e0,f,h,j,k8,n,q6,r,t,x]};{rcases d6 with d6|d6;{rcases p8 with p8|p8<;>linarith only[B,C,E,F,M,N,Q,S,W,a1,b1,b3,b7,b8,c,c6,c7,c9,d6,d9,e0,f,h,j,k8,n,p8,r,s3,t,w,x]};{linarith only[B,C,E,Q,S,W,a1,a9,c,c8,d6,d9,f,h,j,k8,n,q,s3,t,x]}};{linarith only[F,K,N,Q,W,a3,a7,b0,b8,c,f,f2,h,k8,r,s2,t,x]}};{linarith only[C,S,a8,b6,c6,c8,f2,n]}}};{rcases c with c|c|c<;>linarith only[E,F,G,K,M,Q,S,W,X,a0,a1,a3,a7,a8,a9,b1,b2,b3,b6,b7,b8,c,c6,d4,e7,f,h,j,n,q,r,t]}};{rcases c with c|c|c;{rcases q8 with q8|q8<;>linarith only[B,C,F,K,M,S,W,X,a0,a7,b1,b2,b7,b9,c,c6,c8,e7,f,h,j,n,q,q8,t,w]};{linarith only[F,K,N,S,W,a1,a7,b2,b7,c,c6,e7,f,h,j,n,q,r,t,w]};{linarith only[F,G,S,W,a7,a8,b0,b2,b6,b7,c,c6,e7,f,h,j,n,p,q,t,w]}}}}}
   {rcases c with c|c|c;{linarith only[G,M,Q,W,X,a0,a3,a8,b1,b2,b6,b7,b9,c,c0,f,h,j,n,p,q,r]};{linarith only[F,G,N,Q,W,a0,a1,a4,a8,b6,b8,c,f,h,n,p,q,t,w,x]};{rcases D with D|D|D;{linarith only[D,F,G,L,Q,W,a0,a3,a8,b0,b1,b2,b6,b7,b9,c,c0,f,h,j,n,p,q,r,w]};{rcases V with V|V;{rcases I with I|I|I<;>linarith only[D,G,I,L,M,U,V,W,X,a0,a4,a8,b0,b1,b2,b6,b7,b9,c,c0,d9,f,h,j,n,p,q,r,t]};{rcases b4 with b4|b4;{linarith only[D,G,L,Q,U,V,W,X,a0,a4,a8,b4,b6,c,f,h,j,n,q,t,w,x]};{rcases c1 with c1|c1|c1<;>linarith only[D,G,L,M,Q,U,V,W,X,a0,a4,a8,b0,b4,b6,c,c1,f,h,j,n,p,q,t,x]}}};{rcases V with V|V<;>linarith only[D,G,L,Q,U,V,W,X,a0,a8,b0,b1,b2,b6,b7,b9,c,c0,d0,f,h,j,n,p,q,r,t]}}}
 ·rcases c with c|c|c
  ·linarith only[F,M,Q,X,a0,a9,b1,b8,b9,c,f,h,j,n,q,t,w]
  ·linarith only[F,K,N,Q,W,a1,a3,a4,a9,b1,b8,b9,c,f,h,n,q,r,t,x]
  ·rcases D with D|D|D
   ·linarith only[D,F,L,Q,U,W,X,a4,a9,b0,b1,b8,b9,c,f,h,j,n,q,s3,t,w]
   ·rcases a6 with a6|a6|a6
    ·linarith only[F,M,Q,X,a0,a6,a9,b1,b8,b9,f,h,j,n,q,t,w]
    ·rcases j9 with j9|j9
     ·linarith only[D,F,M,N,U,X,a1,a6,a9,b0,b8,c,e2,f,h,j9,n,p,q,t,x]
     ·rcases b5 with b5|b5
      {rcases I with I|I|I;{rcases u with u|u;{linarith only[D,F,I,Q,a1,a6,b1,b5,b8,b9,f,h,j,n,q,t,u,w,x]};{rcases e9 with e9|e9;{rcases S with S|S|S;{linarith only[D,F,I,M,N,S,a1,a6,b0,b1,b5,b9,c,d2,e9,f,n,p,q,t,u,w,x]};{linarith only[D,F,I,M,N,Q,S,a1,a6,a9,b0,b5,c,d2,e9,f,j9,p,t,u,w]};{rcases V with V|V;{linarith only[D,N,Q,S,V,X,a1,a6,b1,b5,b9,d0,d2,e9,f,h,t,u]};{rcases E with E|E|E;{linarith only[D,E,F,I,M,N,S,V,a1,a6,b0,b1,b5,b9,c,d2,e9,f,p,t,u,x]};{rcases c5 with c5|c5<;>linarith only[D,E,I,M,N,Q,S,V,a1,a6,b1,b5,b9,c5,d0,d2,e9,f,h,t,u]};{linarith only[D,E,F,I,L,M,N,X,b1,b5,b9,c,d0,d2,e9,f,n,p,q,t,u]}}}};{linarith only[b3,d7,e9,n]}}};{linarith only[D,I,K,W,X,a1,a3,a4,a6,a9,b1,b5,b8,b9,f,h,j,n,q,r,t]};{linarith only[D,F,I,K,N,W,a1,a3,a4,a6,a9,b1,b5,b9,d0,f,h,j9,n,q,r,t]}}
      ·rcases A with A|A
       {rcases r6 with r6|r6;{linarith only[A,B,D,N,a1,a4,a6,a9,b0,b5,b8,c,c7,d7,d9,e2,f,h,h1,j9,n,p,p7,q,r6,t]};{rcases l1 with l1|l1;{rcases u with u|u;{linarith only[A,D,K,L,M,U,a0,a1,a3,a6,b5,e2,f,h,j,j9,l1,r,t,u]};{rcases b4 with b4|b4<;>linarith only[A,D,F,L,M,U,a3,a9,b4,c,d2,d7,f,h,j,l1,n,p,t,u,w,x]}};{rcases b4 with b4|b4;{rcases u with u|u<;>linarith only[A,D,L,M,N,U,a0,a3,a9,b2,b4,b5,b7,b8,c,d2,d7,d9,e0,f,h,h9,j,j9,l1,n,p,r6,t,u,w]};{linarith only[A,D,K,L,N,U,W,a3,a4,a9,b4,c,f,h,l1,n,p,q,r,t,w]}}}}
       ·rcases c6 with c6|c6
        ·rcases c4 with c4|c4<;>linarith only[A,B,D,L,N,U,X,a4,b1,b9,c,c4,c6,c7,d0,f,h,j,n,p,q,t,w]
        ·rcases a2 with a2|a2
         ·linarith only[A,F,N,Q,U,W,a2,a3,a4,a8,b1,b2,b5,b9,c,c6,c8,f,h,j,n,q,t,w]
         ·rcases V with V|V
          ·linarith only[A,U,V,W,X,a0,a2,a4,a8,a9,b1,b2,b5,b9,c,c6,f,h,j,n,q,t,w]
          ·rcases m0 with m0|m0
           ·rcases u with u|u<;>linarith only[A,D,L,M,N,V,a2,b1,b2,b9,c,d0,e0,f,j,j4,m0,n,p,q,t,u,w,x]
           ·rcases u with u|u
            ·linarith only[A,D,L,N,V,W,X,a4,b1,b2,b9,c,c6,d0,f,h,j,n,p,q,t,u,w]
            ·rcases C with C|C
             ·rcases l3 with l3|l3
              ·linarith only[A,D,M,N,a1,a3,a6,b5,b8,d0,f,h,j,j9,l3,n,q,t,u,w]
              ·rcases I with I|I|I
               ·rcases e1 with e1|e1
                ·linarith only[A,D,F,I,L,W,a2,a4,a8,a9,b1,b2,b9,c,d0,d1,e1,f,j,n,p,q,u]
                ·rcases h7 with h7|h7
                 ·linarith only[A,b5,e1,h7]
                 ·rcases m1 with m1|m1
                  ·rcases b4 with b4|b4<;>linarith only[A,D,L,M,U,V,a4,b4,b5,c,f,h,h7,l3,m1,n,p,q,t,u,w,x]
                  ·rcases e9 with e9|e9
                   ·rcases c3 with c3|c3
                    ·rcases b4 with b4|b4<;>linarith only[D,F,I,L,N,U,a2,a3,a8,a9,b2,b4,b5,c,c3,d2,d9,e9,f,h,j,l3,m1,p,t,u,w]
                    ·rcases g4 with g4|g4
                     {rcases E with E|E|E;{rcases c2 with c2|c2;{rcases k7 with k7|k7;{linarith only[A,E,F,I,N,a2,a4,a8,a9,b2,c,c2,d2,f,g4,h,j,k7,n,p,u,w]};{rcases l7 with l7|l7;{rcases c5 with c5|c5;{rcases j2 with j2|j2;{rcases k0 with k0|k0<;>linarith only[A,B,C,E,I,M,Q,U,a0,a8,a9,b1,b7,b8,b9,c,c3,c5,c6,d2,d7,d9,e1,f,j,j2,k0,k7,l7,n,u,w]};{linarith only[A,E,N,V,a2,a4,a8,c,c5,c7,d2,d7,f,h,h1,j,j2,k7,l7,m0,n,p,u,w]}};{rcases r2 with r2|r2;{rcases k0 with k0|k0<;>linarith only[A,E,I,M,Q,U,a0,a3,a8,a9,b1,b7,b9,c,c2,c3,c5,c6,d7,d9,e1,f,f3,j,k0,k7,l7,n,q,r2,u,w]};{linarith only[A,E,I,M,N,V,a2,a4,a8,b1,c,c5,c7,d2,f,j,k7,l7,n,p,q,r2,u,w]}}};{linarith only[A,E,F,I,N,V,a2,a8,b2,b8,c,c2,d2,f,h,j,k7,l7,n,p]}}};{rcases b4 with b4|b4;{linarith only[F,I,N,a2,a4,a8,a9,b2,b4,b8,c,c2,f,g4,h,j,n,p,q,w]};{rcases c5 with c5|c5;{rcases j2 with j2|j2;{rcases q2 with q2|q2<;>linarith only[C,E,F,I,Q,U,a0,a2,a8,a9,b2,b4,b7,b8,c,c2,c6,d2,d7,d9,f,g4,j,j2,n,p,q2,u,w]};{linarith only[A,E,M,V,a2,a4,a8,b4,c,c5,c7,f,g4,h,j,j2,n,p,q,u,w]}};{linarith only[A,I,M,Q,U,V,a0,a2,a4,a8,b4,c,c2,c5,d2,d7,f,f3,g4,j,n,p,w]}}}};{linarith only[E,c6,g4,m1]};{rcases b4 with b4|b4<;>linarith only[A,D,E,F,I,L,M,N,Q,a2,a4,a8,a9,b2,b4,b8,c,d2,d7,e1,f,g4,h,j,n,p,q]}}
                     {rcases g8 with g8|g8;{linarith only[Q,a3,a9,b1,b2,b5,b9,d9,e1,g4,g8,w]};{rcases S with S|S|S;{linarith only[S,V,b2,d9,g4,u]};{rcases b4 with b4|b4<;>linarith only[D,F,I,L,N,S,a3,a9,b2,b4,c,d2,d9,e9,f,g4,g8,h,j,l3,m1,p,t,u,w,x]};{rcases E with E|E|E;{linarith only[E,V,b2,d9,g4,u]};{rcases c5 with c5|c5<;>linarith only[A,D,E,N,Q,S,V,a1,a6,c5,d0,f,g8,h,h7,n,q,u,w]};{rcases b4 with b4|b4<;>linarith only[A,C,D,E,F,I,L,N,W,a9,b2,b4,c,d0,d2,d7,d9,e1,f,g4,h,h1,j,m0,n,p,q,u]}}}}
                   ·linarith only[b3,d7,e9,n]
               ·linarith only[I,U,a0,b5]
               {rcases c5 with c5|c5;{rcases b4 with b4|b4<;>linarith only[A,D,I,L,U,V,W,a4,a9,b1,b4,b9,c,c5,f,h,j,n,q,u,w]};{linarith only[A,D,I,L,N,V,W,a4,b1,b8,c,c5,f,f3,h,j,n,q,u,w]}}
             ·linarith only[A,B,C,U,X,a0,a2,a8,a9,b1,b5,b9,c,c6,c8,c9,f,h,j,m0,n,t,u,w]
    ·rcases b5 with b5|b5
     {rcases u with u|u;{rcases f9 with f9|f9<;>linarith only[D,F,L,N,W,a4,a6,b1,b5,b9,d0,f,f9,h,n,p,q,t,u,w,x]};{rcases c6 with c6|c6;{linarith only[D,F,L,N,U,a4,a6,b1,b5,b9,c6,c7,d0,f,h,n,p,q,t,u,w,x]};{rcases f5 with f5|f5;{linarith only[D,L,M,N,U,a3,a6,a9,b0,b1,b9,c,c8,f,f5,h,n,p,q,t,u,x]};{rcases a2 with a2|a2;{linarith only[F,N,Q,W,a2,a4,a6,a8,b1,b2,b5,b8,b9,c6,d0,f,f5,h,q,r,t,u,w]};{rcases E with E|E|E;{linarith only[D,E,F,L,N,U,a2,a3,a6,a8,b1,b2,b5,b9,f,f5,h,p,q,r,t,u,w]};{rcases b4 with b4|b4<;>linarith only[D,E,F,L,N,U,a2,a3,a6,a8,a9,b1,b2,b4,b5,b9,c,f,f5,h,n,p,q,r,t,u,w,x]};{linarith only[D,E,F,L,N,W,a2,a4,a8,b1,b2,b5,b8,b9,c,c6,d0,f,f5,h,p,q,r,t]}}}}}}
     ·rcases c2 with c2|c2
      ·rcases A with A|A
       ·linarith only[A,D,F,L,M,N,U,a6,a9,b5,b8,c2,e2,f,h,n,q,t,x]
       ·rcases S with S|S|S
        {rcases a2 with a2|a2;{rcases c5 with c5|c5<;>linarith only[A,F,N,Q,S,U,a2,a3,a8,b1,b5,b8,b9,c,c5,c8,f,h,j,n,p,q,t,w]};{rcases V with V|V;{linarith only[A,D,L,S,U,V,X,a2,a8,b1,b2,b5,b8,b9,c,f,h,j,n,p,q,t,w]};{rcases r4 with r4|r4;{linarith only[A,M,b5,c2,r4]};{rcases u with u|u;{linarith only[A,D,L,S,U,V,X,b1,b8,b9,c,f,h,j,n,p,q,r4,t,u,w]};{rcases f4 with f4|f4;{linarith only[V,a2,b2,e0,f4,u]};{rcases c6 with c6|c6;{linarith only[A,N,Q,S,U,V,X,a4,a8,b1,b9,c,c6,c7,f,f4,h,h1,j,n,p,q,t,w]};{rcases h5 with h5|h5;{rcases m4 with m4|m4;{rcases j6 with j6|j6;{rcases e1 with e1|e1;{linarith only[A,D,F,L,S,a0,a2,a3,a8,b1,b2,b9,c,e1,f,f4,h,h1,j,j6,m4,n,q]};{rcases m5 with m5|m5;{linarith only[A,F,M,S,V,a2,a8,b2,b8,c,d2,e1,f,f4,h,h1,j,j6,m5,n,p,w]};{rcases n6 with n6|n6;{rcases n7 with n7|n7;{linarith only[A,F,S,U,V,a8,b2,b7,b8,c2,c6,d9,f,f4,h5,j4,j6,m4,n,n6,n7,q,w]};{rcases r0 with r0|r0<;>linarith only[A,M,S,V,a0,a2,a3,a8,b2,b8,c,c2,d2,d7,f,f4,h,h1,j,j6,m5,n,n7,p,q,r0,u,w]}};{rcases c5 with c5|c5<;>linarith only[A,M,S,V,a4,a8,b1,c,c5,c7,d2,d7,f,f4,h,h1,j,j4,j6,m5,n,n6,p,u,w]}}}};{linarith only[N,Q,S,U,a8,b1,b9,f4,h5,j6,m4,u]}};{linarith only[F,N,S,U,a2,a8,a9,b2,c,c2,c6,f,f4,h,j,m4,n,p,q,u,w]}};{linarith only[A,F,S,U,a8,b1,b2,b8,b9,c,c2,c6,d1,f,f4,h,h1,h5,n,p,q,u]}}}}}}}}
        ·linarith only[A,D,F,L,M,N,S,U,a9,b5,b8,c,c2,e2,f,h,n,q,t,x]
        ·rcases u with u|u
         ·rcases V with V|V<;>linarith only[A,D,L,N,U,V,W,X,a4,b1,b5,b9,c,d0,d1,f,h,j,n,p,q,t,u,w]
         ·rcases a2 with a2|a2
          ·linarith only[A,F,Q,U,W,X,a2,a4,a8,b1,b5,b8,b9,c,c8,f,h,j,n,q,t,u,w]
          {rcases I with I|I|I;{rcases g1 with g1|g1;{linarith only[A,b5,c2,g1]};{rcases h7 with h7|h7;{linarith only[A,D,F,I,L,X,a0,a2,a8,a9,b1,b2,b9,c,d0,f,g1,h7,j,n,p,q,u]};{rcases c4 with c4|c4;{linarith only[A,B,D,I,L,N,X,a4,c,c4,c7,d0,f,h,h7,j,n,p,q,t,w]};{rcases E with E|E|E;{rcases p1 with p1|p1;{linarith only[E,F,I,Q,U,a0,a2,a8,b1,b2,b8,b9,c,f,j,n,p,p1,p7,q,u,w]};{rcases h5 with h5|h5;{rcases m9 with m9|m9;{rcases q9 with q9|q9;{linarith only[A,D,E,F,I,L,U,a2,a3,a8,b2,c,c2,d2,f,j,m9,n,p,q9,r,u,w]};{rcases e1 with e1|e1;{linarith only[A,D,E,F,I,L,a9,b1,b2,b9,c,c4,e1,f,h,h9,j,m9,p,p1,q,r,u]};{rcases c3 with c3|c3;{linarith only[S,c3]};{rcases n8 with n8|n8;{rcases r7 with r7|r7;{rcases q4 with q4|q4<;>linarith only[A,D,E,L,Q,U,a2,a8,c2,c3,c4,d7,e1,h5,n,n8,p,q4,q9,r7,u,w]};{linarith only[F,M,a0,a2,a3,a8,a9,b2,c,c2,c4,f,h,h9,j,n,p,p1,q,r7]}};{linarith only[A,E,F,I,Q,U,a2,a8,b2,b8,c,c2,c3,f,j,m9,n8,p,q,r,u]}}}}};{linarith only[A,E,F,M,N,a2,a3,a8,b1,b2,b9,c,c4,c8,f,h,h5,m9,n,q,u,w]}};{linarith only[A,E,F,I,U,a2,a3,a8,b1,b2,b9,c,c2,c4,d1,d2,d7,f,h5,n,p,u]}}};{linarith only[E,g1]};{rcases b4 with b4|b4<;>linarith only[A,D,E,F,I,L,M,N,a2,a3,a8,b1,b2,b4,b9,c,c4,d0,f,j,n,p,q,u]}}}}};{linarith only[I,U,a0,b5]};{rcases c5 with c5|c5<;>linarith only[A,D,I,L,N,S,W,a3,a4,b1,b8,c,c2,c5,f,h,j,n,q,u,w]}}
      ·rcases I with I|I|I
       {rcases f9 with f9|f9;{rcases a2 with a2|a2;{linarith only[D,F,I,L,M,N,U,a2,a6,a8,b1,b9,c2,c8,f,f9,n,p,q,t,w,x]};{rcases V with V|V;{linarith only[D,L,M,N,U,V,X,a2,a6,a8,b2,c2,f,f9,h,n,p,q,t,w]};{rcases u with u|u<;>rcases A with A|A<;>linarith only[A,D,L,M,N,Q,U,V,X,a3,a6,b5,c,c2,f,f9,h,j,n,p,q,t,u,w,x]}}};{rcases a2 with a2|a2;{linarith only[F,I,M,N,Q,U,a2,a6,a8,b5,b8,c2,c8,f,f9,n,q,w,x]};{rcases V with V|V;{linarith only[M,N,Q,U,V,X,a2,a6,a8,b2,b5,c2,f,f9,h,n,q,t,w]};{rcases e9 with e9|e9;{rcases c5 with c5|c5;{rcases b4 with b4|b4;{rcases u with u|u<;>linarith only[I,M,N,U,V,a2,a3,a8,b1,b2,b4,b5,b9,c,c2,c5,f,h,j,n,p,q,t,u,w]};{rcases u with u|u;{rcases A with A|A<;>linarith only[A,D,L,M,N,U,V,a2,a3,a8,b0,b2,b5,c,c2,c5,f,f9,h,n,p,q,t,u,w]};{rcases r9 with r9|r9<;>linarith only[F,I,U,V,a0,a2,a4,a8,b2,b4,b8,c,c2,c5,d9,f,h,j,n,p,q,r9,u,w]}}};{rcases b4 with b4|b4;{rcases u with u|u<;>linarith only[I,N,V,a2,a6,a8,b1,b2,b4,b8,b9,c,c2,c5,f,f3,h,j,n,p,q,t,u,w,x]};{rcases u with u|u<;>rcases A with A|A<;>linarith only[A,D,I,K,L,M,N,U,V,a0,a2,a3,a8,a9,b0,b2,b4,b5,b8,c,c2,c5,d0,d2,e9,f,f3,f9,h,j,n,p,q,r,t,u,w,x]}}};{linarith only[b3,d7,e9,n]}}}}}
       ·linarith only[D,I,L,M,U,X,a3,a6,a9,b5,b8,c2,f,h,j,n,q,t,w]
       {rcases c6 with c6|c6;{rcases a2 with a2|a2;{linarith only[D,F,I,L,M,N,U,a2,a3,a4,a6,a8,c2,c6,c7,c8,f,h,n,q,t,w,x]};{rcases V with V|V;{linarith only[N,V,X,a2,a4,a6,a8,b2,c2,c6,c7,f,h,n,p,q,t,w]};{rcases u with u|u<;>rcases A with A|A<;>linarith only[A,D,I,K,L,M,N,U,V,a4,a6,b5,c,c2,c6,c7,f,h,j,n,p,q,r,t,u,w,x]}}};{rcases a2 with a2|a2;{linarith only[D,F,I,L,M,N,U,a2,a3,a6,a8,b1,b2,b9,c2,c6,c8,f,h,n,q,w,x]};{rcases c5 with c5|c5;{rcases V with V|V;{linarith only[I,U,V,a2,a6,a8,b2,b5,c2,c5,c6,f,h,j,n,p,q,t,w]};{rcases b4 with b4|b4;{rcases u with u|u<;>linarith only[D,I,L,M,N,U,V,a2,a3,a6,a8,b2,b4,c,c2,c5,f,h,j,n,p,q,t,u,w]};{rcases u with u|u;{rcases A with A|A<;>linarith only[A,D,I,L,M,N,U,V,b0,b2,b5,b8,c,c2,c5,c6,f,h,j,n,q,t,u,w]};{linarith only[D,I,L,U,V,a0,a2,a3,a8,b2,b4,c,c2,c5,f,h,j,n,q,u,w]}}}};{rcases V with V|V;{linarith only[D,I,L,M,N,U,V,a2,a6,a8,b1,b2,b5,c2,c5,c6,f,h,n,q,t,w]};{rcases e9 with e9|e9;{rcases b4 with b4|b4;{rcases u with u|u<;>linarith only[D,I,L,M,N,U,V,b1,b4,b5,b8,b9,c,c2,c5,f,f3,h,j,n,p,q,t,u,w,x]};{rcases u with u|u<;>rcases A with A|A<;>linarith only[A,D,I,L,M,N,U,V,a0,a2,a3,a8,b0,b2,b4,b5,b8,c,c2,c5,c6,d0,d2,e9,f,f3,h,j,n,p,q,t,u,w,x]}};{linarith only[b3,d7,e9,n]}}}}}}
   {rcases I with I|I|I;{rcases c4 with c4|c4;{linarith only[B,D,I,L,N,Q,X,a4,b0,b1,b8,b9,c,c4,c7,f,h,j,n,q,t]};{rcases b4 with b4|b4;{rcases c5 with c5|c5<;>linarith only[B,D,L,N,Q,a3,a9,b1,b4,b9,c,c4,c5,f,h,n,q,t,w]};{linarith only[B,D,F,I,L,M,N,Q,U,X,a9,b1,b4,b9,c,c4,f,j,n,q,t,w]}}};{linarith only[D,I,K,L,W,X,a0,a3,a4,b0,b1,b8,b9,c,f,h,j,r,t]};{linarith only[D,I,L,N,W,X,a3,a4,a9,b0,b1,b9,c,f,h,j,n,q,t]}}
