import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 198550000 in
theorem case_q0 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE:ℤ}
 (f:7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P≤ -1)
 (N:0≤ i)
 (K:0≤ b)
 (v9:0≤ i-b)
 (I:0≤ -i+e)
 (g4:0≤ 1-e)
 (p:0≤ H)
 (d8:0≤ 1-i-H)
 (d0:0≤ -H+e)
 (b5:0≤ a)
 (f0:0≤ a-z)
 (U:0≤ z)
 (f8:0≤ 1-z)
 (d5:0≤ m)
 (a1:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (t:0≤ k+2*i)
 (r:0≤ -2*d+o)
 (e5:0≤ 1+2*d-o)
 (r0:0≤ y)
 (G:0≤ 1-y)
 (a4:0≤ g₁)
 (B:0≤ -a+2*o+i+y)
 (b8:0≤ g)
 (g8:0≤ s)
 (C:0≤ zd)
 (V:0≤ yy)
 (b3:0≤ -g∨0≤ -yy)
 (j:0≤ -d+P)
 (q:0≤ d+P)
 (l2:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (Q:0≤ k+3*i+T)
 (a8:0≤ 1+4*R-e+π₀)
 (w0:0≤ 1+4*T+π₀)
 (a2:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a-2*o+2*i+2*m-π₀-y)
 (a6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b6:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (n:0≤ -2*l+4*i+3*m)
 (b2:0≤ 2*a+2*i+4*R+m)
 (j1:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (E:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (a0:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (D:0≤ -s∨0≤ -4*s+π₀-4*zd∨0≤ -4*s+2*d-o-4*T)
 (W:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (u:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (F:0≤ -k+2*a+4*R-4*H+2*xr)
 (c0:0≤ k-2*a-4*R+4*H-2*xr)
 (c9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (v:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a9:0≤ a-o+2*R-T-2*g+uu)
 (b9:0≤ -a+o-2*R+T+2*g-uu)
 (J:0≤ a-o-yy+R-g+zz)
 (e2:0≤ -a+o+yy-R+g-zz)
 (e0:0≤ xr-yr∨0≤ xr)
 (c1:0≤ -xr+yr∨0≤ yr)
 (S:0≤ -xr)
 (d6:0≤ uu-zz∨0≤ -yr+uu)
 (c5:0≤ -uu+zz∨0≤ -yr+zz)
 (A:0≤ yr-uu∨0≤ yr-zz)
 (x:0≤ 1+w)
 (e1:0≤ 1+w+yr∨0≤ 1+w+yr-zz)
 (L:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (l0:0≤ rA)
 (c4:0≤ 1-rA)
 (b4:0≤ w+rA)
 (d3:0≤ rB)
 (a5:0≤ 1-rB)
 (g5:0≤ rC)
 (b0:0≤ 1-rC)
 (X:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (e9:0≤ rD)
 (c3:0≤ 1-rD)
 (c6:0≤ w+xr+rD∨0≤ w+yr-zz+rC)
 (w1:0≤ rE)
 (w2:0≤ 1-rE)
 (a3:0≤ -k)
 (f3:0≤ -xr-rB∨0≤ -2+xr+rB)
 (k3:0≤ -a+z∨0≤ -2+a-z)
 (j2:0≤ -a-z∨0≤ -2+a+z)
 (s9:0≤ -k-2*z-2*rB∨0≤ -4+k+2*z+2*rB)
 (c2:0≤ -1-d∨0≤ d)
 (h3:0≤ -o∨0≤ -1+o)
 (d9:0≤ -1-R∨0≤ R)
 (g0:0≤ -P∨0≤ -1+P)
 (M:0≤ -R+T)
 (f4:0≤ -d-P∨0≤ -2+d+P)
 (j7:0≤ -2-xr-uu+rA∨0≤ xr+uu-rA)
 (g9:0≤ -d∨0≤ -1+d)
 (b7:0≤ -i∨0≤ -1+i)
 (r2:0≤ -e∨0≤ -1+e)
 (m7:0≤ -2+2*P∨0≤ -2*P)
 (p7:0≤ d-P∨0≤ -2-d+P)
 (r3:0≤ -2-d+P∨0≤ d-P)
 (f1:0≤ -2-yy+g-rC∨0≤ yy-g+rC)
 (l3:0≤ -yy-g-rC∨0≤ -2+yy+g+rC)
 (c8:0≤ -g∨0≤ -1+g)
 (b1:0≤ -1+yy-uu∨0≤ -yy+uu)
 (e7:0≤ -1-2*H-uu∨0≤ 2*H+uu)
 (n5:0≤ -yy+g-rC∨0≤ -2+yy-g+rC)
 (m4:0≤ -2-yr+rD∨0≤ yr-rD)
 (d7:0≤ -4-k+2*a+2*rB∨0≤ k-2*a-2*rB)
 (a7:0≤ -2-R+T∨0≤ R-T)
 (t8:0≤ -k-a+z∨0≤ -2+k+a-z)
 (t9:0≤ -s∨0≤ -1+s)
 (u0:0≤ -1-d-g∨0≤ d+g)
 (k5:0≤ -k-2*P∨0≤ -2+k+2*P)
 (n8:0≤ -k-d-P∨0≤ -2+k+d+P)
 (d2:0≤ -2-uu+rA-rB∨0≤ uu-rA+rB)
 (f9:0≤ -2+xr-uu+rA∨0≤ -xr+uu-rA)
 (h0:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (p0:0≤ -2-yr-rD∨0≤ yr+rD)
 (e4:0≤ -2-xr+rB∨0≤ xr-rB)
 (f2:0≤ -2-xr-rB∨0≤ xr+rB)
 (h8:0≤ -R∨0≤ -1+R)
 (m9:0≤ 2*k-d-P∨0≤ -2-2*k+d+P)
 (q5:0≤ -xr+uu-rA∨0≤ -2+xr-uu+rA)
 (u7:0≤ -a+z-2*P∨0≤ -2+a-z+2*P)
 (k7:0≤ -k-2*a-2*rB∨0≤ -4+k+2*a+2*rB)
 (s0:0≤ -a+z-2*T∨0≤ -2+a-z+2*T)
 (v0:0≤ -k+2*z-2*rB∨0≤ -4+k-2*z+2*rB)
 (l5:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (l6:0≤ -9*d-P∨0≤ -2+9*d+P)
 (l7:0≤ -a+z-2*R∨0≤ -2+a-z+2*R)
 (v2:0≤ -2-uu-rA+rB∨0≤ uu+rA-rB)
 (q6:0≤ -uu∨0≤ -1+uu)
 (j6:0≤ -2-l-o+6*i∨0≤ l+o-6*i)
 (j4:0≤ m-P∨0≤ -1-m+P)
 (r5:0≤ -2-k+xr+rB∨0≤ k-xr-rB)
 (e3:0≤ -H∨0≤ -1+H)
 (h2:0≤ -1-m-uu∨0≤ m+uu)
 (m1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (h7:0≤ 2*d-o∨0≤ -1-2*d+o)
 (f5:0≤ -2-4*i-R-T∨0≤ 4*i+R+T)
 (l1:0≤ -m∨0≤ -1+m)
 (p8:0≤ -2-k∨0≤ k)
 (m8:0≤ -a-3*z∨0≤ -2+a+3*z)
 (t5:0≤ -a+5*z∨0≤ -2+a-5*z)
 (t6:0≤ -1+k-d∨0≤ -k+d)
 (t7:0≤ -1+2*k-d∨0≤ -2*k+d)
 (q1:0≤ -1-d+H∨0≤ d-H)
 (r6:0≤ -d-2*o-P∨0≤ -2+d+2*o+P)
 (u3:0≤ -k-2*o-2*R-2*rA∨0≤ -4+k+2*o+2*R+2*rA)
 (g3:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA)
 (u4:0≤ -k-2*o+2*R-2*rA∨0≤ -4+k+2*o-2*R+2*rA)
 (h6:0≤ -4-k+2*o-2*R+2*rA∨0≤ k-2*o+2*R-2*rA)
 (s1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (f6:0≤ -i+P∨0≤ -1+i-P)
 (c7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (l8:0≤ -k-i∨0≤ -1+k+i)
 (k0:0≤ -d-i∨0≤ -1+d+i)
 (q7:0≤ -H+y∨0≤ -1+H-y)
 (v7:0≤ -2+4*o-xr+rB∨0≤ -4*o+xr-rB)
 (m6:0≤ -R-e∨0≤ -1+R+e)
 (q9:0≤ -a-z+2*H∨0≤ -2+a+z-2*H)
 (k2:0≤ -w-rA∨0≤ -1+w+rA)
 (s5:0≤ -R+w∨0≤ -1+R-w)
 (n3:0≤ b-P∨0≤ -1-b+P)
 (d4:0≤ -i+H∨0≤ -1+i-H)
 (q3:0≤ -2-k-a+z∨0≤ k+a-z)
 (p3:0≤ -m-y∨0≤ -1+m+y)
 (v1:0≤ -1-d+rB∨0≤ d-rB)
 (n1:0≤ -4-k+2*z-6*rB∨0≤ k-2*z+6*rB)
 (s2:0≤ -4-k-14*o+2*T+2*rA∨0≤ k+14*o-2*T-2*rA)
 (k1:0≤ 2*a-2*z-2*i∨0≤ -2-2*a+2*z+2*i)
 (p5:0≤ -H-2*m∨0≤ -1+H+2*m)
 (m2:0≤ -4-k-2*o+2*R+2*rA∨0≤ k+2*o-2*R-2*rA)
 (g6:0≤ -k+2*o+2*R-2*rA∨0≤ -4+k-2*o-2*R+2*rA)
 (k4:0≤ -i-P∨0≤ -1+i+P)
 (r4:0≤ -2-k-2*H∨0≤ k+2*H)
 (p9:0≤ -2-l-o-2*R∨0≤ l+o+2*R)
 (j5:0≤ -2-yr+2*P+rD∨0≤ yr-2*P-rD)
 (r7:0≤ -a+z+2*g₁∨0≤ -2+a-z-2*g₁)
 (p2:0≤ -4-2*k∨0≤ 2*k)
 (h1:0≤ -i-g∨0≤ -1+i+g)
 (k8:0≤ -2+2*i-xr+rB∨0≤ -2*i+xr-rB)
 (s3:0≤ -4-3*k+2*o+2*R+2*rA∨0≤ 3*k-2*o-2*R-2*rA)
 (v5:0≤ -xr-3*yr+rC-rE∨0≤ -2+xr+3*yr-rC+rE)
 (s4:0≤ -4-k-6*o-2*R+2*rA∨0≤ k+6*o+2*R-2*rA)
 (n2:0≤ -2*T-xr-rB∨0≤ -2+2*T+xr+rB)
 (p6:0≤ -k+2*o-2*T-2*rA∨0≤ -4+k-2*o+2*T+2*rA)
 (s6:0≤ -k-2*o+2*T-2*rA∨0≤ -4+k+2*o-2*T+2*rA)
 (l9:0≤ -yr+2*uu+rD∨0≤ -2+yr-2*uu-rD)
 (d1:0≤ -k-4*H-yr-rD∨0≤ -2+k+4*H+yr+rD)
 (s7:0≤ -1-R-xr∨0≤ R+xr)
 (f7:0≤ -d+2*R-P∨0≤ -2+d-2*R+P)
 (h4:0≤ -1-m-zz∨0≤ m+zz)
 (l4:0≤ -2*s-xr-rB∨0≤ -2+2*s+xr+rB)
 (j8:0≤ -k-g∨0≤ -1+k+g)
 (n9:0≤ -1-d+3*R∨0≤ d-3*R)
 (p1:0≤ -d-2*T-P∨0≤ -2+d+2*T+P)
 (u5:0≤ -2*yy-xr-rB∨0≤ -2+2*yy+xr+rB)
 (u6:0≤ -2-R+7*T∨0≤ R-7*T)
 (q4:0≤ -1-R-yr∨0≤ R+yr)
 (h9:0≤ k-yy-g-rC∨0≤ -2-k+yy+g+rC)
 (r9:0≤ -k+2*z+4*g-2*rB∨0≤ -4+k-2*z-4*g+2*rB)
 (p4:0≤ yy-P∨0≤ -1-yy+P)
 (j0:0≤ -2-R+T+2*g₁∨0≤ R-T-2*g₁)
 (q0:0≤ -s+i∨0≤ -1+s-i)
 (e8:0≤ -a+z+2*m∨0≤ -2+a-z-2*m)
 (u2:0≤ k+2*o+2*R+2*rA∨0≤ -4-k-2*o-2*R-2*rA)
 (s8:0≤ -4-k+2*o-4*i-2*R+2*rA∨0≤ k-2*o+4*i+2*R-2*rA)
 (n4:0≤ -2-l-d+o+P∨0≤ l+d-o-P)
 (m3:0≤ -2-l-2*s+o∨0≤ l+2*s-o)
 (g2:0≤ -1-o-g₁∨0≤ o+g₁)
 (e6:0≤ -k-2*a+4*xr-2*rB∨0≤ -4+k+2*a-4*xr+2*rB)
 (r8:0≤ -1-s+y∨0≤ s-y)
 (u8:0≤ -4-k+10*o+2*T+2*rA∨0≤ k-10*o-2*T-2*rA)
 (v3:0≤ -k-4*s-2*o-2*T-2*rA∨0≤ -4+k+4*s+2*o+2*T+2*rA)
 (v4:0≤ -k-4*s-2*o-2*R-2*rA∨0≤ -4+k+4*s+2*o+2*R+2*rA)
 (v6:0≤ -4-k+4*d-2*o-2*T-2*rA∨0≤ k-4*d+2*o+2*T+2*rA)
 (t1:0≤ -1+o-H∨0≤ -o+H)
 (g1:0≤ -4-k-2*z-2*xr∨0≤ k+2*z+2*xr)
 (m5:0≤ -l+o-2*H∨0≤ -2+l-o+2*H)
 (t4:0≤ -s+2*m∨0≤ -1+s-2*m)
 (n7:0≤ 1-s-rC∨0≤ -2+s+rC)
 (q2:0≤ -1-d-yy∨0≤ d+yy)
 (k6:0≤ -2-k-d+2*o-P∨0≤ k+d-2*o+P)
 (n0:0≤ -4-k+14*o+2*T+2*rA∨0≤ k-14*o-2*T-2*rA)
 (g7:0≤ -R-xr∨0≤ -1+R+xr)
 (m0:0≤ -d+4*i-xr-P-rB∨0≤ -2+d-4*i+xr+P+rB)
 (r1:0≤ -z-g₁∨0≤ -1+z+g₁)
 (q8:0≤ -4-k+2*o+2*T+8*g₁+2*rA∨0≤ k-2*o-2*T-8*g₁-2*rA)
 (t3:0≤ -4-k+12*d-2*o+2*R+2*rA∨0≤ k-12*d+2*o-2*R-2*rA)
 (h5:0≤ -i+2*g∨0≤ -1+i-2*g)
 (u1:0≤ -k-2*a+2*rB∨0≤ -4+k+2*a-2*rB)
 (j9:0≤ yy+g-rC∨0≤ -2-yy-g+rC)
 (u9:0≤ -k-2*s-yy-g-rC∨0≤ -2+k+2*s+yy+g+rC)
 (v8:0≤ -1-l+d∨0≤ l-d)
 (k9:0≤ -2-k-l+2*a-o∨0≤ k+l-2*a+o)
 (t2:0≤ -4-k+8*s+2*o+2*R+2*rA∨0≤ k-8*s-2*o-2*R-2*rA)
 (t0:0≤ -2-yy-g+2*y-rC∨0≤ yy+g-2*y+rC)
 (j3:0≤ -2+a+d+z+P∨0≤ -a-d-z-P)
 (n6:0≤ -2-l-o-2*H∨0≤ l+o+2*H):False:=by
 rcases W with W|W
 ·rcases b1 with b1|b1
  ·rcases a6 with a6|a6
   ·rcases E with E|E|E
    {rcases u0 with u0|u0;{linarith only[a1,d5,e5,u0]};{rcases j7 with j7|j7;{rcases u with u|u;{linarith only[E,F,I,Q,a1,a3,a9,c4,d0,d5,j7,u]};{rcases A with A|A;{rcases a7 with a7|a7;{linarith only[A,B,E,F,G,I,a3,a7,a9,b8,c4,d0,j7,u,v]};{rcases f9 with f9|f9;{linarith only[B,E,G,I,M,a3,a9,b8,c0,c4,d0,f9,j7]};{rcases c with c|c|c<;>linarith only[A,B,C,F,G,M,N,Q,W,a1,a4,a7,a9,b4,b9,c,f,f9,h,j,j7,n,p,q,t,u,v]}}};{rcases X with X|X;{rcases c with c|c|c<;>linarith only[A,B,C,E,G,I,J,Q,W,X,a1,a3,a4,a5,a9,b1,b8,c,d0,d5,f,h,n,p,q,r,t,u,v]};{rcases f4 with f4|f4;{rcases u7 with u7|u7;{rcases h0 with h0|h0<;>linarith only[A,B,E,F,G,I,J,K,L,M,V,a1,a3,a9,b1,b4,b8,c0,c4,d0,d5,f,h0,r,u,u7,v]};{linarith only[A,B,E,G,I,J,Q,U,V,a3,a9,b1,b8,d0,f4,u,u0,u7,v]}};{rcases c with c|c|c<;>linarith only[A,B,C,E,G,I,J,M,N,Q,V,X,a3,a4,a9,b0,b1,b5,b8,c,d0,f,f4,h,n,p,r,t,u,v,x]}}}}};{rcases D with D|D|D;{rcases A with A|A<;>linarith only[A,D,E,J,K,L,N,S,U,W,a1,a6,a8,b1,b2,b4,b5,c0,d0,f,h,j,j7,l0,p,q,r,t,v]};{rcases A with A|A<;>linarith only[A,B,C,D,G,J,Q,S,W,a6,a9,b1,b2,b4,b8,f,h,j,j7,l0,n,p,q,t,v]};{linarith only[D,E,I,M,Q,S,W,a3,b2,b4,b9,f,h,j,j7,n,p,q,r]}}}}
    {rcases c6 with c6|c6;{rcases c1 with c1|c1;{rcases f9 with f9|f9;{rcases c with c|c|c<;>linarith only[B,C,E,M,N,Q,S,a1,a4,a9,b4,b8,c,c0,c1,c3,c4,c6,d5,f,f9,j,q,t,v,x]};{rcases D with D|D|D;{rcases A with A|A<;>linarith only[A,B,D,E,F,J,K,L,M,N,U,a1,a9,b1,b4,b5,b8,c0,c3,c6,d5,f,f9,j,p,q,r,t,v]};{rcases A with A|A<;>linarith only[A,B,C,D,E,F,J,M,Q,a6,a9,b1,b4,b8,c0,c1,c3,c6,f,f9,h,j,p,q,t,v]};{linarith only[D,F,M,Q,W,b4,b9,f,f9,h,j,n,p,q,r,t]}}};{rcases d2 with d2|d2;{rcases c with c|c|c<;>linarith only[B,C,E,M,N,Q,a1,a4,a9,b8,c,c0,c1,c3,c4,c6,d2,d3,d5,f,j,q,t,v,x]};{rcases f3 with f3|f3;{rcases D with D|D|D;{rcases A with A|A<;>linarith only[A,B,D,E,F,J,K,L,M,N,U,a1,a9,b1,b4,b5,c1,d2,d5,f,f3,j,p,q,r,t,v]};{rcases A with A|A<;>linarith only[A,B,C,D,E,F,J,M,Q,W,a6,a9,b1,b4,b8,c1,c3,c6,d2,f,f3,h,j,n,p,q,t,v]};{linarith only[D,E,F,M,Q,b4,b9,d2,f,f3,h,j,n,p,q,r,t]}};{linarith only[S,a5,f3]}}}};{rcases c with c|c|c;{rcases A with A|A<;>linarith only[A,B,E,J,K,L,M,N,U,V,a1,a9,b0,b1,b8,c,c6,d5,f,j,p,q,r,t,v,x]};{linarith only[B,C,E,I,J,K,L,Q,U,a6,a8,a9,b0,b1,b2,b8,c,c6,d5,f,h,j,n,p,q,v]};{linarith only[B,E,J,M,Q,a1,a4,a9,b0,b1,b8,c,c6,f,h,j,n,p,q,t,v]}}}
    ·linarith only[E,W]
   ·rcases f5 with f5|f5
    ·linarith only[I,M,a3,a6,a8,d8,f5,h,p]
    ·rcases d6 with d6|d6
     ·rcases u with u|u
      {rcases E with E|E|E;{linarith only[B,E,G,I,J,a3,b1,b8,d0,d6,u]};{rcases c with c|c|c;{rcases c1 with c1|c1<;>linarith only[B,E,F,J,N,a1,b1,b8,c,c1,d5,d6,f,j,q,t,u,v,x]};{linarith only[B,C,E,J,K,L,U,a6,a8,b1,b8,c,d0,d6,d8,f,h,j,n,q,u,x]};{linarith only[B,E,J,K,L,M,U,a4,a6,a8,b1,b8,c,d0,d6,d8,f,h,j,n,q,u,x]}};{linarith only[E,W]}}
      {rcases E with E|E|E;{rcases X with X|X;{rcases c with c|c|c<;>linarith only[B,C,E,G,I,J,M,N,Q,W,X,a1,a3,a4,a5,b1,b8,c,d0,d5,d6,f,f5,h,j,n,q,r,u,v]};{rcases t6 with t6|t6;{linarith only[W,a1,a3,d5,e5,t6]};{rcases m9 with m9|m9;{rcases p0 with p0|p0;{rcases A with A|A<;>linarith only[A,B,E,G,I,J,M,V,a3,a9,b8,d0,e9,p0,u,v]};{rcases e4 with e4|e4;{rcases t5 with t5|t5;{rcases t8 with t8|t8;{rcases s0 with s0|s0;{rcases v2 with v2|v2<;>linarith only[B,E,F,G,I,J,K,L,M,V,W,X,a3,a5,b0,b1,b4,b8,b9,c3,c4,d0,d6,e4,f,f0,f8,j,m9,p,p0,r,s0,u,v,v2]};{linarith only[E,I,J,K,L,X,a1,a3,a9,b0,b1,c3,d0,d5,f,m9,p0,r,s0,t6,t8,u,v]}};{linarith only[E,I,a3,a6,a8,c3,d0,h,p0,t5,t8,u,v]}};{linarith only[B,E,G,I,U,a3,b8,d0,h,n,t5,u]}};{linarith only[B,E,G,I,J,a3,b1,b8,c0,d0,d3,d6,e4]}}};{rcases c with c|c|c<;>linarith only[C,E,I,J,M,V,W,X,a1,a4,a6,a8,b0,c,f,h,m9,n,p,r,t,u,v,w0,x]}}}};{rcases c with c|c|c;{rcases A with A|A<;>linarith only[A,B,E,J,M,N,V,a1,a9,b1,b8,c,d5,d6,f,j,q,t,u,v,x]};{linarith only[B,C,E,I,J,K,L,U,a6,a8,b1,b8,c,d6,f,h,j,n,q,t,u,x]};{linarith only[B,E,J,M,Q,a4,b1,b8,c,d6,e5,f,h,j,n,q,u,x]}};{linarith only[E,W]}}
     ·rcases c1 with c1|c1
      ·rcases e1 with e1|e1
       ·rcases a7 with a7|a7
        ·rcases A with A|A<;>rcases c with c|c|c<;>linarith only[A,B,C,G,I,J,N,a1,a3,a4,a6,a7,a8,a9,b1,b2,b8,c,e1,f,f5,g8,h,j,p,q,r,t,v,x]
        ·rcases u with u|u
         {rcases k5 with k5|k5;{rcases s1 with s1|s1;{linarith only[I,a6,a8,d3,d8,f0,f8,g4,h,s1,u]};{rcases g0 with g0|g0;{rcases d2 with d2|d2;{linarith only[F,c1,c4,d2,d3,d6,u]};{rcases c7 with c7|c7;{rcases c6 with c6|c6;{rcases q7 with q7|q7;{rcases E with E|E|E;{rcases v7 with v7|v7<;>linarith only[E,I,K,L,S,U,W,a5,a7,b4,b5,b9,c0,c3,c6,c7,c9,d0,d2,d6,f,g0,j,k5,r,s1,u,v7]};{rcases q9 with q9|q9;{rcases q6 with q6|q6;{rcases m4 with m4|m4<;>linarith only[E,F,K,L,M,U,a1,a9,b8,c0,c1,c3,c6,c7,c9,d5,d6,f,g0,m4,q6,q7,q9,r,u]};{rcases c with c|c|c<;>linarith only[C,E,K,L,M,U,W,a4,a7,b2,b5,b9,c,f,h,j,k5,n,q,q6,q9,t,u,x]}};{linarith only[Q,a5,a7,c7,q9,s1,u]}};{linarith only[E,W]}};{rcases c with c|c|c<;>linarith only[C,F,K,L,M,N,Q,S,U,W,a4,a7,b5,c,c1,e1,e5,f,j,q,q7,r0,t,v]}};{rcases c with c|c|c<;>linarith only[C,F,J,K,L,Q,U,W,a1,a4,a7,a9,b0,b1,b9,c,c1,c6,c7,c9,d5,d6,f,f5,h,j,n,p,q,r,t,u,v]}};{rcases c with c|c|c<;>linarith only[C,F,I,M,S,W,a3,a4,a6,a7,a8,b5,c,c1,c7,e1,e5,f,f5,g4,h,j,n,p,q,r,v,x]}}};{rcases c with c|c|c<;>linarith only[C,I,M,W,a1,a4,a6,a8,b2,b5,c,e1,f,g0,h,k5,n,p,r,t,u,v]}}};{rcases c with c|c|c<;>linarith only[C,M,N,Q,W,a1,a4,a7,b2,b5,b9,c,c9,d6,e1,f,f5,h,k5,n,p,r,t,u,v,x]}}
         {rcases m7 with m7|m7;{rcases c with c|c|c<;>linarith only[C,F,I,M,N,Q,W,a1,a4,a6,a7,a8,b2,b5,b9,c,c1,c9,d6,e1,f,f5,h,m7,n,p,r,t,u,v,x]};{rcases k0 with k0|k0;{rcases d2 with d2|d2;{rcases c with c|c|c<;>linarith only[C,M,N,Q,W,a1,a4,a7,a9,c,c4,d2,d3,d6,e1,f,f5,h,k0,n,q,r,t,u,v]};{rcases h0 with h0|h0;{linarith only[F,K,L,U,W,a3,a5,a7,b5,b9,c4,d2,e1,e5,f,h0,k0,m7,u,v]};{rcases c with c|c|c<;>linarith only[C,M,N,Q,W,a1,a4,a7,a9,b4,c,c1,d6,f,f5,h,h0,j,k0,n,p,q,r,t,u,v]}}};{rcases c with c|c|c;{linarith only[b5,c,e1,f,h,j,k0,n,q,r,t,u,v,x]};{rcases A with A|A<;>linarith only[A,C,F,I,J,M,S,W,a1,a6,a8,a9,b1,c,c1,d6,e1,f,h,j,k0,m7,n,p,r,v,x]};{rcases A with A|A<;>linarith only[A,F,I,J,M,S,W,a1,a4,a6,a8,a9,b1,c,c1,d6,e1,f,h,j,k0,m7,n,p,r,v,x]}}}}
       {rcases a7 with a7|a7;{rcases c with c|c|c;{rcases A with A|A<;>linarith only[A,B,G,I,J,K,L,N,U,V,a1,a6,a7,a8,a9,b1,b8,c,d5,e1,f,j,p,q,t,v,x]};{linarith only[B,C,G,I,J,K,L,U,a1,a6,a7,a8,a9,b1,b8,c,e1,f,h,j,n,p,r,t,v]};{linarith only[B,G,I,J,N,a4,a6,a7,a8,a9,b1,b8,c,e1,f,h,j,n,p,q,r,v]}};{rcases u with u|u;{rcases c with c|c|c<;>linarith only[C,F,J,K,L,Q,U,W,a1,a4,a7,b1,b9,c,c1,d5,d6,e1,f,f5,h,j,n,p,q,r,t,u,v]};{rcases f4 with f4|f4;{rcases m8 with m8|m8;{rcases c with c|c|c;{rcases A with A|A<;>linarith only[A,J,M,N,U,V,W,a1,a9,b1,c,d5,e1,f,h,m8,n,q,r,t,u,v,x]};{linarith only[C,J,U,W,a1,a7,b1,c,d6,e1,f,f5,h,m8,n,q,r,t,u]};{linarith only[J,K,L,M,Q,U,W,a1,a4,b1,c,d6,e1,f,h,m8,n,p,q,r,t]}};{rcases p3 with p3|p3;{rcases c with c|c|c<;>linarith only[B,C,J,K,L,M,Q,V,a4,a7,a9,b1,b2,b8,c,d5,d6,e1,f,f0,f4,h,j,m8,n,p3,q,t,u,v]};{rcases E with E|E|E;{rcases t7 with t7|t7;{linarith only[W,a1,a3,d5,e5,t7]};{rcases l5 with l5|l5;{rcases s2 with s2|s2;{rcases A with A|A<;>linarith only[A,E,J,V,W,a1,a7,a9,c4,d0,d5,s2,u,v]};{linarith only[B,E,G,I,K,L,M,a5,b4,b8,d0,f,f4,j,l5,r,s2,t7,u]}};{linarith only[B,E,G,I,a3,b8,d0,d3,h,l5,m8,n,u]}}};{rcases j1 with j1|j1<;>linarith only[E,F,S,W,e5,f4,h,j,j1,p,p3]};{linarith only[E,W]}}}};{rcases c with c|c|c<;>linarith only[B,C,F,G,I,J,M,N,V,W,a1,a4,a6,a7,a8,b1,b8,c,c1,d6,e1,f,f4,f5,h,n,p,r,t,u,v,x]}}}}
      ·rcases X with X|X
       ·rcases a7 with a7|a7
        {rcases D with D|D|D;{rcases A with A|A<;>linarith only[A,B,D,G,I,J,N,X,a1,a5,a6,a7,a8,a9,b1,b8,f,h,j,p,q,r,t,v,x]};{rcases A with A|A<;>linarith only[A,B,C,D,G,I,J,N,a1,a3,a6,a7,a8,a9,b1,b8,c1,f,h,j,p,q,r,t,v,x]};{linarith only[B,D,G,I,N,a6,a7,a8,b2,f,g8,h,j,n,p,r,x]}}
        ·rcases f4 with f4|f4
         ·rcases n5 with n5|n5
          ·linarith only[W,b1,c1,d6,g5,n5]
          ·rcases u with u|u
           {rcases k1 with k1|k1;{rcases m4 with m4|m4;{linarith only[c1,c3,m4]};{rcases q3 with q3|q3;{linarith only[I,g4,k1,q3,t]};{rcases l1 with l1|l1;{rcases b7 with b7|b7;{rcases p5 with p5|p5;{rcases c6 with c6|c6<;>linarith only[J,K,L,U,W,a3,a7,b0,b1,b5,b7,b9,c0,c6,c9,d5,d6,f,f4,j,m4,p5,r,u]};{rcases c with c|c|c<;>linarith only[C,F,K,L,M,N,S,U,W,X,a4,a5,a7,b5,b7,c,c1,f,f5,h,j,l1,p5,q,v]}};{rcases c with c|c|c<;>linarith only[C,I,M,Q,U,W,X,a4,a5,a6,a7,a8,b7,c,c1,d8,f,j,l1,n,q,q3,r,u,v,x]}};{rcases j1 with j1|j1<;>linarith only[F,S,W,e5,f4,h,j,j1,l1,p]}}}};{rcases a0 with a0|a0|a0;{linarith only[I,a0,f0,k1]};{rcases c with c|c|c;{linarith only[b5,c,f,f0,h,k1,n,q,r,t,u,x]};{rcases A with A|A<;>linarith only[A,C,I,J,M,W,a0,a1,a6,a8,a9,b0,b1,c,d6,f,f0,f8,h,j,k1,n5,p,q,r,t,u,v,x]};{rcases A with A|A<;>linarith only[A,I,J,M,W,a0,a1,a4,a6,a8,a9,b0,b1,b9,c,d6,f,f0,f8,h,j,k1,n5,p,q,r,u,v,x]}};{rcases c with c|c|c<;>linarith only[C,F,I,K,L,M,Q,S,a0,a6,a8,b2,b5,c,f,f8,h,k1,n,p,q,t,u,x]}}}
           {rcases f6 with f6|f6;{rcases k7 with k7|k7;{rcases c with c|c|c<;>linarith only[C,K,L,M,U,W,X,a1,a4,b2,b5,c,f,f6,h,k7,n,p,r,t,u,v]};{linarith only[F,K,L,S,U,W,X,a3,a5,a7,b9,c1,c9,d6,e5,f,f4,f6,k7,p]}};{rcases c with c|c|c;{linarith only[b5,c,c1,f,f6,h,j,n,q,r,t,u,v,x]};{rcases A with A|A<;>linarith only[A,C,F,I,J,M,S,W,a1,a6,a7,a8,a9,b0,b9,c,c1,d6,f,f6,h,j,n5,p,q,v,x]};{rcases A with A|A<;>linarith only[A,F,I,J,M,S,W,X,a1,a4,a5,a6,a8,a9,b0,b9,c,d6,f,f6,h,j,n5,p,q,v,x]}}}
         ·rcases c with c|c|c<;>linarith only[C,F,I,M,N,S,W,X,a4,a5,a6,a7,a8,b5,c,c1,f,f4,f5,h,j,n,p,r,t,v,x]
       ·rcases D with D|D|D<;>linarith only[C,D,F,I,J,K,L,N,Q,S,U,W,X,a1,a6,a9,b0,b1,b9,c1,d5,d6,f,f5,h,j,n,p,q,r,t,v]
  ·rcases a6 with a6|a6
   ·rcases a7 with a7|a7
    {rcases c with c|c|c;{rcases g3 with g3|g3;{linarith only[B,G,I,W,a1,a6,a8,c,c4,f,g3,h,n,p,q,r,t,x]};{rcases A with A|A<;>linarith only[A,B,G,J,N,V,a1,a7,a9,b2,b4,b8,c,f,g3,h,j,n,p,q,r,t,v,x]}};{rcases g6 with g6|g6;{rcases D with D|D|D;{linarith only[C,D,N,b4,c,f,g6,h,j,n,p,q,t]};{rcases k4 with k4|k4;{linarith only[B,C,G,K,L,N,U,b4,c,f,g6,h,j,k4,l0,n,p,t]};{rcases u with u|u<;>linarith only[B,C,D,G,I,a6,b4,b8,c,d8,f,g4,g6,h,j,k4,n,t,u]}};{linarith only[B,D,G,I,a3,a6,a7,a8,f,g6,h,j,l0,n,p,r,t,x]}};{linarith only[B,C,F,G,I,S,a3,a6,a8,b4,c,c4,e5,f,g6,h,j,n,p]}};{linarith only[B,G,I,K,L,U,a4,a6,a7,a8,b2,c,f,h,j,n,p,q,t,x]}}
    ·rcases j6 with j6|j6
     {rcases j5 with j5|j5;{rcases c with c|c|c<;>linarith only[C,F,M,Q,S,V,W,a4,a7,b1,b5,b9,c,c3,c9,f,h,j,j5,j6,n,p,q,r,t,x]};{rcases d2 with d2|d2;{linarith only[V,b1,c4,d2,d3]};{rcases c with c|c|c;{linarith only[W,a1,b5,c,e9,f,h,j,j5,j6,n,p,q,t,v,x]};{rcases c6 with c6|c6;{linarith only[C,F,Q,S,W,a1,a7,b2,c,c6,f,h,j,j5,n,p,q,v]};{rcases k3 with k3|k3;{rcases e4 with e4|e4<;>linarith only[C,F,J,Q,S,V,W,a5,a7,b0,b1,b2,b4,b9,c,c6,d2,e4,e9,f,f8,h,j,j5,j6,k3,n,p,q,t,v]};{linarith only[C,F,I,J,Q,S,U,V,W,a7,b0,b1,b9,c,c6,e9,f,g4,j,j5,k3,p,q,v]}}};{rcases c6 with c6|c6;{linarith only[F,M,Q,S,W,a1,a4,b2,c,c6,f,h,j,j5,n,p,q,v]};{rcases r7 with r7|r7;{rcases r4 with r4|r4;{rcases e4 with e4|e4<;>linarith only[F,J,M,S,V,W,a4,a5,b0,b2,b4,b9,c,c0,c6,d2,e4,e9,f,f8,h,j,j5,n,p,q,r4,r7,t,v]};{linarith only[F,M,S,V,W,a4,b1,b9,c,e9,f,j,j5,j6,q,r,r4,t,v,x]}};{linarith only[F,I,J,Q,S,U,V,W,a4,a7,b0,b1,b9,c,c6,e9,f,g4,j,j5,p,q,r7,v]}}}}}}
     {rcases c2 with c2|c2;{linarith only[N,W,a1,c2,e5,j6,n]};{rcases f6 with f6|f6;{rcases b6 with b6|b6;{rcases j4 with j4|j4;{rcases u with u|u;{rcases f9 with f9|f9;{linarith only[S,V,b1,c4,f9]};{rcases c with c|c|c<;>linarith only[C,F,K,L,N,Q,U,W,a4,a7,b2,b4,b5,b6,b9,c,f,f6,f9,h,j,j4,p,r,t,u]}};{rcases d2 with d2|d2;{linarith only[V,b1,c4,d2,d3]};{rcases q5 with q5|q5;{rcases c with c|c|c<;>linarith only[C,F,K,L,M,Q,U,V,W,a4,a5,a7,b1,b4,b5,b6,b9,c,d2,f,f6,h,j,j4,p,q5,r,t,u]};{linarith only[S,V,b1,c4,q5]}}}};{rcases c with c|c|c<;>linarith only[C,M,N,Q,V,W,a4,a7,b1,b2,b5,b6,b9,c,f,j,j4,n,p,r,t,x]}};{rcases j4 with j4|j4;{rcases u with u|u;{rcases d2 with d2|d2;{linarith only[V,b1,c4,d2,d3]};{rcases e4 with e4|e4;{linarith only[F,a5,e4,u]};{rcases c with c|c|c<;>linarith only[C,K,L,M,N,Q,S,U,W,a3,a4,a7,b2,b4,b5,b6,b9,c,c0,d2,e4,f,f6,h,n,p,r,t]}}};{rcases d2 with d2|d2;{linarith only[V,b1,c4,d2,d3]};{rcases k8 with k8|k8;{rcases c with c|c|c<;>linarith only[C,F,M,V,W,a4,a5,a7,b1,b4,b5,b6,b8,b9,c,d2,f,f6,g8,h,j,j6,k8,p,r,u]};{linarith only[K,L,Q,S,U,W,a3,a7,b4,b9,d2,d3,f,h,j,j4,j6,k8,l0,r,u]}}}};{rcases c with c|c|c<;>linarith only[C,M,N,Q,V,W,a4,a7,b1,b2,b5,b6,b9,c,c2,f,h,j4,n,p,r,t,x]}}};{rcases j1 with j1|j1<;>linarith only[F,S,W,e5,f6,h,j,j1,j6,n,p]}}}
   ·rcases a7 with a7|a7
    {rcases D with D|D|D;{rcases s3 with s3|s3;{rcases A with A|A<;>linarith only[A,D,I,J,V,a1,a6,a7,a8,a9,b4,b8,c4,f,h,j,n,p,q,r,s3,t,v]};{linarith only[D,N,W,a1,b4,f,h,n,p,q,r,s3,t]}};{rcases v5 with v5|v5;{rcases A with A|A;{linarith only[A,B,C,D,F,G,I,N,a1,a6,a7,a8,a9,b0,f,h,j,p,q,r,v,v5,w1,x]};{rcases s4 with s4|s4;{rcases E with E|E|E;{linarith only[E,I,W,a1,a6,a8,c4,d5,s4,t]};{rcases s5 with s5|s5<;>linarith only[A,B,C,D,E,F,I,J,S,V,W,a1,a6,a8,c4,d5,f,h,j,n,p,q,r,s4,s5,t,v,x]};{linarith only[E,W]}};{linarith only[A,C,D,I,J,N,V,a3,a6,b4,f,h,j,n,p,q,s4,v,x]}}};{linarith only[C,D,F,I,K,L,S,U,W,a6,b2,b5,f,g5,h,j,n,p,q,v,v5,w2,x]}};{linarith only[B,D,G,I,N,a6,a7,a8,b2,f,h,j,n,p,r,t,x]}}
    {rcases p9 with p9|p9;{rcases c with c|c|c<;>linarith only[B,C,F,G,N,Q,S,V,W,a1,a4,a7,b1,b2,b9,c,d5,f,h,p,p9,q,r,t,x]};{rcases h1 with h1|h1;{rcases d2 with d2|d2;{linarith only[V,b1,c4,d2,d3]};{rcases u with u|u;{rcases n2 with n2|n2<;>rcases c with c|c|c<;>linarith only[C,F,K,L,M,N,Q,S,U,V,W,a3,a4,a5,a7,b1,b2,b4,b5,b8,b9,c,d2,d5,f,g8,h,h1,j,n,n2,p9,r,u]};{rcases p6 with p6|p6;{rcases c with c|c|c<;>linarith only[C,K,L,M,Q,U,V,a3,a4,a7,b1,b2,b4,b8,b9,c,f,h,h1,j,n,p,p6,q,r,t,u]};{linarith only[V,W,a3,a7,b1,b5,b9,c4,p6]}}}};{rcases a0 with a0|a0|a0;{linarith only[I,W,a0,h1]};{rcases D with D|D|D;{linarith only[D,V,W,a7,b1,b5,b9,f,h,h1,j,n,p,q,t,x]};{rcases A with A|A<;>linarith only[A,C,D,I,J,M,V,W,a0,a1,a6,a8,a9,f,h,h1,j,p,v,x]};{rcases A with A|A<;>linarith only[A,D,I,J,M,V,W,a1,a6,a8,a9,f,h,h1,j,p,r,v,x]}};{rcases c with c|c|c<;>linarith only[C,F,I,M,S,V,W,a0,a6,a7,a8,b1,b5,b9,c,f,h,h1,j,n,p,q,t,w0,x]}}}}
 ·rcases X with X|X
  ·rcases d1 with d1|d1
   ·rcases h2 with h2|h2
    ·rcases c with c|c|c<;>linarith only[B,C,G,M,N,Q,X,a1,a4,a5,a9,b8,c,d5,f,h,h2,j,n,p,q,r,t,v]
    ·rcases d4 with d4|d4
     ·rcases A with A|A
      {rcases f7 with f7|f7;{rcases c8 with c8|c8;{rcases a7 with a7|a7;{rcases c with c|c|c<;>linarith only[A,C,N,a1,a4,a7,a9,c,d4,d5,f,f7,g8,q,r,t,v,x]};{rcases h8 with h8|h8;{rcases l4 with l4|l4<;>linarith only[A,F,K,L,N,U,X,a3,a5,a7,b9,c0,c8,c9,d1,d3,d4,e9,f,f7,h,h2,h8,j,l4,r,t,v]};{rcases c with c|c|c<;>linarith only[A,C,K,L,M,N,U,X,a4,a5,a9,b5,c,c8,d4,f,h,h2,h8,j,q,t,v]}}};{rcases c with c|c|c<;>linarith only[A,B,C,G,M,N,Q,a4,a9,c,c8,d1,d4,e9,f,q,r,t,v,x]}};{rcases D with D|D|D;{linarith only[A,B,D,G,N,Q,a9,b2,b8,d4,f,f7,h,j,r,t,v,x]};{rcases a2 with a2|a2|a2<;>linarith only[A,B,C,D,F,G,I,Q,S,X,a2,a3,a5,a8,a9,b8,d1,d4,e9,f,f7,h,h2,j,n,r,t,v]};{linarith only[A,B,D,F,G,Q,S,X,a3,a5,a9,d4,f,f7,h,j,n,r,v,x]}}}
      ·rcases h4 with h4|h4
       {rcases D with D|D|D;{linarith only[A,B,D,G,J,N,V,X,a1,a5,d4,d5,f,h4,n,q,r,t,v]};{rcases a6 with a6|a6;{rcases c with c|c|c;{linarith only[A,B,G,J,N,V,X,a1,a5,c,d4,d5,f,h4,n,q,r,t,v]};{rcases c5 with c5|c5<;>linarith only[B,C,D,G,K,L,N,U,X,a5,a6,b8,c,c5,c9,d4,f,h,h2,h4,j,n,t]};{linarith only[B,G,J,N,Q,V,X,a4,a5,b9,c,d4,d5,f,h2,h4,j,n,q,t,v]}};{linarith only[A,B,C,D,G,J,N,V,X,a1,a5,a6,d0,d4,d5,f,h,h4,n,q,r,v]}};{linarith only[B,D,G,J,N,Q,V,X,a5,b9,d4,d5,f,h2,h4,j,n,r,t,v]}}
       {rcases h8 with h8|h8;{rcases n9 with n9|n9;{linarith only[A,B,G,b5,d1,d4,e5,e9,h,h4,h8,n9]};{rcases p1 with p1|p1;{rcases u with u|u;{rcases u5 with u5|u5;{linarith only[A,F,K,L,Q,U,X,a3,b8,b9,c9,d1,d4,e2,e9,f,h,h2,h4,p1,r,u,u5]};{rcases a7 with a7|a7<;>linarith only[A,B,G,J,Q,a1,a3,a5,a7,b8,b9,c0,c9,d1,d4,e5,e9,h,h2,j,n,n9,p1,r,u,u5]}};{rcases u6 with u6|u6;{linarith only[A,B,G,K,L,U,X,a5,b8,c9,d1,d4,e5,e9,f,h,h4,j,p1,q,u,u6]};{rcases v0 with v0|v0<;>linarith only[A,K,L,Q,U,X,a3,a5,b9,c9,d1,d4,e9,f,h,h2,h4,p1,r,u,u6,v0]}}};{rcases c with c|c|c;{rcases s9 with s9|s9;{linarith only[N,U,X,c,d1,d4,e9,f,h,j,n,n9,q,r,s9,t]};{rcases l3 with l3|l3;{linarith only[K,L,N,a3,a5,b8,c,c9,d1,d4,e2,e9,f,f0,g5,h,h4,j,l3,n,s9,x]};{rcases u with u|u<;>linarith only[A,B,G,J,N,b0,d1,d4,e9,l3,t,u,v]}}};{rcases r9 with r9|r9;{rcases q4 with q4|q4<;>rcases u with u|u<;>linarith only[A,B,C,F,G,K,L,N,S,X,a3,b8,c,c9,d1,d4,e9,f,f0,h,h4,n,n9,q4,r,r9,t,u,v]};{linarith only[U,a3,a5,b8,r9]}};{linarith only[N,a4,c,d4,f,h,h8,n,p1,r,t,x]}}}};{rcases c with c|c|c<;>linarith only[A,B,C,G,J,M,N,V,a4,b5,c,d4,f,g8,h8,q,r,t,v,x]}}
     ·rcases E with E|E|E
      ·linarith only[E,I,d4,p]
      {rcases f3 with f3|f3;{rcases c with c|c|c;{linarith only[E,F,X,a5,b5,c,d4,f,f3,h,j,n,p,q,r,t,v]};{rcases a6 with a6|a6;{rcases u with u|u<;>linarith only[B,C,E,F,I,X,a6,a8,b2,c,d4,f,f3,h,j,n,p,q,t,u,v]};{linarith only[C,E,F,I,X,a1,a6,a8,c,d4,f,f3,h,j,n,p,q,t,v]}};{linarith only[E,F,M,Q,X,a4,c,f,f3,h,j,n,p,q,r,t,v]}};{linarith only[S,a5,f3]}}
      {rcases m6 with m6|m6;{rcases c2 with c2|c2;{linarith only[B,F,G,I,S,b2,c2,e5,h,m6,p]};{rcases c with c|c|c;{linarith only[I,c,d4,f,h,m6,n,p,q,r,t,x]};{rcases b6 with b6|b6;{rcases a6 with a6|a6;{rcases c7 with c7|c7;{rcases u with u|u;{rcases u2 with u2|u2<;>linarith only[C,I,a6,a8,b2,b4,b6,c,c2,c4,d4,d8,f,h,j,q,r,t,u,u2,x]};{linarith only[E,b6,c2,c7,d4,d8,r,u]}};{linarith only[B,C,F,G,I,S,a3,a6,a8,b6,c,c7,e5,f,h,j,p,x]}};{linarith only[C,I,a6,a8,b6,c,d4,f,h,m6,p,q,r,x]}};{linarith only[B,C,E,G,b2,b6,c,f,h,j,p,q,r,x]}};{rcases a0 with a0|a0|a0;{linarith only[I,a0,d4,p]};{rcases b6 with b6|b6;{rcases s8 with s8|s8<;>linarith only[B,G,I,Q,a0,a4,b2,b4,b6,c,c2,c4,f,h,j,m6,n,p,q,r,s8,x]};{linarith only[B,E,F,G,M,Q,S,a4,b6,c,c2,f,h,p,q,r,x]}};{linarith only[B,F,G,M,Q,S,a0,c,f,h,j,n,p,q,x]}}}};{rcases c with c|c|c;{rcases u with u|u<;>linarith only[B,E,G,X,a5,b2,b5,c,d4,f,g4,h,m6,n,p,q,r,u,v,x]};{linarith only[C,c,d4,f,g4,h,m6,n,p,q,r,t,x]};{linarith only[M,a4,c,d4,f,g4,h,m6,n,p,q,r,t,x]}}}
   ·rcases f1 with f1|f1
    ·rcases E with E|E|E
     {rcases c5 with c5|c5;{linarith only[M,a9,c5,e2,f1,g5]};{rcases u with u|u;{rcases b3 with b3|b3;{linarith only[V,b3,f1,g5]};{rcases h7 with h7|h7;{rcases n4 with n4|n4;{rcases c with c|c|c<;>linarith only[C,N,Q,a4,b2,b3,b5,c,c5,c9,d5,e2,f,h,h7,j,n,n4,t,u,x]};{rcases u3 with u3|u3<;>linarith only[E,I,K,L,U,a3,b3,b4,b5,c4,c5,c9,d0,e2,f,h,j,n,n4,r,u,u3]}};{rcases c with c|c|c<;>linarith only[C,E,I,K,L,M,Q,U,a3,a4,b3,b5,c,c5,c9,e2,f,h,h7,j,n,p,q,t,u,x]}}};{linarith only[B,E,G,I,V,a3,b5,d0,f1,g5,h,n,u]}}}
     ·linarith only[E,V,f1,g5]
     ·rcases A with A|A
      ·rcases c with c|c|c<;>linarith only[A,B,C,F,G,M,N,Q,S,V,a4,a9,b2,b5,c,c3,d1,f,f1,g5,h,j,p,q,r,t,v,x]
      ·rcases c5 with c5|c5
       ·linarith only[M,a9,c5,e2,f1,g5]
       ·rcases g2 with g2|g2
        ·linarith only[B,G,W,b5,d5,d8,g2,g4,p,r]
        ·rcases u with u|u
         ·rcases c6 with c6|c6
          ·rcases e6 with e6|e6
           {rcases b7 with b7|b7;{rcases c2 with c2|c2;{linarith only[B,G,b5,b7,c2,e5]};{rcases b3 with b3|b3;{linarith only[E,b3]};{rcases n8 with n8|n8;{rcases u8 with u8|u8;{rcases h6 with h6|h6;{linarith only[K,L,S,U,b3,b7,c4,c5,c9,d3,e2,e5,e6,f,h6,j,n8,t,u,x]};{rcases c with c|c|c<;>linarith only[A,C,J,K,L,M,N,U,V,a4,b2,b3,b4,b5,b7,c,c0,c2,c5,c9,d3,e2,e6,f,h,h6,j,l0,n,q,r,t,u,u8,v]}};{linarith only[K,L,M,S,U,a3,b3,b4,b7,c2,c5,c9,d3,e2,e6,f,l0,n8,r,u,u8]}};{rcases c with c|c|c<;>linarith only[C,M,N,Q,S,a3,a4,b2,b5,c,c3,c6,d3,e6,f,h,n,n8,p,r,u,x]}}}};{rcases a0 with a0|a0|a0;{linarith only[I,a0,b7]};{rcases r8 with r8|r8;{linarith only[A,G,J,V,a0,b7,f,g2,h,j,n,p,r8,t,v,x]};{rcases D with D|D|D;{linarith only[D,E,r8]};{rcases a2 with a2|a2|a2;{rcases v4 with v4|v4<;>linarith only[A,C,D,J,S,V,a0,a2,b4,c0,c4,d3,e6,f,g2,h,j,n,p,q,t,v,v4,x]};{linarith only[A,C,D,F,I,J,S,V,a0,a2,a8,b7,d3,e6,f,g2,h,j,p,v,x]};{linarith only[A,C,D,E,I,J,S,V,a0,a2,a8,b7,d3,d8,e6,f,g2,h,j,q,u,v,x]}};{rcases v6 with v6|v6<;>linarith only[A,D,E,F,J,M,Q,S,V,a0,b4,b7,c4,d3,d8,e6,f,g2,h,j,n,p,q,r,r8,v,v6,x]}}};{rcases c with c|c|c<;>linarith only[C,F,M,Q,S,a0,b2,b5,b7,c,c3,c6,d3,e6,f,h,n,p,q,t,u,x]}}}
           ·rcases b3 with b3|b3
            ·linarith only[V,b3,f1,g5]
            ·rcases b6 with b6|b6
             ·rcases l8 with l8|l8
              {rcases a0 with a0|a0|a0;{rcases D with D|D|D;{linarith only[D,F,K,L,N,U,a0,a5,b3,b6,c3,c5,c6,c9,d0,e2,e6,f,j,t,u]};{rcases a2 with a2|a2|a2<;>linarith only[C,D,E,F,I,K,L,U,a0,a2,a5,a8,b3,b6,c3,c5,c6,c9,d0,e2,e6,f,h,j,l8,t,u]};{linarith only[D,F,I,Q,a0,a5,b3,b6,c3,c5,c6,c9,d0,e2,e6,f,j,l8,r,u]}};{rcases n3 with n3|n3;{rcases l5 with l5|l5;{rcases c7 with c7|c7;{rcases r2 with r2|r2;{linarith only[I,a0,a5,b3,b6,c5,c9,d0,e2,f0,j,l5,n3,r2,u,v9]};{rcases p8 with p8|p8;{rcases a2 with a2|a2|a2<;>linarith only[E,F,I,a2,a5,a8,b3,b6,c5,c7,c9,d8,e2,e6,h,p8,r2,t,u]};{rcases f3 with f3|f3<;>linarith only[F,S,a5,f3,f8,l5,p8,u]}}};{linarith only[I,c7,g4,l8]}};{linarith only[B,F,G,U,a0,d3,e6,j,l5,l8,n3,u,v9]}};{rcases c with c|c|c<;>linarith only[C,K,N,Q,S,a0,a4,a5,b2,b3,b6,c,c3,c5,c6,c9,e2,e6,f,g2,h,j,n,n3,r,t,u]}};{rcases c with c|c|c;{linarith only[F,K,L,U,a0,a5,c,e6,f,h,n,q,t,u,x]};{rcases D with D|D|D;{linarith only[D,K,L,U,a0,a5,c3,c6,e6,f,h,n,q,t,u,x]};{rcases a2 with a2|a2|a2;{rcases t1 with t1|t1<;>linarith only[A,C,D,I,J,K,L,U,V,a0,a2,a8,b3,b6,c,c5,c9,e2,e5,f,j,q,t,t1,u,v,x]};{linarith only[C,D,F,I,K,L,U,a0,a2,a5,b6,c,e6,f,h,p,q,u,x]};{linarith only[C,D,E,K,L,U,a0,a2,b3,b6,c,c5,c9,d8,e2,f,h,n,q,u,x]}};{linarith only[D,Q,a0,a5,b6,c3,c6,e6,f,q,u]}};{linarith only[Q,a0,a5,b6,c,c3,c6,e6,f,q,u]}}}
              ·rcases c with c|c|c<;>linarith only[C,F,M,S,a3,a4,a5,b3,b6,c,c3,c5,c6,c9,e2,e6,f,j,l8,p,q,r,u,x]
             ·rcases c with c|c|c<;>linarith only[B,C,F,G,M,S,V,X,a3,a4,a5,b6,c,c3,c5,c6,c9,d1,e2,e6,f,f1,g2,g5,h,j,q,r,u,x]
          ·rcases g1 with g1|g1
           ·linarith only[F,U,d8,g1,p,t,u]
           ·rcases b3 with b3|b3
            ·linarith only[E,b3]
            ·rcases c7 with c7|c7
             ·rcases j0 with j0|j0
              {rcases c with c|c|c;{rcases k8 with k8|k8;{linarith only[F,a5,c,f,f0,g1,h,k8,n,q,r,t,u,x]};{rcases m5 with m5|m5;{rcases h6 with h6|h6<;>linarith only[K,L,N,b2,b3,b4,b5,c,c0,c4,c5,c9,e2,f,g1,h,h6,j,m5,n,q,r,t,u,x]};{linarith only[A,B,F,G,J,S,V,d3,k8,m5,t,v]}}};{rcases r5 with r5|r5;{rcases c2 with c2|c2;{linarith only[B,C,F,G,S,c,c2,e5,f,f0,g1,h,n,p,q,x]};{rcases p2 with p2|p2;{rcases a2 with a2|a2|a2;{rcases g6 with g6|g6<;>linarith only[B,C,G,I,a2,a8,b4,c,c2,c4,c7,f,g6,h,j,n,p2,q,r,t,u]};{linarith only[I,S,a2,a8,c7,d8,f0,g1,h,p2,u]};{linarith only[E,I,a2,a8,c2,c7,d8,h,p2,r,u]}};{linarith only[S,a5,p2,r5]}}};{rcases m5 with m5|m5;{rcases g3 with g3|g3<;>linarith only[C,F,K,L,N,a3,b2,b3,b4,c,c0,c4,c5,c7,c9,d3,e2,f,g1,g3,h,j,m5,n,p,r5,u,x]};{linarith only[B,C,F,G,J,V,b0,c,c6,c7,d3,f,h,j,m5,n,q,r,r5,u,v]}}};{linarith only[B,G,Q,b2,c,c7,f,h,j,j0,n,p,q,r,x]}}
              {rcases d9 with d9|d9;{rcases a0 with a0|a0|a0;{linarith only[I,Q,a0,a4,c7,d9,j0]};{rcases c with c|c|c;{linarith only[b3,c,c5,c7,c9,d9,e2,f,h,j,n,p,q,x]};{rcases v3 with v3|v3<;>linarith only[A,C,J,Q,V,a0,a4,b0,b4,c,c0,c4,c6,c7,f,f0,g1,g2,h,j,j0,l0,n,p,q,v,v3]};{rcases s6 with s6|s6<;>linarith only[A,J,M,Q,V,a0,a4,b4,c,c0,c4,c7,f,f0,g1,g2,h,j,n,p,q,s6,v,x]}};{linarith only[M,a0,j0]}};{rcases q2 with q2|q2;{linarith only[M,V,e5,g2,j0,q2]};{rcases a0 with a0|a0|a0;{rcases p4 with p4|p4;{rcases l4 with l4|l4;{rcases u4 with u4|u4<;>linarith only[A,F,J,K,L,M,N,Q,a0,a4,b0,b4,c4,c6,d0,d3,d9,f,f0,g1,g2,j,j0,l4,p,p4,r,t,u,u4,v]};{linarith only[I,K,L,a0,a5,b3,b5,c0,c5,c7,c9,d0,e2,g1,j,l4,p4,u]}};{rcases c with c|c|c<;>linarith only[C,M,N,V,a4,b2,c,c0,d9,f,f0,g1,g2,h,j0,n,p4,q2,r,t,u,x]}};{rcases k6 with k6|k6;{rcases c with c|c|c<;>linarith only[A,C,J,M,V,a0,a4,b0,c,c0,c6,d9,f,f0,g1,j,k6,t,v,x]};{rcases g9 with g9|g9;{rcases l6 with l6|l6;{rcases n0 with n0|n0<;>rcases c with c|c|c<;>linarith only[A,C,J,K,L,M,N,a0,a3,a4,b0,b2,b4,b5,c,c0,c4,c6,d9,f,g1,g2,g8,h,j,j0,k6,l6,n0,q,q2,r,t,u,v,x]};{rcases c with c|c|c<;>linarith only[A,C,J,N,Q,V,a4,b0,b2,c,c6,d9,f,g9,h,j0,l6,n,r,t,u,v,x]}};{rcases c with c|c|c<;>linarith only[C,M,N,Q,a3,a4,b2,b5,c,c7,d9,f,g9,h,k6,n,p,r,u,x]}}};{linarith only[M,a0,j0]}}}}
             {rcases c with c|c|c;{linarith only[A,B,F,G,J,S,V,a3,b0,c,c6,c7,f,h,n,p,q,r,v]};{rcases l2 with l2|l2<;>linarith only[B,C,E,F,G,S,V,a3,b0,b3,c,c3,c5,c6,c7,c9,d1,e2,f,f1,h,l2,n,p,r,u,v]};{linarith only[A,B,F,G,J,M,Q,S,V,a4,b0,c,c6,c7,e5,f,j,p,v]}}
         ·linarith only[A,B,F,G,J,N,S,V,a3,d8,f1,g5,u,v]
    ·rcases f2 with f2|f2
     {rcases D with D|D|D;{rcases b3 with b3|b3<;>linarith only[D,F,K,L,N,U,X,b0,b3,b5,c3,d1,d3,f,f1,f2,j,q,r,t,v]};{rcases e0 with e0|e0;{rcases a2 with a2|a2|a2<;>linarith only[B,C,D,G,K,L,U,X,a2,a3,a5,b5,c0,c3,d0,d1,d3,d8,e0,f,f2,h,j,n,q,r,t]};{linarith only[d3,e0,f2]}};{linarith only[B,D,F,G,M,Q,d3,f,f2,h,j,n,p,r,t,x]}}
     ·rcases g7 with g7|g7
      ·rcases d7 with d7|d7
       ·rcases b7 with b7|b7
        ·rcases c1 with c1|c1
         {rcases g0 with g0|g0;{rcases e3 with e3|e3;{rcases u with u|u;{rcases j2 with j2|j2;{linarith only[U,a5,b7,d7,j2,t]};{rcases h3 with h3|h3;{rcases e4 with e4|e4<;>linarith only[B,F,G,S,a5,b7,d7,e4,h3,t,u]};{rcases c with c|c|c;{linarith only[K,L,N,c,f,g0,h,h3,j,j2,n,t,u,x]};{rcases a2 with a2|a2|a2<;>linarith only[C,I,K,L,a2,a3,a8,b7,c,e3,f,g0,h,h3,j,j2,r0,t,u,x]};{linarith only[K,L,Q,a3,a4,b7,c,f,g0,h,h3,j,j2,n,u,x]}}}};{linarith only[F,S,a3,c3,d1,e3,u,v]}};{rcases c with c|c|c;{rcases b3 with b3|b3<;>linarith only[F,K,L,N,U,X,a5,b0,b3,c,c1,e3,f,f1,g7,h,j,n,q,t,v,x]};{linarith only[B,C,F,G,K,L,S,U,b7,c,e3,f,g0,h,j,n,t,x]};{linarith only[B,F,G,K,L,M,Q,U,a4,b7,c,d5,e3,f,g7,h,j,n,x]}}};{rcases c with c|c|c;{linarith only[B,G,N,a5,c,c0,d7,f,f2,g0,h,n,r,t,x]};{rcases D with D|D|D;{linarith only[B,C,D,G,N,a5,c,d7,f,g0,h,n,p,r,t,x]};{rcases a2 with a2|a2|a2<;>linarith only[B,C,D,G,I,a2,a3,a5,b7,c,c0,d7,f,f2,g0,h,n,p,r,t,x]};{linarith only[B,C,D,G,Q,a3,a5,b7,c,d7,f,g0,h,n,p,r,x]}};{linarith only[B,G,M,Q,a3,a4,a5,b7,c,d7,f,g0,h,n,p,r,x]}}}
         ·rcases e0 with e0|e0
          {rcases a0 with a0|a0|a0;{linarith only[S,a0,a3,c3,d0,d1,e0]};{rcases m0 with m0|m0;{linarith only[B,G,a0,b7,c1,d7,e0,f2,j,m0,t]};{rcases c with c|c|c;{linarith only[N,S,a5,c,c0,d5,d7,f,h,m0,n,r,x]};{rcases E with E|E|E;{linarith only[E,S,a3,c3,d0,d1,e0]};{rcases D with D|D|D;{linarith only[D,N,S,a5,c0,d7,f,h,m0,n,r,t,x]};{rcases a2 with a2|a2|a2<;>linarith only[B,C,D,E,F,N,S,X,a2,a3,a5,a8,c,c1,c3,d0,d1,d7,f,h,j,m0,n,r,r0,t,v,x]};{linarith only[D,E,F,N,Q,S,a5,c1,c3,d1,d7,f,j,r,t,v,x]}};{linarith only[B,C,E,G,N,S,a0,a3,a5,c,c0,c9,e0,f,h,j,m0,n,x]}};{linarith only[N,Q,S,a3,a4,a5,c,c0,d7,f,h,m0,n,r,x]}}};{rcases c with c|c|c;{linarith only[K,L,U,X,a0,a5,b7,c,c0,d7,e0,f,q,t,x]};{rcases a2 with a2|a2|a2<;>linarith only[B,C,G,K,L,U,X,a0,a2,a3,a5,a8,b7,c,c0,c1,c3,d0,d1,d8,e0,f,h,j,n,q,t,x]};{linarith only[K,L,M,Q,U,a0,a3,b7,c,c0,c3,d1,e0,f,h,n,q,x]}}}
          {rcases e3 with e3|e3;{rcases j2 with j2|j2;{linarith only[U,a5,b7,d7,j2,t]};{rcases h3 with h3|h3;{rcases s7 with s7|s7<;>linarith only[B,F,G,S,a5,b2,b7,c0,d7,e0,e3,h,h3,p,s7]};{rcases a2 with a2|a2|a2;{rcases D with D|D|D<;>linarith only[C,D,I,K,L,N,Q,a2,a3,a8,b7,c0,e0,e3,f,f0,h,h3,j,j2,n,r,t,x]};{linarith only[I,a2,a3,a5,a8,b7,c0,d7,e0,e3,h]};{linarith only[I,a2,a3,a8,b7,c0,e0,e3,h,h3,r0]}}}};{rcases c with c|c|c;{linarith only[B,F,G,K,L,N,U,c,e0,e3,f,g7,h,j,n,t,x]};{rcases a2 with a2|a2|a2<;>linarith only[B,C,F,G,K,L,S,U,a2,a8,b7,c,d0,e3,f,g7,h,j,n,q,t,x]};{linarith only[B,F,G,K,L,M,Q,S,U,a4,b7,c,e3,f,h,j,n,t,x]}}}
        {rcases a0 with a0|a0|a0;{linarith only[I,a0,b7]};{rcases E with E|E|E;{linarith only[E,I,b7]};{rcases c with c|c|c;{linarith only[E,F,S,X,a0,a5,b7,c,c3,d1,d7,d8,f,j,t,v]};{rcases a2 with a2|a2|a2<;>linarith only[B,C,E,F,I,S,X,a0,a2,a5,a8,b7,c,c3,d1,d8,f,h,j,t,v,x]};{linarith only[E,F,M,Q,S,a0,a4,b7,c,c3,d1,d8,f,j,v,x]}};{rcases b3 with b3|b3;{linarith only[E,b3]};{rcases c with c|c|c;{linarith only[F,S,a5,b0,b3,b7,c,c3,d1,d7,d8,f,f1,h,j,n,q,t,v,x]};{rcases a2 with a2|a2|a2<;>linarith only[B,C,F,I,S,a0,a2,a3,a8,b0,b3,b7,c,c3,d1,d8,f,f1,h,j,t,v,x]};{linarith only[F,M,Q,S,a0,a4,b0,b3,b7,c,c3,d1,d8,f,f1,j,v,x]}}}};{rcases D with D|D|D;{linarith only[D,a0,a5,b7,c0,d7,f,f2,h,n,q,t,x]};{rcases c with c|c|c;{linarith only[a0,a5,b7,c,c0,d7,f,f2,h,n,q,t,x]};{rcases A with A|A;{linarith only[A,B,C,F,G,Q,S,a9,b2,b7,b8,c,c3,d1,e5,f,h,j,t,v,x]};{rcases a2 with a2|a2|a2<;>linarith only[A,B,C,D,F,G,I,J,S,a0,a2,a5,a8,b0,b7,c,c0,c3,d1,d5,d8,e5,f,f1,f2,h,j,q,v,x]}};{linarith only[B,F,G,M,Q,S,a0,c,f,h,j,n,p,q,x]}};{linarith only[B,D,F,G,M,Q,S,a0,f,h,j,n,p,q,x]}}}
       ·rcases r1 with r1|r1
        {rcases q8 with q8|q8;{rcases c with c|c|c;{rcases r3 with r3|r3;{linarith only[B,G,K,L,N,U,b5,c,c0,d7,f,f2,h,n,r3,t,x]};{rcases b3 with b3|b3;{linarith only[F,K,L,N,S,U,X,b3,b5,c,c3,d1,d7,f,g7,j,q,t,v]};{rcases m3 with m3|m3;{linarith only[K,L,N,U,b5,c,c0,d7,f,f2,j,m3,q,t,x]};{rcases b6 with b6|b6;{rcases g3 with g3|g3<;>linarith only[F,K,L,N,S,U,X,b0,b2,b3,b4,b5,b6,c,c3,c4,d1,d3,d7,f,f1,f2,g3,g7,h,j,q,r,r3,t,v]};{linarith only[F,X,a3,b2,b6,c,c3,d1,d3,d7,f,g7,h,m3,q,r,r3,v]}}}}};{rcases b7 with b7|b7;{rcases m3 with m3|m3;{linarith only[C,K,L,N,U,b2,b5,c,c0,d7,f,f2,h,j,m3,q,t,x]};{rcases v1 with v1|v1;{linarith only[B,C,F,G,K,L,U,b2,b5,c,d7,f,g7,g8,h,p,q,v1,x]};{rcases t3 with t3|t3<;>linarith only[C,F,K,L,N,S,U,b2,b4,b7,c,c4,d3,d7,f,h,j,m3,n,p,q,r,t3,v1,x]}}};{linarith only[C,F,S,b5,b7,c,d3,d7,f,h,n,p,q,r,x]}};{linarith only[K,L,M,Q,U,b2,c,c0,c4,d3,d7,f,f2,g8,h,j,n,q8,r1,x]}};{rcases q1 with q1|q1;{linarith only[B,F,G,U,W,d5,d7,e5,f2,g4,g7,q1,r1]};{rcases c with c|c|c<;>linarith only[C,F,K,L,M,Q,S,U,a3,a4,b2,b4,b5,c,c0,d3,d7,f,f2,h,n,p,q,q1,q8,r]}}}
        {rcases c with c|c|c;{rcases c2 with c2|c2;{linarith only[B,G,K,L,U,b5,c,c0,c2,d7,f,f2,h,n,q,t,x]};{rcases m2 with m2|m2<;>linarith only[K,L,N,U,b2,b4,b5,c,c0,c2,c4,d7,f,f2,g7,h,j,m2,n,p,r,t]}};{rcases c2 with c2|c2;{linarith only[B,C,F,G,K,L,S,U,b2,b5,c,c2,d3,d7,f,h,p,q,x]};{rcases m2 with m2|m2<;>linarith only[C,F,N,S,b2,b4,b5,c,c2,c4,d3,d7,f,f2,g7,h,j,m2,n,p,q,r]}};{linarith only[F,M,S,a3,c,d3,d7,f0,g8,p,r1]}}
      {rcases c with c|c|c;{rcases b3 with b3|b3<;>linarith only[K,L,N,S,U,X,a5,b0,b3,b5,c,c0,f,f1,g7,j,q,r,t,v]};{linarith only[C,S,c,g7,g8]};{linarith only[M,S,a4,c,g7,g8]}}
  ·rcases e7 with e7|e7
   ·rcases j8 with j8|j8
    {rcases l9 with l9|l9;{rcases c1 with c1|c1;{rcases e0 with e0|e0;{rcases h5 with h5|h5;{rcases c2 with c2|c2;{rcases c with c|c|c<;>linarith only[B,C,G,J,K,L,M,U,V,W,X,a1,a9,b0,b5,c,c0,c2,c9,e0,e7,f,g4,h,h5,n,p,q,t,v,x]};{rcases p7 with p7|p7;{rcases k3 with k3|k3;{rcases u1 with u1|u1;{rcases h0 with h0|h0;{rcases A with A|A<;>linarith only[A,B,G,J,V,a1,a5,c0,c4,d5,e0,e7,h0,h5,j8,u1]};{linarith only[K,L,M,a9,b4,c0,c1,c3,c9,e7,f,f8,h0,h5,j8,k3,l0,l9,p7,q,r]}};{linarith only[N,d3,f8,h5,j8,k3,u1]}};{rcases A with A|A<;>linarith only[A,B,G,J,M,Q,U,V,a9,c0,c3,e0,e7,h5,j8,k3,l9]}};{rcases c with c|c|c<;>linarith only[B,C,G,J,M,N,Q,V,X,a1,a4,a9,b0,c,c0,c2,c9,e0,e7,f,h,h5,n,p,p7,r,t,v,x]}}};{rcases a0 with a0|a0|a0;{linarith only[I,a0,b8,h5]};{rcases t4 with t4|t4;{linarith only[F,J,V,X,a0,a1,b0,c1,d8,f,h,h5,j,j8,p,t4,v]};{rcases j9 with j9|j9;{rcases c with c|c|c<;>linarith only[B,C,G,J,M,Q,X,a0,a1,a4,a9,b8,c,c0,e0,e7,f,h,h5,j,j9,n,p,q,r,t,t4,v]};{linarith only[V,b0,b8,j9]}}};{rcases E with E|E|E;{linarith only[E,I,b8,h5]};{rcases c with c|c|c<;>linarith only[B,C,E,F,J,M,Q,V,X,a0,a1,a9,b0,b8,c,c0,c1,e0,e5,e7,f,h,h5,j,n,p,q,t,v,x]};{linarith only[E,d8,h5,p]}}}};{linarith only[c1,c3,e0,e7,l9,p]}};{linarith only[c1,c3,e7,l9,p]}};{rcases c with c|c|c<;>linarith only[B,C,G,J,M,N,Q,V,X,a1,a4,a9,b0,b8,c,d5,e9,f,h,j,l9,p,q,t,v,x]}}
    {rcases c with c|c|c;{rcases A with A|A<;>linarith only[A,B,G,J,M,N,V,a3,a9,c,e7,f,j,j8,p,q,r,v,x]};{linarith only[B,C,G,J,K,L,M,N,Q,U,V,X,a3,a9,b0,c,e7,f,h,j,j8,n,p,v]};{linarith only[B,G,J,K,L,M,N,Q,U,V,X,a3,a4,a9,b0,c,e7,f,h,j,j8,n,p,v]}}
   ·rcases c8 with c8|c8
    ·rcases e8 with e8|e8
     ·rcases n1 with n1|n1
      {rcases n7 with n7|n7;{linarith only[J,V,X,a1,c8,d3,f,f8,g5,h,n,n1,n7,p,q,r,t,v]};{rcases c with c|c|c;{linarith only[b0,c,n7]};{rcases r6 with r6|r6;{rcases E with E|E|E;{linarith only[C,E,I,b0,b2,c,d3,e8,f8,h,n1,n7]};{rcases l3 with l3|l3<;>linarith only[B,C,E,I,J,V,X,a1,b0,b2,c,c8,f,g4,h,l3,n,n7,p,q,r,r6,t,v]};{linarith only[E,c8]}};{linarith only[C,F,J,S,V,X,b0,b2,c,d3,e8,f,f8,h,j,n,n1,p,r,r6,v]}};{rcases u9 with u9|u9<;>linarith only[F,I,J,Q,S,V,X,a1,a4,b0,b9,c,c8,d3,e7,f,f8,g4,h,j,n,n1,n7,p,q,t,u9,v]}}}
      ·rcases k2 with k2|k2
       {rcases h9 with h9|h9;{rcases D with D|D|D;{linarith only[D,J,K,L,N,V,X,a1,e8,f,h,h9,p,q,r,t,v]};{rcases a6 with a6|a6;{rcases c5 with c5|c5;{linarith only[B,C,D,F,G,K,L,S,V,X,a3,a6,c5,e7,e8,f,h,h9,j,k2,l0,n,r,v]};{rcases c with c|c|c<;>linarith only[B,C,D,F,G,J,K,L,N,Q,S,V,X,a1,a3,a4,a6,b8,b9,c,c5,c8,c9,e2,e7,e8,f,g5,h,h9,j,n,p,q,r,t,v]}};{linarith only[C,D,I,J,K,L,V,X,a1,a3,a6,c8,e8,f,h,h9,j,n,p,r,v]}};{linarith only[D,F,J,K,L,Q,S,V,X,a1,a3,b9,c8,e7,e8,f,h,h9,j,p,r,v]}};{rcases c with c|c|c;{linarith only[J,K,L,X,a1,b0,c,c8,e8,f,h,h9,n,p,q,r,t,v]};{rcases q0 with q0|q0;{rcases a0 with a0|a0|a0;{linarith only[I,J,X,a0,a1,b0,c8,f,h,h9,n,p,q,q0,r,t,v]};{rcases t9 with t9|t9;{linarith only[J,K,L,X,a1,b0,c8,e8,f,h,h9,n,p,q,r,t,t9,v]};{rcases f3 with f3|f3<;>linarith only[C,F,J,S,V,X,a0,a1,a5,b0,c,c8,e8,f,f3,f8,h,j,n,n1,p,q0,t9,v]}};{linarith only[C,a0,c,f,h,n,p,q,q0,t,x]}};{linarith only[B,C,F,G,J,K,L,S,X,b0,c,c8,e8,f,f8,h,h9,j,n,p,q,q0,v]}};{rcases e4 with e4|e4<;>linarith only[F,J,K,L,M,Q,S,V,X,a4,a5,b0,b2,b9,c,c8,e4,e7,e8,f,f8,h,h9,j,n,n1,p,q,r,t,v]}}}
       {rcases c with c|c|c;{rcases A with A|A<;>linarith only[A,J,K,L,N,U,V,a1,b5,c,c4,c8,e7,e8,f,h,j,k2,p,q,r,t,v]};{rcases E with E|E|E;{rcases D with D|D|D;{linarith only[C,D,K,L,c,c4,e8,f,h,k2,n,p,q,r,t]};{rcases a2 with a2|a2|a2<;>linarith only[B,C,D,E,G,I,K,L,a1,a2,a3,c,c4,c8,e8,f,f8,h,j,k2,n,p,r,t]};{linarith only[D,M,Q,a1,c4,c8,f,h,j,k2,n,p,r]}};{linarith only[B,C,E,K,L,b2,c,c4,e8,f,f8,h,j,k2,n,p,q]};{linarith only[E,c8]}};{linarith only[F,M,Q,S,a4,b9,c,c4,c8,e7,f,h,j,k2,n,p,q,r]}}
     {rcases D with D|D|D;{linarith only[B,D,G,J,K,L,N,U,V,X,b0,d5,e8,f,j,n,p,t,v]};{rcases a6 with a6|a6;{rcases c7 with c7|c7;{rcases c with c|c|c;{linarith only[B,G,J,N,U,V,X,b0,c,e8,f,j,n,p,q,t,v]};{rcases k4 with k4|k4;{rcases v8 with v8|v8<;>linarith only[B,C,D,G,J,K,L,N,U,V,X,a6,b0,c,c7,d5,e8,f,h,j,k4,p,q,t,v,v8,x]};{rcases j9 with j9|j9;{rcases E with E|E|E<;>linarith only[B,C,D,E,G,I,J,X,a6,c8,f,h,j,j9,k4,n,p,q,t,v]};{linarith only[V,b0,b8,j9]}}};{linarith only[B,G,I,Q,U,a4,a6,a8,b9,c,c8,d8,e7,e8,f,h,j,n,q,t,x]}};{linarith only[B,C,D,G,I,J,U,V,X,a6,b0,c7,e5,e8,f,g4,h,j,n,p,v]}};{linarith only[B,C,D,G,I,J,U,V,X,a6,b0,e8,f,h,j,n,p,q,t,v]}};{rcases a2 with a2|a2|a2<;>linarith only[B,D,G,I,J,Q,U,V,X,a2,a8,b0,b9,c8,d0,d8,e7,e8,f,h,j,n,r,t,v,x]}}
    ·rcases E with E|E|E
     {rcases f7 with f7|f7;{rcases k9 with k9|k9;{rcases u with u|u;{rcases c with c|c|c<;>linarith only[B,C,E,G,N,Q,a4,c,d0,f,f7,k9,q,r,t,u,x]};{linarith only[B,E,G,I,a3,c8,d0,h,k9,n,u]}};{rcases h7 with h7|h7;{rcases u with u|u;{rcases t2 with t2|t2<;>linarith only[E,I,K,L,U,a3,b4,b5,c4,d0,f,f7,g8,h,h7,j,k9,n,p,q,r,t2,u]};{linarith only[B,E,G,I,a3,b5,c8,d0,h,n,u]}};{rcases c with c|c|c<;>linarith only[C,E,I,J,K,L,M,Q,U,V,X,a4,b0,b2,b5,c,f,f7,h,h7,j,k9,p,q,t,v,x]}}};{rcases D with D|D|D;{linarith only[B,D,G,N,b2,f,f7,h,j,n,p,r,t,x]};{rcases a6 with a6|a6;{rcases u with u|u<;>linarith only[B,C,D,E,F,G,I,S,a3,a6,a8,c8,d0,f,f7,h,n,r,u,x]};{linarith only[C,D,E,I,a3,a6,a8,f,f7,h,n,p,r,x]}};{linarith only[B,D,E,F,G,I,Q,S,a3,f,f7,h,j,n,p,r,x]}}}
     ·linarith only[E,c8]
     ·rcases d9 with d9|d9
      ·rcases D with D|D|D
       ·linarith only[B,D,F,G,N,S,d9,f,h,j,n,p,q,t,x]
       {rcases c2 with c2|c2;{linarith only[B,F,G,I,S,b2,c2,d9,e5,g4,h,p]};{rcases b3 with b3|b3;{linarith only[b3,c8]};{rcases c with c|c|c;{linarith only[B,F,G,K,L,N,S,U,c,d9,f,h,j,n,p,t,x]};{rcases l2 with l2|l2;{linarith only[B,C,G,b2,c,c2,c8,f,h,l2,n,p,r,t,x]};{rcases c5 with c5|c5;{linarith only[M,a9,b3,c5,c8,e2]};{rcases b6 with b6|b6;{rcases e3 with e3|e3;{rcases t0 with t0|t0;{linarith only[G,V,c8,g5,t0]};{rcases u with u|u;{rcases c7 with c7|c7;{rcases a2 with a2|a2|a2;{rcases g6 with g6|g6<;>linarith only[B,C,D,G,I,a2,a8,b4,b6,c,c2,c4,c7,d9,f,g6,j,q,r,t,u]};{linarith only[I,a2,a8,c7,d8,d9,h,p]};{linarith only[E,I,a2,a8,b3,b6,c2,c5,c7,c9,d9,e2,e3,h,r,u]}};{linarith only[B,C,X,b0,b3,b6,c,c5,c7,c9,e2,f,j,l2,n,p]}};{linarith only[B,C,F,S,b0,b3,b6,c,c8,d8,d9,e3,f,q,r,t0,u,x]}}};{linarith only[B,C,G,K,L,U,b3,b6,c,c5,c9,d8,d9,e2,e3,f,j,t,x]}};{linarith only[B,C,X,b0,b3,b6,c,c2,c5,c8,c9,e2,f,h,l2,p,q,r]}}}};{rcases a0 with a0|a0|a0;{linarith only[B,G,I,Q,a0,a3,a4,b2,c,d9,f,h,j,n,p,q,x]};{rcases b6 with b6|b6;{rcases m1 with m1|m1<;>linarith only[J,M,Q,V,X,a0,a4,b0,b4,b6,c,c2,c4,f,j,m1,p,q,r,t,v]};{linarith only[B,F,G,M,Q,S,a4,b6,c,c2,c8,f,h,p,q,r,x]}};{linarith only[B,F,G,M,Q,S,a0,c,f,h,j,n,p,q,x]}}}}}
       {rcases b6 with b6|b6;{rcases c5 with c5|c5;{linarith only[B,D,F,G,M,Q,S,X,a9,b0,b6,c5,c8,f,h,n,p,q,r,v]};{rcases b3 with b3|b3;{linarith only[b3,c8]};{rcases m1 with m1|m1<;>linarith only[D,J,M,Q,V,X,b0,b3,b4,b6,c4,c5,c9,e2,f,h,j,m1,n,p,q,r,t,v]}}};{linarith only[B,D,F,G,M,Q,S,b2,b6,c8,f,h,p,q,r,x]}}
      ·rcases c2 with c2|c2
       ·rcases c with c|c|c<;>linarith only[B,C,G,J,K,L,M,U,V,W,X,b0,b5,c,c2,d9,f,g4,h,n,p,q,t,v,x]
       ·rcases c7 with c7|c7
        {rcases j3 with j3|j3;{rcases c5 with c5|c5;{rcases b3 with b3|b3<;>linarith only[M,a9,b3,c5,c8,e2]};{rcases l7 with l7|l7;{rcases b3 with b3|b3;{linarith only[b3,c8]};{rcases b7 with b7|b7;{rcases g9 with g9|g9;{rcases u with u|u;{rcases g3 with g3|g3;{linarith only[b3,b7,c2,c4,c5,c9,d9,e2,g3,h,n,r]};{rcases c with c|c|c<;>linarith only[C,K,L,M,N,Q,a4,b4,c,c7,d9,f,f0,g3,g9,h,j,j3,l7,n,r,t,u]}};{rcases k7 with k7|k7;{linarith only[F,S,b7,c2,c7,c8,d3,f0,h,k7,l7,n,r,u]};{rcases e4 with e4|e4<;>linarith only[B,F,G,N,S,a5,b7,c7,c8,d9,e4,f0,f8,h,k7,l7,n,u]}}};{rcases c with c|c|c<;>linarith only[C,J,M,N,Q,V,X,a4,b0,c,d9,f,g9,h,j,n,p,r,t,v]}};{rcases c with c|c|c<;>linarith only[C,J,M,V,X,a4,b0,b7,c,c2,d9,f,h,n,p,q,r,t,v]}}};{rcases c with c|c|c;{rcases A with A|A<;>linarith only[A,B,G,J,M,N,Q,U,V,X,a9,b0,c,c8,d9,f,j,j3,l7,p,r,t,v,x]};{linarith only[B,C,G,J,K,L,N,V,X,b0,c,d9,f,h,j,j3,l7,n,p,t,v]};{linarith only[B,G,J,K,L,M,N,Q,V,X,a4,b0,c,d9,f,h,j,j3,l7,n,p,v]}}}};{rcases n6 with n6|n6;{rcases c with c|c|c<;>linarith only[C,J,M,N,Q,V,X,a4,b0,c,c2,d9,f,n6,p,q,r,t,v,x]};{rcases e3 with e3|e3;{rcases u with u|u;{rcases h6 with h6|h6<;>linarith only[K,L,U,b4,b5,c2,c4,c7,d9,e3,f,h6,j,j3,l0,n6,r,u]};{linarith only[c2,c7,c8,e3,h,n,r,u]}};{rcases c with c|c|c<;>linarith only[B,C,F,G,J,K,L,M,N,S,U,V,X,a4,b0,c,c2,e3,f,g8,h,j3,n,q,r,t,v,x]}}}}
        ·rcases c with c|c|c<;>linarith only[B,C,G,J,M,V,W,X,a3,a4,b0,c,c2,c7,d9,f,g4,h,n,p,q,r,v]
