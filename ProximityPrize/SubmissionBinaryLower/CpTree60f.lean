import ProximityPrize.SubmissionBinaryLower.CpTree60d
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 113850000 in
theorem tree_f {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0≤ i)
 (c3:0≤ b)
 (M:0≤ -i+e)
 (b1:0≤ 1-e)
 (n:0≤ H)
 (Q:0≤ 1-i-H)
 (j0:0≤ -H+e)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (k2:0≤ 1-z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (b5:0≤ k+2*i)
 (K:0≤ -2*d+o)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (e0:0≤ s)
 (y:0≤ yy)
 (f3:0≤ yy)
 (A:0≤ -g∨0≤ -yy)
 (f:0≤ -l+2*s-o)
 (f1:0≤ 1+2*o+i)
 (b7:0≤ 1+2*d+i)
 (a1:0≤ -d+o-z+i)
 (D:0≤ k+3*i+T)
 (v9:0≤ 1+4*R-e+π₀)
 (b9:0≤ 1+4*T+π₀)
 (b2:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (d8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (d5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (G:0≤ -2*l+4*i+3*m)
 (b3:0≤ 2*a+2*i+4*R+m)
 (d0:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (r:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (I:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (X:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (k3:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (t:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (a9:0≤ -a+o-2*R+T+2*g-uu)
 (B:0≤ a-o-yy+R-g+zz)
 (c0:0≤ -a+o+yy-R+g-zz)
 (e4:0≤ xr-yr∨0≤ xr)
 (h5:0≤ -xr+yr∨0≤ yr)
 (C:0≤ -xr∨0≤ -yr)
 (d6:0≤ uu-zz∨0≤ -yr+uu)
 (h1:0≤ -uu+zz∨0≤ -yr+zz)
 (b0:0≤ yr-uu∨0≤ yr-zz)
 (p2:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (F:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (p6:0≤ 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (w0:0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (w1:0≤ rA)
 (c4:0≤ 2-rA)
 (h6:0≤ -R-T+2*v+rA)
 (j1:0≤ rB)
 (c9:0≤ 2-rB)
 (N:0≤ 2*w+rB∨0≤ 2*w+yr-zz+rA)
 (g8:0≤ rC)
 (f0:0≤ 2-rC)
 (e7:0≤ 2*w+rC∨0≤ 2*w+yr-uu+rA)
 (U:0≤ 2-rD)
 (h2:0≤ rE)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr+rD∨0≤ 2*w+yr-zz+rE)
 (m1:0≤ rF)
 (c7:0≤ 2-rF)
 (a5:0≤ 2*w+xr+rF∨0≤ 2*w+yr-zz+rE)
 (w2:0≤ rG)
 (d3:0≤ 2-rG)
 (J:0≤ 2*w+rG∨0≤ 2*w+yr-uu+rE)
 (c1:0≤ -uu∨0≤ -2+uu)
 (d1:0≤ -R+T∨0≤ -2+R-T)
 (e9:0≤ -1-w∨0≤ w)
 (q1:0≤ -g∨0≤ -1+g)
 (V:0≤ -2-uu∨0≤ uu)
 (a0:0≤ -2-zz∨0≤ zz)
 (h7:0≤ -k∨0≤ -2+k)
 (q4:0≤ -2-xr-zz∨0≤ xr+zz)
 (q6:0≤ -yr+uu∨0≤ -2+yr-uu)
 (f4:0≤ -a∨0≤ -1+a)
 (c5:0≤ -1-d∨0≤ d)
 (q7:0≤ -1-o∨0≤ o)
 (q8:0≤ -z∨0≤ -1+z)
 (j2:0≤ -m∨0≤ -1+m)
 (m5:0≤ -2-yr∨0≤ yr)
 (b4:0≤ -4-yy+g+rE∨0≤ yy-g-rE)
 (j6:0≤ -2-yy+g∨0≤ yy-g)
 (h3:0≤ -4-9*yy+g-rE∨0≤ 9*yy-g+rE)
 (g3:0≤ -xr-rD∨0≤ -4+xr+rD)
 (j3:0≤ -4-k-2*z∨0≤ k+2*z)
 (j7:0≤ -4-k+2*a∨0≤ k-2*a)
 (l4:0≤ -4-k-2*a∨0≤ k+2*a)
 (m9:0≤ -a-z∨0≤ -2+a+z)
 (a2:0≤ -H∨0≤ -1+H)
 (g5:0≤ -4-yr+rF∨0≤ yr-rF)
 (e2:0≤ -R+T+rB+rC∨0≤ -4+R-T-rB-rC)
 (l5:0≤ -rB∨0≤ -2+rB)
 (c6:0≤ -yy+g-rE∨0≤ -4+yy-g+rE)
 (t3:0≤ -4-R+T+rA∨0≤ R-T-rA)
 (n3:0≤ -yr-rF∨0≤ -4+yr+rF)
 (e3:0≤ -yr+zz∨0≤ -2+yr-zz)
 (j9:0≤ -2-xr∨0≤ xr)
 (j5:0≤ -yy∨0≤ -1+yy)
 (f8:0≤ -4-xr+rD∨0≤ xr-rD)
 (f5:0≤ -2+R-T∨0≤ -R+T)
 (u2:0≤ -xr+rD∨0≤ -4+xr-rD)
 (f6:0≤ -R+T-rA∨0≤ -4+R-T+rA)
 (n6:0≤ -2-R+T∨0≤ R-T)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (b8:0≤ -k-2*z∨0≤ -4+k+2*z)
 (u7:0≤ -k+2*z∨0≤ -4+k-2*z)
 (q3:0≤ -2-rA+rE∨0≤ rA-rE)
 (m0:0≤ -4-xr+2*yr-uu+rB∨0≤ xr-2*yr+uu-rB)
 (k7:0≤ -2-rC+rE∨0≤ rC-rE)
 (e1:0≤ -i-R∨0≤ -1+i+R)
 (k8:0≤ -4-5*xr-uu+2*zz+rB∨0≤ 5*xr+uu-2*zz-rB)
 (l3:0≤ -k+6*z∨0≤ -4+k-6*z)
 (s0:0≤ -4-R+T-rB+rC∨0≤ R-T+rB-rC)
 (s1:0≤ -yy+g+xr-yr-rG∨0≤ -4+yy-g-xr+yr+rG)
 (n2:0≤ -xr+2*yr-uu-rB∨0≤ -4+xr-2*yr+uu+rB)
 (t6:0≤ -4-R+T-xr+2*yr-uu+rC∨0≤ R-T+xr-2*yr+uu-rC)
 (n4:0≤ -k-2*i∨0≤ -2+k+2*i)
 (l7:0≤ -4-R+T+rB+rC∨0≤ R-T-rB-rC)
 (u5:0≤ -4-R+T-rA∨0≤ R-T+rA)
 (u6:0≤ -4+7*R+T-rA∨0≤ -7*R-T+rA)
 (v4:0≤ -xr-uu+2*zz-rB∨0≤ -4+xr+uu-2*zz+rB)
 (d9:0≤ -zz∨0≤ -2+zz)
 (p4:0≤ -2-uu+zz∨0≤ uu-zz)
 (g1:0≤ -4+xr+rD∨0≤ -xr-rD)
 (p7:0≤ -xr-yr∨0≤ -2+xr+yr)
 (m2:0≤ -yr-zz∨0≤ -2+yr+zz)
 (g9:0≤ -k-2*a+4*o∨0≤ -4+k+2*a-4*o)
 (q5:0≤ -4-k-2*z+yr-rF∨0≤ k+2*z-yr+rF)
 (r2:0≤ -4+rA-rB-rC∨0≤ -rA+rB+rC)
 (g2:0≤ 7*yy+g-rE∨0≤ -4-7*yy-g+rE)
 (d2:0≤ 3*yy+g-rE∨0≤ -4-3*yy-g+rE)
 (g4:0≤ xr-rD∨0≤ -4-xr+rD)
 (n0:0≤ -2*yy-2*g+3*xr-rD∨0≤ -4+2*yy+2*g-3*xr+rD)
 (s9:0≤ -zz+rD∨0≤ -2+zz-rD)
 (t2:0≤ -4+3*R-3*T+rA∨0≤ -3*R+3*T-rA)
 (h8:0≤ R-T-rA∨0≤ -4-R+T+rA)
 (t9:0≤ 3*xr-yr-rE+rG∨0≤ -4-3*xr+yr+rE-rG)
 (u9:0≤ -4-yy+g-xr-yr+rG∨0≤ yy-g+xr+yr-rG)
 (h0:0≤ -R+2*H+T∨0≤ -2+R-2*H-T)
 (l8:0≤ -8-k-4*o+2*z∨0≤ 4+k+4*o-2*z)
 (v6:0≤ -xr-2*zz-rD∨0≤ -4+xr+2*zz+rD)
 (g6:0≤ -1-H-w∨0≤ H+w)
 (n7:0≤ -3*xr-uu+rB∨0≤ -4+3*xr+uu-rB)
 (l9:0≤ -4-yr+2*uu-rF∨0≤ yr-2*uu+rF)
 (p1:0≤ -2+3*yy+g∨0≤ -3*yy-g)
 (d7:0≤ -2+yy+g∨0≤ -yy-g)
 (p3:0≤ -4-xr+yr+rD-rF∨0≤ xr-yr-rD+rF)
 (k6:0≤ -s-R∨0≤ -1+s+R)
 (r1:0≤ -4+8*o-R+T-rB+rC∨0≤ -8*o+R-T+rB-rC)
 (r7:0≤ 4*yy-R+T-rA∨0≤ -4-4*yy+R-T+rA)
 (m7:0≤ -l-5*a-T∨0≤ -2+l+5*a+T)
 (d4:0≤ -1-d-g∨0≤ d+g)
 (l6:0≤ -R+T-2*yr∨0≤ -2+R-T+2*yr)
 (t1:0≤ -4-4*yy-xr+rD∨0≤ 4*yy+xr-rD)
 (u0:0≤ -uu-rB-rD∨0≤ -4+uu+rB+rD)
 (h4:0≤ -4-k+2*z+2*zz∨0≤ k-2*z-2*zz)
 (f9:0≤ -R+T+rA∨0≤ -4+R-T-rA)
 (u3:0≤ -2*k+xr+rD∨0≤ -4+2*k-xr-rD)
 (v0:0≤ -2+rB-rE∨0≤ -rB+rE)
 (v3:0≤ -k-2*i+xr∨0≤ -2+k+2*i-xr)
 (k1:0≤ -4-xr+2*zz+rD∨0≤ xr-2*zz-rD)
 (v5:0≤ -4-4*R-xr+rD∨0≤ 4*R+xr-rD)
 (n8:0≤ -2+yr+zz∨0≤ -yr-zz)
 (n9:0≤ -4*g-yr-rF∨0≤ -4+4*g+yr+rF)
 (k4:0≤ -xr-uu-2*zz-rB∨0≤ -4+xr+uu+2*zz+rB)
 (k5:0≤ -2*yy-zz∨0≤ -2+2*yy+zz)
 (p9:0≤ -4+4*g-xr+rD∨0≤ -4*g+xr-rD)
 (l2:0≤ -xr+9*yr+rD-rF∨0≤ -4+xr-9*yr-rD+rF)
 (r0:0≤ 4*a-rB+rF∨0≤ -2-4*a+rB-rF)
 (r5:0≤ -4*a-xr+rD-2*rF∨0≤ -4+4*a+xr-rD+2*rF)
 (s4:0≤ -2+4*H-xr∨0≤ -4*H+xr)
 (n1:0≤ -4-2*yy+2*g-xr+rD∨0≤ 2*yy-2*g+xr-rD)
 (f2:0≤ yy-g-rE∨0≤ -4-yy+g+rE)
 (j8:0≤ -3*yy-g-rE∨0≤ -4+3*yy+g+rE)
 (f7:0≤ 4*a-uu∨0≤ -2-4*a+uu)
 (j4:0≤ -a+5*z∨0≤ -2+a-5*z)
 (t5:0≤ -4-xr+10*uu+rD∨0≤ xr-10*uu-rD)
 (n5:0≤ -4-uu+rB+rD∨0≤ uu-rB-rD)
 (l0:0≤ -2-5*yr+zz∨0≤ 5*yr-zz)
 (u4:0≤ -xr-uu-rA+rC∨0≤ -4+xr+uu+rA-rC)
 (l1:0≤ -k-2*z+4*H∨0≤ -4+k+2*z-4*H)
 (p0:0≤ -2+4*i-R+T-xr∨0≤ -4*i+R-T+xr)
 (k9:0≤ -2+4*H-yr+zz∨0≤ -4*H+yr-zz)
 (g7:0≤ -2+o-z-R-yr∨0≤ -o+z+R+yr)
 (v7:0≤ -R+T+2*yr+rE∨0≤ -2+R-T-2*yr-rE)
 (m4:0≤ -2-xr+2*rB+rC∨0≤ xr-2*rB-rC)
 (q9:0≤ -4+k+2*a∨0≤ -k-2*a)
 (m6:0≤ -4-5*xr+5*yr+rD-rF∨0≤ 5*xr-5*yr-rD+rF)
 (r4:0≤ -yy-g+2*m∨0≤ -2+yy+g-2*m)
 (m8:0≤ -2-2*H+rD∨0≤ 2*H-rD)
 (s5:0≤ 4*g-xr-rD∨0≤ -4-4*g+xr+rD)
 (s8:0≤ -k-6*z+xr-rD∨0≤ -4+k+6*z-xr+rD)
 (t4:0≤ -4-k+2*a+4*g∨0≤ k-2*a-4*g)
 (t7:0≤ 6-k-2*i∨0≤ -8+k+2*i)
 (u1:0≤ -yr+uu+zz∨0≤ -2+yr-uu-zz)
 (k0:0≤ -2*yy-2*g+yr-3*rF∨0≤ -4+2*yy+2*g-yr+3*rF)
 (h9:0≤ 2*a-2*z-yy+g-yr∨0≤ -2-2*a+2*z+yy-g+yr)
 (u8:0≤ -2*yy-2*g-4*m+yr-rF∨0≤ -4+2*yy+2*g+4*m-yr+rF)
 (r3:0≤ -2-yy+g-yr+rE∨0≤ yy-g+yr-rE)
 (r6:0≤ -yy+g-2*zz-rE∨0≤ -4+yy-g+2*zz+rE)
 (r8:0≤ 3*yy-3*g-rE∨0≤ -4-3*yy+3*g+rE)
 (s3:0≤ 4*d-yy+g-rE∨0≤ -4-4*d+yy-g+rE)
 (s6:0≤ -yy+g+8*m-rE∨0≤ -4+yy-g-8*m+rE)
 (s7:0≤ -2-4*z-yy+g∨0≤ 4*z+yy-g)
 (t0:0≤ -4+3*yy-3*g+rE∨0≤ -3*yy+3*g-rE)
 (t8:0≤ 4*z-yy+g+2*zz-rE∨0≤ -4-4*z+yy-g-2*zz+rE)
 (v1:0≤ -yy+g-rE-2*rF∨0≤ -4+yy-g+rE+2*rF)
 (s2:0≤ -4-R+T+rA+4*rB+6*rF∨0≤ R-T-rA-4*rB-6*rF)
 (p5:0≤ -yy-g+3*zz∨0≤ -2+yy+g-3*zz)
 (v2:0≤ -2-yy+g-4*zz∨0≤ yy-g+4*zz)
 (v8:0≤ -yy+g-4*zz-rE∨0≤ -4+yy-g+4*zz+rE)
 (m3:0≤ -yy-g-2*rB∨0≤ -2+yy+g+2*rB)
 (p8:0≤ -yy+g-6*zz-rE∨0≤ -4+yy-g+6*zz+rE)
 (q0:0≤ -uu-2*zz∨0≤ -2+uu+2*zz)
 (q2:0≤ -R+T+5*zz∨0≤ -2+R-T-5*zz)
 (r9:0≤ -k+2*z-4*i∨0≤ -4+k-2*z+4*i):0≤2*k-l+a-z+6*i-R+2*H+v+2*w:=by
 by_contra! he
 have c:2*k-l+a-z+6*i-R+2*H+v+2*w≤ -1:=by clear * - he;omega
 rcases u with u|u
 ·rcases V with V|V
  {rcases d6 with d6|d6;{linarith only[B,E,G,S,U,V,W,a3,a6,a9,b5,c,d6,f,h,n,p,q,u,y]};{rcases F with F|F;{linarith only[F,U,V,a1,a3,a6,a7,b5,c,d6,e8,f,h,j,n,q,u,y]};{rcases h5 with h5|h5;{rcases e4 with e4|e4;{rcases j2 with j2|j2;{rcases a0 with a0|a0;{linarith only[B,D,F,G,Q,U,a0,a3,a4,b7,c,e4,f,f1,h,j,n,p,q,u,y]};{rcases A with A|A;{rcases d1 with d1|d1<;>linarith only[A,D,F,G,K,L,P,Q,U,V,W,a3,a4,a7,a9,b5,b6,c,d1,d6,e4,e8,f,h,j,j2,n,q,u]};{linarith only[A,D,G,K,L,P,Q,U,V,a0,a4,a7,b6,c,c0,d6,e4,f,h,j,j2,u]}}};{linarith only[D,E,F,P,Q,S,U,V,a8,c,d6,h,h5,j2,n,p,u]}};{linarith only[V,d6,e4,h5]}};{linarith only[V,d6,h5]}}}}
  ·rcases J with J|J
   ·rcases a0 with a0|a0
    ·linarith only[B,E,G,S,U,V,W,a0,a3,a6,a9,b5,c,f,h,n,p,q,u,y]
    ·rcases F with F|F
     ·rcases I with I|I
      ·rcases C with C|C
       ·rcases A with A|A
        ·rcases g3 with g3|g3<;>linarith only[A,C,F,J,K,U,a8,b5,c,d3,e0,f,g3,h,j,k2,n,p,u,y]
        ·rcases k7 with k7|k7
         {rcases e7 with e7|e7;{linarith only[E,F,G,Q,b5,b7,c,e7,f,f1,f3,h,j,k7,n,q,x]};{rcases f5 with f5|f5;{rcases t with t|t<;>linarith only[C,D,F,J,P,Q,U,V,a6,a8,a9,b7,c,d3,f,f1,f5,h,j,n,p,q,t,u,y]};{rcases q5 with q5|q5;{linarith only[I,J,K,L,Q,b1,b3,b5,c,c4,d3,e0,e7,e8,f5,g0,j,m1,n,p,q5]};{rcases r2 with r2|r2;{linarith only[c4,g8,j1,r2]};{rcases g2 with g2|g2<;>linarith only[A,E,F,G,L,a6,b5,b6,c,c7,c9,e7,f,f5,g2,g8,h,j,k7,n,p,q,q5,r2,x,y]}}}}}
         ·rcases a5 with a5|a5
          {rcases f5 with f5|f5;{linarith only[C,D,F,I,Q,a4,a5,b1,c,c7,e8,f,f1,f5,h,j,n,q,y]};{rcases g9 with g9|g9;{rcases e3 with e3|e3;{rcases n4 with n4|n4;{rcases n0 with n0|n0;{linarith only[C,E,F,J,K,W,b3,b5,b6,c,d3,f,h,j,n,n0,p,u,y]};{rcases t with t|t;{rcases t2 with t2|t2;{linarith only[c4,f5,t2]};{rcases a2 with a2|a2;{rcases r with r|r|r;{rcases u9 with u9|u9<;>linarith only[A,C,E,F,G,I,J,K,W,a2,a4,a5,a7,a8,b3,c,c7,d3,f,g9,h,j,n,n4,p,r,t,u9,y]};{linarith only[A,U,a8,n0,r,t]};{rcases j3 with j3|j3<;>linarith only[A,E,Q,W,a2,a4,a5,a7,b3,c,c0,c7,e3,f,g0,h,j,j3,n4,r,t]}};{linarith only[C,F,J,Q,S,W,a1,a2,a8,b5,c,d3,e0,g9,h6,t2,y]}}};{linarith only[F,U,a0,a1,a5,a8,b5,c,c0,c7,f,f3,g9,h,j,n0,q,t]}}};{linarith only[C,F,J,S,a1,a6,a8,c,d3,f5,g9,h,n,n4,y]}};{linarith only[B,E,Q,a1,a4,a5,b3,b5,c,c7,e0,e3,g9,h,j,n,p,q,y]}};{linarith only[C,F,J,S,a6,a8,b7,c,d3,f5,g9,k2,n,q,y]}}}
          ·rcases h0 with h0|h0
           ·rcases e4 with e4|e4
            {rcases g9 with g9|g9;{rcases v6 with v6|v6<;>linarith only[B,C,F,U,W,a0,a7,b5,b6,c,c0,e4,f,g9,h,j,n,q,u,v6,y]};{linarith only[C,F,J,S,a6,a8,b7,c,d3,g9,h0,k2,n,q,y]}}
            ·rcases l8 with l8|l8
             ·linarith only[Q,a6,b5,h,l8,n,q]
             ·rcases f5 with f5|f5
              ·linarith only[D,F,J,P,Q,a4,b7,c,d3,e0,e4,f5,h,h0,j,q,y]
              ·rcases e3 with e3|e3
               ·rcases g6 with g6|g6
                ·rcases n7 with n7|n7
                 {rcases l9 with l9|l9;{rcases p3 with p3|p3<;>linarith only[F,U,a0,a7,c0,c9,e4,g6,l9,m1,n,n7,p3,u]};{rcases c1 with c1|c1;{rcases b4 with b4|b4<;>linarith only[A,L,S,a0,a1,a4,a5,a6,b4,b6,c,c1,e3,e4,f5,g6,h,n,p,q,x,y]};{linarith only[A,D,E,J,K,L,a4,b3,b5,c,c0,c1,c7,d3,e3,e4,f,h,h0,j,l9,p]}}}
                 ·rcases d2 with d2|d2
                  ·rcases c5 with c5|c5
                   ·linarith only[C,F,S,a5,a6,a8,b7,c,c5,e3,g0,h0,l8,n,x,y]
                   ·rcases r with r|r|r
                    {rcases l7 with l7|l7;{rcases k6 with k6|k6;{rcases u7 with u7|u7;{rcases d5 with d5|d5;{rcases j7 with j7|j7;{linarith only[A,J,M,W,a1,a4,a7,c,c0,c3,c8,d3,d5,e3,e4,f,j,j7,n,r]};{rcases h7 with h7|h7;{rcases k8 with k8|k8;{linarith only[A,F,K,L,a5,a8,b5,c,c0,c9,e4,f,h,h0,h7,j,j7,k8,n,p,x]};{rcases N with N|N;{rcases r1 with r1|r1;{rcases u6 with u6|u6<;>linarith only[C,G,I,K,M,N,P,W,a4,a5,a7,a9,b3,b5,c,c4,e0,e3,e4,f,f0,g6,h6,h7,j7,k6,k8,r,r1,u6,u7,x]};{linarith only[B,C,M,P,a4,a5,a9,c5,e3,g6,h7,k7,k8,n,q,r,r1,y]}};{rcases r7 with r7|r7;{rcases m7 with m7|m7;{linarith only[A,E,J,K,N,P,a4,a7,a9,b3,b5,c,d3,e0,e3,f0,h,h7,j,k8,l7,m7,r7]};{rcases n2 with n2|n2;{linarith only[L,a8,h7,j1,j7,m7,n,n2,p]};{rcases s0 with s0|s0;{rcases u5 with u5|u5<;>linarith only[C,E,F,J,M,a4,a7,a9,b3,c,c3,c4,c5,c8,d3,e4,f,f0,g6,h,h6,h7,j7,k6,n,n2,q,r,s0,u5,y]};{linarith only[B,M,a4,a5,a9,c5,c9,d5,g6,h7,j7,k7,m7,n,n2,q,r,s0,y]}}}};{linarith only[C,M,a4,a7,a9,c4,c5,e3,f,f0,f3,h7,j0,j7,k6,k8,l7,q,r,r7]}}}};{linarith only[S,a5,c,d5,e3,e5,h,h0,h7,n,x]}}};{linarith only[A,C,E,I,S,a4,a5,a7,a9,c,c0,c5,d2,d5,e3,f0,g6,h,l7,n,n7,q,r]}};{linarith only[B,C,G,I,S,a5,a8,b7,c,c3,e5,f,g0,h0,n,p,p6,q,r,u7,x,y]}};{linarith only[F,K,M,P,S,W,a4,a5,c,c3,c8,e3,e4,h0,k6,n,q,r,x,y]}};{linarith only[a5,e3,g6,h0,j1,k7,l7]}}
                    ·linarith only[A,a5,d2,e3,g6,n,r]
                    ·linarith only[E,F,W,a4,a5,b3,c,c5,e3,e4,f,h,j,n,r,x,y]
                  ·linarith only[b6,d2,x,y]
                ·linarith only[E,F,G,P,b5,c,f,f1,g6,h,j,l8,q,y]
               ·linarith only[B,E,J,W,a1,b3,b5,c,d3,e0,e3,h,j,l8,n,p,q,y]
           ·rcases t with t|t<;>linarith only[B,C,D,F,I,Q,V,a1,a5,a6,a8,a9,b1,c,e8,f,f1,h,h0,j,n,p,q,t,x,y]
       {rcases c1 with c1|c1;{rcases j5 with j5|j5;{rcases l6 with l6|l6;{rcases t1 with t1|t1<;>linarith only[E,F,G,K,L,U,W,a0,a1,a3,a4,a6,a7,a8,b3,b5,c,c0,c1,f,f3,h,j,j5,l6,n,q,t1,u]};{rcases t with t|t<;>linarith only[C,D,F,Q,U,V,a6,a7,a9,b7,c,f,f3,h,j,l6,q,t,u]}};{linarith only[C,F,U,a1,a3,a6,a7,b5,c,e0,e8,h,j,j5,k2,n,q,u]}};{rcases e7 with e7|e7;{rcases n6 with n6|n6;{rcases g3 with g3|g3<;>linarith only[C,E,F,G,Q,S,U,W,a1,a4,a6,a8,b3,b5,b7,c,e7,f,f0,g3,h,n,n6,q,u,y]};{linarith only[C,F,S,a1,a6,a7,a9,b5,c,c1,e7,f0,h,n,n6,q,y]}};{linarith only[C,E,F,G,Q,b7,c,c1,c4,e7,e8,f,f1,f3,h,j,n,q]}}}
      ·linarith only[E,F,I,J,M,P,b3,b7,c,d3,f,f1,h,j,n,q,y]
     ·rcases c2 with c2|c2
      ·rcases c1 with c1|c1
       ·rcases b4 with b4|b4
        {rcases a2 with a2|a2;{rcases h4 with h4|h4;{rcases A with A|A;{linarith only[A,b4,x,y]};{rcases r with r|r|r;{linarith only[A,D,F,J,K,L,M,P,S,W,b4,c,c0,c1,d3,f,h,h4,n,r,x]};{linarith only[b4,r,x,y]};{rcases C with C|C;{linarith only[C,D,F,J,L,M,S,a8,b1,b4,c,c0,c1,d3,h,h4,k2,n,x]};{rcases c5 with c5|c5;{linarith only[A,C,D,F,Q,a6,a7,c0,c5,h,h4,n,q]};{rcases u3 with u3|u3;{linarith only[C,D,F,J,Q,S,U,a4,a7,b4,c,c0,c5,d3,h,h4,n,r,u3,x,y]};{rcases v3 with v3|v3<;>linarith only[C,D,F,J,P,Q,S,U,W,a2,a3,a4,a7,a8,b3,b4,c,c0,c2,c3,c5,c8,d3,f,h,h4,n,p,r,u,u3,v3,x]}}}}}};{rcases c5 with c5|c5;{linarith only[B,F,G,J,P,S,V,a3,a9,b4,b7,c,c2,c5,d3,f1,h4,n,x,y]};{rcases b2 with b2|b2|b2;{linarith only[D,F,L,P,U,a0,b2,b4,b9,c,c1,c5,e0,h,h4,j,n,p,q,u,x,y]};{rcases r with r|r|r;{rcases f9 with f9|f9;{linarith only[D,F,J,M,P,S,b4,c,c4,c5,d3,f9,h,n,q,r,x,y]};{rcases v5 with v5|v5<;>linarith only[B,D,F,J,M,P,S,U,W,a1,a3,a4,a8,b2,b3,b9,c,c2,c5,d3,e5,f,f9,h,h4,h6,n,p,r,u,v5,y]}};{linarith only[b4,r,x,y]};{linarith only[B,F,J,P,S,V,W,a9,b4,c,c2,c5,d3,e5,f,h4,n,r,x,y]}};{linarith only[D,E,F,L,P,U,a0,b2,b4,b9,c,c1,c5,e0,h,h4,j,n,p,q,u,x,y]}}}};{linarith only[D,E,F,G,J,K,P,Q,U,a2,c,d3,f,h,j,p,q,u]}}
        ·rcases a5 with a5|a5
         ·rcases A with A|A
          {rcases N with N|N;{rcases r with r|r|r;{rcases n9 with n9|n9;{rcases e6 with e6|e6<;>linarith only[F,G,K,M,P,V,W,a1,a3,a4,a5,a7,a9,c,c3,c8,e6,f,h,j,n9,r,w0]};{linarith only[A,D,E,K,L,M,N,P,b3,c,c1,c7,c9,e0,f,h,j,n,n9,p,r]}};{rcases m2 with m2|m2;{rcases p7 with p7|p7;{rcases g5 with g5|g5<;>linarith only[A,B,D,F,G,K,V,a3,a4,a5,a7,a9,b4,c,c7,f,g5,h,h2,j,m2,n,p7]};{linarith only[A,B,E,G,K,U,W,a3,a4,b3,c,f,h,j,m2,p,p7,u,y]}};{rcases p2 with p2|p2;{rcases b8 with b8|b8;{rcases j9 with j9|j9;{linarith only[D,F,K,M,P,V,a5,a8,a9,b1,b5,c,c7,f,h,j,j9,n,r]};{rcases a2 with a2|a2;{rcases g1 with g1|g1<;>linarith only[A,D,E,F,K,L,P,Q,U,a2,a3,a4,b3,b8,c,c1,c2,c3,c8,f,g1,h,j,j9,n,p,p2,r,u]};{linarith only[A,G,K,N,P,Q,U,a2,a3,b5,c,c3,c8,c9,f,h,j,p,u]}}};{rcases e6 with e6|e6<;>linarith only[A,D,F,G,K,M,N,U,V,W,a1,a4,a5,a9,b8,c,c3,c7,c9,e6,f,h,j,n,p,u,w0]}};{linarith only[A,D,E,K,L,N,a4,a5,b3,b4,c,c0,c1,c7,c9,f,h,h2,j,m2,n,p,p2]}}};{linarith only[A,r]}};{rcases n8 with n8|n8;{linarith only[A,D,E,J,K,L,N,P,Q,a4,a5,b3,c,c1,c4,c7,d3,f,h,j,n,n8,p]};{rcases f8 with f8|f8<;>linarith only[A,B,D,F,K,Q,U,V,W,a3,a4,a5,a7,a8,a9,b3,b4,b5,c,c3,c7,c8,f,f8,h,h2,j,n,n8,u]}}}
          {rcases k1 with k1|k1;{rcases k4 with k4|k4;{linarith only[A,B,D,F,K,U,V,a5,a8,a9,b4,b5,c,c7,f,h,h2,j,j1,k1,k4,n]};{rcases d6 with d6|d6;{linarith only[U,c1,c9,d6,k1,k4]};{rcases b2 with b2|b2|b2;{linarith only[A,D,F,K,L,P,Q,U,a4,a5,b2,b6,b9,c,c0,c1,c7,c9,f,h,j,k1,k4]};{rcases k5 with k5|k5;{linarith only[U,b4,b6,c1,c9,h2,k1,k4,k5]};{rcases N with N|N;{rcases e6 with e6|e6;{linarith only[A,F,K,U,V,W,a4,a5,a9,b4,c,c0,c2,c7,e6,f,h2,j,k5,n,p,u]};{rcases I with I|I;{linarith only[A,F,I,J,K,L,W,a4,a5,b1,b2,b6,b9,c,c0,c1,c2,c7,d3,f,j,k5,n]};{rcases l2 with l2|l2;{rcases r0 with r0|r0;{rcases r5 with r5|r5<;>linarith only[A,D,E,F,I,K,L,M,N,U,a5,a8,b1,b4,c,c1,c7,d6,e6,f,h,h2,j,l2,n,p,r0,r5,u]};{linarith only[A,F,I,K,M,P,U,a4,a5,b2,b4,b9,c,c3,c8,c9,e6,f,h,h2,j0,l2,n,p,p6,r0]}};{linarith only[A,F,K,M,P,V,a4,a7,a9,b2,b4,b9,c,c0,c3,c7,c8,e6,f,h,h2,j0,k5,l2,n,p6,u]}}}};{linarith only[A,D,K,L,N,P,Q,b4,c,c0,c1,c3,c4,c8,d6,f,h,h2,j,k5,n,p]}}};{linarith only[A,E,F,K,M,P,S,U,a7,a8,b1,b2,b6,b9,c,c0,c1,c9,d6,h,k1,k4,n,u]}}}};{linarith only[B,G,W,a0,a3,a4,b3,b4,b5,c,f,h,h2,j,k1,p,q,u,y]}}
         ·linarith only[B,E,G,K,W,a3,a5,b4,b5,c,f,h,j,n,p,q]
       ·linarith only[D,E,F,J,K,P,Q,a9,b3,c,c1,d3,f,h,j,n,q]
      ·linarith only[D,F,J,K,Q,U,a3,b3,c,c2,d3,f,g0,j,n,p,q,u]
   ·rcases C with C|C
    ·rcases d7 with d7|d7
     ·rcases d6 with d6|d6
      {rcases A with A|A;{linarith only[A,B,E,G,J,W,a3,b5,c,d6,d7,f,h,j,n,p,q,x]};{rcases X with X|X|X;{rcases t with t|t<;>linarith only[A,B,D,J,L,P,Q,U,W,X,b7,c,d6,d7,f,f1,h,j,n,p,q,t,u,x]};{rcases t with t|t<;>linarith only[A,B,C,D,J,L,P,Q,X,a1,a6,a8,b7,c,d6,d7,f,f1,h,j,n,p,q,t,x,y]};{linarith only[A,B,D,J,Q,X,b7,c,d6,d7,e0,f,f1,h,j,n,p,q,x]}}}
      {rcases A with A|A;{rcases b0 with b0|b0;{rcases a5 with a5|a5;{rcases r with r|r|r;{rcases j9 with j9|j9;{linarith only[A,D,K,L,M,P,V,a5,a8,b0,b5,c,c7,f,h,j,j9,n,p,r]};{rcases g4 with g4|g4<;>linarith only[A,C,D,E,J,K,L,M,P,U,a4,b0,b3,c,f,g4,h,j,j9,n,p,r,u,x]}};{rcases s4 with s4|s4;{linarith only[D,K,L,P,Q,U,V,a5,a8,b0,b5,c,c7,f,h,j,p,r,s4,u]};{rcases g1 with g1|g1<;>linarith only[A,C,D,K,L,Q,U,a5,a8,b0,b5,c,c7,f,g0,g1,h,j,n,p,s4,u]}};{linarith only[A,r]}};{linarith only[A,B,E,G,W,a3,a5,b5,c,d7,f,h,j,n,p,q,x]}};{linarith only[A,B,E,J,a3,a6,b0,b3,b5,c,d6,d7,e0,h,j,k2,n,p,q,x]}};{rcases b0 with b0|b0;{rcases X with X|X|X;{rcases t with t|t<;>linarith only[A,D,J,L,P,U,X,b0,b7,c,d6,d7,e5,f,f1,h,j,n,p,q,t,u,x]};{linarith only[A,D,J,L,Q,X,b0,b7,c,d7,e0,f,f1,h,j,n,p,q,x]};{rcases N with N|N;{rcases f9 with f9|f9<;>linarith only[A,C,D,N,P,Q,V,X,a6,a8,b0,c,c4,c9,d7,e0,f,f1,f9,h,h6,j,n,p,q,w1]};{linarith only[A,B,D,M,N,X,a6,b1,c,c4,d7,e0,f,f1,h,j,n,p,q]}}};{rcases t with t|t<;>linarith only[A,B,C,D,J,L,P,Q,S,U,a6,a8,b0,b7,c,d6,d7,f,h,j,n,p,q,t,u,x,y]}}}
     {rcases a0 with a0|a0;{linarith only[B,G,Q,S,U,V,W,a0,a3,a6,a9,b5,c,c3,c8,f,f3,h,n,p,q,u]};{rcases r with r|r|r;{rcases n1 with n1|n1;{rcases t with t|t<;>linarith only[J,K,M,P,S,U,V,W,a0,a8,a9,c,c0,c3,c8,d7,f,n,n1,p,r,t,x,y]};{linarith only[C,D,E,J,K,L,M,P,a4,b3,b6,c,c3,c8,d7,f,h,j,n,n1,p,r,u,x]}};{rcases f2 with f2|f2<;>linarith only[D,J,K,L,P,Q,V,a3,b3,b5,b6,c,c3,c8,d7,f,f2,h,j,n,p,r,x,y]};{linarith only[d7,r,y]}}}
    ·rcases e2 with e2|e2
     ·rcases t with t|t
      ·rcases a0 with a0|a0
       ·linarith only[B,G,Q,U,W,a0,a3,a6,b7,c,e8,f,h,j,p,q,t,u,y]
       ·rcases f7 with f7|f7
        ·rcases I with I|I
         {rcases f4 with f4|f4;{rcases d1 with d1|d1;{rcases r with r|r|r;{rcases t5 with t5|t5<;>linarith only[L,M,U,V,W,a1,a3,a4,a8,b3,c,c3,c8,d1,e8,f,f4,f7,j,p,q,r,t,t5,u]};{rcases b4 with b4|b4;{linarith only[b4,r,x,y]};{rcases b0 with b0|b0;{rcases g1 with g1|g1<;>linarith only[C,E,G,J,K,L,U,W,a3,a4,a8,b0,b3,c,d1,f,g1,h,j,n,p,r,t,u,x]};{linarith only[B,C,G,J,L,a1,a3,b0,b4,b5,b6,c,d1,f,h,j,n,p,q,r]}}};{linarith only[E,G,I,J,L,Q,b1,b7,c,d1,f,f4,f7,h,j,p,q,r,t,x]}};{rcases b2 with b2|b2|b2<;>linarith only[D,E,G,I,J,K,L,P,Q,S,U,V,W,a1,b1,b2,b9,c,d1,e5,f,f4,h,j,p,q,t,u,x]}};{rcases X with X|X|X;{linarith only[C,U,W,X,a3,a6,a7,c,e8,f,f4,j,n,q,t,u]};{rcases q1 with q1|q1;{rcases c6 with c6|c6<;>linarith only[C,D,G,J,K,L,M,U,V,W,X,a0,a1,a3,a6,a7,b1,b6,c,c0,c6,e8,f,f4,h,j,n,p,q,q1,t,u,x,y]};{linarith only[C,D,J,L,Q,U,X,a6,a7,c,f,f4,h,j,q,q1,t,u,x,y]}};{rcases d1 with d1|d1;{rcases c5 with c5|c5;{linarith only[Q,a6,c5,f4,n,q]};{rcases g3 with g3|g3<;>linarith only[C,D,E,G,J,L,M,Q,U,V,W,X,a1,a3,a4,a8,b1,b3,c,c3,c5,c8,d1,f,f4,g3,h,j,n,p,t,u,x]}};{rcases b2 with b2|b2|b2<;>linarith only[C,D,E,I,J,L,Q,U,V,X,a1,a9,b1,b2,b7,b9,c,d1,f,f4,h,j,n,p,q,t,u,x]}}}}
         {rcases X with X|X|X;{linarith only[C,E,I,M,S,U,V,X,a7,a9,b7,c,e5,f,f7,h,n,q,t,u]};{linarith only[C,E,I,M,S,U,V,X,a3,a7,a9,b7,c,e5,f,f7,h,n,q,u,y]};{rcases d2 with d2|d2;{rcases n5 with n5|n5;{rcases A with A|A;{rcases e6 with e6|e6;{linarith only[A,E,I,K,M,S,U,V,X,a3,a9,c,e5,e6,f,f7,h,n,p,u]};{rcases g4 with g4|g4<;>linarith only[A,C,D,G,I,K,L,M,U,V,a4,a8,c,c9,e6,f,f7,g4,h,j,j0,n5,p,t,u]}};{rcases l0 with l0|l0;{rcases r with r|r|r;{rcases s9 with s9|s9;{rcases f9 with f9|f9<;>linarith only[A,B,D,J,M,U,V,X,a7,a9,b7,c,c0,c3,c4,d2,f,f7,f9,h,h6,l0,n,p,p6,q,r,s9]};{linarith only[A,C,D,J,K,L,M,V,c,c0,c3,c8,c9,d2,e2,f,f0,f7,h,j,n,n5,p,r,s9]}};{linarith only[A,C,E,I,J,K,M,Q,V,a3,c,c3,c8,d2,f,f7,h,j,n,p,r]};{rcases l1 with l1|l1;{linarith only[A,D,J,M,Q,S,V,X,a7,a9,b1,c,c0,d2,f,f7,g0,j,l0,l1,r]};{rcases b2 with b2|b2|b2;{linarith only[A,E,I,J,L,M,S,X,a3,b2,b7,b9,c,c0,d2,f,h,j0,l0,l1,n,q,t]};{rcases c5 with c5|c5<;>linarith only[A,C,D,E,G,J,L,M,S,V,X,a3,a6,a7,b2,b9,c,c3,c5,c8,c9,d2,e2,f,f0,h,j,l1,n,p,q,r]};{linarith only[A,E,J,S,U,V,X,a1,a3,a6,b2,b9,c,c0,d2,f,h,l0,l1,n,p,u]}}}};{linarith only[B,C,E,I,J,M,S,V,a9,b7,c,d2,f,f1,f7,h,j,l0,n,p,q,y]}}};{linarith only[C,D,E,G,K,M,X,a7,a9,b1,c,f,f7,h,j,j1,n,n5,q,u]}};{linarith only[b6,d2,x,y]}}}
        ·rcases d5 with d5|d5<;>linarith only[C,E,J,K,P,Q,b3,b5,c,d5,f,f7,h,j,n,p,q,t,x]
      ·rcases a5 with a5|a5
       ·rcases a2 with a2|a2
        ·rcases I with I|I
         {rcases c1 with c1|c1;{rcases a0 with a0|a0;{linarith only[B,E,G,S,V,W,a0,a3,a4,a5,a6,a9,b5,c,c7,f,h,q,y]};{rcases A with A|A;{rcases r with r|r|r;{rcases t3 with t3|t3;{linarith only[G,J,L,S,W,a3,a4,a5,b5,b6,c,c1,c4,c7,f,j,n,p,q,t3,x]};{rcases g4 with g4|g4<;>linarith only[A,C,D,G,I,J,K,L,M,U,V,W,a1,a4,a5,a8,a9,b3,c,c1,c3,c7,c8,f,g4,h6,j,n,p,r,t,t3,u,w1,x]}};{rcases d1 with d1|d1;{rcases g5 with g5|g5<;>linarith only[A,C,E,G,K,L,M,P,S,U,V,W,a3,a4,a5,a7,a9,b1,c,c1,c3,c7,c8,d1,f,g5,h,j,n,p,t,u]};{rcases b2 with b2|b2|b2<;>linarith only[A,E,G,I,K,Q,S,U,V,W,a2,a4,a5,a9,b1,b2,b9,c,c3,c7,c8,d1,f,h,j,n,p,r,t,u]}};{linarith only[A,r]}};{rcases d7 with d7|d7;{rcases d5 with d5|d5<;>linarith only[A,C,D,E,G,I,L,Q,S,V,a1,a2,a4,a5,a6,a7,a9,b1,b7,c,c1,c7,d5,d7,f,h,j,q,t]};{rcases f8 with f8|f8<;>linarith only[C,G,I,J,K,M,S,U,V,W,a0,a1,a4,a5,a8,a9,b1,b3,c,c0,c3,c7,c8,d7,f,f8,h,j,n,p,t,u,x,y]}}}};{linarith only[C,E,G,I,J,K,W,b1,c,c1,f,h,j,n,p,q,t,x]}}
         ·rcases X with X|X|X
          ·linarith only[C,E,I,J,M,P,S,V,X,a4,a5,a7,a9,b7,c,c7,e5,f,h,n,q,x]
          ·linarith only[C,E,I,J,M,P,S,V,X,a3,a7,a9,b7,c,e5,f,h,n,q,x,y]
          ·rcases d0 with d0|d0
           {rcases d9 with d9|d9;{linarith only[B,I,M,P,S,V,X,a2,a4,a5,a9,b7,c,c7,d0,d9,f,h,j0,q,t,y]};{rcases l3 with l3|l3;{rcases N with N|N;{rcases f4 with f4|f4;{rcases p0 with p0|p0<;>linarith only[C,D,I,M,P,Q,S,V,X,a2,a4,a5,a7,a8,a9,c,c7,d0,f,f4,h,l3,n,p0,t]};{linarith only[D,I,M,N,S,X,c,c9,d0,e2,f,f0,f4,h,n]}};{linarith only[C,D,G,I,K,M,N,P,Q,X,c,c4,d0,d9,f,h,j,n,p,q]}};{rcases b2 with b2|b2|b2<;>linarith only[C,D,E,I,J,L,M,P,S,U,X,a4,a5,b2,b9,c,c7,d0,e5,f,g0,j0,l3,n,p,q,t,u,x]}}}
           {rcases k9 with k9|k9;{rcases N with N|N;{rcases g7 with g7|g7;{rcases b8 with b8|b8;{rcases v7 with v7|v7<;>linarith only[C,D,I,J,K,M,P,Q,S,V,X,a7,a9,b1,b8,c,c3,c8,d0,f,g0,g7,j,n,v7,x]};{rcases q7 with q7|q7;{linarith only[G,J,L,S,X,a6,a7,b3,b8,c,c9,d0,e2,f,f0,g7,n,q,q7,x]};{rcases j6 with j6|j6;{linarith only[D,J,L,U,X,a7,b8,c,c9,e2,f,f0,g7,j,j6,n,q,q7,u,x,y]};{rcases c2 with c2|c2;{rcases m4 with m4|m4;{rcases c6 with c6|c6;{linarith only[D,J,K,L,M,V,a8,b1,b8,c,c3,c6,c8,c9,e2,f,f0,g7,h,j,j6,m4,n,p]};{rcases u2 with u2|u2;{rcases A with A|A<;>linarith only[A,J,K,L,N,U,V,W,a8,b6,b8,c,c6,c9,e2,f,f0,h,j,n,p,u2,x]};{linarith only[C,D,K,Q,X,a8,b8,c,c3,c8,c9,f,f0,g7,h,j,m4,n,p,u,u2]}}};{linarith only[C,K,N,S,W,X,a2,a3,a4,a7,b3,c,c2,e2,f,f0,g7,j,m4]}};{linarith only[D,G,J,K,L,U,X,a3,b8,c,c2,c9,e2,f,f0,j,n,p,q,u,x]}}}}};{rcases A with A|A;{linarith only[A,C,I,M,P,a3,d0,e5,g7,h]};{rcases q9 with q9|q9;{rcases u4 with u4|u4<;>linarith only[A,C,D,J,S,U,V,X,a1,a2,a4,a6,a7,a8,a9,c,c0,c4,c9,e2,f,f0,g7,h,h6,k9,p,q,q9,u,u4,x]};{linarith only[A,D,P,Q,V,X,a2,a7,a9,c0,f,g7,h,k9,q9,t]}}}};{linarith only[D,E,G,K,N,P,Q,X,a2,c,c4,d0,f,h,j,k9,q]}};{linarith only[B,C,I,M,P,b7,d0,e5,k9,n,q,y]}}
        ·linarith only[D,J,K,L,P,Q,U,a2,c,c3,c8,f,h,j,p,q,u,x]
       {rcases c1 with c1|c1;{rcases u0 with u0|u0;{linarith only[D,E,G,K,L,P,Q,V,c,f,h,j,j1,n,p,q,u,u0]};{rcases a2 with a2|a2;{rcases a0 with a0|a0;{linarith only[B,E,G,S,U,V,W,a0,a2,a3,a6,a9,c,f,f3,h,p,q,t,u]};{rcases m6 with m6|m6;{linarith only[U,a8,m1,m6,p,t]};{rcases h5 with h5|h5;{rcases l4 with l4|l4;{linarith only[K,M,P,Q,a3,b1,c3,c8,e8,f,g0,l4,q,t]};{rcases r4 with r4|r4;{rcases j5 with j5|j5;{rcases f8 with f8|f8;{rcases d5 with d5|d5<;>linarith only[E,S,U,V,a0,a2,a4,a5,a7,a8,a9,b6,c,c0,c7,d5,f8,h,j5,l4,m6,n,x]};{linarith only[C,c1,c9,f8,h5,u0]}};{linarith only[B,E,G,W,a5,a6,a8,c,f,h,h5,j,j5,n,p,q,r4,x]}};{linarith only[B,G,W,a5,a6,c,e8,f,h,j,l4,p,q,r4,t,x]}}};{rcases j3 with j3|j3;{linarith only[E,G,Q,a3,g0,j3,t]};{rcases c6 with c6|c6<;>linarith only[B,D,L,S,W,a1,a3,a5,a6,b5,c,c1,c6,e8,f,h,h5,j,j3,n,p,q,t,x,y]}}}}};{linarith only[B,D,E,G,J,L,P,Q,U,a2,a5,b5,c,f,h,j,p,q,u,x,y]}}};{rcases d5 with d5|d5<;>linarith only[C,E,G,J,P,Q,S,a9,b3,c,c1,d5,h,n,p,t,x]}}
     ·rcases h3 with h3|h3
      ·linarith only[D,E,G,J,L,P,Q,S,U,c,f1,h,h3,n,p,u,x,y]
      ·rcases b0 with b0|b0
       ·rcases N with N|N
        {rcases A with A|A;{linarith only[A,C,D,K,N,P,Q,S,U,V,a9,c,c3,c8,e2,f,g8,h,n,u]};{rcases e9 with e9|e9;{rcases m8 with m8|m8;{rcases b2 with b2|b2|b2;{linarith only[L,N,P,Q,S,V,b0,b2,b5,b9,c,e2,e9,g8,h,n,p]};{rcases c2 with c2|c2;{rcases c6 with c6|c6;{rcases k3 with k3|k3;{linarith only[C,J,V,c6,e9,h3,k3]};{rcases r with r|r|r;{rcases s5 with s5|s5;{rcases t4 with t4|t4<;>linarith only[A,D,J,L,M,N,P,S,U,V,a1,a8,b0,b7,c,c6,e2,e5,e9,g8,h,h3,n,p,r,s5,t4,u,x]};{linarith only[C,J,K,L,N,S,U,W,a4,b2,b9,c,c2,c6,c9,f,h3,k3,r,s5,x]}};{linarith only[D,J,K,L,N,P,Q,V,b1,b2,b9,c,c6,e2,e9,f,g8,h,h3,j,k3,n,p,r]};{rcases s8 with s8|s8;{linarith only[A,C,E,L,N,Q,a4,b0,b1,b2,b9,c2,e2,e9,g0,g8,h3,k3,m8,n,r,s8,x]};{rcases m9 with m9|m9;{linarith only[D,J,L,N,S,U,V,a8,b0,c,e2,e5,g8,h,m9,n,p,s8,x]};{rcases p9 with p9|p9;{rcases t7 with t7|t7<;>linarith only[A,D,L,M,N,S,U,V,a8,b0,b1,c,c9,e2,e9,g8,h,h3,m9,n,p,p9,t7,x]};{linarith only[C,J,L,S,W,a4,b0,b1,b2,b9,c,c2,c6,f,h3,k3,m8,n,p9,r,u]}}}}}};{linarith only[A,C,D,K,M,N,P,S,U,V,a9,b1,c,c3,c6,c8,e2,f,g8,h,n,u,x]}};{linarith only[C,D,E,G,L,N,Q,S,U,b0,c,c2,e2,g0,g8,n,p,u]}};{linarith only[D,E,L,M,N,P,S,V,b0,b1,b2,b9,c,e2,e9,g8,h,n,p,q]}};{linarith only[C,D,K,L,P,Q,b0,c,c3,c8,e9,f,h,j,m8,p,q,u]}};{linarith only[D,E,G,K,L,P,Q,V,b0,c,e9,f,h,j,n,p,q]}}}
        ·linarith only[B,D,E,G,L,N,P,Q,V,b0,c,c4,e2,f,f1,f3,g8,h,j,j1,n,p,q]
       ·linarith only[B,C,D,P,Q,S,U,V,a6,a9,b0,c,e2,g8,h,h3,j1,n,p,q,u,x]
 ·rcases j4 with j4|j4
  ·rcases a2 with a2|a2
   ·rcases C with C|C
    ·rcases t with t|t
     ·rcases a0 with a0|a0
      ·linarith only[B,G,a0,a1,a2,a3,a6,b6,c,e8,f,j,p,q,t,u,x,y]
      ·rcases u1 with u1|u1
       ·rcases I with I|I
        ·rcases q6 with q6|q6
         ·rcases d2 with d2|d2
          ·rcases e1 with e1|e1
           ·rcases b8 with b8|b8
            ·rcases N with N|N
             {rcases c2 with c2|c2;{rcases k0 with k0|k0;{linarith only[B,E,N,a1,b3,b5,b8,c,c9,d2,e1,f,j,k0,m1,n,p,u]};{rcases h9 with h9|h9;{rcases h1 with h1|h1;{linarith only[C,D,L,W,a7,a8,b8,c,c0,c2,d2,e1,f,h1,h9,j,n,q,q6,u]};{rcases u8 with u8|u8;{linarith only[B,a1,a2,b3,b8,c,d2,e1,e8,f,h1,h9,j,k0,p,t,u,u8]};{rcases r with r|r|r;{rcases m0 with m0|m0;{linarith only[D,L,M,a8,b8,c0,c2,c9,e1,h1,h9,j4,m0,r,t]};{rcases e7 with e7|e7;{rcases v4 with v4|v4;{linarith only[G,I,K,M,N,a7,b8,c,c0,c2,c3,c8,e1,f,h9,j,m0,q,r,t,v4]};{rcases t6 with t6|t6<;>linarith only[B,C,G,I,L,M,S,a4,a7,a8,a9,b8,c,c0,c2,c3,c8,c9,e1,e7,f,f0,h1,h9,j,q,r,t,t6,v4,y]}};{linarith only[G,I,M,N,W,a4,a7,b7,b8,c,c2,c4,c7,e1,e7,f,h9,j,m0,q,r,t,u8]}}};{linarith only[B,C,E,G,a7,a8,b8,c,c2,d2,e1,f,h9,j,n,q,r,u]};{linarith only[C,W,a7,a8,b8,c0,c2,e1,f,h1,h9,n,q,r]}}}};{linarith only[B,E,N,a1,b3,b5,b8,c,c9,e1,f,h9,j,n,p,u,x]}}};{linarith only[B,E,G,M,N,a6,b1,c,c2,c9,f,j,j4,n,p,q,t,u,x,y]}}
             {rcases c2 with c2|c2;{rcases k0 with k0|k0;{linarith only[B,E,K,N,a1,b3,b5,b8,c,c4,d2,e0,e1,f3,j,k0,k2,m1,n,p,u]};{rcases c5 with c5|c5;{linarith only[C,E,a6,a8,b3,c5,e1,n,q]};{rcases n3 with n3|n3;{linarith only[B,E,G,N,a3,a7,b8,c,c2,c4,c5,e1,f,j,k0,n,n3,q,t]};{rcases f6 with f6|f6;{rcases r with r|r|r;{rcases h8 with h8|h8;{linarith only[B,E,I,M,N,b3,c,c3,c5,c8,f,f3,f6,h,h8,j,n,p,q,r,t]};{rcases J with J|J;{rcases r3 with r3|r3;{rcases q3 with q3|q3;{linarith only[B,E,G,N,W,b3,c,c5,f,h,h6,h8,p,q,q3,t,x,y]};{rcases e9 with e9|e9;{rcases s1 with s1|s1<;>linarith only[C,G,I,J,a2,a4,a7,a8,b8,c2,c4,c5,d3,e1,e9,q,q3,r,r3,s1,t,y]};{linarith only[E,G,I,a1,b3,c,e9,f,h,j,n,r,t]}}};{linarith only[B,E,S,b3,b5,b8,c,f6,h,h8,p,r3,t,u]}};{linarith only[B,I,J,K,L,M,N,a1,b3,b5,b8,c,c7,d2,e0,f6,h8,j,n,n3,p,r,t,x]}}};{linarith only[B,E,N,b3,b5,b8,c,c4,c7,d2,f6,h,h6,n3,p,r,t,u]};{linarith only[B,E,N,W,b3,b5,c,c4,c5,e1,f,h,j,n,p,r,y]}};{linarith only[C,D,a8,b8,c2,c4,e1,f6,n]}}}}};{linarith only[B,E,G,N,Q,a6,b3,c,c2,c4,f,f3,j,j4,n,p,q,t]}}
            ·linarith only[B,C,G,I,W,a1,a6,a8,b1,b8,c,e1,f,j,n,p,u,x,y]
           ·linarith only[B,D,G,I,P,Q,S,a2,b1,b7,c,e1,f3,h,p,q,t,u,x]
          ·linarith only[b6,d2,x,y]
         ·linarith only[B,D,I,K,L,Q,b1,b3,c,e0,h,j,n,p,q,q6,t,u,u1,x,y]
        {rcases X with X|X|X;{linarith only[B,E,I,M,P,X,b7,c,e5,f,h,j,n,p,q,u,x,y]};{linarith only[B,C,D,E,I,M,P,S,X,a8,b7,c,e5,f,h,n,p,q,u,x,y]};{rcases d0 with d0|d0<;>linarith only[B,C,D,E,I,M,P,Q,S,X,a8,b7,c,d0,f,f1,h,n,p,q,u,x,y]}}
       ·linarith only[B,D,E,L,M,P,a0,a3,b1,b3,c,e0,h,j,n,p,q,t,u,u1,x,y]
     {rcases F with F|F;{rcases d2 with d2|d2<;>linarith only[B,C,F,W,a3,a6,a8,b5,b6,c,d2,e8,f,h,j,n,p,q,t,u,x,y]};{rcases f2 with f2|f2<;>linarith only[B,C,D,F,P,Q,S,W,a3,a6,a8,b6,c,e8,f,f2,h,j,n,p,q,t,u,x,y]}}
    ·rcases I with I|I
     ·rcases d4 with d4|d4
      ·linarith only[a3,a6,d4,e8]
      ·rcases A with A|A
       ·rcases b4 with b4|b4<;>linarith only[A,B,E,G,a1,a3,b4,b5,b6,c,f,h,j,n,p,q,u,x,y]
       ·rcases d8 with d8|d8
        ·rcases t with t|t
         {rcases b0 with b0|b0;{rcases r with r|r|r;{rcases b8 with b8|b8;{rcases c6 with c6|c6<;>linarith only[A,B,C,D,G,I,L,M,b0,b6,b8,c,c6,d4,e0,h,j,p,q,r,t,u,x,y]};{linarith only[B,I,L,W,a1,a6,b0,b8,b9,c,d4,d8,f,f3,h,j,n,p,r,u,x]}};{rcases V with V|V;{linarith only[B,E,L,V,W,a1,a2,a3,b0,b9,c,d8,f,j,p,r,t,u,x,y]};{rcases a0 with a0|a0;{linarith only[B,S,V,a0,a1,a2,a9,b0,b6,c,d4,p,q,r,t,u,x,y]};{rcases c6 with c6|c6<;>linarith only[A,B,C,E,G,K,a0,a3,b6,c,c6,f,h,j,n,p,r,t,u,x,y]}}};{linarith only[B,C,E,I,L,a2,a6,b0,b1,b9,c,d8,f,h,j,p,q,r,t,u,x,y]}};{rcases r with r|r|r;{rcases r6 with r6|r6<;>linarith only[A,B,C,G,I,M,W,a2,b0,b6,b7,c,d4,f,h,j,p,q,r,r6,t,u,x,y]};{rcases a0 with a0|a0;{linarith only[B,G,S,a0,a1,a2,a3,b0,b6,b9,c,d8,p,q,r,t,u,x,y]};{rcases p4 with p4|p4;{linarith only[A,C,E,K,L,a1,a3,b0,b6,b9,c,c0,d8,f,h,j,p,p4,t,u,x]};{rcases e1 with e1|e1;{rcases c2 with c2|c2;{rcases s3 with s3|s3<;>linarith only[B,C,K,W,a1,b0,b6,c,c2,d4,e1,f,j,n,p,q,r,s3,t,u,x,y]};{linarith only[B,E,G,K,M,a0,b1,c,c2,d8,f,j,j4,n,p,r,t,u,v9,x,y]}};{linarith only[B,P,Q,S,a0,a2,a9,b0,c,e1,h,p,p4,r,t,u,x,y]}}}};{linarith only[B,C,a1,a2,a6,b0,c,f,h,j,p,q,r,t,u,x,y]}}}
         ·rcases N with N|N
          {rcases b0 with b0|b0;{rcases r with r|r|r;{rcases q8 with q8|q8;{rcases s7 with s7|s7;{linarith only[B,I,L,N,P,S,a2,b0,b7,b9,c,c9,d8,e5,f3,j4,p,q,r,s7,t,u,x]};{rcases t0 with t0|t0<;>linarith only[A,B,D,G,I,L,a2,b0,b6,c,d4,e0,e5,f3,j,p,q,q8,r,s7,t,t0,u,x]}};{linarith only[B,M,W,a1,a6,c,d4,f,h,j,n,p,q8,r,t,u,x,y]}};{rcases f2 with f2|f2<;>linarith only[B,E,G,a3,b5,b6,c,d4,f,f2,h,j,n,p,q,r,u,x,y]};{linarith only[B,E,I,L,a2,a6,b0,b1,b9,c,d8,f,h,j,p,q,r,t,u,x,y]}};{rcases s6 with s6|s6;{rcases b8 with b8|b8;{rcases j2 with j2|j2<;>linarith only[B,C,E,G,I,N,a2,a6,b0,b1,b8,c,c9,d4,f,h,j,j2,n,p,q,s6,t,u,y]};{linarith only[B,C,N,W,a1,a6,b0,b8,c,c9,d4,f,h,j,n,p,y]}};{linarith only[A,b6,e8,s6,x]}}}
          {rcases F with F|F;{rcases a0 with a0|a0;{linarith only[B,F,N,W,a0,a1,a2,b6,c,c4,d4,f,j,p,q,t,y]};{rcases r with r|r|r;{rcases b8 with b8|b8;{rcases t8 with t8|t8<;>linarith only[A,C,F,G,I,M,P,W,a0,a2,a7,b6,b8,c,c0,f,f3,h,j,j4,q,r,t,t8,u,x]};{linarith only[B,C,F,W,a0,a1,a6,b8,c,d4,e5,f,j,k2,n,u,x,y]}};{rcases g2 with g2|g2<;>linarith only[A,C,F,W,a0,a2,a3,a7,b6,c,e8,f,f3,g2,h,j,q,r,t,u,x]};{linarith only[B,C,F,N,a1,a2,a6,a7,c,c4,f,h,j,q,r,t,y]}}};{rcases r with r|r|r;{rcases p1 with p1|p1;{linarith only[A,B,D,F,I,M,N,a1,a2,b7,b9,c,c4,d8,f,j,p,p1,q,r,t]};{rcases j8 with j8|j8<;>linarith only[B,D,F,G,M,a1,a3,b6,c,e0,h,j,j8,n,p,p1,q,r,t,u,x,y]}};{rcases j8 with j8|j8<;>linarith only[A,B,E,G,a1,a3,b6,c,f,h,j,j8,n,p,q,r,t,u,x,y]};{linarith only[B,E,F,I,N,a2,a6,b1,b9,c,c4,d8,f,h,j,p,q,r,t,y]}}}
        ·rcases t with t|t
         ·rcases l5 with l5|l5
          ·rcases N with N|N
           ·linarith only[E,G,I,K,N,W,b1,c,f,h,j,l5,n,q,t]
           ·rcases d0 with d0|d0
            ·rcases F with F|F
             {rcases r with r|r|r;{rcases m5 with m5|m5;{linarith only[B,F,G,M,N,S,a1,a2,a6,a7,b9,c,c3,c4,d0,d4,d8,f,m5,p6,q,t,y]};{rcases q4 with q4|q4;{linarith only[B,N,a1,a2,a6,a8,c,c4,d0,d4,d8,f,j,j0,m5,p,q,q4,t,v9,y]};{rcases s2 with s2|s2;{rcases g5 with g5|g5;{linarith only[c7,g5,m5]};{rcases v1 with v1|v1<;>linarith only[A,B,C,G,I,M,S,W,a4,a7,b6,b7,c,c3,c4,c8,e0,f,g5,j,l5,q,q4,r,s2,t,u,v1,x,y]}};{linarith only[B,D,G,I,M,N,W,b7,b9,c,d8,f,h,j,j1,m1,n,p,q,r,s2,t,y]}}}};{rcases d1 with d1|d1;{rcases a0 with a0|a0;{linarith only[B,G,N,S,a0,a1,a2,b6,c,c4,d0,d1,d4,p,q,r,t,y]};{rcases f6 with f6|f6;{rcases h8 with h8|h8;{linarith only[C,E,F,G,N,W,a0,b3,c,d4,f,f6,h,h6,h8,q,r,t,y]};{rcases r8 with r8|r8<;>linarith only[A,B,C,F,S,a0,a1,b3,b5,b6,c,d0,d4,f,f6,h8,j,r,r8,t,u,x,y]}};{linarith only[c4,d1,f6]}}};{linarith only[B,C,D,F,I,K,N,a2,b9,c,c4,d0,d1,d8,f,h,j,p,r,t,y]}};{linarith only[B,C,F,N,a1,a2,a6,a7,c,c4,f,h,j,q,r,t,y]}}
             {rcases h1 with h1|h1;{rcases d9 with d9|d9;{rcases t9 with t9|t9;{rcases p5 with p5|p5;{rcases v8 with v8|v8<;>linarith only[B,D,F,G,K,N,a1,a2,a3,a4,b3,b6,c,c4,d0,d3,d4,d8,d9,f,h,j,j0,n,p,p5,q,t,t9,u,v8,v9,x,y]};{linarith only[B,F,L,M,N,a1,a2,a6,b7,b9,c,c4,d0,d4,d8,f,h1,j,p,p5,q,t,y]}};{linarith only[C,a8,t,t9,w2,x]}};{linarith only[A,C,D,F,I,K,N,a7,b1,b6,b9,c,c0,c4,d8,d9,f,h,j,n,t]}};{rcases f6 with f6|f6<;>linarith only[B,C,D,F,G,I,N,W,a1,a2,a3,a6,b1,b5,b9,c,c4,d0,d8,f,f6,h,h1,j,n,p,q,t,y]}}
            {rcases e7 with e7|e7;{rcases d9 with d9|d9;{rcases m3 with m3|m3;{rcases p8 with p8|p8<;>linarith only[B,G,W,a1,a2,b6,c,d0,d4,d9,e7,f,f0,j,j1,m3,p,p8,q,t,u,x,y]};{linarith only[B,G,I,N,a1,a2,a6,b1,c,c4,d0,d9,f,j,l5,m3,p,q,t,y]}};{linarith only[A,E,I,K,N,Q,b1,b6,c,c0,c3,c4,c8,d0,d9,f,h,j,n,p,t]}};{rcases d9 with d9|d9;{rcases q0 with q0|q0;{rcases q2 with q2|q2;{rcases g2 with g2|g2<;>linarith only[A,B,E,G,L,W,b6,c,d4,d9,f,g2,h,j,p,q,q0,q2,t,u,x,y]};{linarith only[B,G,L,W,a1,a2,a6,b9,c,c4,d0,d4,d8,e7,f,j,j0,p,q,q2,t,y]}};{linarith only[B,E,G,I,b1,b3,c,c4,d0,d9,e7,f,h,j,n,p,q,q0,t,y]}};{linarith only[A,E,I,K,N,Q,b1,b6,c,c0,c3,c4,c8,d0,d9,f,h,j,n,p,t]}}}
          {rcases a0 with a0|a0;{linarith only[B,E,G,W,a0,a1,a2,a3,c,d4,f,j,p,q,t,u,x,y]};{rcases F with F|F;{rcases c6 with c6|c6<;>linarith only[A,C,F,W,a0,a2,a6,a7,b6,c,c6,d4,f,h,j,q,t,u,x,y]};{rcases d9 with d9|d9;{rcases v0 with v0|v0;{linarith only[B,C,D,F,I,a3,b1,b9,c,c9,d4,d8,f,h,j,n,p,q,t,u,v0,y]};{rcases v2 with v2|v2;{linarith only[B,C,D,F,I,a0,a1,a2,a6,b1,b9,c,d8,f,j,q,t,u,v2,x,y]};{rcases b4 with b4|b4<;>linarith only[B,W,a1,a3,b4,b6,c,d4,d9,e8,f,j,l5,p,q,t,u,v0,v2,x]}}};{linarith only[A,C,D,F,I,K,a7,b1,b6,b9,c,c0,d8,d9,f,h,j,n,t,u,x]}}}}
         {rcases J with J|J;{rcases b4 with b4|b4;{rcases d5 with d5|d5<;>linarith only[B,E,G,I,J,Q,S,a1,a2,a6,b1,b4,b7,b9,c,d3,d5,d8,f,h,j,p,q,t,u,x,y]};{linarith only[B,E,G,K,a1,a3,b4,c,f,h,j,n,p,q,t,u]}};{rcases F with F|F;{rcases a0 with a0|a0;{linarith only[B,D,F,J,L,a0,a1,a2,b6,c,d4,f,j,p,q,t,u,x,y]};{rcases r with r|r|r;{rcases e9 with e9|e9;{rcases r9 with r9|r9;{rcases c6 with c6|c6<;>linarith only[A,B,D,I,J,L,M,a0,a1,b6,b7,b9,c,c6,d8,e9,f,j,p,r,r9,t,u,x,y]};{linarith only[B,C,G,I,J,L,M,S,a0,b7,b9,c,d8,j4,n,p,q,r,r9,u,x,y]}};{linarith only[F,G,I,W,a0,a3,c,c0,e9,f,h,j,q,r,t,y]}};{rcases b4 with b4|b4<;>linarith only[A,B,E,G,K,W,a0,a3,b3,b4,c,f,h,j,n,p,r,t,u,x,y]};{linarith only[B,C,F,a1,a2,a6,a7,c,f,h,j,q,r,t,u,x,y]}}};{rcases f2 with f2|f2<;>linarith only[B,D,F,G,I,K,a1,a2,a3,a6,b1,b9,c,d8,f,f2,h,j,n,p,q,t,u,x,y]}}}
     {rcases X with X|X|X;{linarith only[B,E,I,M,P,X,b7,c,e5,f,h,j,n,p,q,u,x,y]};{linarith only[B,C,E,I,M,P,X,a3,b7,c,e5,f,h,j,n,p,q,u,x,y]};{rcases j6 with j6|j6<;>linarith only[B,D,E,G,I,K,M,P,W,X,a3,b1,b7,c,f,h,j,j6,n,p,q,u,x,y]}}
   ·linarith only[B,P,Q,a2,b5,c,c3,c8,e0,f,h,j,p,q,u,x,y]
  ·linarith only[B,E,G,M,a6,b1,b5,c,f,g0,j,j4,n,p,q,u,x,y]
