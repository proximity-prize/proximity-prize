import ProximityPrize.SubmissionBinaryLower.CpTree60qPart1
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 157300000 in
theorem case_q2 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD:ℤ}
 (c:7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P≤ -1)
 (D:0≤ i)
 (a4:0≤ b)
 (w9:0≤ i-b)
 (C:0≤ -i+e)
 (b2:0≤ 1-e)
 (h:0≤ H)
 (e1:0≤ 1-i-H)
 (d5:0≤ -H+e)
 (U:0≤ a)
 (b8:0≤ a-z)
 (a5:0≤ z)
 (g0:0≤ 1-z)
 (c2:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (A:0≤ -2*d+o)
 (f8:0≤ 1+2*d-o)
 (d9:0≤ y)
 (a1:0≤ 1-y)
 (a9:0≤ g₁)
 (G:0≤ -a+2*o+i+y)
 (l3:0≤ g)
 (c9:0≤ zd)
 (K:0≤ yy)
 (a0:0≤ -g∨0≤ -yy)
 (W:0≤ -d+P)
 (a8:0≤ d+P)
 (v:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (x1:0≤ 1+4*R-e+π₀)
 (M:0≤ 1+4*T+π₀)
 (b7:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a-2*o+2*i+2*m-π₀-y)
 (Q:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (q:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (e8:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (c7:0≤ 2*a+2*i+4*R+m)
 (j:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (F:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (u:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (S:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (f:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b0:0≤ -s∨0≤ -4*s+π₀-4*zd∨0≤ -4*s+2*d-o-4*T)
 (E:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (r:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (k4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (b3:0≤ -k+2*a+4*R-4*H+2*xr)
 (c0:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (t:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b1:0≤ a-o+2*R-T-2*g+uu)
 (L:0≤ -a+o-2*R+T+2*g-uu)
 (V:0≤ a-o-yy+R-g+zz)
 (m8:0≤ -a+o+yy-R+g-zz)
 (a7:0≤ -xr+yr∨0≤ yr)
 (b6:0≤ -xr∨0≤ -yr)
 (I:0≤ uu-zz∨0≤ -yr+uu)
 (N:0≤ yr-uu∨0≤ yr-zz)
 (a2:0≤ 1+w)
 (d7:0≤ 1+w+yr∨0≤ 1+w+yr-zz)
 (j8:0≤ 1+w+xr∨0≤ 1+w+yr-zz)
 (a6:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (p4:0≤ rA)
 (d1:0≤ 1-rA)
 (d6:0≤ w+rA)
 (g1:0≤ rB)
 (B:0≤ 1-rB)
 (b9:0≤ rC)
 (X:0≤ 1-rC)
 (n:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (x0:0≤ rD)
 (f6:0≤ 1-rD)
 (m9:0≤ w+xr+rD∨0≤ w+yr-zz+rC)
 (J:0≤ -2+k)
 (g7:0≤ -xr-rB∨0≤ -2+xr+rB)
 (c8:0≤ -a+z∨0≤ -2+a-z)
 (d8:0≤ -k+xr-rB∨0≤ -2+k-xr+rB)
 (h7:0≤ -k-2*z-2*rB∨0≤ -4+k+2*z+2*rB)
 (g2:0≤ -1-d∨0≤ d)
 (n0:0≤ -yr∨0≤ -1+yr)
 (s0:0≤ -P∨0≤ -1+P)
 (s1:0≤ -l+o∨0≤ -2+l-o)
 (k0:0≤ -R+T∨0≤ -2+R-T)
 (d3:0≤ -d∨0≤ -1+d)
 (c6:0≤ -z∨0≤ -1+z)
 (l5:0≤ -i∨0≤ -1+i)
 (e5:0≤ -e∨0≤ -1+e)
 (c5:0≤ d-P∨0≤ -2-d+P)
 (c3:0≤ -2-yy+g-rC∨0≤ yy-g+rC)
 (s5:0≤ -1-o∨0≤ o)
 (e4:0≤ -g∨0≤ -1+g)
 (s9:0≤ -2-yr+rD∨0≤ yr-rD)
 (e2:0≤ -k+R-T∨0≤ -2+k-R+T)
 (t6:0≤ k-2*P∨0≤ -2-k+2*P)
 (c1:0≤ 3*d-P∨0≤ -2-3*d+P)
 (f0:0≤ -2-yr-rD∨0≤ yr+rD)
 (j7:0≤ -k+xr+rB∨0≤ -2+k-xr-rB)
 (k6:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (f7:0≤ -1-w∨0≤ w)
 (f4:0≤ -2-uu-rA+rB∨0≤ uu+rA-rB)
 (v6:0≤ -uu∨0≤ -1+uu)
 (w1:0≤ -rA∨0≤ -1+rA)
 (h6:0≤ -H∨0≤ -1+H)
 (q3:0≤ -rB∨0≤ -1+rB)
 (l9:0≤ -H-g∨0≤ -1+H+g)
 (n7:0≤ -1-b-uu∨0≤ b+uu)
 (h1:0≤ 2*d-o∨0≤ -1-2*d+o)
 (q0:0≤ i-P∨0≤ -1-i+P)
 (j1:0≤ -a+5*z∨0≤ -2+a-5*z)
 (t3:0≤ -1-d+b∨0≤ d-b)
 (l7:0≤ -1-d+H∨0≤ d-H)
 (n5:0≤ -a+3*z∨0≤ -2+a-3*z)
 (t7:0≤ -a+7*z∨0≤ -2+a-7*z)
 (f3:0≤ -d-i∨0≤ -1+d+i)
 (m3:0≤ -d-e∨0≤ -1+d+e)
 (g5:0≤ -2+yy+g-rC∨0≤ -yy-g+rC)
 (w5:0≤ -uu+rA-rB∨0≤ -2+uu-rA+rB)
 (m6:0≤ -a+z+2*H∨0≤ -2+a-z-2*H)
 (d4:0≤ -2-k+xr-rB∨0≤ k-xr+rB)
 (p2:0≤ a-i∨0≤ -1-a+i)
 (r8:0≤ -z-i∨0≤ -1+z+i)
 (s3:0≤ -xr-uu+rA∨0≤ -2+xr+uu-rA)
 (h8:0≤ -2-R+T+2*g∨0≤ R-T-2*g)
 (s7:0≤ -1-R-g₁∨0≤ R+g₁)
 (h9:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (t9:0≤ d-o∨0≤ -1-d+o)
 (t0:0≤ -2-l-o-R-T∨0≤ l+o+R+T)
 (t1:0≤ -k-2*z+6*rB∨0≤ -4+k+2*z-6*rB)
 (m0:0≤ -d-g∨0≤ -1+d+g)
 (b4:0≤ -d+y∨0≤ -1+d-y)
 (q9:0≤ -k-2*o-2*R+2*rA∨0≤ -4+k+2*o+2*R-2*rA)
 (g9:0≤ -4-k+2*l+2*T+2*rA∨0≤ k-2*l-2*T-2*rA)
 (r0:0≤ -2-d+4*i-P∨0≤ d-4*i+P)
 (m2:0≤ -1-e+rB∨0≤ e-rB)
 (h4:0≤ -1-T-m∨0≤ T+m)
 (w3:0≤ -d+g₁∨0≤ -1+d-g₁)
 (h5:0≤ -1-i-w∨0≤ i+w)
 (r1:0≤ -1-i+rA∨0≤ i-rA)
 (m7:0≤ -2*R-xr+rB∨0≤ -2+2*R+xr-rB)
 (j3:0≤ -m+xr∨0≤ -1+m-xr)
 (b5:0≤ -2-3*yy+g-rC∨0≤ 3*yy-g+rC)
 (s2:0≤ -b-g∨0≤ -1+b+g)
 (e0:0≤ -g₁∨0≤ -1+g₁)
 (s4:0≤ -k+2*o-2*R+2*rA∨0≤ -4+k-2*o+2*R-2*rA)
 (q4:0≤ -g-y∨0≤ -1+g+y)
 (k3:0≤ -R-P∨0≤ -1+R+P)
 (f2:0≤ -o-g₁∨0≤ -1+o+g₁)
 (q8:0≤ -o-i∨0≤ -1+o+i)
 (e3:0≤ -1-s-T∨0≤ s+T)
 (m4:0≤ -1-a+i∨0≤ a-i)
 (w6:0≤ -k-2*i+R-T∨0≤ -2+k+2*i-R+T)
 (j0:0≤ -2-yy+g-2*y-rC∨0≤ yy-g+2*y+rC)
 (h0:0≤ -z-yy∨0≤ -1+z+yy)
 (l1:0≤ 3*yy+g-rC∨0≤ -2-3*yy-g+rC)
 (v2:0≤ -1+i-rB∨0≤ -i+rB)
 (f5:0≤ -R-g₁∨0≤ -1+R+g₁)
 (u0:0≤ -1-zz+2*rC∨0≤ zz-2*rC)
 (g4:0≤ -2+k-2*zz∨0≤ -k+2*zz)
 (r6:0≤ -k+2*o+2*R+2*rA∨0≤ -4+k-2*o-2*R-2*rA)
 (l0:0≤ -2-k+xr-uu+rA∨0≤ k-xr+uu-rA)
 (p6:0≤ -R+T+2*g∨0≤ -2+R-T-2*g)
 (g8:0≤ -1-i+rB∨0≤ i-rB)
 (j2:0≤ -1-g+m∨0≤ g-m)
 (v9:0≤ -2*k-2*T∨0≤ -2+2*k+2*T)
 (r4:0≤ yr-g₁∨0≤ -1-yr+g₁)
 (s8:0≤ -4+k-2*o-2*R-2*rA∨0≤ -k+2*o+2*R+2*rA)
 (p3:0≤ -2-d+R-T-P∨0≤ d-R+T+P)
 (e9:0≤ -d+H∨0≤ -1+d-H)
 (n1:0≤ -1-i+y∨0≤ i-y)
 (q1:0≤ z-g∨0≤ -1-z+g)
 (u9:0≤ 2*d-R+T∨0≤ -2-2*d+R-T)
 (f9:0≤ -xr+2*P-rB∨0≤ -2+xr-2*P+rB)
 (k8:0≤ -2-k+xr+uu+rA∨0≤ k-xr-uu-rA)
 (p9:0≤ -k+2*a+2*rB∨0≤ -4+k-2*a-2*rB)
 (n2:0≤ -k+xr-3*uu-rA∨0≤ -2+k-xr+3*uu+rA)
 (k9:0≤ -k-2*i+xr-rB∨0≤ -2+k+2*i-xr+rB)
 (t4:0≤ -i-uu∨0≤ -1+i+uu)
 (k2:0≤ -1+g-g₁∨0≤ -g+g₁)
 (h3:0≤ -1+k-m∨0≤ -k+m)
 (n6:0≤ -1+s-m∨0≤ -s+m)
 (u2:0≤ -k+2*zz∨0≤ -2+k-2*zz)
 (d2:0≤ -k+6*z+2*rB∨0≤ -4+k-6*z-2*rB)
 (e7:0≤ -2+a-2*o-z∨0≤ -a+2*o+z)
 (u5:0≤ -2-xr+4*g₁-rB∨0≤ xr-4*g₁+rB)
 (j6:0≤ -2-d-2*R-P∨0≤ d+2*R+P)
 (v1:0≤ -k+xr-2*rA-rB∨0≤ -2+k-xr+2*rA+rB)
 (v3:0≤ -1-g₁+2*rB∨0≤ g₁-2*rB)
 (n9:0≤ -xr-uu+2*P-rA∨0≤ -2+xr+uu-2*P+rA)
 (k7:0≤ -xr+4*g₁-rB∨0≤ -2+xr-4*g₁+rB)
 (m5:0≤ -g+2*rA∨0≤ -1+g-2*rA)
 (q5:0≤ -2-k+2*d+2*P∨0≤ k-2*d-2*P)
 (v5:0≤ -k-T∨0≤ -1+k+T)
 (w0:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (g6:0≤ -1-yr-uu∨0≤ yr+uu)
 (j9:0≤ -w-y∨0≤ -1+w+y)
 (p7:0≤ 2*e-g₁∨0≤ -1-2*e+g₁)
 (p8:0≤ -1+k-s∨0≤ -k+s)
 (j4:0≤ -2-k+d-2*R+P∨0≤ k-d+2*R-P)
 (s6:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (h2:0≤ -d+4*y-P∨0≤ -2+d-4*y+P)
 (q2:0≤ -1-2*a-d∨0≤ 2*a+d)
 (u3:0≤ -2-k+d+2*g₁+P∨0≤ k-d-2*g₁-P)
 (v0:0≤ -k+R-T+4*y∨0≤ -2+k-R+T-4*y)
 (p0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (r3:0≤ -a+rB∨0≤ -1+a-rB)
 (w8:0≤ -k+2*d+2*P∨0≤ -2+k-2*d-2*P)
 (r5:0≤ -1+2*o-xr∨0≤ -2*o+xr)
 (q6:0≤ -2+k-3*d-P∨0≤ -k+3*d+P)
 (l4:0≤ -1-g₁+rC∨0≤ g₁-rC)
 (r9:0≤ -k-2*a+2*xr-4*g₁∨0≤ -4+k+2*a-2*xr+4*g₁)
 (l6:0≤ -4-k-2*a+2*xr-4*g₁∨0≤ k+2*a-2*xr+4*g₁)
 (j5:0≤ -4-k-2*z+4*P+2*rB∨0≤ k+2*z-4*P-2*rB)
 (k1:0≤ -k+2*d+R-T∨0≤ -2+k-2*d-R+T)
 (n3:0≤ -2*s+2*R-2*T∨0≤ -2+2*s-2*R+2*T)
 (n4:0≤ -2*k+2*xr∨0≤ -2+2*k-2*xr)
 (t5:0≤ -1-zz+3*g₁∨0≤ zz-3*g₁)
 (t8:0≤ -k+4*i+xr-rB∨0≤ -2+k-4*i-xr+rB)
 (u4:0≤ -4-k-2*z+4*P-2*rB∨0≤ k+2*z-4*P+2*rB)
 (u6:0≤ -l-o+8*g₁∨0≤ -2+l+o-8*g₁)
 (k5:0≤ -1+2*z-g₁∨0≤ -2*z+g₁)
 (m1:0≤ -2-2*k-2*R-2*T-2*g₁∨0≤ 2*k+2*R+2*T+2*g₁)
 (l2:0≤ z-rB∨0≤ -1-z+rB)
 (v8:0≤ -k-2*d-R-T∨0≤ -2+k+2*d+R+T)
 (r2:0≤ k-3*d-P∨0≤ -2-k+3*d+P)
 (q7:0≤ -1+2*y-g₁∨0≤ -2*y+g₁)
 (u7:0≤ H-uu∨0≤ -1-H+uu)
 (u8:0≤ -2-d+xr-3*P+rB∨0≤ d-xr+3*P-rB)
 (d0:0≤ -d-yr∨0≤ -1+d+yr)
 (r7:0≤ -d-2*g₁∨0≤ -1+d+2*g₁)
 (p5:0≤ -d+2*H-P∨0≤ -2+d-2*H+P)
 (l8:0≤ -z-2*w∨0≤ -1+z+2*w)
 (u1:0≤ -1+zz-g₁∨0≤ -zz+g₁)
 (f1:0≤ -1-y+rA∨0≤ y-rA)
 (g3:0≤ -b-y∨0≤ -1+b+y)
 (n8:0≤ -1-w-y∨0≤ w+y)
 (v4:0≤ -k-d-R-T-P∨0≤ -2+k+d+R+T+P)
 (w2:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (w4:0≤ a-2*o-z∨0≤ -2-a+2*o+z)
 (p1:0≤ -d+z∨0≤ -1+d-z)
 (v7:0≤ -k+l+o-2*g₁∨0≤ -2+k-l-o+2*g₁)
 (w7:0≤ -2-k+xr+3*uu-rA∨0≤ k-xr-3*uu+rA)
 (e6:0≤ -2-k+l-o-2*H∨0≤ k-l+o+2*H)
 (t2:0≤ -k-R-T+2*e∨0≤ -2+k+R+T-2*e):False:=by
 rcases v with v|v
 ·rcases f with f|f|f
  ·rcases d7 with d7|d7<;>linarith only[A,D,G,J,K,U,V,a1,a3,a4,a5,a6,a8,c,d7,f,h,t,v,x]
  ·linarith only[A,D,G,J,a1,a2,a3,c,c2,c7,c9,f,h,l3,v,x]
  ·rcases n with n|n
   ·rcases b7 with b7|b7|b7
    ·linarith only[A,B,D,J,M,U,a3,a4,a5,a6,a9,b7,c,f,h,n,t,v,x]
    ·rcases E with E|E
     ·rcases b5 with b5|b5
      {rcases q with q|q;{linarith only[A,B,D,E,J,a8,a9,c,f,h,n,p,q,t]};{rcases I with I|I;{linarith only[A,B,D,E,G,I,J,K,L,U,V,a1,a2,b5,b9,c,f,h,n,q,t,v,x]};{rcases n2 with n2|n2;{rcases k9 with k9|k9;{rcases u with u|u|u<;>linarith only[A,C,E,G,I,J,K,L,M,U,a1,a3,a4,a5,a6,b1,b5,b7,b9,c,c0,c2,c7,d5,d6,e1,f,g1,k9,n,n2,p,q,t,u,v,x]};{rcases r with r|r;{linarith only[K,b5,b9,r]};{rcases j with j|j;{linarith only[A,B,I,J,K,L,U,W,a8,b2,b5,b9,c,f,h,j,n,p,q,r,v,x]};{rcases u with u|u|u<;>linarith only[A,B,C,E,G,I,J,K,M,U,a1,a5,b1,b2,b3,b5,b7,b8,b9,c,c4,d6,f,h,j,k9,n,n2,p,q,t,u,v]}}}};{linarith only[A,D,E,L,U,b3,c,d1,d6,f,h,n2,q,v,x]}}}}
      ·rcases I with I|I
       ·linarith only[A,B,D,E,G,I,J,K,L,V,a1,a3,c,f,h,n,p,t,v,x]
       {rcases S with S|S;{rcases a7 with a7|a7;{rcases a0 with a0|a0<;>linarith only[B,D,E,I,J,L,M,S,W,X,a0,a7,a9,b2,b3,b5,b7,c,f,h,n,p,t,v]};{rcases u with u|u|u<;>linarith only[A,B,D,E,I,J,L,M,S,a2,a3,a4,a5,a6,a7,a9,b2,b7,c,c2,f,h,n,p,t,u,v,x]}};{rcases c3 with c3|c3;{rcases a0 with a0|a0<;>linarith only[a0,b5,b9,c3]};{rcases j with j|j;{rcases a0 with a0|a0;{linarith only[B,C,D,E,J,S,U,W,a0,a3,a9,c,f,h,j,n,p,t]};{rcases q with q|q<;>linarith only[B,D,E,I,J,L,W,X,a0,a9,c,c3,c4,f,h,j,n,p,q]}};{rcases e2 with e2|e2;{rcases q with q|q;{linarith only[A,B,C,D,E,J,M,U,b7,c,f,h,j,n,p,q,t,v]};{rcases u with u|u|u;{linarith only[A,B,C,E,I,J,L,U,c,e2,f,h,j,n,p,q,u,v,x]};{linarith only[A,C,D,E,S,j,u]};{rcases u5 with u5|u5<;>linarith only[B,C,E,U,a2,a3,b2,b3,c,c0,c2,f,h,j,n,p,q,t,u,u5,v,x]}}};{rcases p3 with p3|p3;{rcases g9 with g9|g9;{rcases u with u|u|u;{linarith only[A,B,C,E,U,a3,c,d1,f,g9,h,j,n,t,u,v,x]};{linarith only[A,B,D,E,U,a3,c,d1,e2,f,g9,h,j,n,p3,t,u,v]};{rcases q with q|q;{linarith only[D,J,a8,c,d1,d6,e2,f,g9,h,q,u]};{rcases v1 with v1|v1<;>linarith only[B,C,E,I,L,M,U,a3,a4,a5,a6,b2,b3,b7,c,c0,d1,d6,f,h,j,n,p,q,u,v,v1,x]}}};{rcases q with q|q<;>linarith only[A,C,D,E,I,J,L,M,U,b7,c,c4,d6,e2,f,g9,h,j,p,p3,q,v]}};{linarith only[A,B,D,E,I,L,a3,c,e2,f,h,j,n,p,p3,t,v,x]}}}}}}
     ·rcases b5 with b5|b5
      ·rcases r with r|r
       ·linarith only[K,b5,b9,r]
       ·rcases q with q|q
        ·linarith only[A,B,D,J,M,U,W,a9,b2,b7,c,f,h,n,p,q,r,t,v]
        ·rcases j with j|j
         ·linarith only[A,B,J,K,U,W,a8,b2,b5,b9,c,f,h,j,n,p,q,r,t,v,x]
         ·rcases u with u|u|u
          {rcases v3 with v3|v3;{linarith only[A,B,E,K,W,a2,b5,b9,c,f,h,j,p,q,r,u,v,v3,x]};{rcases I with I|I;{linarith only[A,D,G,I,J,K,L,V,a1,b5,b9,c,c7,f,h,n,p,q,r,t,u,v,v3,x]};{rcases q3 with q3|q3;{rcases k7 with k7|k7<;>linarith only[A,C,E,I,L,U,a3,a4,a5,a6,b3,c,c0,c4,d5,f,h,j,k7,n,p,q,q3,t,u,v,x]};{rcases q5 with q5|q5;{linarith only[A,B,C,E,I,L,U,a3,c,f,h,j,n,p,q,q5,u,x]};{rcases s9 with s9|s9;{linarith only[c4,f6,j,q,s9]};{rcases w0 with w0|w0<;>linarith only[B,C,D,E,I,L,a4,a5,a6,b8,c,f,h,j,n,q,q3,q5,s9,v,w0,x,x0]}}}}}}
          ·linarith only[A,B,E,K,W,b2,b5,b9,c,f,h,j,n,p,q,r,t,u,v,x]
          ·rcases F with F|F|F
           ·linarith only[B,C,E,F,U,a4,a5,a6,c,f,h,j,n,p,q,t,u,v,x]
           ·linarith only[F,K,b5,b9]
           ·rcases m7 with m7|m7
            ·linarith only[B,C,E,G,K,a1,a2,b2,b3,b5,b9,c,f,h,j,m7,p,q,r,u,v,x]
            ·rcases r0 with r0|r0
             ·linarith only[C,K,U,a3,b2,b5,b9,c,c0,e1,f,j,m7,n,p,q,r,r0,t,u,v]
             ·rcases g6 with g6|g6
              ·linarith only[C,D,M,b1,b7,c4,g6,j,q]
              ·rcases m2 with m2|m2
               ·linarith only[B,C,E,U,a2,a4,a5,a6,c,f,h,j,m2,p,q,u,v,x]
               ·rcases h5 with h5|h5
                ·linarith only[B,E,U,a2,a4,a5,a6,c,f,h,h5,m2,n,p,q,t,u,v,x]
                ·rcases e2 with e2|e2
                 {rcases d4 with d4|d4;{linarith only[C,E,U,a4,a5,a6,b2,c,c0,c7,d4,e1,f,j,n,p,t,u,v]};{rcases c8 with c8|c8;{rcases c6 with c6|c6;{rcases n1 with n1|n1;{linarith only[E,K,L,U,a1,b5,b9,c,e2,f,g6,h,h5,m2,n,n1,p,q,r,t,u,v,x]};{rcases t1 with t1|t1;{linarith only[B,E,F,U,a5,b3,c,d4,f,h,h5,j,m2,n1,p,q,r0,t1,u,x]};{rcases b6 with b6|b6;{linarith only[F,L,U,W,b2,b6,c,f,g1,g6,h,h5,m7,n1,p,q,r,r0,t,u,v,x]};{rcases j4 with j4|j4;{linarith only[C,E,L,b2,b3,c,c6,c8,d4,e2,f,g6,h,h5,j4,p,q,t,t1,u,x]};{rcases f5 with f5|f5<;>linarith only[C,E,F,L,U,a2,b2,b6,c,f,f5,g6,h,h5,j4,n1,p,q,t,u,v,x]}}}}};{linarith only[C,E,L,b2,b3,b8,c,c6,d4,f,g6,h,h5,m2,p,q,t,u,v,x]}};{linarith only[C,E,L,a2,a5,b2,c,c8,d4,e2,f,g6,h,m7,p,q,t,u,v,x]}}}
                 {rcases m4 with m4|m4;{rcases d4 with d4|d4;{linarith only[C,E,U,a4,a5,a6,b2,c,c0,c7,d4,e1,f,j,n,p,t,u,v]};{rcases f5 with f5|f5;{rcases t3 with t3|t3;{linarith only[B,C,M,a2,a5,a6,b2,b3,b7,c,d4,f,f5,h,j,m4,r,t3,u,v,x]};{rcases I with I|I;{linarith only[E,I,K,L,U,V,a3,a4,a5,a6,c,e2,f,h,h5,j,m4,r,t3,u,v,x]};{rcases d8 with d8|d8;{rcases s6 with s6|s6<;>linarith only[B,C,E,I,L,U,a2,b3,c,c0,d4,d8,f,f5,f8,g6,h,h5,j,m4,n,p,q,s6,t,u,v,x]};{linarith only[B,C,E,I,L,M,a2,b2,b3,b7,c,d8,f,f5,g6,h,m4,q,u,v]}}}};{linarith only[C,E,M,U,a2,b7,c,f,f5,h,j,p,q,u,v,x]}}};{linarith only[B,C,E,L,c,c2,f,g6,h,h5,m4,n,p,q,t,u,v,x]}}
      ·rcases b0 with b0|b0|b0
       ·linarith only[A,B,D,J,U,a3,a4,a5,a6,b0,c,h,n,t,v,x]
       ·rcases c3 with c3|c3
        ·rcases a0 with a0|a0<;>linarith only[a0,b5,b9,c3]
        ·rcases I with I|I
         ·linarith only[A,B,C,D,E,G,I,J,L,V,X,a1,a2,a3,b5,c,c3,f,h,n,t,v,x]
         ·rcases m0 with m0|m0
          ·linarith only[B,C,E,I,J,L,M,U,a4,a5,a6,a8,b0,b7,c,c2,c4,c9,f,h,m0,n,v]
          ·rcases q with q|q
           ·linarith only[A,B,J,U,a8,a9,c,f,h,n,p,q,t,v]
           ·rcases r with r|r
            ·rcases j with j|j
             ·linarith only[A,B,D,J,U,W,a2,a9,c,f,h,j,m0,n,p,q,r,t]
             {rcases r4 with r4|r4;{linarith only[A,C,D,E,U,W,a2,c,f,h,j,m0,p,q,r,r4,t,x]};{rcases c8 with c8|c8;{rcases j3 with j3|j3;{rcases p0 with p0|p0;{rcases u9 with u9|u9;{linarith only[A,B,a3,c,c0,c4,c8,f,g0,j,j3,l3,n,p,p0,q,r4,u9,v,x]};{rcases k8 with k8|k8;{rcases u with u|u|u;{linarith only[B,C,L,U,W,c,c0,c7,d1,d5,f,j,k8,n,p0,q,r,t,u,v,x]};{linarith only[C,E,L,U,c0,c2,c4,d1,e1,k8,m0,p,q,r,r4,u,u9]};{rcases q6 with q6|q6;{linarith only[B,C,E,I,L,M,U,a3,a4,a6,b7,c,c0,c2,c8,d1,f,h,j,k8,n,q6,r,v]};{rcases h6 with h6|h6;{rcases v6 with v6|v6;{rcases r1 with r1|r1;{linarith only[C,E,U,a2,a4,a6,c,c0,c8,d1,f,h6,j,k8,l3,p,q6,r1,u,v6,x]};{rcases r5 with r5|r5;{linarith only[C,E,M,U,W,b7,c,c0,d6,f,h6,j,j3,l3,q,r1,r5,u]};{rcases v2 with v2|v2;{linarith only[C,E,I,L,M,U,a4,a6,b2,b7,c,c0,c8,e1,f,j,j3,n,p,u,v,v2]};{rcases d4 with d4|d4<;>linarith only[B,C,E,L,U,a4,a5,a6,c,c0,c7,d4,d6,e1,f,h,h6,j,j3,k8,q,q6,r,r1,r5,u,v2,x]}}}};{linarith only[B,C,E,L,U,W,a4,a6,c,c0,c7,c8,f,j,j3,n,q,r,t,u,v6,x]}};{linarith only[B,E,I,L,U,W,a4,a6,c,c8,d5,e1,f,h6,j,n,p,q,r,u,x]}}}};{linarith only[I,L,U,W,a3,a4,a6,c,c4,c8,d6,f,h,j,j3,k8,p,p0,p4,r,v]}}};{linarith only[A,C,D,E,I,L,U,W,a2,c,c0,c4,d5,f,j,j3,p0,q,r]}};{linarith only[A,B,C,D,E,U,W,b3,c,f,h,j,j3,n,p,q,r,t,x]}};{linarith only[A,B,C,E,M,a5,b7,c,c7,c8,f,h,j,n,p,q,t,v,x]}}}
            ·rcases j with j|j
             ·linarith only[A,B,D,J,M,U,W,b0,b7,c,c9,f,h,j,n,p,q,r,t,v,x]
             ·rcases S with S|S
              ·linarith only[A,D,E,J,S,a2,b0,b2,b7,c,c9,f,h,j,m0,p,q,v]
              ·rcases e0 with e0|e0
               ·linarith only[A,B,C,D,E,I,L,S,W,c,e0,f,h,j,n,p,q,r,x]
               ·rcases c5 with c5|c5
                {rcases m6 with m6|m6;{rcases l6 with l6|l6;{linarith only[A,B,E,I,L,U,a3,c,c0,c7,d5,e1,f,j,l6,n,p,v,x]};{rcases u with u|u|u;{rcases j5 with j5|j5;{linarith only[A,B,C,E,U,a2,a5,b3,c,c5,f,j,j5,l6,m6,p,q,u,x]};{rcases w3 with w3|w3<;>linarith only[A,C,D,E,I,L,U,W,a4,a6,b3,b8,c,f,h,j,j5,l6,n,p,q,t,u,v,w3,x]}};{linarith only[e0,u]};{rcases t4 with t4|t4;{linarith only[B,C,E,I,L,U,a4,a6,c,f,h,j,m6,n,p,q,t4,u,v,x]};{rcases j5 with j5|j5<;>linarith only[B,C,E,L,U,W,a2,a5,b2,b3,b8,c,c5,f,j,j5,l6,m6,n,p,q,t,t4,u,v,x]}}}};{linarith only[A,C,E,a2,a5,b2,c,c5,f,h,j,l3,m6,p,q,v,x]}}
                {rcases j1 with j1|j1;{rcases h0 with h0|h0;{rcases u with u|u|u;{rcases n4 with n4|n4;{rcases j4 with j4|j4;{linarith only[A,C,E,K,a2,a3,c,c0,c7,f,h0,j1,j4,n4,p,u,x]};{rcases t5 with t5|t5;{rcases t8 with t8|t8<;>linarith only[A,B,C,D,I,L,U,V,X,a4,a6,c,c0,c3,c4,d5,f,j1,j4,n,n4,p,t5,t8,u,v]};{linarith only[A,C,E,U,c0,c5,d5,h0,j,j1,j4,m8,n4,t5,u,x]}}};{linarith only[A,B,C,D,E,I,L,U,X,b3,c,c3,c5,f,h,h0,j,j1,n,n4,p,q,x]}};{linarith only[e0,u]};{rcases F with F|F|F;{linarith only[B,C,E,F,I,L,U,X,a2,a4,a6,c,c3,c5,f,h,h0,j,j1,n,p,q,u]};{linarith only[B,C,E,F,M,U,a4,a6,b7,c,c5,c7,f,h,j,j1,n,q,t,u,x]};{rcases s7 with s7|s7;{linarith only[B,C,E,F,I,L,M,X,a3,b2,b5,b7,c,f,h,h0,j1,n,s7,t,u,v,x]};{rcases u4 with u4|u4<;>linarith only[B,C,E,I,L,U,X,a2,a3,a4,a6,b8,c,c3,c4,c5,f,h,h0,j,j1,n,p,q,s7,u,u4,v,x]}}}};{rcases a0 with a0|a0;{linarith only[A,B,C,D,E,I,L,M,U,a0,a3,b7,c,c5,c7,f,h,j,n,x]};{rcases u6 with u6|u6;{rcases j6 with j6|j6;{rcases u with u|u|u<;>linarith only[C,E,M,a0,a2,a3,a4,a6,b7,b8,c,c7,e0,f,h,h0,j,j6,q,u,v,x]};{linarith only[A,B,D,I,L,X,a0,b8,c,c3,f,h,h0,j,j6,n,p,q,u6,v,x]}};{linarith only[A,C,D,E,X,a0,a2,b8,c,c3,c5,f,h,h0,j,p,q,u6,x]}}}};{linarith only[A,B,C,E,M,a5,b7,c,c7,f,h,j,j1,n,p,q,t,v,x]}}
       ·rcases e3 with e3|e3
        ·rcases I with I|I
         ·linarith only[A,B,C,G,I,J,L,U,V,X,a1,a2,a3,b2,b5,c,e3,h,n,p,t,v,x]
         ·rcases q with q|q
          ·linarith only[A,B,J,U,a8,c,e3,h,n,p,q,t,v]
          ·rcases j with j|j
           ·linarith only[A,B,C,I,L,U,a8,b2,c,e3,h,j,n,p,q,v,x]
           ·rcases u with u|u|u
            {rcases a0 with a0|a0;{rcases c8 with c8|c8;{rcases d8 with d8|d8;{rcases b6 with b6|b6;{linarith only[J,b6,d8,g1]};{rcases c5 with c5|c5<;>linarith only[A,B,C,E,I,L,U,a0,a2,a3,a4,a5,a6,b6,c,c0,c2,c4,c5,c8,d5,d8,f,g1,j,l3,n,p,u,x]}};{linarith only[A,B,C,D,E,I,L,U,W,a0,b3,c,d8,f,h,j,n,p,q,x]}};{linarith only[A,B,C,E,I,L,a3,a5,c,c8,f,h,j,n,p,q,u,v,x]}};{rcases r3 with r3|r3;{rcases c8 with c8|c8;{rcases v9 with v9|v9;{rcases c6 with c6|c6;{rcases m1 with m1|m1;{linarith only[A,C,E,c6,c7,c8,m1,p,u]};{rcases f7 with f7|f7;{rcases f5 with f5|f5;{rcases k6 with k6|k6;{rcases k7 with k7|k7<;>linarith only[A,B,C,I,L,U,a4,a6,b3,c,c0,c4,c6,c7,c8,d5,f,f5,f7,h,j,k6,k7,m1,n,t,u,v,v9,x]};{linarith only[A,B,C,D,E,c,c6,c8,f,f5,h,j,k6,m1,n,q,t,x]}};{linarith only[B,D,I,L,U,W,X,a0,b5,c,f,f5,h,j,n,p,q,v,x]}};{rcases k6 with k6|k6<;>linarith only[A,C,D,E,I,L,U,W,X,a0,a4,a6,b5,c,c4,c8,f,f7,h,j,k6,m1,p,q,v,x]}}};{rcases d8 with d8|d8<;>linarith only[A,B,C,E,I,L,b3,b8,c,c0,c6,c7,d5,d8,f,h,j,n,p,q,r3,u,v,x]}};{linarith only[A,B,C,D,E,U,c,c2,f,h,j,n,q,t,v,v9,x]}};{linarith only[B,a5,c8,r3]}};{linarith only[A,C,E,I,L,a3,c,f,g1,h,j,n,p,q,r3,u,v,x]}}}
            ·linarith only[A,C,D,E,J,M,U,a2,b7,c,e3,h,j,q,u,v,x]
            {rcases F with F|F|F;{linarith only[B,C,E,F,I,L,U,a4,a5,a6,c,f,h,j,n,p,q,u,v,x]};{rcases n5 with n5|n5;{rcases g8 with g8|g8;{linarith only[B,C,E,F,I,L,U,W,a2,a4,a6,c,f,g8,h,j,n,n5,p,q,u]};{rcases r2 with r2|r2;{rcases d4 with d4|d4<;>linarith only[C,E,F,I,L,U,W,a4,a6,b2,b3,c,c0,c7,d4,e1,f,g8,h,j,n,n5,p,q,r2,u,x]};{linarith only[B,C,E,M,U,W,b2,b7,c,f,h,j,l3,n,q,r2,t,u,x]}}};{linarith only[C,E,M,a2,a5,b7,c,c7,f,h,j,n5,p,q,u,v,x]}};{rcases c8 with c8|c8;{rcases p2 with p2|p2;{linarith only[C,D,E,a2,a4,a6,c,c8,f,h,j,p,p2,q,u,v,x]};{rcases a0 with a0|a0;{linarith only[F,a0]};{rcases n3 with n3|n3;{rcases w8 with w8|w8;{rcases k3 with k3|k3;{rcases u7 with u7|u7;{rcases u8 with u8|u8<;>linarith only[B,C,E,F,I,M,U,X,a0,b3,b5,b7,c,c0,e1,f,h,j,k3,n,n3,p,q,u,u7,u8,v,w8,x]};{linarith only[B,C,E,L,U,b2,c,f,h,j,n,n3,q,t,u,u7,v,x]}};{linarith only[B,C,E,U,X,a0,b5,c,f,h,j,k3,n,n3,p,p2,q,t,u,x]}};{linarith only[B,C,E,I,L,M,U,a4,a6,b7,c,c8,f,f8,h,j,n,p2,q,v,w8]}};{linarith only[C,E,b2,c7,f,n3,p2,u]}}}};{linarith only[C,E,M,a2,a3,a5,b7,c,c8,f,h,j,p,q,u,v,x]}}}
        {rcases S with S|S;{rcases j with j|j<;>rcases q with q|q<;>linarith only[A,B,D,E,G,J,M,S,W,a1,a8,b0,b2,b7,c,e3,f,h,j,n,p,q,t,v]};{rcases I with I|I;{rcases a0 with a0|a0<;>linarith only[A,B,C,D,E,G,I,J,K,L,S,V,X,a0,a1,a3,b5,c,c2,e3,f,h,n,t,v,x]};{rcases q with q|q;{linarith only[A,B,J,U,a8,b0,c,h,n,p,q,t,v]};{rcases r with r|r<;>rcases j with j|j<;>linarith only[A,B,C,D,E,I,J,L,M,S,U,W,a2,a9,b0,b2,b7,c,e3,f,h,j,n,p,q,r,x]}}}}
    ·linarith only[A,B,G,J,M,U,a3,a4,a5,a6,a9,b7,c,f,h,n,t,v,x]
   ·rcases n0 with n0|n0
    ·rcases d0 with d0|d0
     ·rcases b0 with b0|b0|b0
      ·linarith only[A,D,G,J,K,V,X,a1,a4,a5,a6,a8,b0,c,h,n,t]
      {rcases r with r|r;{rcases j with j|j;{linarith only[A,D,J,K,V,W,X,a3,a8,a9,c,f,h,j,n,p,r,t]};{rcases b7 with b7|b7|b7<;>linarith only[A,C,D,G,J,K,V,X,a3,a4,a5,a6,b0,b7,c,c2,c4,c7,c9,d0,h,j,n,r,t,v,x]}};{rcases k0 with k0|k0;{linarith only[A,D,G,J,K,V,X,a1,a3,a9,c,c2,d0,f,h,k0,n,p,t,v,x]};{rcases I with I|I;{linarith only[A,D,G,I,J,K,L,V,X,a1,a3,a9,b2,c,f,h,n,p,r,t,v,x]};{rcases q with q|q;{linarith only[A,D,G,J,K,U,V,X,a1,a8,a9,c,f,h,n,p,q,t]};{rcases S with S|S;{rcases a7 with a7|a7;{rcases b7 with b7|b7|b7<;>linarith only[D,G,J,K,M,S,V,W,X,a1,a7,a8,a9,b0,b3,b7,c,c9,f,h,n,q,t,x]};{linarith only[A,I,K,L,S,V,X,a7,a9,b2,c,f,h,k0,n,p,q,r,t,v]}};{rcases j with j|j<;>linarith only[A,I,J,K,L,S,U,V,W,X,a3,a8,b2,c,d0,f,h,j,n,p,q,r,t,v,x]}}}}}}
      {rcases h7 with h7|h7;{linarith only[J,a5,g1,h7]};{rcases l9 with l9|l9;{rcases j with j|j<;>linarith only[A,D,J,K,U,V,W,X,a3,a8,b0,c,c4,c7,d0,h,j,l9,n,p,t,v]};{rcases r with r|r;{linarith only[A,K,V,W,X,a3,b0,c,c2,l9,n,p,r,t,x]};{rcases s2 with s2|s2;{linarith only[K,V,W,X,a3,a4,a9,b0,c,c2,f,l9,n,p,s2,t,x]};{rcases q with q|q;{linarith only[A,B,D,G,J,K,V,X,a1,a8,a9,b8,c,f,h,h7,n,p,q,t]};{rcases a7 with a7|a7;{rcases p5 with p5|p5;{rcases g5 with g5|g5<;>linarith only[A,D,G,J,K,V,W,X,a1,a7,a8,b0,b2,b3,c,f,g5,n,p,p5,q,r,t,x]};{linarith only[A,D,G,J,K,V,X,a1,a7,a9,b2,b3,c,f,h,n,p,p5,q,r,t,x]}};{linarith only[A,B,G,J,K,V,X,a1,a3,a6,a7,b2,b8,c,f,h7,l9,n,p,q,r,s2,t,v,x]}}}}}}}
     ·rcases E with E|E<;>linarith only[A,C,D,E,J,K,U,V,W,X,a3,a9,c,d0,f,h,l3,n,n0,p,t,v,x]
    ·rcases E with E|E<;>linarith only[A,C,D,E,G,J,K,U,V,X,a1,a2,a3,a5,b8,c,c2,c7,f,h,n,n0,p,t,v,x]
 ·rcases Q with Q|Q
  {rcases f with f|f|f;{rcases j8 with j8|j8<;>linarith only[A,D,G,J,K,U,V,a1,a2,a4,a5,a6,a8,c,c0,f,h,j8,t]};{linarith only[C,D,G,J,Q,W,a1,a2,a3,c,c9,f,h,v,x,x1]};{rcases N with N|N;{rcases j with j|j;{rcases d7 with d7|d7<;>linarith only[D,G,J,K,M,N,Q,V,W,a1,a8,a9,b1,c,d7,f,h,j,p,t,v,x]};{linarith only[A,D,G,J,M,N,Q,a2,a3,a9,b1,c,f,h,j,p,t,v,x]}};{linarith only[A,D,G,J,K,M,N,Q,V,a1,a2,a3,a9,c,f,h,p,t,v,x]}}}
  ·rcases f with f|f|f
   ·rcases j8 with j8|j8<;>linarith only[A,D,G,J,K,U,V,a1,a2,a3,a4,a5,a6,a8,c,c0,f,h,j8,t,x]
   ·linarith only[A,C,D,G,J,Q,a2,a3,c,c9,f,h,v,x,x1]
   ·rcases b4 with b4|b4
    ·rcases n with n|n
     ·rcases b6 with b6|b6
      ·rcases a7 with a7|a7
       {rcases N with N|N;{rcases r with r|r;{linarith only[B,C,D,J,M,Q,U,W,a7,a8,a9,b3,b4,c,f,h,n,p,r,t,v]};{rcases F with F|F|F;{rcases q with q|q;{linarith only[A,B,D,F,G,J,M,N,Q,W,a1,a2,a8,b1,c,f,h,n,p,q,r,t]};{rcases s1 with s1|s1<;>linarith only[A,B,C,D,F,G,J,W,a2,a7,a8,a9,b3,b6,c,f,h,n,p,q,r,s1,t,v,x]}};{linarith only[B,D,F,J,M,Q,W,a7,a9,b3,b4,c,f,h,n,p,r,t,v,x]};{rcases d3 with d3|d3;{rcases h3 with h3|h3;{linarith only[A,B,C,D,G,J,M,N,Q,W,a1,a7,a8,b1,b3,b6,c,f,h,h3,n,r,t]};{rcases g7 with g7|g7;{rcases u with u|u|u;{linarith only[A,B,C,G,J,N,W,a1,a7,a8,b1,b3,c,f,g7,h,h3,n,p,r,t,u]};{rcases j2 with j2|j2;{linarith only[B,G,W,a1,a7,b2,b3,c,d3,f,g7,h,j2,n,p,r,t,u,x]};{rcases k4 with k4|k4<;>linarith only[A,B,D,F,G,J,M,N,Q,a1,a8,b1,b2,b3,c,f,g7,h,h3,j2,k4,n,p,r,t,u,v]}};{linarith only[B,F,M,N,Q,a7,a8,b1,b3,c,f,g7,h,n,p,r,t,u,v,x]}};{linarith only[B,b6,g7]}}};{linarith only[A,B,M,N,Q,W,a7,a9,b1,b3,b4,c,d3,f,h,n,p,r,t,v,x]}}}};{linarith only[A,D,G,J,K,N,V,W,a1,a2,a8,a9,b3,b6,c,f,h,p,t]}}
       {rcases N with N|N;{rcases r with r|r;{linarith only[B,C,D,J,M,Q,U,a7,a9,b3,b4,b6,c,c2,d9,f,h,n,p,r,t,v]};{rcases d3 with d3|d3;{rcases h3 with h3|h3;{linarith only[A,C,D,G,J,M,N,Q,W,a1,a2,a7,a8,b1,b3,b6,c,f,h,h3,r,t]};{rcases u with u|u|u;{rcases e0 with e0|e0<;>linarith only[A,B,C,G,J,N,W,a1,a7,a8,b1,b3,b6,c,d3,e0,f,h,h3,n,p,r,t,u,v]};{rcases j2 with j2|j2;{linarith only[B,G,W,a1,a7,b2,b3,b6,c,d3,f,h,j2,n,p,r,t,u,x]};{rcases k4 with k4|k4<;>linarith only[A,B,D,G,J,M,N,Q,W,a1,a2,a8,b1,b3,b6,c,f,h3,j2,k4,n,p,r,t,u]}};{linarith only[M,N,Q,a2,a7,a8,b1,b3,b6,c,d9,f,h,p,r,t,u,v,x]}}};{linarith only[A,B,M,N,Q,a7,a9,b1,b3,b4,b6,c,d3,f,h,n,p,r,t,v,x]}}};{linarith only[A,D,G,J,K,N,V,W,a1,a2,a8,a9,b3,b6,c,f,h,p,t]}}
      ·rcases b5 with b5|b5
       ·rcases r with r|r
        ·linarith only[K,b5,b9,r]
        ·rcases N with N|N
         ·rcases d2 with d2|d2
          ·rcases S with S|S
           {rcases u with u|u|u;{linarith only[B,G,K,M,N,Q,S,W,a1,a2,a9,b1,b5,b9,c,f,h,n,p,r,t,u,v]};{rcases m9 with m9|m9;{rcases r8 with r8|r8;{linarith only[B,D,G,K,M,N,Q,S,W,a1,a2,a9,b1,b2,b5,b9,c,c0,d2,f,f6,m9,r8,t,u,x]};{rcases q with q|q;{linarith only[D,G,J,M,Q,W,a1,a2,a9,b2,b8,c,c0,f,f6,m9,p,q,r,r8]};{rcases g7 with g7|g7<;>linarith only[A,B,G,K,M,Q,S,W,a1,a2,a9,b2,b3,b5,b9,c,c0,f,f6,g7,h,m9,n,q,t,u,v,x]}}};{linarith only[G,K,M,N,Q,S,V,W,a1,a9,b1,b2,b5,b9,c,f,h,m9,t,u,x]}};{linarith only[B,G,K,M,N,Q,S,a1,a8,b1,b2,b5,b9,c,f,h,n,p,t,u,v]}}
           ·rcases E with E|E
            ·rcases q with q|q
             ·linarith only[A,B,D,E,J,S,W,a8,c,f,h,n,p,q,r,t]
             ·rcases I with I|I
              ·linarith only[A,B,C,D,G,I,J,K,L,N,S,V,a1,a8,b5,b6,b9,c,f,h,n,r,t,x]
              ·rcases F with F|F|F
               {rcases c6 with c6|c6;{linarith only[A,B,C,F,G,I,K,L,S,a1,a2,a8,b5,b9,c,c4,c6,d2,f,h,n,q,r,x]};{rcases k3 with k3|k3;{linarith only[B,C,E,F,G,K,S,W,b4,b5,b9,c,f,h,k3,n,p,q,r,t,v,x]};{rcases j with j|j;{linarith only[A,B,D,F,G,I,L,W,a1,b8,c,c6,f,h,j,k3,n,p,q,r,x]};{rcases f9 with f9|f9;{rcases k5 with k5|k5<;>linarith only[A,B,C,E,F,G,K,a1,a2,b3,b5,b8,b9,c,c6,c7,d2,f,f9,g0,h,j,k5,n,p,q,r,t,x]};{linarith only[B,C,E,F,G,I,K,L,a2,a4,a6,b4,b5,b8,b9,c,c0,c4,c6,d2,d5,f,f9,j,q,v]}}}}}
               ·linarith only[F,K,b5,b9]
               {rcases l8 with l8|l8;{rcases w5 with w5|w5;{rcases u with u|u|u;{rcases e0 with e0|e0;{linarith only[A,B,C,D,E,I,K,L,S,b4,b5,b9,c,d2,e0,f,h,l8,n,p,r,t,v,x]};{rcases j with j|j;{linarith only[A,B,W,a2,a8,c,e0,f,h,j,n,p,q,r,t,u,x]};{rcases q9 with q9|q9;{linarith only[A,B,C,G,K,a1,a2,b5,b8,b9,c,d1,d2,e0,f,h,j,p,q,q9,u,v,x]};{rcases k5 with k5|k5<;>linarith only[A,B,D,E,F,G,I,L,a2,b8,c,d2,d6,f,g0,h,j,k5,n,p,q,q9,r,u,v,x]}}}};{linarith only[A,B,C,D,E,F,I,K,L,S,b5,b9,c,d2,f,h,l8,n,p,r,t,u,v,x]};{rcases j with j|j;{linarith only[B,E,I,L,a8,c,f,h,j,n,p,q,u,x]};{rcases j0 with j0|j0;{linarith only[B,C,E,F,G,K,M,Q,a2,b8,b9,c,d2,e1,f,g0,h,j,j0,q,u,v,x]};{rcases s5 with s5|s5;{rcases u1 with u1|u1<;>linarith only[E,G,I,J,K,U,V,a1,a2,a8,b1,b5,b8,b9,c,c4,d1,d2,e1,f,h,j,j0,m8,p,q,s5,u,u1,v,w5,x]};{linarith only[E,G,K,a2,a3,b5,c,f,h,j,j0,p,q,s5,u,v,x]}}}}};{linarith only[B,N,b6,p4,w5]}};{rcases j with j|j<;>rcases u with u|u|u<;>linarith only[A,B,C,D,E,F,G,I,L,S,W,a1,a4,a6,a8,b8,c,e1,f,g0,h,j,l8,n,p,q,r,u,v,x]}}
            ·rcases d0 with d0|d0
             ·rcases q with q|q
              ·linarith only[A,B,J,M,N,Q,S,U,W,a8,b1,c,d0,f,h,n,p,q,r,t,x]
              ·rcases F with F|F|F
               {rcases c6 with c6|c6;{linarith only[A,B,C,F,G,K,S,a1,a8,b5,b6,b9,c,c6,d2,f,h,n,p,q,r,t,x]};{rcases I with I|I;{linarith only[A,C,D,G,I,K,L,N,S,V,a1,a2,b5,b6,b8,b9,c,c6,f,h,r,t,v,x]};{rcases j with j|j;{rcases v8 with v8|v8<;>linarith only[A,B,C,D,F,G,K,N,S,W,a1,a2,a8,b1,b5,b6,b8,b9,c,c4,c6,d0,f,h,j,n,p,q,r,t,v8,x]};{rcases h1 with h1|h1;{rcases f9 with f9|f9;{rcases s4 with s4|s4<;>linarith only[A,C,D,F,G,I,K,L,a1,b3,b5,b8,b9,c,c4,d0,d1,d2,d6,f,f9,g0,h,h1,j,n,p,q,r,s4,x]};{linarith only[B,C,F,G,I,K,L,b5,b8,b9,c,c0,c4,c6,d0,d2,d5,f,f9,h1,j,n,q,r,v]}};{linarith only[B,C,E,F,G,I,L,a4,a6,c,c6,d9,f,h,h1,j,n,p,q,r,v,x]}}}}}
               ·linarith only[F,K,b5,b9]
               {rcases h8 with h8|h8;{rcases u with u|u|u<;>linarith only[A,B,G,S,W,a1,a2,a8,b2,c,c4,d0,f,h,h8,n,p,q,r,t,u,v,x]};{rcases I with I|I;{linarith only[I,K,L,V,b5,b9,h8]};{rcases j with j|j;{rcases u with u|u|u<;>linarith only[A,B,C,F,I,K,L,M,Q,S,W,a2,a8,b5,b8,b9,c,d0,d2,f,h,h8,j,n,p,q,r,t,u,v,x]};{rcases l7 with l7|l7;{rcases u with u|u|u;{linarith only[B,C,G,M,Q,a1,a2,a4,a6,b8,c,d2,d5,f,h8,j,l7,q,r,u,v,x]};{linarith only[A,B,E,M,Q,S,W,c,d0,d5,f,j,l7,n,q,r,u,x]};{rcases q7 with q7|q7;{linarith only[E,K,M,Q,a1,a2,b5,b9,c,f,h8,j,l7,p,q,q7,r,u,v,x]};{rcases h6 with h6|h6<;>linarith only[B,F,G,I,L,a4,a6,b2,b8,c,d2,e1,f,f8,g0,h6,j,l7,n,p,q,q7,r,u,v,x]}}};{rcases u with u|u|u;{rcases j0 with j0|j0;{linarith only[B,C,F,I,K,L,b8,b9,c,c4,d0,d2,f,g0,h,h8,j,j0,n,p,q,r,u,v]};{rcases c6 with c6|c6;{linarith only[B,C,K,M,Q,a2,b5,b8,b9,c,c4,c6,d0,d2,f,h,h8,j,j0,p,q,r,u,v]};{rcases u2 with u2|u2<;>linarith only[B,C,D,E,G,I,K,L,V,a1,a2,b5,b8,b9,c,c4,c6,d0,d2,f,h,j,j0,m8,p,q,r,u,u2,v,x]}}};{linarith only[S,c4,d0,j,q,r,u]};{linarith only[E,F,M,Q,a2,c,f,h,j,l7,p,q,r,u,v,x]}}}}}}
             ·linarith only[A,E,M,N,Q,a2,b1,b4,b6,c,d0,f,h,p,r,t,v]
          ·rcases F with F|F|F
           ·rcases a7 with a7|a7
            ·linarith only[A,D,F,G,M,N,Q,W,a1,a2,a5,a7,a8,b1,b3,c,d2,f,h,n,p,r,t]
            ·rcases e8 with e8|e8
             ·linarith only[A,D,F,G,M,N,Q,W,a2,a5,a7,a8,b1,c,d2,e8,f,h,n,p,r,t,v]
             ·rcases f4 with f4|f4
              ·linarith only[A,B,C,F,G,M,Q,U,a7,b1,b4,c,c2,d6,f,f4,h,p,p4,r,t,v]
              ·rcases a0 with a0|a0
               ·linarith only[K,a0,b5,b9]
               ·rcases f1 with f1|f1
                {rcases l2 with l2|l2;{rcases n7 with n7|n7;{linarith only[A,C,F,G,M,Q,a4,a7,b1,b4,b8,c,c2,d1,f,f4,h,l2,n,n7,p,r,t,v]};{rcases n8 with n8|n8;{rcases g4 with g4|g4<;>linarith only[B,C,D,F,G,K,L,M,Q,V,a0,a4,a6,a7,b4,b8,c,d1,e8,f,f1,g4,h,l2,m8,n,n7,n8,p,r,t,v,x]};{rcases j7 with j7|j7<;>linarith only[A,C,F,G,L,N,a4,a6,a7,b3,b4,b6,b8,c,c0,c4,d1,d5,e8,f,f1,h,j7,l2,n,n7,n8,p,r,t,v,w9,x]}}};{rcases w2 with w2|w2<;>linarith only[A,B,C,D,F,G,M,Q,a2,a3,a4,a5,a6,a7,b4,b8,c,d1,e8,f,f1,h,l2,n,p,r,t,v,w2,x]}}
                {rcases g2 with g2|g2;{linarith only[C,F,G,U,a1,f8,g2]};{rcases v4 with v4|v4;{linarith only[C,F,G,K,L,N,a5,a7,b5,b9,c,d2,e8,f,f1,f4,g1,g2,h,n,p,r,t,v,v4]};{rcases j with j|j;{linarith only[A,B,D,F,N,a5,a7,b1,b8,c,d2,e8,f,f1,f4,h,j,n,p,r,t,v,v4]};{rcases h1 with h1|h1;{rcases l0 with l0|l0;{linarith only[C,F,M,Q,b1,c0,c7,d1,d5,j,l0,p]};{rcases p1 with p1|p1;{rcases j9 with j9|j9;{rcases t7 with t7|t7;{rcases w4 with w4|w4;{rcases h9 with h9|h9;{rcases r9 with r9|r9;{linarith only[A,C,F,L,a4,a6,b6,c,c0,c4,d5,e8,f,f4,l0,n,p1,r,r9,w4]};{rcases d3 with d3|d3;{rcases j7 with j7|j7;{linarith only[C,F,N,a7,b3,c,d1,d3,d6,e8,f,f1,f4,g0,h,h1,h9,j7,p,r9,t,v,x]};{rcases g4 with g4|g4<;>linarith only[A,D,F,G,K,L,M,Q,V,a0,a7,b3,b8,c,d1,d3,e8,f,f1,f4,g0,g4,h,h1,h9,j,j7,j9,m8,n,p,r,t,v,x]}};{rcases E with E|E<;>linarith only[A,B,D,E,F,G,L,N,a7,b3,c,d1,d3,e8,f,f1,f4,h,l0,n,p,r,t,v,x]}}};{linarith only[A,C,F,G,a1,g2,h9,t7]}};{linarith only[A,D,F,N,a7,b3,b8,c,f,f1,f4,g0,h,j,l0,n,p,r,t,v,w4,x]}};{linarith only[C,F,G,a1,a5,h1,p1,t7]}};{linarith only[A,D,F,G,N,a1,a7,b3,c,e8,f,f4,g2,h,j9,l0,n,p,r,t,v,x]}};{rcases E with E|E<;>linarith only[A,B,D,E,F,G,L,N,a5,a7,b3,c,e8,f,f1,f4,h,j,l0,n,p,p1,r,t,v,x]}}};{linarith only[B,C,F,G,N,a3,a4,a5,a6,a7,c,e8,f,f1,f4,h,h1,n,p,r,t,v,x]}}}}}
           ·linarith only[F,K,b5,b9]
           ·rcases I with I|I
            ·linarith only[C,D,G,I,K,L,M,N,Q,V,W,a1,a5,a9,b5,b6,b9,c,d2,f,g1,h,n,p,t,v]
            ·rcases j with j|j
             ·rcases u with u|u|u<;>linarith only[A,B,D,F,G,M,N,Q,W,a5,a8,b1,c,d2,f,h,j,n,p,r,t,u,v,x]
             ·rcases q with q|q
              ·linarith only[A,D,G,J,M,Q,W,a1,a5,a8,c,d2,f,h,j,n,q,r,t,x]
              ·rcases S with S|S
               ·linarith only[A,D,G,I,K,L,M,Q,S,a1,a5,a9,b2,b5,b9,c,d2,f,h,j,n,q,v,x]
               ·rcases a0 with a0|a0
                ·linarith only[K,a0,b5,b9]
                ·rcases v5 with v5|v5
                 ·rcases e5 with e5|e5
                  {rcases e7 with e7|e7;{linarith only[C,G,a1,a5,e5,e7]};{rcases d0 with d0|d0;{rcases c6 with c6|c6;{rcases t9 with t9|t9;{rcases f9 with f9|f9<;>linarith only[A,B,D,F,I,L,M,Q,a3,b3,b8,c,c0,c6,d5,e5,e7,f,f9,h,j,n,p,q,r,t9,v,v5,x]};{linarith only[B,C,F,a4,a6,c,c4,c6,d0,e5,e7,f,h,j,n,p,q,r,t9,v,x]}};{rcases f7 with f7|f7;{rcases g9 with g9|g9;{linarith only[C,N,a3,b1,c7,d1,e5,g9,j,t,x]};{rcases g4 with g4|g4<;>linarith only[B,C,D,F,G,I,K,L,V,a0,a1,b8,c,c4,c6,d0,d6,e5,f,f7,g4,g9,h,j,m8,n,p,q,r,v,x]}};{linarith only[A,C,F,G,a4,a6,c,c4,c6,d0,e5,f,f7,h,j,p,q,r,v,x]}}};{rcases E with E|E<;>linarith only[A,E,F,G,I,L,a2,a3,b6,c,d0,e5,f,h,p,q,r,t,v,x]}}}
                  ·rcases E with E|E
                   {rcases u with u|u|u;{linarith only[e5,u]};{linarith only[A,E,S,e5,j,u]};{rcases q8 with q8|q8;{rcases l5 with l5|l5;{linarith only[E,G,M,Q,a2,a4,a5,a6,b8,c,e5,f,h,j,l5,q,u,v,x]};{rcases d4 with d4|d4;{linarith only[G,I,L,M,Q,a1,a4,a5,a6,b2,b6,c,c0,c4,d4,e1,f,h,n,q8,r,u,x]};{rcases j9 with j9|j9;{rcases k2 with k2|k2;{rcases v7 with v7|v7;{rcases u3 with u3|u3<;>linarith only[B,C,G,M,Q,U,a1,b2,c,d1,d6,f,h,j,j9,k2,l5,n,p,q,q8,r,t,u,u3,v,v7,x]};{linarith only[F,G,U,b2,c,d1,d6,f,h,j,l5,p,q,r,u,v,v7,x]}};{linarith only[B,F,M,Q,U,b3,c,d4,e5,f,h,j,k2,l5,n,p,q,t,u,v]}};{linarith only[B,G,M,Q,a1,a5,b3,b8,c,d4,f,h,j,j9,l5,q,r,u,v,x]}}}};{linarith only[B,E,F,G,M,Q,a3,c,e1,e5,f,h,j,n,q,q8,t,u,v,x]}}}
                   {rcases u with u|u|u;{linarith only[e5,u]};{linarith only[A,E,M,Q,S,W,a2,c,e5,f,h,j,q,r,u,x]};{rcases g8 with g8|g8;{rcases h9 with h9|h9<;>linarith only[B,E,F,G,M,Q,a1,a2,a4,a5,a6,c,e5,f,g8,h,h9,j,q,r,u,v,x]};{rcases f3 with f3|f3;{rcases m3 with m3|m3;{rcases f7 with f7|f7;{rcases w7 with w7|w7;{linarith only[N,b6,c0,c7,d6,e1,f7,w7,x]};{rcases t6 with t6|t6;{rcases k2 with k2|k2;{rcases j6 with j6|j6<;>linarith only[F,G,I,L,M,Q,U,a1,c,d1,d6,e5,f,f3,f8,g8,h,j,j6,k2,m3,n,q,r,u,v,x]};{linarith only[F,G,I,L,M,Q,U,a4,a5,a6,c,e5,f,g8,h,j,k2,n,p,q,t6,u,v]}};{linarith only[G,I,M,Q,a1,b3,c,c4,d1,f,f3,g8,h,j,m3,n,p,q,r,t6,u,w7,x]}}};{linarith only[G,U,a1,a4,a5,a6,c,f,f3,f7,h,j,m3,p,q,r,u,v,x]}};{linarith only[E,F,M,Q,b2,c,f,f3,g8,h,j,m3,n,q,r,t,u,v,x]}};{linarith only[C,E,F,M,Q,a2,c,e1,f,f3,h,j,q,r,u,v,x]}}}}
                 ·linarith only[A,D,F,G,N,a2,a3,a5,b1,b2,b8,c,f,h,j,q,r,t,v,v5]
         ·linarith only[D,G,J,K,M,N,Q,V,W,a1,a2,a8,a9,b5,b6,b9,c,f,h,p,r,t,x]
       ·rcases c3 with c3|c3
        ·rcases a0 with a0|a0<;>linarith only[a0,b5,b9,c3]
        ·rcases c1 with c1|c1
         ·rcases f0 with f0|f0
          {rcases a7 with a7|a7;{rcases a0 with a0|a0<;>linarith only[B,D,J,U,W,X,a0,a4,a5,a6,a7,a8,a9,b3,c,c3,f,f0,f8,h,n,p,t,x0]};{linarith only[a7,f0,x0]}}
          ·rcases S with S|S
           {rcases d3 with d3|d3;{rcases N with N|N;{rcases k1 with k1|k1;{rcases f3 with f3|f3;{rcases n6 with n6|n6;{linarith only[C,M,Q,a8,a9,c1,f,f3,n6]};{rcases e3 with e3|e3;{linarith only[B,D,G,J,M,N,Q,S,a1,a4,a5,a6,b1,b2,c,e3,f0,f3,f6,h,n,p,t,v]};{rcases F with F|F|F;{linarith only[B,D,F,G,J,N,S,W,a1,b1,c,f0,f3,f6,h,k1,n,n6,p,t,x]};{linarith only[B,D,F,J,S,b2,c,c2,d9,f0,f3,f6,h,k1,n,n6,p,t,v,x]};{rcases b0 with b0|b0|b0;{linarith only[A,B,D,F,J,N,U,a3,a8,b0,b1,c,e3,h,k1,n,t,v]};{linarith only[A,B,G,J,N,Q,S,W,a1,a8,b0,b1,c,c9,e3,f0,f3,f6,h,k1,n,t,x]};{rcases a0 with a0|a0;{linarith only[F,a0]};{rcases j with j|j<;>linarith only[B,D,F,J,M,N,Q,S,W,X,a0,b0,b1,b2,c,c1,c3,e3,f3,h,j,k1,n,n6,t,v]}}}}}};{linarith only[B,G,J,M,N,Q,S,a9,b1,b2,c,c1,d3,f,f0,f3,f6,h,n,p,t,v]}};{linarith only[B,D,G,M,N,Q,S,a2,a3,a9,b1,b2,b4,c,c1,d3,f,h,k1,n,t,v]}};{linarith only[A,B,D,G,J,K,M,N,Q,S,V,X,a1,a2,a9,b5,c,c1,f,h,n,p,t,v]}};{rcases N with N|N<;>linarith only[A,B,D,G,J,K,M,N,Q,S,V,a2,a3,a9,b1,b4,c,c1,d3,f,f0,f6,h,n,p,t,v,x]}}
           ·rcases N with N|N
            ·rcases I with I|I
             ·linarith only[A,C,D,G,I,J,K,L,N,S,V,X,a2,a9,b5,b6,c,c1,f,h,t,v,x]
             ·rcases e6 with e6|e6
              {rcases a0 with a0|a0;{rcases F with F|F|F<;>linarith only[B,C,F,I,J,L,U,a0,a3,a9,b4,c,c1,c2,e6,f,f0,f6,h,n,t,v,x]};{rcases F with F|F|F;{linarith only[A,B,C,F,G,N,a3,a4,a5,a6,b1,b4,c,c1,e6,f0,f6,h,n,p,t,v,x]};{linarith only[B,F,I,J,L,U,a3,a9,b4,c,c1,c2,e6,f,f0,f6,h,n,t,v]};{rcases a7 with a7|a7;{linarith only[J,X,a0,a7,b3,c3,e6,h,t]};{rcases q with q|q;{linarith only[A,B,I,J,L,U,X,a0,a2,a8,a9,c,c1,c3,c4,e6,f,h,n,q]};{rcases r with r|r;{linarith only[F,r]};{rcases u with u|u|u;{linarith only[A,C,F,a7,c1,e6,h,q,t,u,v,x]};{rcases E with E|E<;>linarith only[A,B,C,E,F,I,J,L,M,Q,S,X,a0,a7,b4,c,c1,c3,e6,f,h,n,q,r,t,u,v,x]};{linarith only[B,C,F,N,U,X,a0,a7,b1,b2,c,c1,c3,f,h,n,p,q,t,u,v]}}}}}}}
              ·rcases b0 with b0|b0|b0
               ·linarith only[A,B,D,J,N,U,W,a2,a4,a5,a6,a8,b0,b1,c,e6,n,p,t]
               {rcases h4 with h4|h4;{rcases a0 with a0|a0<;>linarith only[B,C,I,J,L,M,Q,U,X,a0,a9,b0,b4,c,c3,c9,e1,e6,f,f0,f6,f8,h4,n,p,t,v]};{rcases r with r|r;{rcases e2 with e2|e2;{rcases j with j|j<;>linarith only[B,C,D,J,M,N,Q,U,W,a4,a5,a6,a9,b0,b1,b4,c,c1,c9,e2,f,h,h4,j,n,p,r,t,v,x]};{linarith only[A,B,C,D,I,L,Q,a3,a9,b0,b4,c,c1,c2,c9,e2,f,h,n,r,v,x]}};{rcases t2 with t2|t2;{rcases f2 with f2|f2;{linarith only[A,S,a8,c1,f2,r]};{rcases F with F|F|F;{rcases a7 with a7|a7;{linarith only[B,D,F,N,W,a7,b1,b3,b6,c,f,f2,h,h4,n,p,r,t]};{rcases p7 with p7|p7;{linarith only[A,B,D,F,N,S,a7,b1,b4,c,c1,f,h,h4,n,p,p7,r,t,v]};{rcases a0 with a0|a0<;>linarith only[B,C,D,I,J,L,U,X,a0,a3,a7,b4,c,c1,c3,d5,e6,f,f2,h4,n,p,p7,t,t2,v]}}};{linarith only[B,C,F,I,J,L,S,U,a4,a5,a6,b4,c,c1,c2,c4,f,h,h4,n,r,v]};{rcases u with u|u|u;{rcases j with j|j<;>linarith only[A,B,D,F,N,S,W,b1,c,c1,f,f2,h,h4,j,n,p,r,t,u,v]};{rcases j with j|j<;>linarith only[A,B,F,N,Q,S,W,a2,b0,b1,c,c1,c9,f,h,j,n,p,r,t,u,v,x]};{linarith only[B,F,M,N,Q,a8,b1,c,c1,f,f0,f6,h,n,p,r,t,u,v,x]}}}};{linarith only[A,B,C,D,G,N,U,a8,b1,b4,c,f,f0,f6,h,h4,n,p,r,t,t2,v]}}}}
               {rcases F with F|F|F;{rcases r with r|r;{rcases w6 with w6|w6;{rcases j with j|j<;>linarith only[A,B,C,D,F,J,M,N,Q,S,U,W,b0,b1,b4,c,h,j,n,p,r,t,v,w6]};{linarith only[A,B,D,F,I,L,a1,a2,a3,b0,b4,c,d5,e6,n,p,r,v,w6]}};{rcases q with q|q;{linarith only[A,B,C,F,N,S,U,W,a8,b1,b6,c,f,h,n,p,q,r,t]};{rcases f2 with f2|f2;{linarith only[A,S,a8,c1,f2,r]};{rcases j with j|j;{linarith only[B,F,I,L,W,a2,c,f,f2,h,j,n,p,q,r,x]};{rcases p8 with p8|p8;{rcases a0 with a0|a0<;>linarith only[A,B,C,D,S,U,X,a0,a3,a4,a5,a6,b4,c,c1,c2,c3,e6,f,f2,h,j,n,p,p8,q,t,v]};{linarith only[A,B,C,F,S,b4,b6,c,c1,f,h,j,n,p,p8,q,r,v,x]}}}}}};{linarith only[B,C,F,I,J,L,S,U,a4,a5,a6,b0,b4,c,c1,c2,c4,e6,h,n,v]};{rcases r with r|r;{linarith only[F,r]};{rcases a0 with a0|a0;{linarith only[F,a0]};{rcases p6 with p6|p6;{linarith only[A,C,D,F,J,N,S,X,a0,a2,b1,b6,c,c1,c3,f,h,p6,r,t,v,x]};{rcases j with j|j<;>linarith only[A,B,F,J,M,N,Q,U,W,b1,c,c1,f,h,j,n,p,p6,r,t,v,x]}}}}}
            ·linarith only[A,B,C,D,G,K,N,S,V,a8,a9,b6,c,c1,c2,f,h,n,p,t,v,x]
         ·rcases E with E|E
          {rcases I with I|I;{linarith only[B,D,E,G,I,J,L,V,X,a1,a2,a3,a4,a5,a6,b5,c,c1,c3,f,h,n,p,t,x]};{rcases r with r|r;{linarith only[B,C,E,G,J,M,Q,a1,a3,a4,a5,a6,a9,c,c1,c2,f,f8,h,n,p,r,t]};{rcases a0 with a0|a0;{linarith only[B,E,G,I,J,L,a0,a1,a3,a4,a5,a6,a9,c,c1,c2,f,f8,h,n,p,x]};{rcases j with j|j;{linarith only[B,C,D,E,G,J,M,Q,X,a0,a1,a3,a4,a5,a6,c,c1,c3,f,h,j,n,p,r,t]};{rcases e0 with e0|e0;{linarith only[B,D,E,G,J,a1,a3,c,c1,e0,f,h,j,n,p,t]};{rcases n9 with n9|n9;{linarith only[A,B,E,J,U,X,a0,a3,b1,b3,c,c1,c3,d6,e0,f,h,j,n,n9,p,t,x]};{rcases u with u|u|u;{linarith only[C,G,I,L,X,a0,a2,a4,a5,a6,b6,b8,c,c0,c1,c2,c3,c4,c7,d1,d5,f,n9,r,u,v]};{linarith only[e0,u]};{rcases F with F|F|F<;>linarith only[B,C,E,F,G,I,J,L,M,Q,X,a0,a2,a3,a4,a5,a6,b4,c,c0,c1,c2,c3,c7,d1,e0,e1,f,h,j,n,n9,p,u,v]}}}}}}}}
          {rcases r with r|r;{linarith only[B,C,E,J,M,Q,U,a3,a4,a5,a6,a9,c,c1,c2,f,f8,h,n,p,r,t]};{rcases I with I|I;{linarith only[C,D,E,G,I,J,L,V,X,a1,a2,a3,a4,a5,a6,b5,b6,c,c1,c3,c4,f,h,r,x]};{rcases e4 with e4|e4;{linarith only[B,C,E,I,J,L,U,a3,a4,a5,a6,c,c1,c2,c7,e4,f,h,n,p,r,x]};{rcases N with N|N;{rcases a0 with a0|a0;{linarith only[a0,e4]};{rcases e9 with e9|e9;{rcases g2 with g2|g2;{linarith only[B,G,I,J,L,M,Q,X,a0,a1,a2,a3,a4,a5,a6,b2,c,c2,c3,f,f8,g2,h,n,r,v]};{rcases l4 with l4|l4;{linarith only[B,D,E,G,J,M,N,Q,X,a1,b1,b2,c,c1,e4,e9,f,g2,l4,n,p,r,t]};{rcases p9 with p9|p9;{rcases j with j|j;{linarith only[B,C,D,J,M,N,Q,U,a0,a2,b1,c,c1,c3,e9,f,g2,j,l4,n,p,r,t]};{rcases u with u|u|u;{rcases u0 with u0|u0<;>linarith only[A,B,C,E,G,I,K,L,N,V,X,a0,a1,a2,a3,a4,a5,a6,b1,b6,c,c1,c3,c4,c7,d5,e4,e9,f,g2,j,l4,m8,n,p,p9,t,u,u0]};{linarith only[a0,c3,e4,l4,u]};{linarith only[B,C,E,M,N,Q,X,a0,b1,c,c1,c3,d9,e9,f,g2,j,l4,n,p,p9,t,u,v]}}};{linarith only[E,I,L,U,X,a0,a3,a4,a5,a6,b4,c,c1,c2,c3,c7,e9,f,g1,n,p,p9,r,v,x]}}}};{linarith only[B,C,E,U,X,a0,a3,c,c1,c2,c3,e9,f,h,n,p,r,t,x]}}};{linarith only[D,E,G,I,J,K,L,M,N,Q,V,a1,a2,a4,a5,a6,b6,c,c1,e4,f,h,p,r,t]}}}}}
     ·rcases b0 with b0|b0|b0
      ·linarith only[D,G,J,K,U,V,W,X,a1,a3,a4,a5,a6,b0,c,h,n,t,x]
      ·rcases S with S|S
       {rcases q1 with q1|q1;{rcases N with N|N;{rcases k0 with k0|k0;{linarith only[A,C,D,G,J,K,Q,V,X,a1,a3,a9,b0,c,c7,c9,f,h,k0,n,t,v,x]};{rcases j with j|j<;>linarith only[A,C,D,G,J,K,M,N,Q,S,V,W,X,a8,b0,b1,b2,c,c9,g0,h,j,k0,n,p,q1,t,v]}};{linarith only[A,C,D,G,J,K,N,Q,S,V,a1,a2,b0,c,c7,c9,h,t,v,x]}};{rcases q with q|q;{linarith only[D,G,J,K,Q,S,V,W,X,a1,a8,b0,c,c9,h,n,q,t,x]};{rcases j with j|j;{linarith only[D,G,J,K,Q,S,V,W,X,a1,a8,b0,c,c9,h,j,n,q,t,x]};{rcases c5 with c5|c5<;>linarith only[A,D,G,J,K,Q,S,V,X,a1,a5,b0,b2,c,c5,c9,f8,h,j,n,q,q1,t,v,x]}}}}
       ·rcases b6 with b6|b6
        {rcases h7 with h7|h7;{linarith only[J,a5,g1,h7]};{rcases r with r|r;{rcases j with j|j<;>linarith only[B,C,D,J,K,Q,S,V,W,X,a3,a4,a6,a9,b0,b3,b4,b6,c,c9,f,h,h7,j,n,p,r,t,v,x]};{rcases a7 with a7|a7<;>rcases q with q|q<;>linarith only[A,D,J,K,S,V,W,X,a7,a8,b3,b6,c,f,h,n,p,q,r,t,x]}}}
        ·rcases h2 with h2|h2
         ·rcases v0 with v0|v0
          ·rcases e7 with e7|e7
           {rcases r with r|r;{linarith only[C,S,a5,c2,e7,r]};{rcases N with N|N;{rcases j with j|j;{linarith only[A,C,G,K,M,N,Q,S,V,W,X,a1,a5,a8,b1,c,e7,f,h,j,n,p,r,t]};{rcases u with u|u|u<;>linarith only[A,C,G,J,K,M,N,Q,S,V,X,a1,a3,a4,a5,a6,b1,c,e7,f,h,h2,j,n,p,r,t,u,v,x]}};{linarith only[A,C,G,J,K,M,N,Q,S,V,X,a1,a5,b6,c,c2,e7,f,h,n,p,r,t,v]}}}
           ·rcases g3 with g3|g3
            {rcases e4 with e4|e4;{linarith only[C,J,K,Q,S,V,W,X,a4,a5,a6,a9,b0,b4,c,c2,c9,e4,f,g3,h,n,p,t,x]};{rcases N with N|N;{rcases F with F|F|F;{rcases q with q|q;{linarith only[A,D,G,J,K,U,V,X,a4,a8,a9,c,f,g3,h,n,p,q,t]};{rcases q2 with q2|q2;{linarith only[C,F,G,U,a4,f8,g3,q2]};{rcases I with I|I;{linarith only[A,C,D,G,I,J,K,L,N,S,V,X,a4,a8,a9,b6,c,f,g3,h,n,t,v0,x]};{rcases s3 with s3|s3;{rcases r with r|r;{linarith only[e4,r]};{rcases j with j|j;{linarith only[A,D,F,G,J,K,S,V,W,X,a4,a8,c,f,g3,h,j,n,p,q,r,t]};{rcases e3 with e3|e3<;>linarith only[A,C,F,G,I,K,S,V,X,a4,b3,b4,b8,c,d1,e3,e7,f,g3,h,j,n,p,q,q2,r,s3,t,v,x]}}};{linarith only[C,F,G,K,L,N,Q,V,X,a4,a9,b0,b6,c,c0,c9,d5,f,f8,g3,h2,n,p4,q,q2,s3,v]}}}}};{linarith only[F,e4]};{linarith only[F,a4,g3]}};{linarith only[A,C,D,G,J,K,N,Q,V,W,X,a4,a8,b0,b6,c,c9,e4,g3,h,n,t,x]}}}
            {rcases r with r|r;{rcases j with j|j<;>linarith only[A,C,D,J,K,Q,S,V,W,X,a3,a4,a5,a6,a9,b0,c,c2,c9,f,g3,h,j,n,p,r,t,v,w9]};{rcases a7 with a7|a7;{rcases q with q|q<;>linarith only[A,D,J,K,S,V,W,X,a7,b3,b8,c,e7,f,h,n,p,q,r,t,x]};{rcases e4 with e4|e4;{linarith only[A,J,K,S,V,X,a3,a7,c,c2,e4,f,g3,h,n,p,r,t,v,w9,x]};{rcases q with q|q;{linarith only[A,D,J,K,S,V,W,X,b8,c,e7,f,h,n,p,q,r,t]};{rcases F with F|F|F<;>linarith only[A,C,F,G,K,M,Q,S,V,X,a4,a6,a7,b8,c,e4,e7,f,g0,g3,h,n,p,q,r,t,v,w9,x]}}}}}
          ·linarith only[A,C,D,G,K,Q,V,X,a4,a5,a6,a8,a9,b0,c,c9,f,h,h2,n,t,v,v0]
         {rcases r with r|r;{linarith only[C,D,J,K,Q,S,V,X,a3,a4,a5,a6,b0,b4,c,c2,c9,h,h2,n,r,t,x]};{rcases F with F|F|F;{linarith only[A,C,F,G,K,M,Q,V,X,a1,a3,a4,a5,a6,b4,c,f,h,h2,n,p,r,t]};{linarith only[F,K,S,V,X,a3,b4,c,c2,d9,f,f8,h,h2,n,p,r,t,x]};{rcases q with q|q;{linarith only[A,D,F,J,K,S,V,X,b4,c,f,h,h2,n,p,q,r,t]};{rcases j with j|j<;>linarith only[A,F,G,K,S,V,X,b2,b4,c,f,h,h2,j,n,p,q,r,t,v,x]}}}}
      ·rcases c5 with c5|c5
       ·rcases q4 with q4|q4
        ·linarith only[C,D,G,J,K,M,Q,V,W,X,a4,a5,a6,b0,b4,c,c2,d9,h,n,p,q4,t]
        ·rcases N with N|N
         ·rcases q with q|q
          ·linarith only[A,D,J,K,V,X,a8,b0,c,c5,h,n,p,q,t]
          ·rcases m5 with m5|m5
           {rcases I with I|I;{linarith only[A,D,G,I,J,K,L,V,X,a8,b0,c,c5,h,n,p,q,t,v,x]};{rcases j with j|j;{rcases r with r|r;{linarith only[A,C,D,J,K,M,Q,V,W,X,b0,c,h,j,n,p,q,r,t]};{rcases u with u|u|u;{linarith only[A,D,G,I,J,K,L,V,W,X,a1,b0,c,f,h,j,n,p,q,r,u,x]};{rcases r7 with r7|r7;{rcases g5 with g5|g5<;>linarith only[A,D,G,I,J,K,L,V,W,X,a1,a8,a9,b2,c,c4,f,g5,h,j,n,p,q,r,r7,t,u,x]};{linarith only[A,K,V,W,X,c,f,h,j,n,p,q,r7,t,u,x]}};{linarith only[I,K,L,V,X,a8,c,c5,f,h,j,n,p,q,u,x]}}};{rcases e9 with e9|e9;{rcases r with r|r;{linarith only[A,D,I,J,K,L,M,Q,V,X,a3,b0,c,c5,d5,e9,j,n,q,q4,r,v]};{rcases s0 with s0|s0;{rcases r6 with r6|r6;{rcases t0 with t0|t0;{linarith only[A,G,I,K,L,M,Q,V,W,X,a1,a8,a9,c,c4,e9,f,j,n,p,r,t0,x]};{rcases f2 with f2|f2<;>linarith only[A,D,I,J,K,L,V,X,a8,b0,b2,b4,c,c5,d1,d9,e9,f,f2,h,j,n,p,q,r,r6,t,t0,v,x]}};{linarith only[A,G,K,M,Q,V,X,a3,c,c5,d6,e9,f,j,m5,n,q4,r,r6,s0,t,v]}};{linarith only[A,I,K,L,V,X,a9,b4,c,c5,e9,f,j,n,p,q,s0,v,x]}}};{linarith only[A,C,D,K,M,Q,V,X,b0,b4,c,c5,e9,h,j,n,q,t,v,x]}}}}
           {rcases r with r|r;{linarith only[m5,p4,r]};{rcases e2 with e2|e2;{rcases I with I|I;{linarith only[A,D,G,I,J,K,L,V,W,a1,b2,c,d6,e2,f,h,m5,p,q,r,v,x]};{rcases j with j|j;{rcases q0 with q0|q0;{rcases S with S|S;{rcases u with u|u|u;{linarith only[D,G,I,J,K,L,S,V,W,X,a1,b0,c,h,j,n,p,q,q0,t,u]};{rcases g5 with g5|g5<;>linarith only[A,D,G,I,J,K,L,M,Q,S,V,W,X,a1,a8,a9,b2,c,f,g5,h,j,n,p,q,q0,r,u,x]};{linarith only[K,V,X,a8,c,c5,f,h,j,n,p,q,t,u,x]}};{linarith only[A,K,S,V,W,X,a8,c,f,h,j,n,p,q,r,t,x]}};{linarith only[A,D,K,V,X,a9,c,c5,f,h,j,n,p,q,q0,t,x]}};{rcases w1 with w1|w1;{rcases d3 with d3|d3;{rcases s8 with s8|s8<;>linarith only[A,G,J,K,M,Q,U,V,W,X,b2,b4,c,c5,d3,d6,f,h,j,m5,n,p,p4,q,r,s8,t,v,w1,x]};{linarith only[A,K,V,X,a9,b4,c,c5,d3,f,h,j,n,p,q,t,v,x]}};{linarith only[A,G,K,V,W,X,a1,a8,b2,c,f,h,j,m5,n,p,q,r,t,v,w1,x]}}}};{linarith only[D,G,K,N,V,X,a1,a3,a9,b0,b1,b2,b4,c,c2,c5,e2,f,h,n,r,t,v]}}}
         ·linarith only[A,C,D,G,J,K,M,N,Q,V,a2,a8,b0,c,c5,h,p,t,v]
       {rcases r with r|r;{linarith only[A,K,V,X,a3,b0,c,c2,c5,h,n,p,r,t,x]};{rcases l1 with l1|l1;{rcases a0 with a0|a0;{linarith only[C,D,M,Q,V,X,a0,a3,a9,b0,c,c2,c5,f,h,l1,n,t,x]};{rcases q with q|q;{linarith only[A,D,G,J,K,M,Q,V,X,a1,a9,b2,c,c5,f,h,n,p,q,r,t]};{rcases j with j|j;{linarith only[A,D,G,J,V,X,a1,b0,b2,c,c5,f,h,j,l1,n,p,q,r,t,x]};{rcases u with u|u|u<;>linarith only[A,G,J,K,M,Q,V,X,a0,a1,a3,a4,a5,a6,b2,c,c5,f,h,j,l1,n,p,q,r,t,u,v,x]}}}};{linarith only[K,V,X,a3,a9,b0,c,c2,c5,f,h,l1,n,p,t,x]}}}
    {rcases S with S|S;{rcases d8 with d8|d8;{rcases F with F|F|F;{linarith only[A,C,F,G,S,a2,a3,a9,b4,c,c0,d5,d8,d9,f,g1,p,v,x]};{rcases a7 with a7|a7<;>linarith only[A,C,D,F,J,M,Q,S,a2,a3,a7,a9,b4,c,c0,c7,d8,d9,f,g1,h,p,t,v,x]};{rcases q with q|q<;>linarith only[A,D,F,G,J,M,Q,S,W,a2,a9,b2,b4,c,c0,d5,d8,e1,f,g1,h,q,v,x]}};{rcases N with N|N;{rcases a7 with a7|a7;{rcases d7 with d7|d7<;>linarith only[A,K,M,N,Q,S,V,W,a2,a7,a9,b1,b3,b4,c,d7,d9,f,h,p,t,x]};{linarith only[A,B,D,G,M,N,Q,S,a2,a7,a9,b1,b3,b4,c,d8,d9,f,h,p,t,v,x]}};{linarith only[A,B,C,D,G,J,K,M,N,Q,V,a2,a9,b3,b4,c,d8,d9,f,h,t,v,x]}}};{rcases N with N|N;{rcases I with I|I;{linarith only[A,C,D,G,I,K,N,S,V,a2,a9,b4,c,c7,d9,f,h,p,t,v,x]};{rcases d7 with d7|d7;{rcases E with E|E;{rcases j with j|j<;>linarith only[A,C,D,E,G,M,N,Q,W,a3,a9,b1,b4,c,d7,d9,f,h,j,p,t,v]};{rcases q with q|q;{linarith only[A,C,M,N,Q,U,W,a2,a9,b1,b4,c,d7,d9,f,h,p,q,t,x]};{rcases j with j|j<;>rcases r with r|r<;>linarith only[A,C,D,E,I,J,L,M,Q,S,U,W,a2,a9,b2,b4,c,d7,d9,f,h,j,p,q,r,t,v,x]}}};{rcases j with j|j;{linarith only[A,C,D,K,M,N,Q,V,W,a9,b1,b4,c,d7,d9,f,h,j,p,t]};{rcases E with E|E<;>linarith only[A,C,D,E,G,K,M,N,Q,S,V,W,a3,b1,b4,c,d7,d9,f,h,j,p,t,v,x]}}}};{linarith only[A,C,D,G,K,N,S,V,a2,a9,b4,c,c7,d9,f,h,p,t,v,x]}}}
