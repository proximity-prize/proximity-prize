import ProximityPrize.SubmissionBinaryLower.CpTree60iPart5
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
section
set_option maxRecDepth 11000
set_option maxHeartbeats 11000000 in
theorem tree_i {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (F0:0<= i-b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:0<= 2*o+4*g-m)
 (C:0<= k+2*i-m)
 (d1:0<= k+2*i)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:0<= -a-2*d+3*o+i)
 (E:0<= g)
 (e2:0<= s)
 (t:0<= yy)
 (d9:0<= yy)
 (b2:0<= -g\/0<= -yy)
 (q:0<= -l+2*s-o)
 (c5:0<= -s\/0<= l-2*s+o)
 (q6:0<= 1+2*o+i)
 (f9:0<= 1+2*d+i)
 (h1:0<= -d+o-z+i)
 (L:0<= k+3*i+T)
 (e7:0<= 1+4*R-e+π₀)
 (U:0<= 1+4*T+π₀)
 (k6:0<= a+3*i-π₀\/0<= 4*i-e+4*m-π₀\/0<= 2*a+2*d-3*o+2*i+2*m-π₀)
 (K:0<= a+3*i+2*m-π₀\/0<= 4*i-e+4*m-π₀)
 (a1:0<= -l+2*i\/0<= -l-o+2*i-2*g+2*m)
 (e5:0<= -2*l+4*i+3*m)
 (j0:0<= 2*a+2*i+4*R-m\/0<= a-o+i+2*R-2*g+m)
 (f6:0<= 2*a+2*i+4*R+m)
 (A:0<= 2*o+4*g-3*m\/0<= a-o+i+2*R-2*g+m/\0<= -a+o-i-2*R+2*g-m)
 (f:0<= -e\/0<= -g/\0<= 2*d-o\/0<= -1+g/\0<= -1-2*d+o)
 (a4:0<= a-i+e-m\/0<= -2-a+i-e+m)
 (Xh:0<= -s\/0<= -s-yy-R\/0<= -s-T-g)
 (c9:0<= -s\/0<= -4*s-4*yy+π₀\/0<= -4*s+2*d-o-4*T)
 (W:0<= a+d-o+R+g\/0<= 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (j7:0<= -g\/0<= a+2*d-i+4*g+e-m)
 (D:0<= k-2*a-4*R+4*H\/0<= k+l-o+4*H-2*g)
 (c0:0<= -k+2*a+4*R-4*H+2*xr)
 (M:0<= k-2*a-4*R+4*H-2*xr)
 (c2:0<= l+2*a-o+4*R-2*g+2*yr)
 (h:0<= -l-2*a+o-4*R+2*g-2*yr)
 (Q:0<= a-o+2*R-T-2*g+uu)
 (a5:0<= -a+o-2*R+T+2*g-uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:0<= -a+o+yy-R+g-zz)
 (f4:0<= xr-yr\/0<= xr)
 (d4:0<= -xr+yr\/0<= yr)
 (c1:0<= -xr\/0<= -yr)
 (c7:0<= uu-zz\/0<= -yr+uu)
 (y:0<= yr-uu\/0<= yr-zz)
 (h3:0<= l+o+2*T+2*g\/0<= -2*yy-2*R+2*T+2*g)
 (b8:0<= l+o+2*yy+2*R\/0<= 2*yy+2*R-2*T-2*g)
 (h5:0<= -l-o-2*yy-2*R\/0<= -l-o-2*T-2*g)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (h0:0<= 2+2*w+yr\/0<= 2+2*w+yr-zz)
 (g7:0<= 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0<= 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (g3:0<= 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (G:0<= 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (j2:0<= 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (a6:0<= 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (l9:0<= rB)
 (h9:0<= 2-rB)
 (c6:0<= 2*w+rB)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr+rE\/0<= 2*w+yr-zz+rA)
 (k3:0<= rF)
 (g8:0<= 2-rF)
 (f5:0<= 2*w+xr+rF\/0<= 2*w+yr-zz+rA)
 (a0:0<= 2+yy+v-g)
 (g2:0<= 1+w)
 (t3:0<= rB-rD)
 (n1:0<= -rB+rD)
 (e0:0<= -zz\/0<= -2+zz)
 (f8:0<= -uu\/0<= -2+uu)
 (d2:0<= -yr\/0<= -2+yr)
 (e9:0<= -4-4*T\/0<= 4*T)
 (g4:0<= -4-4*R\/0<= 4*R)
 (a9:0<= -k\/0<= -2+k)
 (f7:0<= -xr\/0<= -2+xr)
 (a8:0<= -k+2*a\/0<= -4+k-2*a)
 (k9:0<= -l+o\/0<= -2+l-o)
 (c8:0<= yy-g\/0<= -2-yy+g)
 (m3:0<= -l\/0<= -1+l)
 (m2:0<= -a\/0<= -1+a)
 (b6:0<= -1-d\/0<= d)
 (k5:0<= -1-o\/0<= o)
 (p3:0<= -1-R\/0<= R)
 (n7:0<= -1-T\/0<= T)
 (e6:0<= -g\/0<= -1+g)
 (b3:0<= -2-uu\/0<= uu)
 (d6:0<= -2-zz\/0<= zz)
 (r5:0<= -xr+rE\/0<= -4+xr-rE)
 (h6:0<= -4-k+2*z\/0<= k-2*z)
 (g9:0<= -z\/0<= -1+z)
 (n5:0<= -v\/0<= -1+v)
 (k0:0<= -m\/0<= -1+m)
 (v7:0<= -1-uu\/0<= uu)
 (b7:0<= -k+2*z\/0<= -4+k-2*z)
 (l3:0<= -yr+rF\/0<= -4+yr-rF)
 (l1:0<= -2-l+o\/0<= l-o)
 (e1:0<= -s\/0<= -1+s)
 (j8:0<= -o\/0<= -1+o)
 (h7:0<= -yy\/0<= -1+yy)
 (q2:0<= -yr\/0<= -1+yr)
 (u:0<= -R+T\/0<= -4+R-T)
 (q8:0<= -4-6*R+2*T\/0<= 6*R-2*T)
 (m7:0<= -4-5*R+T\/0<= 5*R-T)
 (q9:0<= -k-2*a\/0<= -4+k+2*a)
 (m1:0<= 3-d\/0<= -4+d)
 (m4:0<= -2+yy-g\/0<= -yy+g)
 (g1:0<= -a+z\/0<= -2+a-z)
 (l2:0<= -4-k+2*a\/0<= k-2*a)
 (s6:0<= -1-v\/0<= v)
 (b4:0<= -k-2*z\/0<= -4+k+2*z)
 (g6:0<= -R-3*T\/0<= -4+R+3*T)
 (h2:0<= -2-xr\/0<= xr)
 (h4:0<= -4*R\/0<= -4+4*R)
 (t5:0<= -R\/0<= -1+R)
 (s0:0<= -4+R-5*T\/0<= -R+5*T)
 (a7:0<= -4-xr+rE\/0<= xr-rE)
 (f1:0<= -4-yr+rF\/0<= yr-rF)
 (B1:0<= -4+3*R+5*T\/0<= -3*R-5*T)
 (n2:0<= -3*R-T\/0<= -4+3*R+T)
 (l8:0<= -4-R+T-2*zz\/0<= R-T+2*zz)
 (y4:0<= 4-R+T\/0<= -8+R-T)
 (B2:0<= -4+2*a-2*o-2*T\/0<= -2*a+2*o+2*T)
 (d7:0<= -d\/0<= -1+d)
 (m9:0<= -1-l\/0<= l)
 (k8:0<= -4-3*R-T\/0<= 3*R+T)
 (l6:0<= -5*R+T\/0<= -4+5*R-T)
 (p7:0<= -6*R+2*T\/0<= -4+6*R-2*T)
 (p5:0<= -4-5*R-3*T\/0<= 5*R+3*T)
 (k4:0<= -4-R-3*T\/0<= R+3*T)
 (c3:0<= -rA\/0<= -2+rA)
 (h8:0<= -2-k\/0<= k)
 (e3:0<= -4-k-2*z\/0<= k+2*z)
 (n3:0<= -4-k-2*a\/0<= k+2*a)
 (n:0<= -4+yy-g+rA\/0<= -yy+g-rA)
 (P:0<= -i\/0<= -1+i)
 (e8:0<= -H\/0<= -1+H)
 (j4:0<= -e\/0<= -1+e)
 (m0:0<= -4*T\/0<= -4+4*T)
 (q3:0<= R-5*T\/0<= -4-R+5*T)
 (B3:0<= 4-4*R\/0<= -8+4*R)
 (w5:0<= -4-2*R+2*T-yr+rF\/0<= 2*R-2*T+yr-rF)
 (j1:0<= -rB\/0<= -2+rB)
 (l7:0<= -rD\/0<= -2+rD)
 (B5:0<= -5*R-3*T\/0<= -4+5*R+3*T)
 (j9:0<= -1-w\/0<= w)
 (B6:0<= -4+5*R+7*T\/0<= -5*R-7*T)
 (w7:0<= l+2*a-o-2*g\/0<= -4-l-2*a+o+2*g)
 (w8:0<= l-2*a-o-2*g\/0<= -4-l+2*a+o+2*g)
 (v8:0<= 2*yy-R+T-2*g+2*rA\/0<= -4-2*yy+R-T+2*g-2*rA)
 (B8:0<= -4-4*yy+4*g-xr-4*rA+rE\/0<= 4*yy-4*g+xr+4*rA-rE)
 (l4:0<= -4-2*R+2*T-xr+rE\/0<= 2*R-2*T+xr-rE)
 (B9:0<= 2-a+z\/0<= -4+a-z)
 (C0:0<= -8-k+2*a\/0<= 4+k-2*a)
 (x2:0<= -4+3*R-3*T-yr+rF\/0<= -3*R+3*T+yr-rF)
 (v9:0<= -4+2*R-2*T-yr+rF\/0<= -2*R+2*T+yr-rF)
 (C1:0<= 2-l+o\/0<= -4+l-o)
 (z6:0<= -2*R+2*T-yr+rF\/0<= -4+2*R-2*T+yr-rF)
 (l5:0<= -4+2*a-2*o-2*R\/0<= -2*a+2*o+2*R)
 (r0:0<= -4+l-2*a-o-2*g\/0<= -l+2*a+o+2*g)
 (j5:0<= yy-g+rA\/0<= -4-yy+g-rA)
 (y5:0<= -8+xr-yr-rE+rF\/0<= 4-xr+yr+rE-rF)
 (C7:0<= -4+yy-R+T-g-2*zz+rA\/0<= -yy+R-T+g+2*zz-rA)
 (C8:0<= 28-k-2*z\/0<= -32+k+2*z)
 (w0:0<= 2+a-i+e-m\/0<= -4-a+i-e+m)
 (C9:0<= -R+T+2*zz\/0<= -4+R-T-2*zz)
 (k2:0<= xr-yr-rE+rF\/0<= -4-xr+yr+rE-rF)
 (m5:0<= -4+yy-g-2*zz+rA\/0<= -yy+g+2*zz-rA)
 (r7:0<= 4-k-2*z\/0<= -8+k+2*z)
 (A1:0<= -4*yy+4*g-2*zz-4*rA\/0<= -4+4*yy-4*g+2*zz+4*rA)
 (x8:0<= -4+4*yy-R+T-4*g+4*rA\/0<= -4*yy+R-T+4*g-4*rA)
 (A2:0<= 2-d\/0<= -3+d)
 (t6:0<= -R+T-2*zz\/0<= -4+R-T+2*zz)
 (s4:0<= 2*a-2*o-2*T\/0<= -4-2*a+2*o+2*T)
 (u3:0<= -4-yy+g-2*zz-rA\/0<= yy-g+2*zz+rA)
 (p8:0<= -4-R+T-xr+rE\/0<= R-T+xr-rE)
 (f0:0<= -2-yr\/0<= yr)
 (k7:0<= 1-d\/0<= -2+d)
 (A3:0<= 2-o\/0<= -3+o)
 (k1:0<= -rE\/0<= -2+rE)
 (s8:0<= 3*R+5*T\/0<= -4-3*R-5*T)
 (q7:0<= -rF\/0<= -2+rF)
 (f2:0<= -4-R+T\/0<= R-T)
 (f3:0<= -4-xr-uu+rB\/0<= xr+uu-rB)
 (q4:0<= -R+T+uu-rB+rE\/0<= -4+R-T-uu+rB-rE)
 (r1:0<= -4-R+T-uu+rB-rE\/0<= R-T+uu-rB+rE)
 (D2:0<= -4-3*R+3*T-uu+rB-rE\/0<= 3*R-3*T+uu-rB+rE)
 (u4:0<= -4-2*R+2*T-uu+rB-rE\/0<= 2*R-2*T+uu-rB+rE)
 (s7:0<= -4+2*R-2*T-uu+rB-rE\/0<= -2*R+2*T+uu-rB+rE)
 (u5:0<= -4-4*R+4*T-xr-uu+rB\/0<= 4*R-4*T+xr+uu-rB)
 (t0:0<= -4-3*R+3*T-xr+rE\/0<= 3*R-3*T+xr-rE)
 (y6:0<= -4+yy-g-6*zz+rA\/0<= -yy+g+6*zz-rA)
 (r9:0<= -4+yy-g-8*zz+rA\/0<= -yy+g+8*zz-rA)
 (r8:0<= -4+yy-g-4*zz+rA\/0<= -yy+g+4*zz-rA)
 (v1:0<= -8-4*R\/0<= 4+4*R)
 (j6:0<= -4-R+T+2*zz\/0<= R-T-2*zz)
 (A4:0<= -yy-R+T+g+2*zz-rA\/0<= -4+yy+R-T-g-2*zz+rA)
 (A5:0<= 2*R-6*T\/0<= -4-2*R+6*T)
 (n4:0<= -4+R-T-uu+rB-rE\/0<= -R+T+uu-rB+rE)
 (r3:0<= -4+R-T-xr+rE\/0<= -R+T+xr-rE)
 (D3:0<= -4-xr+4*yr+rE-4*rF\/0<= xr-4*yr-rE+4*rF)
 (m6:0<= -xr-uu+rB\/0<= -4+xr+uu-rB)
 (n6:0<= R-T-xr-uu+rB\/0<= -4-R+T+xr+uu-rB)
 (u6:0<= -4-R+T+uu-rB+rE\/0<= R-T-uu+rB-rE)
 (p6:0<= 4-xr-uu+rB\/0<= -8+xr+uu-rB)
 (D6:0<= -4+3*yy-3*g-2*zz+3*rA\/0<= -3*yy+3*g+2*zz-3*rA)
 (A6:0<= yy-g-2*zz+rA\/0<= -4-yy+g+2*zz-rA)
 (q5:0<= 2*a-2*o-2*R\/0<= -4-2*a+2*o+2*R)
 (D7:0<= -xr+4*yr+rE-4*rF\/0<= -4+xr-4*yr-rE+4*rF)
 (t7:0<= 5*R+7*T\/0<= -4-5*R-7*T)
 (v2:0<= 7*R+9*T\/0<= -4-7*R-9*T)
 (D8:0<= -4-xr+3*yr+rE-3*rF\/0<= xr-3*yr-rE+3*rF)
 (u8:0<= -8-R+T+2*zz\/0<= 4+R-T-2*zz)
 (D9:0<= -4+4*xr-yr-4*rE+rF\/0<= -4*xr+yr+4*rE-rF)
 (t8:0<= 4*yy-4*g-2*zz+4*rA\/0<= -4-4*yy+4*g+2*zz-4*rA)
 (w1:0<= 2*yy-2*g-2*zz+2*rA\/0<= -4-2*yy+2*g+2*zz-2*rA)
 (t9:0<= 3*yy-R+T-3*g+3*rA\/0<= -4-3*yy+R-T+3*g-3*rA)
 (v3:0<= -4+3*yy-R+T-3*g+3*rA\/0<= -3*yy+R-T+3*g-3*rA)
 (v4:0<= -3*yy-R+T+3*g-2*zz-3*rA\/0<= -4+3*yy+R-T-3*g+2*zz+3*rA)
 (x9:0<= 4-5*R+T\/0<= -8+5*R-T)
 (E0:0<= -4+yy-g+3*xr+rA-3*rE\/0<= -yy+g-3*xr-rA+3*rE)
 (y7:0<= 6+a-i+e-m\/0<= -8-a+i-e+m)
 (w2:0<= 3*yy-3*g-2*zz+3*rA\/0<= -4-3*yy+3*g+2*zz-3*rA)
 (w3:0<= 8-5*R+T\/0<= -12+5*R-T)
 (t1:0<= R-T-xr+rE\/0<= -4-R+T+xr-rE)
 (p2:0<= -R+T+xr-rE\/0<= -4+R-T-xr+rE)
 (E1:0<= -4-xr-3*yr+rE+3*rF\/0<= xr+3*yr-rE-3*rF)
 (E3:0<= -4-R+T+3*xr-3*rE\/0<= R-T-3*xr+3*rE)
 (p1:0<= 5-d\/0<= -6+d)
 (p9:0<= -4-R+T+xr-rE\/0<= R-T-xr+rE)
 (u0:0<= 8-k+2*z\/0<= -12+k-2*z)
 (E4:0<= -4+2*R-2*T-xr-uu+rB\/0<= -2*R+2*T+xr+uu-rB)
 (E5:0<= -8-R+T+xr-rE\/0<= 4+R-T-xr+rE)
 (y8:0<= 4+R-T-xr+rE\/0<= -8-R+T+xr-rE)
 (y9:0<= 8+a-i+e-m\/0<= -10-a+i-e+m)
 (u9:0<= 4+R-T-xr-uu+rB\/0<= -8-R+T+xr+uu-rB)
 (x0:0<= -4-R+T+2*xr-2*rE\/0<= R-T-2*xr+2*rE)
 (y0:0<= -R+T+2*xr-2*rE\/0<= -4+R-T-2*xr+2*rE)
 (y1:0<= 8-k-2*z\/0<= -12+k+2*z)
 (E6:0<= 8-m\/0<= -9+m)
 (q0:0<= -4+2*yy-R+T-2*g+2*zz+2*rA\/0<= -2*yy+R-T+2*g-2*zz-2*rA)
 (x4:0<= yy-g-8*zz+rA\/0<= -4-yy+g+8*zz-rA)
 (y2:0<= yy-R+T-g-2*zz+rA\/0<= -4-yy+R-T+g+2*zz-rA)
 (u1:0<= yy-g+4*yr+rA-4*rF\/0<= -4-yy+g-4*yr-rA+4*rF)
 (E9:0<= yy-g-4*yr+rA+4*rF\/0<= -4-yy+g+4*yr-rA-4*rF)
 (v5:0<= 4-k+2*a\/0<= -8+k-2*a)
 (y3:0<= 10+a-i+e-m\/0<= -12-a+i-e+m)
 (p4:0<= -4*yy-R+T+4*g-4*rA\/0<= -4+4*yy+R-T-4*g+4*rA)
 (w6:0<= -4*yy+4*g-xr-4*rA+rE\/0<= -4+4*yy-4*g+xr+4*rA-rE)
 (n9:0<= 4+yy-g+rA\/0<= -8-yy+g-rA)
 (x1:0<= yy-R+T-g+2*zz+rA\/0<= -4-yy+R-T+g-2*zz-rA)
 (z0:0<= yy-g-2*uu+rA+2*rB-2*rE\/0<= -4-yy+g+2*uu-rA-2*rB+2*rE)
 (s1:0<= -3*yy-R+T+3*g-3*rA\/0<= -4+3*yy+R-T-3*g+3*rA)
 (z1:0<= -4-4*yy+4*g-xr-uu-4*rA+rB\/0<= 4*yy-4*g+xr+uu+4*rA-rB)
 (w4:0<= -4*yy+4*g-xr-uu-4*rA+rB\/0<= -4+4*yy-4*g+xr+uu+4*rA-rB)
 (n0:0<= -4+yy-R+T-g+2*zz+rA\/0<= -yy+R-T+g-2*zz-rA)
 (u7:0<= 2*yy-R+T-2*g+2*zz+2*rA\/0<= -4-2*yy+R-T+2*g-2*zz-2*rA)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE\/0<= -8+4*yy-4*g+xr+4*rA-rE)
 (D5:0<= -12-R+T+xr-rE\/0<= 8+R-T-xr+rE)
 (A9:0<= -8-4*yy-R+T+4*g-4*rA\/0<= 4+4*yy+R-T-4*g+4*rA)
 (v6:0<= -4+yy-R+T-g+xr+rA-rE\/0<= -yy+R-T+g-xr-rA+rE)
 (t4:0<= 16-6*R+2*T\/0<= -20+6*R-2*T)
 (v0:0<= -12-R+T+2*zz\/0<= 8+R-T-2*zz)
 (B0:0<= 4-3*yy+3*g-xr-uu-3*rA+rB\/0<= -8+3*yy-3*g+xr+uu+3*rA-rB)
 (n8:0<= yy-R+T-g+xr+rA-rE\/0<= -4-yy+R-T+g-xr-rA+rE)
 (x5:0<= -16-5*R+T\/0<= 12+5*R-T)
 (q1:0<= 8+yy-g+rA\/0<= -12-yy+g-rA)
 (m8:0<= 4-4*yy+4*g-xr-uu-4*rA+rB\/0<= -8+4*yy-4*g+xr+uu+4*rA-rB)
 (r2:0<= -4+R-T-xr-uu+rB\/0<= -R+T+xr+uu-rB)
 (r6:0<= 8-4*yy+4*g-xr-4*rA+rE\/0<= -12+4*yy-4*g+xr+4*rA-rE)
 (B4:0<= -4+yy-g+4*uu+rA-4*rB+4*rE\/0<= -yy+g-4*uu-rA+4*rB-4*rE)
 (B7:0<= -4+yy-g+3*uu+rA-3*rB+3*rE\/0<= -yy+g-3*uu-rA+3*rB-3*rE)
 (z3:0<= 4+yy-g+3*yr+rA-3*rF\/0<= -8-yy+g-3*yr-rA+3*rF)
 (p0:0<= -8+yy-R+T-g+2*zz+rA\/0<= 4-yy+R-T+g-2*zz-rA)
 (z4:0<= 8-3*yy-R+T+3*g-3*rA\/0<= -12+3*yy+R-T-3*g+3*rA)
 (C3:0<= -4*yy-R+T+4*g-uu-4*rA+rB-rE\/0<= -4+4*yy+R-T-4*g+uu+4*rA-rB+rE)
 (x3:0<= 40-k-2*z\/0<= -44+k+2*z)
 (z9:0<= 52-k+2*a\/0<= -56+k-2*a)
 (A0:0<= 56-k+2*z\/0<= -60+k-2*z)
 (D0:0<= 12+yy-g+rA\/0<= -16-yy+g-rA)
 (D1:0<= 8-3*yy-R+T+3*g+uu-3*rA-rB+rE\/0<= -12+3*yy+R-T-3*g-uu+3*rA+rB-rE)
 (s3:0<= 4+yy-R+T-g+xr+rA-rE\/0<= -8-yy+R-T+g-xr-rA+rE)
 (s9:0<= -12+yy-R+T-g+2*zz+rA\/0<= 8-yy+R-T+g-2*zz-rA)
 (s5:0<= 8+yy-R+T-g+xr+rA-rE\/0<= -12-yy+R-T+g-xr-rA+rE)
 (D4:0<= -16+yy-R+T-g+2*zz+rA\/0<= 12-yy+R-T+g-2*zz-rA)
 (A7:0<= 72-k-2*z\/0<= -76+k+2*z)
 (E2:0<= 4-3*yy-R+T+3*g+uu-3*rA-rB+rE\/0<= -8+3*yy+R-T-3*g-uu+3*rA+rB-rE)
 (A8:0<= -12-yy-R+T+g+xr-rA-rE\/0<= 8+yy+R-T-g-xr+rA+rE)
 (t2:0<= 3*yy-R+T-3*g+2*zz+3*rA\/0<= -4-3*yy+R-T+3*g-2*zz-3*rA)
 (E7:0<= 4+4*yy-R+T-4*g+2*zz+4*rA\/0<= -8-4*yy+R-T+4*g-2*zz-4*rA)
 (E8:0<= -36+l-2*a-o-2*g\/0<= 32-l+2*a+o+2*g)
 (r4:0<= yy-g-uu+rA+rB-rE\/0<= -4-yy+g+uu-rA-rB+rE)
 (x6:0<= -R+T-3*uu+3*rB-3*rE\/0<= -4+R-T+3*uu-3*rB+3*rE)
 (z2:0<= -R+T+2*xr+2*uu-2*rB\/0<= -4+R-T-2*xr-2*uu+2*rB)
 (x7:0<= 4-R+T+xr-rE\/0<= -8+R-T-xr+rE)
 (z5:0<= -8+R-T-xr+rE\/0<= 4-R+T+xr-rE)
 (C2:0<= -R+T+3*xr+3*uu-3*rB\/0<= -4+R-T-3*xr-3*uu+3*rB)
 (C4:0<= -4-R+T+2*xr+2*uu-2*rB\/0<= R-T-2*xr-2*uu+2*rB)
 (u2:0<= 4*yy-R+T-4*g+2*zz+4*rA\/0<= -4-4*yy+R-T+4*g-2*zz-4*rA)
 (C5:0<= 12-5*R+T\/0<= -16+5*R-T)
 (z7:0<= -4+4*yy-R+T-4*g+2*zz+4*rA\/0<= -4*yy+R-T+4*g-2*zz-4*rA)
 (C6:0<= 32-k-2*z\/0<= -36+k+2*z)
 (z8:0<= -32+l-2*a-o-2*g\/0<= 28-l+2*a+o+2*g)
 (w9:0<= 4+3*yy-R+T-3*g+2*zz+3*rA\/0<= -8-3*yy+R-T+3*g-2*zz-3*rA):0<=21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w:=by
 by_contra! he
 have c:21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w<= -1:=by clear * - he;omega
 obtain a8|a8:=a8
 .obtain b8|b8:=b8
  .rcases K with K|K
   .rcases W with W|W
    .exact uBXg c d3 j x b1 B N d8 b5 I d0 b0 e4 d5 C d1 g5 p a2 E e2 t d9 b2 q c5 q6 f9 h1 L e7 U K a1 e5 j0 f6 A f a4 Xh c9 W j7 D c0 M c2 h Q a5 F c4 f4 d4 c1 c7 y b8 h5 J b9 h0 g7 g0 g3 G j2 a6 S V l9 h9 c6 j3 a3 r k3 g8 f5 a0 g2 e0 f8 d2 e9 g4 a9 f7 a8 c8 m3 m2 b6 p3 e6 b3 d6 h6 k0 b7 l3 l1 e1 j8 h7 u m7 q9 m4 g1 l2 b4 g6 h4 a7 f1 n2 l8 d7 k4 c3 h8 e3 n P e8 j4 j9 w7 x2 z6 k2 m5 s8 q7 f2 f3 q4 r1 u4 r8 j6 n4 m6 t7
    .exact uBXh c d3 j x b1 B N d8 b5 I d0 b0 e4 d5 C d1 g5 p a2 E e2 t d9 b2 q c5 q6 f9 h1 L e7 U k6 K a1 e5 f6 A f a4 Xh c9 W D c0 M c2 h Q a5 F c4 f4 d4 c1 c7 y b8 h5 J b9 h0 g7 g0 g3 G j2 a6 S V l9 h9 c6 j3 a3 r k3 g8 f5 a0 g2 e0 f8 d2 e9 g4 a9 f7 a8 k9 c8 b6 k5 n7 e6 b3 d6 h6 g9 n5 k0 b7 l3 l1 e1 j8 h7 u q8 m4 g1 l2 b4 g6 h2 h4 a7 f1 d7 k8 l6 k4 c3 h8 e3 n3 n P e8 j4 m0 w5 C7 m5 s4 u3 f0 q7 f2 f3 u5 n4 r3 m6 u6 A6
   .exact uBXi c d3 j F0 x b1 B N d8 b5 I d0 b0 e4 d5 C d1 g5 p a2 E e2 t d9 b2 q c5 q6 f9 h1 L e7 U K a1 e5 j0 f6 A f a4 Xh c9 W j7 D c0 M c2 h Q a5 F c4 f4 d4 c1 c7 y h3 b8 J b9 g7 g0 g3 G j2 a6 s2 S V l9 h9 c6 j3 a3 r k3 g8 f5 a0 g2 t3 n1 e0 f8 d2 e9 g4 a9 f7 a8 c8 m3 m2 b6 k5 p3 n7 e6 b3 d6 r5 h6 g9 n5 k0 b7 l3 l1 e1 j8 h7 q2 u q8 q9 g1 l2 s6 b4 g6 h2 h4 a7 f1 B2 d7 m9 k8 p7 k4 c3 h8 e3 n3 n P e8 j4 m0 j1 l7 w8 v8 l4 r0 j5 w0 C9 k2 r7 f0 q7 f2 f3 q4 t0 j6 r3 m6 t8 t9 E4 E5
  .rcases K with K|K
   .rcases W with W|W
    .exact uBXj c d3 j x b1 B N d8 b5 I d0 b0 e4 d5 C d1 g5 p a2 E e2 t d9 b2 q c5 q6 f9 h1 L e7 U K a1 e5 j0 f6 A f a4 Xh c9 W D c0 M c2 h Q a5 F c4 f4 d4 c1 c7 y h3 b8 h5 J b9 g7 g0 g3 G j2 a6 S V h9 c6 j3 a3 r k3 g8 f5 a0 g2 e0 f8 d2 e9 g4 a9 f7 a8 k9 c8 m3 b6 k5 e6 b3 d6 h6 g9 n5 k0 b7 j8 h7 u q8 l2 b4 g6 h2 h4 t5 a7 f1 B1 n2 d7 m9 p7 k4 c3 h8 e3 n P e8 j4 j9 B6 l4 v9 k2 m5 t6 p8 f0 k1 f2 f3 y6 r9 j6 D3 x4
    .exact uBXk c d3 j x b1 B N d8 b5 I d0 b0 e4 d5 C d1 g5 p a2 E e2 t d9 b2 q c5 f9 h1 L e7 U K a1 e5 j0 f6 A f a4 Xh c9 W j7 D c0 M c2 h Q a5 F c4 f4 d4 c1 c7 y b8 h5 J b9 g7 g0 g3 G j2 a6 S V l9 h9 c6 j3 a3 r k3 g8 f5 a0 g2 e0 f8 d2 g4 a9 f7 a8 k9 c8 m2 b6 k5 p3 n7 e6 b3 d6 r5 h6 k0 b7 l3 l1 e1 j8 h7 q2 u m7 m4 g1 l2 s6 b4 g6 h2 h4 a7 f1 n2 d7 m9 l6 p7 p5 k4 c3 h8 e3 n3 n P e8 m0 q3 j1 B5 j9 j5 k2 m5 t6 p8 f0 k1 f2 f3 r1 s7 u5 r8 j6 A4 A5 n4 m6 D6 t7 v2 D8 D9 w2 y2
   .rcases W with W|W
    .exact uBXl c d3 j x b1 B N d8 b5 I d0 b0 e4 d5 C d1 g5 p a2 E e2 t d9 b2 q c5 q6 f9 h1 L e7 U K a1 e5 j0 f6 A f a4 Xh c9 W j7 D c0 M c2 h Q a5 F c4 d4 c1 c7 y h3 b8 J b9 h0 g7 g0 g3 G j2 a6 S V l9 h9 c6 j3 a3 r k3 g8 f5 a0 g2 e0 f8 d2 e9 g4 a9 f7 a8 c8 m3 m2 b6 k5 p3 n7 e6 b3 d6 h6 g9 n5 k0 b7 l3 e1 j8 h7 u m7 q9 m4 g1 l2 b4 g6 h2 h4 a7 f1 n2 d7 m9 k4 c3 h8 e3 n P e8 j4 m0 q3 j9 C0 r0 j5 k2 f0 k7 f3 q4 D2 u4 s7 j6 n4 w1
    .rcases r with r|r
     .exact uBXm c d3 j x b1 B N d8 b5 I d0 b0 e4 d5 C d1 g5 p a2 E e2 t d9 b2 q c5 q6 f9 h1 L e7 U K a1 e5 j0 f6 A f a4 Xh c9 W j7 D c0 M c2 h Q a5 F c4 f4 d4 c1 c7 y b8 h5 J b9 g7 g0 g3 G j2 a6 s2 S V l9 h9 c6 j3 a3 r k3 g8 f5 a0 g2 t3 n1 e0 f8 d2 e9 g4 a9 f7 a8 k9 c8 m2 b6 k5 n7 e6 b3 d6 r5 h6 g9 n5 k0 v7 b7 l3 l1 e1 j8 h7 q2 u m4 g1 b4 g6 h2 h4 s0 a7 f1 n2 y4 d7 k8 l6 p5 k4 c3 h8 e3 n3 n P e8 j4 m0 q3 B3 l7 j9 l4 k2 x8 f0 k1 f2 f3 t0 j6 m6 t8 v3 v4 E0
     .exact uBXn c d3 j x b1 B N d8 b5 I d0 b0 e4 d5 C d1 g5 p a2 E e2 t d9 b2 q c5 q6 f9 h1 L e7 U K a1 e5 j0 f6 A f a4 Xh c9 W j7 D c0 M c2 h Q a5 F c4 f4 d4 c1 c7 y h3 b8 h5 J b9 g7 g0 g3 G j2 a6 S V j3 a3 r k3 g8 a0 g2 e0 f8 d2 e9 g4 a9 f7 a8 k9 c8 m3 m2 b6 p3 e6 b3 d6 h6 g9 n5 k0 b7 l3 l1 e1 j8 h7 u m7 q9 m4 g1 l2 b4 g6 h2 h4 s0 a7 f1 d7 k8 p7 c3 h8 e3 n P e8 j4 m0 j9 f0 f2 j6
 .exact uBXo c d3 j F0 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t d9 b2 q c5 q6 f9 h1 L U k6 K a1 e5 f6 A f Xh W j7 c0 M c2 h Q a5 F c4 d4 c1 y h3 J b9 h0 g7 g0 g3 G j2 a6 s2 S V l9 h9 c6 j3 a3 r k3 g8 a0 g2 t3 n1 a8 c8 m2 b6 b3 g9 u m7 m1 m4 g1 h4 f1 d7 k8 l6 c3 n P e8 j4 j1 l7 j9 w8 B8 B9 C1 l5 r0 j5 y5 C8 r7 A1 A2 s4 f0 k7 A3 k1 q7 v1 j6 r3 m6 n6 p6 q5 D7 u8 x9 y7 w3 t1 p2 E1 E3 p1 p9 u0 y8 y9 u9 x0 y0 y1 E6 q0 u1 E9 v5 y3 p4 w6 n9 x1 z0 s1 z1 w4 n0 u7 l0 D5 A9 v6 t4 v0 B0 n8 x5 q1 m8 r2 r6 B4 B7 z3 p0 z4 C3 x3 z9 A0 D0 D1 s3 s9 s5 D4 A7 E2 A8 t2 E7 E8 r4 x6 z2 x7 z5 C2 C4 u2 C5 z7 C6 z8 w9
end
section
set_option maxRecDepth 9200
set_option maxHeartbeats 13524000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row_i (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v):
 0<=grade .ha k l s a d o (a%2) i b yy P R H T v w:=by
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
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 clear * - eu ex ey ez hh je la na nb nc nd ne nf nh ni nl op pa pb pc pd pe previous r0 r10 r11 r12 r13 r15 r17 r18 r19 r20 r21 r23 r24 r25 r26 r27 r29 r3 r30 r31 r32 r34 r35 r38 r39 r41 r42 r43 r44 r45 r47 r5 r6 r7 r8 r9 red tr tu tw tx ty tz we yr0
 refine tree_i (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r11 r9;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r31;omega
 .clear * - r17;omega
 .clear * - yr0;omega
 .clear * - red;omega
 .clear * - r45;omega
 .clear * - r47;omega
 .clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 .clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 .clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r18 r23 r44 r7;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r12 r8;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r21 r8;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r20 r8;omega
 .clear * - r0 r18 r27 r29 r43 r44 r7;omega
 .clear * - r0 r26 r5;omega
 .clear * - r18 r25 r43;omega
 .clear * - r18 r25 r43;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - r18 r19 r42 r43;omega
 .clear * - r8 tr;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - tx;omega
 .clear * - ty;omega
 .clear * - tz;omega
 .clear * - tu;omega
 .clear * - tw;omega
 .clear * - la;omega
 .clear * - la;omega
 .clear * - la;omega
 .clear * - ex ey je op we;omega
 .clear * - na nb nc nd ne nf nl;omega
 .clear * - na nb nc nd ne nf nh;omega
 .clear * - previous;omega
 .clear * - pa;omega
 .clear * - pb;omega
 .clear * - pc;omega
 .clear * - pd;omega
 .clear * - pe;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf nl;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf nh;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf ni;omega
 .clear * - ex ey je op we;omega
 .clear * - na nb nc nd ne nf nl;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - nf;omega
 .clear * - ne;omega
 .clear * - nd;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - r32;omega
 .clear * - ex ey je op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - r18 r30;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ne;omega
 .clear * - nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - r18 r30;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - nc;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - r32;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - r18 r30;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - r0 r26 r5;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex nc;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - nd;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - r0 r26 r5;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - r0 r26 r5;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - r0 r26 r5;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex nc;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex nc;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex nc;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
