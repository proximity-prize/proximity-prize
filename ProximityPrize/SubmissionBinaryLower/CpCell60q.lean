import ProximityPrize.SubmissionBinaryLower.CpTree60r
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
section
set_option maxRecDepth 11000
set_option maxHeartbeats 25300000 in
theorem tree_q {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE:ℤ}
 (L:0<= i)
 (V:0<= b)
 (E5:0<= i-b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (a0:0<= z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:0<= 2*o+4*g-m)
 (h:0<= k+2*i-m)
 (Q:0<= k+2*i)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (h9:0<= y)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:0<= -a+2*o+i+y)
 (c8:0<= g)
 (k1:0<= s)
 (a1:0<= zd)
 (G:0<= yy)
 (b6:0<= -g\/0<= -yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (b0:0<= i+R-g+P\/0<= 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (r:0<= k+3*i+T)
 (d3:0<= 1+4*R-e+π₀)
 (b8:0<= 1+4*T+π₀)
 (a6:0<= a+3*i-π₀\/0<= 4*i-e+4*m-π₀\/0<= 2*a-2*o+2*i+2*m-π₀-y)
 (a8:0<= a+3*i+2*m-π₀\/0<= 4*i-e+4*m-π₀)
 (K:0<= -l+2*i\/0<= -l-o+2*i-2*g+2*m)
 (t:0<= -2*l+4*i+3*m)
 (m9:0<= 2*a+2*i+4*R-m\/0<= a-o+i+2*R-2*g+m)
 (c1:0<= 2*a+2*i+4*R+m)
 (S:0<= 2*o+4*g-3*m\/0<= a-o+i+2*R-2*g+m/\0<= -a+o-i-2*R+2*g-m)
 (u:0<= -e\/0<= -g/\0<= -y\/0<= -1+g/\0<= -1+y)
 (B:0<= -e\/0<= -g₁/\0<= 2*d-o\/0<= -1+g₁/\0<= -1-2*d+o)
 (c5:0<= a-i+e-m\/0<= -2-a+i-e+m)
 (c:0<= -s\/0<= -s-R-zd\/0<= -s-T-g₁)
 (N:0<= -s\/0<= -4*s+π₀-4*zd\/0<= -4*s+2*d-o-4*T)
 (c0:0<= a+d-o+R-g+2*g₁\/0<= 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0<= -g\/0<= a+2*d-i+e-m+4*g₁)
 (a4:0<= k-2*a-4*R+4*H\/0<= k+l-o+4*H-2*g)
 (b1:0<= -k+2*a+4*R-4*H+2*xr)
 (a7:0<= k-2*a-4*R+4*H-2*xr)
 (c4:0<= l+2*a-o+4*R-2*g+2*yr)
 (n:0<= -l-2*a+o-4*R+2*g-2*yr)
 (b3:0<= a-o+2*R-T-2*g+uu)
 (b4:0<= -a+o-2*R+T+2*g-uu)
 (E:0<= a-o-yy+R-g+zz)
 (g2:0<= -a+o+yy-R+g-zz)
 (d8:0<= xr-yr\/0<= xr)
 (b9:0<= -xr+yr\/0<= yr)
 (a3:0<= -xr\/0<= -yr)
 (b7:0<= uu-zz\/0<= -yr+uu)
 (f0:0<= -uu+zz\/0<= -yr+zz)
 (C:0<= yr-uu\/0<= yr-zz)
 (M:0<= 1+w)
 (f6:0<= 1+w+yr\/0<= 1+w+yr-zz)
 (g3:0<= 1+w+xr\/0<= 1+w+yr-zz)
 (Xh:0<= 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (e6:0<= rC)
 (U:0<= 1-rC)
 (v:0<= w+yr+rB\/0<= w+yr-zz+rC)
 (h5:0<= rD)
 (d1:0<= 1-rD)
 (b5:0<= w+xr+rD\/0<= w+yr-zz+rC)
 (V3:0<= rE)
 (V2:0<= 1-rE)
 (J:0<= -k\/0<= -2+k)
 (g0:0<= -xr-rB\/0<= -2+xr+rB)
 (v8:0<= -xr+rB\/0<= -2+xr-rB)
 (g7:0<= -yr-rD\/0<= -2+yr+rD)
 (J7:0<= -2-l+o\/0<= l-o)
 (g4:0<= -a+z\/0<= -2+a-z)
 (d5:0<= -a-z\/0<= -2+a+z)
 (k5:0<= -k+xr-rB\/0<= -2+k-xr+rB)
 (l6:0<= -k-2*z-2*rB\/0<= -4+k+2*z+2*rB)
 (c7:0<= -1-d\/0<= d)
 (p1:0<= -o\/0<= -1+o)
 (g8:0<= -1-R\/0<= R)
 (B7:0<= -yr\/0<= -1+yr)
 (f4:0<= -P\/0<= -1+P)
 (K1:0<= -l+o\/0<= -2+l-o)
 (a2:0<= -R+T\/0<= -2+R-T)
 (e3:0<= -d-P\/0<= -2+d+P)
 (s2:0<= -2-xr-uu+rA\/0<= xr+uu-rA)
 (f5:0<= -d\/0<= -1+d)
 (h4:0<= -z\/0<= -1+z)
 (d6:0<= -i\/0<= -1+i)
 (k2:0<= -e\/0<= -1+e)
 (x7:0<= -2+2*P\/0<= -2*P)
 (f7:0<= d-P\/0<= -2-d+P)
 (E7:0<= -2-d+P\/0<= d-P)
 (e1:0<= -2-yy+g-rC\/0<= yy-g+rC)
 (e9:0<= -yy-g-rC\/0<= -2+yy+g+rC)
 (t0:0<= -1-o\/0<= o)
 (d0:0<= -g\/0<= -1+g)
 (e4:0<= -1+yy-uu\/0<= -yy+uu)
 (j1:0<= -1-2*H-uu\/0<= 2*H+uu)
 (f9:0<= -yy+g-rC\/0<= -2+yy-g+rC)
 (L2:0<= -uu-rA-rB\/0<= -2+uu+rA+rB)
 (m0:0<= -2-yr+rD\/0<= yr-rD)
 (g5:0<= -4-k+2*a+2*rB\/0<= k-2*a-2*rB)
 (c9:0<= -2-R+T\/0<= R-T)
 (l0:0<= -k+R-T\/0<= -2+k-R+T)
 (L4:0<= -k-a+z\/0<= -2+k+a-z)
 (L5:0<= -s\/0<= -1+s)
 (y0:0<= yr-P\/0<= -1-yr+P)
 (L7:0<= -1-d-g\/0<= d+g)
 (L9:0<= k-2*P\/0<= -2-k+2*P)
 (p3:0<= -k-2*P\/0<= -2+k+2*P)
 (M0:0<= -2-k+d+P\/0<= k-d-P)
 (z7:0<= -k-d-P\/0<= -2+k+d+P)
 (f1:0<= -2-uu+rA-rB\/0<= uu-rA+rB)
 (g6:0<= 3*d-P\/0<= -2-3*d+P)
 (h0:0<= -2+xr-uu+rA\/0<= -xr+uu-rA)
 (j7:0<= -2-xr+uu+rA\/0<= xr-uu-rA)
 (k6:0<= -2-yr-rD\/0<= yr+rD)
 (e0:0<= -2-xr+rB\/0<= xr-rB)
 (j8:0<= -2-xr-rB\/0<= xr+rB)
 (F4:0<= -s+4*i\/0<= -1+s-4*i)
 (M6:0<= -l-o+2*i\/0<= -2+l+o-2*i)
 (p9:0<= -R\/0<= -1+R)
 (s4:0<= -yy-3*g-rC\/0<= -2+yy+3*g+rC)
 (N2:0<= -2*d-yy+g-rC\/0<= -2+2*d+yy-g+rC)
 (y2:0<= 2*k-d-P\/0<= -2-2*k+d+P)
 (u6:0<= -k+xr+rB\/0<= -2+k-xr-rB)
 (F5:0<= xr-uu-rA\/0<= -2-xr+uu+rA)
 (C8:0<= -xr+uu-rA\/0<= -2+xr-uu+rA)
 (N6:0<= -a+z-2*P\/0<= -2+a-z+2*P)
 (t6:0<= -k-2*a-2*rB\/0<= -4+k+2*a+2*rB)
 (F7:0<= -a+z-2*T\/0<= -2+a-z+2*T)
 (r4:0<= -k+2*z-2*rB\/0<= -4+k-2*z+2*rB)
 (F8:0<= -4-k-2*z+2*rB\/0<= k+2*z-2*rB)
 (u8:0<= -4-k+2*z+2*rB\/0<= k-2*z-2*rB)
 (u9:0<= -9*d-P\/0<= -2+9*d+P)
 (w6:0<= -d+2*g₁-P\/0<= -2+d-2*g₁+P)
 (p4:0<= -1-w\/0<= w)
 (v0:0<= -a+z-2*R\/0<= -2+a-z+2*R)
 (w7:0<= -2-a-z-2*xr\/0<= a+z+2*xr)
 (l4:0<= -2-uu-rA+rB\/0<= uu+rA-rB)
 (k9:0<= -uu\/0<= -1+uu)
 (r6:0<= -2-l-o+6*i\/0<= l+o-6*i)
 (G1:0<= -2-l-o+4*e\/0<= l+o-4*e)
 (D0:0<= -k+l+o-6*i\/0<= -2+k-l-o+6*i)
 (P8:0<= -rA\/0<= -1+rA)
 (q7:0<= m-P\/0<= -1-m+P)
 (G5:0<= -2-R+T+4*P\/0<= R-T-4*P)
 (G8:0<= -2-k+xr+rB\/0<= k-xr-rB)
 (e8:0<= -H\/0<= -1+H)
 (G9:0<= -rB\/0<= -1+rB)
 (r8:0<= -H-yr\/0<= -1+H+yr)
 (r9:0<= -H-g\/0<= -1+H+g)
 (g9:0<= -1-H-uu\/0<= H+uu)
 (D3:0<= -1-b-uu\/0<= b+uu)
 (n6:0<= -1-m-uu\/0<= m+uu)
 (x1:0<= -4-k+2*o+2*R+2*rA\/0<= k-2*o-2*R-2*rA)
 (j9:0<= 2*d-o\/0<= -1-2*d+o)
 (k3:0<= -2-4*i-R-T\/0<= 4*i+R+T)
 (q2:0<= -m\/0<= -1+m)
 (H6:0<= i-P\/0<= -1-i+P)
 (k0:0<= -2-k\/0<= k)
 (h6:0<= -4-k-2*z-2*rB\/0<= k+2*z+2*rB)
 (y9:0<= -a-3*z\/0<= -2+a+3*z)
 (p5:0<= -a+5*z\/0<= -2+a-5*z)
 (R8:0<= -1+k-d\/0<= -k+d)
 (A8:0<= -2+k-2*d\/0<= -k+2*d)
 (S0:0<= -1+2*k-d\/0<= -2*k+d)
 (S2:0<= -1-d+b\/0<= d-b)
 (r0:0<= -1-d+H\/0<= d-H)
 (I2:0<= -d-2*o-P\/0<= -2+d+2*o+P)
 (D6:0<= -a+3*z\/0<= -2+a-3*z)
 (S3:0<= -a+7*z\/0<= -2+a-7*z)
 (S6:0<= -k-2*o-2*R-2*rA\/0<= -4+k+2*o+2*R+2*rA)
 (l8:0<= -4-k-2*o-2*R+2*rA\/0<= k+2*o+2*R-2*rA)
 (r1:0<= -k-2*o+2*R-2*rA\/0<= -4+k+2*o-2*R+2*rA)
 (p7:0<= -4-k+2*o-2*R+2*rA\/0<= k-2*o+2*R-2*rA)
 (I8:0<= -4-k+2*z-2*rB\/0<= k-2*z+2*rB)
 (T5:0<= -H-P\/0<= -1+H+P)
 (k7:0<= -i+P\/0<= -1+i-P)
 (d7:0<= -k-2*i\/0<= -2+k+2*i)
 (v6:0<= -k-i\/0<= -1+k+i)
 (h7:0<= -d-i\/0<= -1+d+i)
 (B3:0<= -d-e\/0<= -1+d+e)
 (D9:0<= -H+y\/0<= -1+H-y)
 (l9:0<= -2+yy+g-rC\/0<= -yy-g+rC)
 (U7:0<= -2+4*o-xr+rB\/0<= -4*o+xr-rB)
 (E1:0<= -2-3*yr+rD\/0<= 3*yr-rD)
 (U8:0<= -uu+rA-rB\/0<= -2+uu-rA+rB)
 (x6:0<= -R-e\/0<= -1+R+e)
 (B5:0<= -a+z+2*H\/0<= -2+a-z-2*H)
 (E2:0<= -a-z+2*H\/0<= -2+a+z-2*H)
 (j6:0<= -2-k+xr-rB\/0<= k-xr+rB)
 (E4:0<= a-i\/0<= -1-a+i)
 (m3:0<= -w-rA\/0<= -1+w+rA)
 (q4:0<= -m+rC\/0<= -1+m-rC)
 (J4:0<= -R+w\/0<= -1+R-w)
 (M2:0<= z-P\/0<= -1-z+P)
 (z3:0<= b-P\/0<= -1-b+P)
 (g1:0<= -i+H\/0<= -1+i-H)
 (F3:0<= -2-k-2*d\/0<= k+2*d)
 (A1:0<= -1-d-2*g\/0<= d+2*g)
 (N4:0<= -z-i\/0<= -1+z+i)
 (E6:0<= yr-uu\/0<= -1-yr+uu)
 (K3:0<= -xr-uu+rA\/0<= -2+xr+uu-rA)
 (t1:0<= -2-R+T+2*g\/0<= R-T-2*g)
 (h2:0<= -a+o\/0<= -1+a-o)
 (K9:0<= -1-R-g₁\/0<= R+g₁)
 (m4:0<= -a+2*o+z\/0<= -2+a-2*o-z)
 (M3:0<= d-o\/0<= -1-d+o)
 (C6:0<= -2-k-a+z\/0<= k+a-z)
 (A0:0<= -m-y\/0<= -1+m+y)
 (N9:0<= -1-d+rB\/0<= d-rB)
 (y4:0<= -4-k+2*z-6*rB\/0<= k-2*z+6*rB)
 (P3:0<= -4-k-2*o+2*T+2*rA\/0<= k+2*o-2*T-2*rA)
 (F9:0<= -4-k-14*o+2*T+2*rA\/0<= k+14*o-2*T-2*rA)
 (P5:0<= yy-g-rC\/0<= -2-yy+g+rC)
 (s6:0<= 2*a-2*z-2*i\/0<= -2-2*a+2*z+2*i)
 (A5:0<= -H-2*m\/0<= -1+H+2*m)
 (n7:0<= -i+2*P\/0<= -1+i-2*P)
 (q9:0<= -4-k-2*o+2*R+2*rA\/0<= k+2*o-2*R-2*rA)
 (n2:0<= -k+2*o+2*R-2*rA\/0<= -4+k-2*o-2*R+2*rA)
 (t8:0<= -i-P\/0<= -1+i+P)
 (H7:0<= -2-k-2*H\/0<= k+2*H)
 (l1:0<= -1+yr-uu\/0<= -yr+uu)
 (j5:0<= -2-l-o-2*R\/0<= l+o+2*R)
 (R7:0<= -2-l-o-R-T\/0<= l+o+R+T)
 (s0:0<= -2-yr+2*P+rD\/0<= yr-2*P-rD)
 (R9:0<= -k-2*z+6*rB\/0<= -4+k+2*z-6*rB)
 (I4:0<= -a+z+2*g₁\/0<= -2+a-z-2*g₁)
 (B0:0<= -4-2*k\/0<= 2*k)
 (v5:0<= -2-2*o-xr+rB\/0<= 2*o+xr-rB)
 (n9:0<= -i-g\/0<= -1+i+g)
 (h1:0<= -d-g\/0<= -1+d+g)
 (f2:0<= -d+y\/0<= -1+d-y)
 (I6:0<= -k-2*o-2*R+2*rA\/0<= -4+k+2*o+2*R-2*rA)
 (x5:0<= -xr-2*rA+rB\/0<= -2+xr+2*rA-rB)
 (s1:0<= -4-k+2*l+2*T+2*rA\/0<= k-2*l-2*T-2*rA)
 (I7:0<= -2-d+4*i-P\/0<= d-4*i+P)
 (u0:0<= -2+2*i-xr+rB\/0<= -2*i+xr-rB)
 (B2:0<= -1-e+rB\/0<= e-rB)
 (s8:0<= -1-T-m\/0<= T+m)
 (I9:0<= -4-3*k+2*o+2*R+2*rA\/0<= 3*k-2*o-2*R-2*rA)
 (U2:0<= -xr-3*yr+rC-rE\/0<= -2+xr+3*yr-rC+rE)
 (J0:0<= -4-k-6*o-2*R+2*rA\/0<= k+6*o+2*R-2*rA)
 (U5:0<= -d+g₁\/0<= -1+d-g₁)
 (s9:0<= -1-i-w\/0<= i+w)
 (J1:0<= -1-i+rA\/0<= i-rA)
 (y1:0<= -2*T-xr-rB\/0<= -2+2*T+xr+rB)
 (D1:0<= -2*R-xr+rB\/0<= -2+2*R+xr-rB)
 (B6:0<= -k+2*o-2*T-2*rA\/0<= -4+k-2*o+2*T+2*rA)
 (J5:0<= -k-2*o+2*T-2*rA\/0<= -4+k+2*o-2*T+2*rA)
 (u7:0<= -m+xr\/0<= -1+m-xr)
 (v1:0<= -yr+2*uu+rD\/0<= -2+yr-2*uu-rD)
 (f8:0<= -k-4*H-yr-rD\/0<= -2+k+4*H+yr+rD)
 (J6:0<= -1-R-xr\/0<= R+xr)
 (f3:0<= -2-3*yy+g-rC\/0<= 3*yy-g+rC)
 (k8:0<= -d+2*R-P\/0<= -2+d-2*R+P)
 (p2:0<= -1-m-zz\/0<= m+zz)
 (K2:0<= -b-g\/0<= -1+b+g)
 (j4:0<= -g₁\/0<= -1+g₁)
 (K7:0<= -k+2*o-2*R+2*rA\/0<= -4+k-2*o+2*R-2*rA)
 (u3:0<= -2*s-xr-rB\/0<= -2+2*s+xr+rB)
 (F0:0<= -2-k-yy+g-rC\/0<= k+yy-g+rC)
 (w0:0<= -2-yy+g+rC\/0<= yy-g-rC)
 (F1:0<= -g-y\/0<= -1+g+y)
 (t4:0<= 2*g₁-P\/0<= -1-2*g₁+P)
 (w3:0<= 3*yy-g-rC\/0<= -2-3*yy+g+rC)
 (s3:0<= -k-g\/0<= -1+k+g)
 (z8:0<= -1-d+3*R\/0<= d-3*R)
 (w4:0<= -R-P\/0<= -1+R+P)
 (z9:0<= -d-2*T-P\/0<= -2+d+2*T+P)
 (M7:0<= -k-2*a+4*o-2*rB\/0<= -4+k+2*a-4*o+2*rB)
 (M9:0<= -2*yy-xr-rB\/0<= -2+2*yy+xr+rB)
 (N1:0<= -2-R+7*T\/0<= R-7*T)
 (C7:0<= -1-R-yr\/0<= R+yr)
 (q0:0<= k-yy-g-rC\/0<= -2-k+yy+g+rC)
 (F6:0<= -k+2*z+4*g-2*rB\/0<= -4+k-2*z-4*g+2*rB)
 (P0:0<= -yy-g+2*P-rC\/0<= -2+yy+g-2*P+rC)
 (t7:0<= -g+g₁\/0<= -1+g-g₁)
 (n0:0<= -o-g₁\/0<= -1+o+g₁)
 (A3:0<= yy-P\/0<= -1-yy+P)
 (q1:0<= -2-R+T+2*g₁\/0<= R-T-2*g₁)
 (P9:0<= 1-g\/0<= -2+g)
 (Q0:0<= yr-zz\/0<= -1-yr+zz)
 (D2:0<= -s+i\/0<= -1+s-i)
 (j3:0<= -a+z+2*m\/0<= -2+a-z-2*m)
 (Q6:0<= k+2*o+2*R+2*rA\/0<= -4-k-2*o-2*R-2*rA)
 (R0:0<= -4-k+2*o-4*i-2*R+2*rA\/0<= k-2*o+4*i+2*R-2*rA)
 (A7:0<= -2-l-d+o+P\/0<= l+d-o-P)
 (x3:0<= -2-l-2*s+o\/0<= l+2*s-o)
 (l7:0<= -1-o-g₁\/0<= o+g₁)
 (h8:0<= -k-2*a+4*xr-2*rB\/0<= -4+k+2*a-4*xr+2*rB)
 (I3:0<= -o-i\/0<= -1+o+i)
 (I5:0<= -1-s+y\/0<= s-y)
 (T0:0<= -4-k+10*o+2*T+2*rA\/0<= k-10*o-2*T-2*rA)
 (T4:0<= -1-s-R\/0<= s+R)
 (l2:0<= -1-s-T\/0<= s+T)
 (B4:0<= -1-a+i\/0<= a-i)
 (T9:0<= -k-4*s-2*o-2*T-2*rA\/0<= -4+k+4*s+2*o+2*T+2*rA)
 (U0:0<= -k-4*s-2*o-2*R-2*rA\/0<= -4+k+4*s+2*o+2*R+2*rA)
 (U3:0<= -4-k+4*d-2*o-2*T-2*rA\/0<= k-4*d+2*o+2*T+2*rA)
 (V0:0<= -k-2*i+R-T\/0<= -2+k+2*i-R+T)
 (K5:0<= -1+o-H\/0<= -o+H)
 (l5:0<= -4-k-2*z-2*xr\/0<= k+2*z+2*xr)
 (w9:0<= -l+o-2*H\/0<= -2+l-o+2*H)
 (L0:0<= -s+2*m\/0<= -1+s-2*m)
 (t2:0<= -2-yy+g-2*y-rC\/0<= yy-g+2*y+rC)
 (x9:0<= -H+P\/0<= -1+H-P)
 (z6:0<= 1-s-rC\/0<= -2+s+rC)
 (C4:0<= -1-d-yy\/0<= d+yy)
 (t5:0<= -2-k-d+2*o-P\/0<= k+d-2*o+P)
 (y3:0<= -4-k+14*o+2*T+2*rA\/0<= k-14*o-2*T-2*rA)
 (N5:0<= -4-3*k+2*o+2*T+2*rA\/0<= 3*k-2*o-2*T-2*rA)
 (r5:0<= -z-yy\/0<= -1+z+yy)
 (n1:0<= -R-xr\/0<= -1+R+xr)
 (r7:0<= -2-R+T+4*m\/0<= R-T-4*m)
 (v2:0<= -d+4*i-xr-P-rB\/0<= -2+d-4*i+xr+P+rB)
 (H0:0<= -z-g₁\/0<= -1+z+g₁)
 (D4:0<= -4-k+2*o+2*T+8*g₁+2*rA\/0<= k-2*o-2*T-8*g₁-2*rA)
 (R3:0<= -4-k+12*d-2*o+2*R+2*rA\/0<= k-12*d+2*o-2*R-2*rA)
 (R6:0<= -4-5*k+2*o+2*T+2*rA\/0<= 5*k-2*o-2*T-2*rA)
 (I1:0<= -2-l+o+4*e\/0<= l-o-4*e)
 (n8:0<= g-e\/0<= -1-g+e)
 (p6:0<= -i+2*g\/0<= -1+i-2*g)
 (S4:0<= -2-xr-2*P-rB\/0<= xr+2*P+rB)
 (x4:0<= -k-2*a+2*rB\/0<= -4+k+2*a-2*rB)
 (m7:0<= yy+g-rC\/0<= -2-yy-g+rC)
 (z2:0<= 3*yy+g-rC\/0<= -2-3*yy-g+rC)
 (B1:0<= -3*uu-rA-rB\/0<= -2+3*uu+rA+rB)
 (T1:0<= -k-2*s-yy-g-rC\/0<= -2+k+2*s+yy+g+rC)
 (T3:0<= -1+i-rB\/0<= -i+rB)
 (U9:0<= -1-l+d\/0<= l-d)
 (u1:0<= -2-k-l+2*a-o\/0<= k+l-2*a+o)
 (p0:0<= -R-g₁\/0<= -1+R+g₁)
 (K8:0<= -4-k+8*s+2*o+2*R+2*rA\/0<= k-8*s-2*o-2*R-2*rA)
 (K0:0<= -1-H-w\/0<= H+w)
 (J9:0<= -2-yy-g+2*y-rC\/0<= yy+g-2*y+rC)
 (v9:0<= -w-rC\/0<= -1+w+rC)
 (C1:0<= -o-3*P\/0<= -1+o+3*P)
 (q5:0<= -2+a+d+z+P\/0<= -a-d-z-P)
 (z5:0<= -2-l-o-2*H\/0<= l+o+2*H)
 (M4:0<= -1-zz+2*rC\/0<= zz-2*rC)
 (q6:0<= -2+k-2*zz\/0<= -k+2*zz)
 (v3:0<= -yy+g-2*e-rC\/0<= -2+yy-g+2*e+rC)
 (y6:0<= -xr+uu+rA\/0<= -2+xr-uu-rA)
 (Q2:0<= -2-2*o-yr-rD\/0<= 2*o+yr+rD)
 (G4:0<= -2-4*d-yr-rD\/0<= 4*d+yr+rD)
 (G7:0<= 2*k-xr-rB\/0<= -2-2*k+xr+rB)
 (Q4:0<= -k+2*o+2*R+2*rA\/0<= -4+k-2*o-2*R-2*rA)
 (y7:0<= -2-k+xr-uu+rA\/0<= k-xr+uu-rA)
 (H2:0<= -R+T+2*g\/0<= -2+R-T-2*g)
 (R1:0<= -R+T+2*y\/0<= -2+R-T-2*y)
 (H4:0<= -2-l+o+4*y\/0<= l-o-4*y)
 (l3:0<= -1-i+rB\/0<= i-rB)
 (m6:0<= -2+2*i-yy+g-rC\/0<= -2*i+yy-g+rC)
 (z1:0<= -a-z-4*yy-yr-rD\/0<= -2+a+z+4*yy+yr+rD)
 (t9:0<= -1-g+m\/0<= g-m)
 (D7:0<= -1-i+rC\/0<= i-rC)
 (S8:0<= -k-2*l-4*o-2*T+2*rA\/0<= -4+k+2*l+4*o+2*T-2*rA)
 (S9:0<= k+2*z+2*xr\/0<= -4-k-2*z-2*xr)
 (T7:0<= -1+H-zz\/0<= -H+zz)
 (T8:0<= -k-2*a+4*o-2*xr\/0<= -4+k+2*a-4*o+2*xr)
 (U1:0<= -2*k-2*T\/0<= -2+2*k+2*T)
 (J3:0<= yr-g₁\/0<= -1-yr+g₁)
 (L1:0<= -4+k-2*o-2*R-2*rA\/0<= -k+2*o+2*R+2*rA)
 (m5:0<= -2-l+o+4*P\/0<= l-o-4*P)
 (G0:0<= -2-d+R-T-P\/0<= d-R+T+P)
 (J8:0<= -k-2*o-4*i-2*R-2*rA\/0<= -4+k+2*o+4*i+2*R+2*rA)
 (B8:0<= -2-k-xr-3*rB\/0<= k+xr+3*rB)
 (u2:0<= 2*d-rA\/0<= -1-2*d+rA)
 (m8:0<= -d+H\/0<= -1+d-H)
 (r3:0<= -1-i+y\/0<= i-y)
 (K4:0<= -1-i+e\/0<= i-e)
 (K6:0<= -k-2*o+xr+rB\/0<= -2+k+2*o-xr-rB)
 (E9:0<= z-g\/0<= -1-z+g)
 (t3:0<= -1-2*d-R\/0<= 2*d+R)
 (P1:0<= -i-2*P\/0<= -1+i+2*P)
 (n5:0<= -i-2*g\/0<= -1+i+2*g)
 (x0:0<= 2*d-R+T\/0<= -2-2*d+R-T)
 (R2:0<= -l+o-yr+2*zz-rD\/0<= -2+l-o+yr-2*zz+rD)
 (D5:0<= -1+a-w\/0<= -a+w)
 (q3:0<= -xr+2*P-rB\/0<= -2+xr-2*P+rB)
 (H8:0<= -4-k+2*a+8*P+2*rB\/0<= k-2*a-8*P-2*rB)
 (H9:0<= -k-10*a-2*rB\/0<= -4+k+10*a+2*rB)
 (z0:0<= -2+2*i-uu-rA+rB\/0<= -2*i+uu+rA-rB)
 (n3:0<= uu-g₁\/0<= -1-uu+g₁)
 (p8:0<= -2*k-g₁\/0<= -1+2*k+g₁)
 (N8:0<= 2*o-yy+g-rC\/0<= -2-2*o+yy-g+rC)
 (P4:0<= -1-3*i-R\/0<= 3*i+R)
 (v7:0<= -1-H+g\/0<= H-g)
 (y8:0<= -2-k+xr+uu+rA\/0<= k-xr-uu-rA)
 (B9:0<= -yy-g-xr+3*yr-rE\/0<= -2+yy+g+xr-3*yr+rE)
 (E8:0<= -k+2*a+2*rB\/0<= -4+k-2*a-2*rB)
 (C0:0<= -k+xr-3*uu-rA\/0<= -2+k-xr+3*uu+rA)
 (x8:0<= -k-2*i+xr-rB\/0<= -2+k+2*i-xr+rB)
 (L3:0<= -i-uu\/0<= -1+i+uu)
 (w2:0<= -1+g-g₁\/0<= -g+g₁)
 (s5:0<= -1+k-m\/0<= -k+m)
 (C5:0<= -1+s-m\/0<= -s+m)
 (M5:0<= -k+2*zz\/0<= -2+k-2*zz)
 (j2:0<= -k+6*z+2*rB\/0<= -4+k-6*z-2*rB)
 (m1:0<= -2+a-2*o-z\/0<= -a+2*o+z)
 (N0:0<= -2-xr+4*g₁-rB\/0<= xr-4*g₁+rB)
 (u5:0<= -2-d-2*R-P\/0<= d+2*R+P)
 (N7:0<= -k+xr-2*rA-rB\/0<= -2+k-xr+2*rA+rB)
 (P2:0<= -1-g₁+2*rB\/0<= g₁-2*rB)
 (C9:0<= -xr-uu+2*P-rA\/0<= -2+xr+uu-2*P+rA)
 (w8:0<= -xr+4*g₁-rB\/0<= -2+xr-4*g₁+rB)
 (A4:0<= -g+2*rA\/0<= -1+g-2*rA)
 (G6:0<= -2-k+2*d+2*P\/0<= k-2*d-2*P)
 (Q8:0<= -k-T\/0<= -1+k+T)
 (Q9:0<= -4-k+2*d-2*z+2*P+2*rB\/0<= k-2*d+2*z-2*P-2*rB)
 (q8:0<= -1-yr-uu\/0<= yr+uu)
 (x2:0<= -w-y\/0<= -1+w+y)
 (H3:0<= 2*e-g₁\/0<= -1-2*e+g₁)
 (H5:0<= -1+k-s\/0<= -k+s)
 (v4:0<= -2-k+d-2*R+P\/0<= k-d+2*R-P)
 (R4:0<= -2-d+2*g₁-P\/0<= d-2*g₁+P)
 (s7:0<= -d+4*y-P\/0<= -2+d-4*y+P)
 (I0:0<= -1-2*a-d\/0<= 2*a+d)
 (S7:0<= -2-k+d+2*g₁+P\/0<= k-d-2*g₁-P)
 (T2:0<= -k+R-T+4*y\/0<= -2+k-R+T-4*y)
 (E0:0<= -k+4*g₁\/0<= -2+k-4*g₁)
 (J2:0<= -a+rB\/0<= -1+a-rB)
 (V1:0<= -k+2*d+2*P\/0<= -2+k-2*d-2*P)
 (L6:0<= -1+2*o-xr\/0<= -2*o+xr)
 (F2:0<= -2+k-3*d-P\/0<= -k+3*d+P)
 (A6:0<= -1-g₁+rC\/0<= g₁-rC)
 (R5:0<= -k-2*a+2*xr-4*g₁\/0<= -4+k+2*a-2*xr+4*g₁)
 (z4:0<= -4-k-2*a+2*xr-4*g₁\/0<= k+2*a-2*xr+4*g₁)
 (u4:0<= -4-k-2*z+4*P+2*rB\/0<= k+2*z-4*P-2*rB)
 (w1:0<= -k+2*d+R-T\/0<= -2+k-2*d-R+T)
 (C2:0<= -2*s+2*R-2*T\/0<= -2+2*s-2*R+2*T)
 (C3:0<= -2*k+2*xr\/0<= -2+2*k-2*xr)
 (L8:0<= -1-zz+3*g₁\/0<= zz-3*g₁)
 (M1:0<= -k+4*i+xr-rB\/0<= -2+k-4*i-xr+rB)
 (M8:0<= -4-k-2*z+4*P-2*rB\/0<= k+2*z-4*P+2*rB)
 (N3:0<= -l-o+8*g₁\/0<= -2+l+o-8*g₁)
 (w5:0<= -1+2*z-g₁\/0<= -2*z+g₁)
 (A2:0<= -2-2*k-2*R-2*T-2*g₁\/0<= 2*k+2*R+2*T+2*g₁)
 (y5:0<= z-rB\/0<= -1-z+rB)
 (P7:0<= -k-2*d-R-T\/0<= -2+k+2*d+R+T)
 (G2:0<= k-3*d-P\/0<= -2-k+3*d+P)
 (G3:0<= -1+2*y-g₁\/0<= -2*y+g₁)
 (Q3:0<= H-uu\/0<= -1-H+uu)
 (Q5:0<= -2-d+xr-3*P+rB\/0<= d-xr+3*P-rB)
 (j0:0<= -d-yr\/0<= -1+d+yr)
 (Q7:0<= -d-2*g₁\/0<= -1+d+2*g₁)
 (H1:0<= -d+2*H-P\/0<= -2+d-2*H+P)
 (A9:0<= -z-2*w\/0<= -1+z+2*w)
 (S5:0<= -1+zz-g₁\/0<= -zz+g₁)
 (n4:0<= -1-y+rA\/0<= y-rA)
 (r2:0<= -b-y\/0<= -1+b+y)
 (D8:0<= -1-w-y\/0<= w+y)
 (T6:0<= -k-d-R-T-P\/0<= -2+k+d+R+T+P)
 (U4:0<= -4-k+2*a+4*g₁+2*rB\/0<= k-2*a-4*g₁-2*rB)
 (U6:0<= a-2*o-z\/0<= -2-a+2*o+z)
 (E3:0<= -d+z\/0<= -1+d-z)
 (P6:0<= -k+l+o-2*g₁\/0<= -2+k-l-o+2*g₁)
 (Q1:0<= -2-k+xr+3*uu-rA\/0<= k-xr-3*uu+rA)
 (m2:0<= -2-k+l-o-2*H\/0<= k-l+o+2*H)
 (S1:0<= -k-R-T+2*e\/0<= -2+k+R+T-2*e):0<=7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P:=by
 by_contra! he
 have f:7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P<= -1:=by clear * - he;omega
 rcases J with J|J
 .obtain a3|a3:=a3
  .obtain a2|a2:=a2
   .exact uBXp f L V E5 F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h Q p e7 h9 I a5 A c8 k1 a1 G b6 q x b0 r d3 b8 a6 a8 K t c1 S u B c N D a4 b1 a7 c4 n b3 b4 E g2 d8 b9 a3 b7 f0 C M f6 Xh k4 d2 c6 e5 W e6 U v h5 d1 b5 V3 V2 J g0 g4 d5 l6 c7 p1 g8 f4 a2 e3 s2 f5 d6 k2 x7 f7 E7 e1 e9 d0 e4 j1 f9 m0 g5 c9 L4 L5 L7 p3 z7 f1 h0 j7 k6 e0 j8 p9 y2 C8 N6 t6 F7 r4 u8 u9 v0 l4 k9 r6 q7 G8 e8 n6 x1 j9 k3 q2 k0 y9 p5 R8 S0 r0 I2 S6 l8 r1 p7 I8 k7 d7 v6 h7 D9 U7 x6 E2 m3 J4 z3 g1 C6 A0 N9 y4 F9 s6 A5 q9 n2 t8 H7 j5 s0 I4 B0 n9 u0 I9 U2 J0 y1 B6 J5 v1 f8 J6 k8 p2 u3 s3 z8 z9 M9 N1 C7 q0 F6 A3 q1 D2 j3 Q6 R0 A7 x3 l7 h8 I5 T0 T9 U0 U3 K5 l5 w9 L0 z6 C4 t5 y3 n1 v2 H0 D4 R3 p6 x4 m7 T1 U9 u1 K8 J9 q5 z5
   .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
      (bR 15 (bR 7 (bR 3 (bR 1 (lR k) (bR 2 (lR l) (lR s))) (bR 5 (bR 4 (lR a) (lR d)) (bR 6 (lR o) (lR z)))) (bR 11 (bR 9 (bR 8 (lR i) (lR b)) (bR 10 (lR yy) (lR R))) (bR 13 (bR 12 (lR H) (lR T)) (bR 14 (lR w) (lR g))))) (bR 23 (bR 19 (bR 17 (bR 16 (lR e) (lR m)) (bR 18 (lR π₀) (lR xr))) (bR 21 (bR 20 (lR yr) (lR uu)) (bR 22 (lR zz) (lR y)))) (bR 27 (bR 25 (bR 24 (lR g₁) (lR zd)) (bR 26 (lR P) (lR rA))) (bR 29 (bR 28 (lR rB) (lR rC)) (bR 30 (lR rD) (lR rE))))))
      (bR 43 (bR 21 (bR 10 (bR 5 (bR 2 (bR 1 (lR (gF xV7)) (lR (gF xV8))) (bR 3 (lR (gF (aE (dE 7) xV15))) (bR 4 (lR (gF (sE (kE 1) xV15))) (lR (gF xV11))))) (bR 7 (bR 6 (lR (gF (sE (sE (kE 1) xV7) xV11))) (lR (gF (aE (dE 11) xV15)))) (bR 8 (lR (gF xV3)) (bR 9 (lR (gF (sE xV3 xV6))) (lR (gF xV6)))))) (bR 15 (bR 12 (bR 11 (lR (gF (sE (kE 1) xV6))) (lR (gF xV16))) (bR 13 (lR (gF (sE (aE (cE 2 5) (cE 4 14)) xV16))) (bR 14 (lR (gF (sE (aE xV0 (cE 2 7)) xV16))) (lR (gF (aE xV0 (cE 2 7))))))) (bR 18 (bR 16 (lR (gF (aE (mE (-2) xV4) xV5))) (bR 17 (lR (gF (sE (aE (kE 1) (cE 2 4)) xV5))) (lR (gF (sE (kE 1) xV22))))) (bR 19 (lR (gF xV23)) (bR 20 (lR (gF (aE (aE (aE (dE 3) (cE 2 5)) xV7) xV22))) (lR (gF xV24))))))) (bR 32 (bR 26 (bR 23 (bR 22 (lR (gF xV9)) (lR (oF (gF (dE 14)) (gF (dE 9))))) (bR 24 (lR (gF (aE (dE 4) xV25))) (bR 25 (lR (gF (aE xV4 xV25))) (lR (gF (aE (aE xV0 (cE 3 7)) xV12)))))) (bR 29 (bR 27 (lR (gF (aE (aE (kE 1) (cE 4 12)) xV17))) (bR 28 (lR (oF (gF (sE (aE xV3 (cE 3 7)) xV17)) (oF (gF (sE (aE (sE (cE 4 7) xV15) (cE 4 16)) xV17)) (gF (sE (sE (aE (aE (sE (cE 2 3) (cE 2 5)) (cE 2 7)) (cE 2 16)) xV17) xV22))))) (lR (gF (aE (aE (mE (-2) xV1) (cE 4 7)) (cE 3 16)))))) (bR 30 (lR (oF (gF (sE (aE (cE 2 5) (cE 4 14)) (cE 3 16))) (pF (gF (aE (sE (aE (aE (sE xV3 xV5) xV7) (cE 2 10)) (cE 2 14)) xV16)) (gF (sE (aE (sE (sE (aE (dE 3) xV5) xV7) (cE 2 10)) (cE 2 14)) xV16))))) (bR 31 (lR (oF (gF (dE 15)) (oF (pF (gF (dE 14)) (gF (dE 22))) (pF (gF (aE (nE (kE 1)) xV14)) (gF (aE (nE (kE 1)) xV22)))))) (lR (oF (gF (dE 15)) (oF (pF (gF (dE 23)) (gF (sE (cE 2 4) xV5))) (pF (gF (aE (nE (kE 1)) xV23)) (gF (aE (sE (nE (kE 1)) (cE 2 4)) xV5)))))))))) (bR 37 (bR 34 (bR 33 (lR (oF (gF (sE (aE (sE xV3 xV7) xV15) xV16)) (gF (aE (sE (aE (sE (nE (kE 2)) xV3) xV7) xV15) xV16)))) (lR (oF (gF (dE 2)) (oF (gF (sE (sE (dE 2) xV10) xV24)) (gF (sE (sE (dE 2) xV12) xV23)))))) (bR 35 (lR (oF (gF (dE 14)) (gF (aE (sE (aE (sE (aE xV3 (cE 2 4)) xV7) xV15) xV16) (cE 4 23))))) (bR 36 (lR (oF (gF (aE (sE (sE xV0 (cE 2 3)) (cE 4 10)) (cE 4 11))) (gF (sE (aE (sE (aE xV0 xV1) xV5) (cE 4 11)) (cE 2 14))))) (lR (gF (aE (sE (aE (aE (dE 0) (cE 2 3)) (cE 4 10)) (cE 4 11)) (cE 2 18))))))) (bR 40 (bR 38 (lR (gF (sE (aE (sE (sE xV0 (cE 2 3)) (cE 4 10)) (cE 4 11)) (cE 2 18)))) (bR 39 (lR (gF (aE (sE (aE (sE (aE xV1 (cE 2 3)) xV5) (cE 4 10)) (cE 2 14)) (cE 2 19)))) (lR (gF (sE (aE (sE (aE (sE (dE 1) (cE 2 3)) xV5) (cE 4 10)) (cE 2 14)) (cE 2 19)))))) (bR 41 (lR (gF (aE (sE (sE (aE (sE xV3 xV5) (cE 2 10)) xV12) (cE 2 14)) xV20))) (bR 42 (lR (gF (sE (aE (aE (sE (aE (dE 3) xV5) (cE 2 10)) xV12) (cE 2 14)) xV20))) (lR (gF (aE (sE (aE (sE (sE xV3 xV5) xV9) xV10) xV14) xV21))))))))) (bR 65 (bR 54 (bR 48 (bR 45 (bR 44 (lR (oF (gF (aE (dE 18) xV19)) (gF xV19))) (lR (gF (dE 18)))) (bR 46 (lR (oF (gF (sE xV20 xV21)) (gF (aE (dE 19) xV20)))) (bR 47 (lR (oF (gF (sE xV19 xV20)) (gF (sE xV19 xV21)))) (lR (gF (aE (kE 1) xV13)))))) (bR 51 (bR 49 (lR (oF (gF (aE (aE (kE 1) xV13) xV18)) (gF (sE (aE (aE (kE 1) xV13) xV19) xV21)))) (bR 50 (lR (gF (aE (sE (aE (sE (sE (aE (aE (sE (sE (cE 6 0) (cE 4 1)) (cE 2 2)) xV3) (cE 11 4)) (cE 4 5)) xV6) (cE 28 7)) (cE 6 8)) (cE 3 25)))) (lR (gF xV26)))) (bR 52 (lR (gF (sE (kE 1) xV26))) (bR 53 (lR (gF xV27)) (lR (gF (sE (kE 1) xV27))))))) (bR 59 (bR 56 (bR 55 (lR (gF xV28)) (lR (gF (sE (kE 1) xV28)))) (bR 57 (lR (oF (gF (aE (aE xV13 xV19) xV27)) (gF (aE (sE (aE xV13 xV19) xV21) xV28)))) (bR 58 (lR (gF xV29)) (lR (gF (sE (kE 1) xV29)))))) (bR 62 (bR 60 (lR (oF (gF (aE (aE xV13 xV18) xV29)) (gF (aE (sE (aE xV13 xV19) xV21) xV28)))) (bR 61 (lR (gF (dE 0))) (lR (oF (gF (sE (nE (kE 1)) xV4)) (gF xV4))))) (bR 63 (lR (oF (gF (dE 25)) (gF (aE (nE (kE 1)) xV25)))) (bR 64 (lR (gF (sE (aE (nE (kE 2)) xV10) xV12))) (lR (oF (gF (dE 4)) (gF (aE (nE (kE 1)) xV4))))))))) (bR 76 (bR 70 (bR 67 (bR 66 (lR (oF (gF (dE 7)) (gF (aE (nE (kE 1)) xV7)))) (lR (oF (gF (sE (aE (sE (nE (kE 2)) xV9) xV14) xV28)) (gF (aE (sE xV9 xV14) xV28))))) (bR 68 (lR (oF (gF (sE (nE (kE 1)) xV5)) (gF xV5))) (bR 69 (lR (oF (gF (sE (aE (dE 9) xV14) xV28)) (gF (aE (sE (aE (nE (kE 2)) xV9) xV14) xV28)))) (lR (oF (gF (sE (sE (dE 9) (cE 3 14)) xV28)) (gF (aE (aE (aE (nE (kE 2)) xV9) (cE 3 14)) xV28))))))) (bR 73 (bR 71 (lR (oF (gF (aE (sE (sE (nE (kE 4)) xV0) (cE 2 6)) (cE 2 27))) (gF (sE (aE xV0 (cE 2 6)) (cE 2 27))))) (bR 72 (lR (oF (gF (aE (sE (sE (nE (kE 2)) xV1) xV5) (cE 4 15))) (gF (sE (aE xV1 xV5) (cE 4 15))))) (lR (oF (gF (sE (nE (kE 2)) xV0)) (gF xV0))))) (bR 74 (lR (oF (gF (sE (dE 4) xV7)) (gF (aE (aE (nE (kE 1)) xV4) xV7)))) (bR 75 (lR (oF (gF (sE (aE (aE (nE (kE 2)) xV9) xV14) xV28)) (gF (aE (sE (dE 9) xV14) xV28)))) (lR (oF (gF (sE (sE (nE (kE 2)) xV0) (cE 2 4))) (gF (aE xV0 (cE 2 4))))))))) (bR 81 (bR 78 (bR 77 (lR (oF (gF (sE (aE (sE (sE (nE (kE 2)) xV0) xV9) xV14) xV28)) (gF (aE (sE (aE xV0 xV9) xV14) xV28)))) (lR (oF (gF (aE (aE (sE (nE (kE 2)) xV1) xV5) (cE 4 15))) (gF (sE (sE xV1 xV5) (cE 4 15)))))) (bR 79 (lR (oF (gF (sE (sE (sE (nE (kE 2)) xV18) (cE 2 25)) xV27)) (gF (aE (aE xV18 (cE 2 25)) xV27)))) (bR 80 (lR (oF (gF (sE (sE (sE (nE (kE 2)) (cE 2 5)) xV19) xV29)) (gF (aE (aE (cE 2 5) xV19) xV29)))) (lR (oF (gF (sE (sE (sE (nE (kE 2)) (cE 4 4)) xV19) xV29)) (gF (aE (aE (cE 4 4) xV19) xV29))))))) (bR 84 (bR 82 (lR (oF (gF (sE (sE (cE 2 0) xV18) xV27)) (gF (aE (aE (sE (nE (kE 2)) (cE 2 0)) xV18) xV27)))) (bR 83 (lR (oF (gF (aE (aE (dE 10) xV12) (cE 2 22))) (gF (sE (sE (aE (nE (kE 2)) xV10) xV12) (cE 2 22))))) (lR (oF (gF (sE (sE (sE (sE (dE 3) xV6) (cE 4 9)) xV19) xV29)) (gF (aE (aE (aE (aE (aE (nE (kE 2)) xV3) xV6) (cE 4 9)) xV19) xV29)))))) (bR 85 (lR (oF (gF (aE (sE (sE (sE (dE 0) (cE 2 1)) (cE 4 5)) (cE 2 12)) (cE 2 26))) (gF (sE (aE (aE (aE (aE (nE (kE 4)) xV0) (cE 2 1)) (cE 4 5)) (cE 2 12)) (cE 2 26))))) (bR 86 (lR (oF (gF (aE (aE xV0 (cE 2 6)) (cE 2 18))) (gF (sE (sE (sE (nE (kE 4)) xV0) (cE 2 6)) (cE 2 18))))) (lR (ProximityPrize.SubmissionBinaryLower.IntSum67.Formula.le (aE (aE (aE (sE (aE (aE (sE (sE (sE (cE 7 0) (cE 3 1)) (cE 6 2)) xV4) (cE 2 5)) (cE 24 7)) (cE 2 10)) (cE 2 11)) (cE 2 13)) (cE 3 25)) (nE (kE 1)))))))))))
      (jP 33 (jP 46 (jP 56 (wGo 0xc05bfa78c2383b5f046170a401c2e2a0e38ffd3d95821f) (jP 30 (jP 67 jGAkG (jP 68 (wCg 0x595c70703280b010305e6c82231bffe03d593997043f) (wDF 0x5e7b309290d0322204801f0ee6eff8195ad7043f))) (jP 30 (jP 68 (wY2 0x1824fe46f0acfd06f8703a60be490682f0ab828ddffe5fad9c4803bc) (jD 529940 0x17af2c34e2ce80c383ac17860206127156095bbfe75cf6cc43d)) (wBX 0xbd9982f02daf02c583030380b34161c4e3ff25ecb89fe)))) (wHn 0xd9de64b12b5c0a2b0904826053108c70747f6cb043f)) (jP 33 (wJ8 0x9b36f4c429c239c26c0880b176014228470d887cf17fb043f) (jP 46 (jP 30 (jP 56 (wAd 0x35b847cdc3047039b2c044aac45ca01c1706d828e47f93cc562b7e) (jP 35 (jD 1885832 0x1a160904ec5a1645a140685839c8e77bf34209a17de) (jP 67 jGAkG (jP 68 (wEE 0x2ca6383819405f02060bc5724460ccdeff01eac9ccb8a7e) (wBX 0xb308f66125215c08189722400f82b37bfc0cad6b897e))))) (jP 31 (jP 70 (wFj 0x1982469bbfd35f) (jP 65 (jP 56 jGAkH (jP 35 (jD 394887 0x18522689059c3ffba23) (jP 30 (jP 43 (jP 68 jGAkI jGAkJ) (jP 27 (jP 68 jGAkK jGAkL) (jP 34 jGSl (jP 27 jGAkM (jP 48 jGAkN (jP 61 (wCg 0x5911c24a42b8162c1818388c04811c4fed99b017043f) (jP 69 (jP 29 jGAkO jGAkP) (wOs 0x1019f420f0a2b046f410412893a8a31379e378e1457911881ff)))))))) (wCr 0xb28933305301adac058b07017060e3e38bfad1929a805712fe)))) (wC 0x83ec04882))) (jP 56 (jP 27 (wCg 0x2b64e6606500e0602cb7160341118e5ff2732e5db) (jP 70 (wDd 0x80b7e9af306a053816ab9618718e1ac3337be8ee9d8b821f) (jP 72 (wCG 0x2b6b6065014e02cab8b06130ab0666efea853727317043f) (jP 65 jGAkH (jP 27 (jP 81 (jP 43 (jP 34 (wBT 0x200b7ca65b827380a7808308ec48445915309048e4fcb3d0cc1d821f) (jP 22 (wFP 0x2d5ca294f0948b08787337bf1b30e95a976) (jP 64 (jP 66 (jP 48 jGAkQ jGAkR) (jP 31 (jP 45 jGkQ (wY3 0x5a47d6df0682d3284d2643e6ddff5c301eb06f05f3c95e0d74e82452aec)) (wP9 0x2f71e8dc0ac58afc1c0a750ff6f7f81f2693c2ad3b8480ba3ac))) (wCs 0x1019f4c26a0a22a8c6917266235c2828ddf82aee5344d2b821f)))) (jP 34 jGSl (jP 22 (wDF 0x2ca5890494f0c22c20e87337bf0d4cc95a976) (jP 64 (jP 66 (jP 48 jGAkQ jGAkR) (jP 31 (jP 45 jGkQ (wbc 0x2df93ebaae5e1a16b289a991f36eff5c607ac3785f795786bce848cab059f)) (jD 534037 0x5ee0d22b1f02b162bf07029d43fdbdfe07c9e4f0b93b8480ba3ac))) (wE7 0x1019f4c2263a0a22a8c6917266235c2828ddf82aee5344d2b821f))))) (wJ 0x45131a98b1090)) (wBh 0xd6e4f3381ca20a206026021a60bc001a0de8e397fe4f32f2a3b)))))) (jP 31 (jP 61 (wSW 0x61303804713ff74bf) (jP 66 (wFQ 0x19f8aad0e09b3084b25926902c166fff22d14ec5821f) (jP 45 jGkQ (jP 30 (jP 43 (jP 68 jGAkI jGAkJ) (jP 27 (jP 68 jGAkK jGAkL) (jP 27 jGAkM (jP 48 jGAkN (jP 34 jGSl (jP 69 (jP 29 jGAkO jGAkP) (jD 529936 0xf66614541561949592031f37dfea67561016fc))))))) (jP 70 (wEE 0x3c82b520e046cc10484b124ab1ac0f37bf88591273162de) (jP 27 (wBo 0x280f7d88d3615e08f1013c119586011c2036631d8def8b6d2bf2392f2401bf) (jP 72 (wBo 0x603dee254b87c16d9e16270a8178285cca27612cddff049ae9f62f2f01ef) (jP 34 (wA 0x84483c) (jP 22 (wA 0x82c83c) (jP 74 (kP 28 3 0x44948944494884892902c) (jP 81 (jP 65 (jP 48 (wAh 0x2b185e9d80a0896dc0a21016010263b026387f8b0306ccb0ade) (wBs 0xcc8a0e046cc10484b12548e17d635b1073162de)) (jP 43 (wJ2 0x1e5b211452960801162153377f294e05a261d2b556) (jP 27 (wKg 0x2b3cf7560e12c49201f0ac372a55c10dc7df1cc7a302e1c31b) (jP 48 (wKf 0x6c6219d81422a60a924160209874e6753e61b658ac4db) (jP 35 (jD 533518 0x2ead087f353a3c03fee7853bdf8295e01a036f) (jD 656020 0xc15e7663406680e240a7625c425627733b301585bd79006f)))))) (wJ 0x45131a98b1090)))))))))))) (jP 34 (jP 43 (wP9 0x2f73383c0ac54afc158b830184c0601cb97ff2785c9dc2c05fe) jGSl) (wJc 0x26704d3342a2a82c60a22d060180fc8d02a829b93feab00630b006fe)))))) (jD 934548 0x2405bf00fc9eb2ef1dca015cb8773bbc1dce24e01f24ae1021d3ddc066ee087))))
      ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,⟨c2,j⟩⟩⟩,⟨⟨c3,d4⟩,⟨b2,⟨d9,a0⟩⟩⟩⟩,⟨⟨⟨h3,e2⟩,⟨a9,⟨h,Q⟩⟩⟩,⟨⟨p,⟨e7,I⟩⟩,⟨a5,⟨A,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨G,b6⟩,⟨q,⟨x,r⟩⟩⟩,⟨⟨b8,⟨a6,t⟩⟩,⟨S,⟨u,B⟩⟩⟩⟩,⟨⟨⟨c5,c⟩,⟨D,⟨a4,b1⟩⟩⟩,⟨⟨a7,⟨c4,n⟩⟩,⟨b3,⟨b4,E⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b9,a3⟩,⟨b7,⟨C,M⟩⟩⟩,⟨⟨g3,⟨Xh,k4⟩⟩,⟨d2,⟨e5,W⟩⟩⟩⟩,⟨⟨⟨e6,U⟩,⟨v,⟨h5,d1⟩⟩⟩,⟨⟨b5,⟨J,c7⟩⟩,⟨f4,⟨a2,f5⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,e1⟩,⟨t0,⟨f9,s4⟩⟩⟩,⟨⟨F8,⟨G1,k0⟩⟩,⟨h7,⟨l9,F3⟩⟩⟩⟩,⟨⟨⟨F0,I1⟩,⟨S4,⟨Q2,G4⟩⟩⟩,⟨⟨G7,⟨R1,z1⟩⟩,⟨S8,⟨S9,f⟩⟩⟩⟩⟩⟩⟩
      (by decide +kernel)
  .exact uBXq f L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h Q p e7 h9 I a5 A c8 k1 a1 G b6 q x b0 r d3 b8 a6 a8 K t c1 S u B c5 c N c0 D a4 b1 a7 c4 n b3 b4 E g2 d8 b9 a3 b7 f0 C M Xh k4 d2 c6 e5 W e6 U v h5 d1 b5 V3 V2 J g0 v8 g7 J7 g4 d5 l6 c7 g8 f4 a2 e3 f5 f7 e1 e9 d0 f9 L2 m0 g5 c9 y0 p3 M0 f1 h0 j7 e0 F4 M6 N2 F5 r4 w7 k9 D0 G5 e8 r8 r9 g9 q2 k0 h6 A8 r1 T5 d7 E1 m3 q4 M2 A1 E6 h2 m4 P3 P5 n7 q9 l1 j5 v5 h1 x5 j4 w0 t4 w3 M7 P0 t7 P9 Q0 T4 x9 N5 r7 R6 n8 x4 m7 B1 K0 v9 C1 v3 y6 H4 l3 m6 D7 T7 T8 m5 J8 B8 u2 r3 K4 K6 t3 P1 n5 x0 R2 D5 H8 H9 z0 n3 p8 N8 P4 v7 B9
 .exact uBXr f L V E5 F c2 j c3 d4 b2 d9 a0 h3 a9 h p e7 h9 I a5 A c8 a1 G b6 q x b0 r d3 b8 a6 a8 K t m9 c1 S u B c5 c N c0 D a4 b1 a7 c4 n b3 b4 E g2 b9 a3 b7 C M f6 g3 Xh k4 d2 c6 e5 W e6 U v h5 d1 b5 J g0 g4 k5 l6 c7 B7 f4 K1 a2 f5 h4 d6 k2 f7 e1 t0 d0 m0 l0 L9 g6 k6 u6 w6 p4 l4 k9 P8 e8 G9 r9 D3 j9 H6 p5 S2 r0 D6 S3 h7 B3 l9 U8 B5 j6 E4 N4 K3 t1 K9 m4 M3 R7 R9 h1 f2 I6 s1 I7 B2 s8 U5 s9 J1 D1 u7 f3 K2 j4 K7 F1 w4 n0 I3 l2 B4 V0 t2 r5 z2 T3 p0 M4 q6 Q4 y7 H2 l3 t9 U1 J3 L1 G0 m8 r3 E9 x0 q3 y8 E8 C0 x8 L3 w2 s5 C5 M5 j2 m1 N0 u5 N7 P2 C9 w8 A4 G6 Q8 Q9 q8 x2 H3 H5 v4 R4 s7 I0 S7 T2 E0 J2 V1 L6 F2 A6 R5 z4 u4 w1 C2 C3 L8 M1 M8 N3 w5 A2 y5 P7 G2 G3 Q3 Q5 j0 Q7 H1 A9 S5 n4 r2 D8 T6 U4 U6 E3 P6 Q1 m2 S1
end
section
set_option maxRecDepth 9200
set_option maxHeartbeats 19908000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row_q (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v):
 0<=grade .nq k l s a d o (a%2) i b yy P R H T v w:=by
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
 clear * - eu ex ey ez hh na nb nd ne nonzero r0 r10 r11 r12 r13 r15 r17 r18 r19 r20 r21 r23 r24 r25 r26 r27 r28 r29 r3 r30 r31 r32 r34 r35 r38 r39 r41 r42 r43 r44 r45 r46 r5 r6 r7 r8 r9 red tr tu tv tw tx ty tz yr0
 suffices hsol:0<=7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P by simp only[grade];clear * - hsol;omega
 refine tree_q (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 .clear * - r13;omega
 .clear * - r13;omega
 .clear * - r28;omega
 .clear * - r6 r7;omega
 .clear * - r27;omega
 .clear * - r31;omega
 .clear * - r17;omega
 .clear * - yr0;omega
 .clear * - red;omega
 .clear * - r43;omega
 .clear * - r44;omega
 .clear * - r46 r7 r8;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r23 r7;omega
 .clear * - r23 r6 r7 r9;omega
 .clear * - r12 r8;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r21 r8;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r20 r8;omega
 .clear * - r0 r18 r27 r29;omega
 .clear * - r0 r18 r28 r29;omega
 .clear * - r0 r26 r5;omega
 .clear * - r18 r25;omega
 .clear * - r18 r25;omega
 .clear * - r18 r19 r41 r8;omega
 .clear * - r18 r19 r42;omega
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
 .clear * - tv;omega
 .clear * - tw;omega
 .clear * - nb;omega
 .clear * - nd;omega
 .clear * - ne;omega
 .clear * - nonzero;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - nb;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - nd;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ne;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r18 r30;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r18 r30;omega
 .clear * - na;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - r45;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - na;omega
 .clear * - na r32;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - r32;omega
 .clear * - r32 r45;omega
 .clear * - r32 r45;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r18 r30;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - r45;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r18 r30;omega
 .clear * - r18 r30;omega
 .clear * - r18 r30 r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - na;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex na;omega
 .clear * - ;omega
 .clear * - na;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex na;omega
 .clear * - eu ex na;omega
 .clear * - eu ex na;omega
 .clear * - eu ex na;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - na;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - eu ex;omega
 .clear * - eu ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex na;omega
 .clear * - eu ex na;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - r18 r30;omega
 .clear * - na r18 r30;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex na;omega
 .clear * - ;omega
 .clear * - eu ex r18 r30;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex na r32;omega
 .clear * - ;omega
 .clear * - eu ex na;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - na;omega
 .clear * - eu ex;omega
 .clear * - eu ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex na;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - na;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - na;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex na r32;omega
 .clear * - eu ex na;omega
 .clear * - r18 r30 r45;omega
 .clear * - r18 r30;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex;omega
 .clear * - eu ex na;omega
 .clear * - eu ex;omega
 .clear * - na r32;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - r18 r30;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32 r45;omega
 .clear * - eu ex;omega
 .clear * - eu ex r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - na;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - eu ex;omega
 .clear * - eu ex na;omega
 .clear * - eu ex r32;omega
 .clear * - r18 r30;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r18 r30 r32;omega
 .clear * - ;omega
 .clear * - eu ex na;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - r18 r30;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex na;omega
 .clear * - r32;omega
 .clear * - na;omega
 .clear * - na;omega
 .clear * - r18 r30;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex r18 r30;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - eu ex na r32;omega
 .clear * - r18 r30;omega
 .clear * - na r45;omega
 .clear * - eu ex na;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - na;omega
 .clear * - r18 r30;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - r32;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32 r45;omega
 .clear * - ;omega
 .clear * - ex r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32 r45;omega
 .clear * - r45;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - r32 r45;omega
 .clear * - na r32;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - r32 r45;omega
 .clear * - ;omega
 .clear * - r32 r45;omega
 .clear * - ;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - na r32;omega
 .clear * - na;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ex;omega
 .clear * - r18 r30;omega
 .clear * - ;omega
 .clear * - na r32;omega
 .clear * - ;omega
 .clear * - na r32;omega
 .clear * - r32 r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - na r32 r45;omega
 .clear * - ex;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r18 r30 r32;omega
 .clear * - r32;omega
 .clear * - r18 r30 r32;omega
 .clear * - na r32;omega
