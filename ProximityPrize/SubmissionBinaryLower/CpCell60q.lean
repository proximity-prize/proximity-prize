import ProximityPrize.SubmissionBinaryLower.CpTree60qPart2
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option linter.all false



set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
section
set_option maxRecDepth 11000
set_option maxHeartbeats 25300000 in
theorem tree_q {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (E5:0≤ i-b)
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
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (h9:0≤ y)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (b6:0≤ -g∨0≤ -yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a6:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a-2*o+2*i+2*m-π₀-y)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (t:0≤ -2*l+4*i+3*m)
 (m9:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (c5:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (N:0≤ -s∨0≤ -4*s+π₀-4*zd∨0≤ -4*s+2*d-o-4*T)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (g2:0≤ -a+o+yy-R+g-zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (b9:0≤ -xr+yr∨0≤ yr)
 (a3:0≤ -xr∨0≤ -yr)
 (b7:0≤ uu-zz∨0≤ -yr+uu)
 (f0:0≤ -uu+zz∨0≤ -yr+zz)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (f6:0≤ 1+w+yr∨0≤ 1+w+yr-zz)
 (g3:0≤ 1+w+xr∨0≤ 1+w+yr-zz)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (k4:0≤ rA)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (e6:0≤ rC)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (h5:0≤ rD)
 (d1:0≤ 1-rD)
 (b5:0≤ w+xr+rD∨0≤ w+yr-zz+rC)
 (V3:0≤ rE)
 (V2:0≤ 1-rE)
 (J:0≤ -k∨0≤ -2+k)
 (g0:0≤ -xr-rB∨0≤ -2+xr+rB)
 (v8:0≤ -xr+rB∨0≤ -2+xr-rB)
 (g7:0≤ -yr-rD∨0≤ -2+yr+rD)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (d5:0≤ -a-z∨0≤ -2+a+z)
 (k5:0≤ -k+xr-rB∨0≤ -2+k-xr+rB)
 (l6:0≤ -k-2*z-2*rB∨0≤ -4+k+2*z+2*rB)
 (c7:0≤ -1-d∨0≤ d)
 (p1:0≤ -o∨0≤ -1+o)
 (g8:0≤ -1-R∨0≤ R)
 (B7:0≤ -yr∨0≤ -1+yr)
 (f4:0≤ -P∨0≤ -1+P)
 (K1:0≤ -l+o∨0≤ -2+l-o)
 (a2:0≤ -R+T∨0≤ -2+R-T)
 (e3:0≤ -d-P∨0≤ -2+d+P)
 (s2:0≤ -2-xr-uu+rA∨0≤ xr+uu-rA)
 (f5:0≤ -d∨0≤ -1+d)
 (h4:0≤ -z∨0≤ -1+z)
 (d6:0≤ -i∨0≤ -1+i)
 (k2:0≤ -e∨0≤ -1+e)
 (x7:0≤ -2+2*P∨0≤ -2*P)
 (f7:0≤ d-P∨0≤ -2-d+P)
 (E7:0≤ -2-d+P∨0≤ d-P)
 (e1:0≤ -2-yy+g-rC∨0≤ yy-g+rC)
 (e9:0≤ -yy-g-rC∨0≤ -2+yy+g+rC)
 (t0:0≤ -1-o∨0≤ o)
 (d0:0≤ -g∨0≤ -1+g)
 (e4:0≤ -1+yy-uu∨0≤ -yy+uu)
 (j1:0≤ -1-2*H-uu∨0≤ 2*H+uu)
 (f9:0≤ -yy+g-rC∨0≤ -2+yy-g+rC)
 (L2:0≤ -uu-rA-rB∨0≤ -2+uu+rA+rB)
 (m0:0≤ -2-yr+rD∨0≤ yr-rD)
 (g5:0≤ -4-k+2*a+2*rB∨0≤ k-2*a-2*rB)
 (c9:0≤ -2-R+T∨0≤ R-T)
 (l0:0≤ -k+R-T∨0≤ -2+k-R+T)
 (L4:0≤ -k-a+z∨0≤ -2+k+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (y0:0≤ yr-P∨0≤ -1-yr+P)
 (L7:0≤ -1-d-g∨0≤ d+g)
 (L9:0≤ k-2*P∨0≤ -2-k+2*P)
 (p3:0≤ -k-2*P∨0≤ -2+k+2*P)
 (M0:0≤ -2-k+d+P∨0≤ k-d-P)
 (z7:0≤ -k-d-P∨0≤ -2+k+d+P)
 (f1:0≤ -2-uu+rA-rB∨0≤ uu-rA+rB)
 (g6:0≤ 3*d-P∨0≤ -2-3*d+P)
 (h0:0≤ -2+xr-uu+rA∨0≤ -xr+uu-rA)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (k6:0≤ -2-yr-rD∨0≤ yr+rD)
 (e0:0≤ -2-xr+rB∨0≤ xr-rB)
 (j8:0≤ -2-xr-rB∨0≤ xr+rB)
 (F4:0≤ -s+4*i∨0≤ -1+s-4*i)
 (M6:0≤ -l-o+2*i∨0≤ -2+l+o-2*i)
 (p9:0≤ -R∨0≤ -1+R)
 (s4:0≤ -yy-3*g-rC∨0≤ -2+yy+3*g+rC)
 (N2:0≤ -2*d-yy+g-rC∨0≤ -2+2*d+yy-g+rC)
 (y2:0≤ 2*k-d-P∨0≤ -2-2*k+d+P)
 (u6:0≤ -k+xr+rB∨0≤ -2+k-xr-rB)
 (F5:0≤ xr-uu-rA∨0≤ -2-xr+uu+rA)
 (C8:0≤ -xr+uu-rA∨0≤ -2+xr-uu+rA)
 (N6:0≤ -a+z-2*P∨0≤ -2+a-z+2*P)
 (t6:0≤ -k-2*a-2*rB∨0≤ -4+k+2*a+2*rB)
 (F7:0≤ -a+z-2*T∨0≤ -2+a-z+2*T)
 (r4:0≤ -k+2*z-2*rB∨0≤ -4+k-2*z+2*rB)
 (F8:0≤ -4-k-2*z+2*rB∨0≤ k+2*z-2*rB)
 (u8:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (u9:0≤ -9*d-P∨0≤ -2+9*d+P)
 (w6:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (p4:0≤ -1-w∨0≤ w)
 (v0:0≤ -a+z-2*R∨0≤ -2+a-z+2*R)
 (w7:0≤ -2-a-z-2*xr∨0≤ a+z+2*xr)
 (l4:0≤ -2-uu-rA+rB∨0≤ uu+rA-rB)
 (k9:0≤ -uu∨0≤ -1+uu)
 (r6:0≤ -2-l-o+6*i∨0≤ l+o-6*i)
 (G1:0≤ -2-l-o+4*e∨0≤ l+o-4*e)
 (D0:0≤ -k+l+o-6*i∨0≤ -2+k-l-o+6*i)
 (P8:0≤ -rA∨0≤ -1+rA)
 (q7:0≤ m-P∨0≤ -1-m+P)
 (G5:0≤ -2-R+T+4*P∨0≤ R-T-4*P)
 (G8:0≤ -2-k+xr+rB∨0≤ k-xr-rB)
 (e8:0≤ -H∨0≤ -1+H)
 (G9:0≤ -rB∨0≤ -1+rB)
 (r8:0≤ -H-yr∨0≤ -1+H+yr)
 (r9:0≤ -H-g∨0≤ -1+H+g)
 (g9:0≤ -1-H-uu∨0≤ H+uu)
 (D3:0≤ -1-b-uu∨0≤ b+uu)
 (n6:0≤ -1-m-uu∨0≤ m+uu)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (j9:0≤ 2*d-o∨0≤ -1-2*d+o)
 (k3:0≤ -2-4*i-R-T∨0≤ 4*i+R+T)
 (q2:0≤ -m∨0≤ -1+m)
 (H6:0≤ i-P∨0≤ -1-i+P)
 (k0:0≤ -2-k∨0≤ k)
 (h6:0≤ -4-k-2*z-2*rB∨0≤ k+2*z+2*rB)
 (y9:0≤ -a-3*z∨0≤ -2+a+3*z)
 (p5:0≤ -a+5*z∨0≤ -2+a-5*z)
 (R8:0≤ -1+k-d∨0≤ -k+d)
 (A8:0≤ -2+k-2*d∨0≤ -k+2*d)
 (S0:0≤ -1+2*k-d∨0≤ -2*k+d)
 (S2:0≤ -1-d+b∨0≤ d-b)
 (r0:0≤ -1-d+H∨0≤ d-H)
 (I2:0≤ -d-2*o-P∨0≤ -2+d+2*o+P)
 (D6:0≤ -a+3*z∨0≤ -2+a-3*z)
 (S3:0≤ -a+7*z∨0≤ -2+a-7*z)
 (S6:0≤ -k-2*o-2*R-2*rA∨0≤ -4+k+2*o+2*R+2*rA)
 (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA)
 (r1:0≤ -k-2*o+2*R-2*rA∨0≤ -4+k+2*o-2*R+2*rA)
 (p7:0≤ -4-k+2*o-2*R+2*rA∨0≤ k-2*o+2*R-2*rA)
 (I8:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (T5:0≤ -H-P∨0≤ -1+H+P)
 (k7:0≤ -i+P∨0≤ -1+i-P)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (v6:0≤ -k-i∨0≤ -1+k+i)
 (h7:0≤ -d-i∨0≤ -1+d+i)
 (B3:0≤ -d-e∨0≤ -1+d+e)
 (D9:0≤ -H+y∨0≤ -1+H-y)
 (l9:0≤ -2+yy+g-rC∨0≤ -yy-g+rC)
 (U7:0≤ -2+4*o-xr+rB∨0≤ -4*o+xr-rB)
 (E1:0≤ -2-3*yr+rD∨0≤ 3*yr-rD)
 (U8:0≤ -uu+rA-rB∨0≤ -2+uu-rA+rB)
 (x6:0≤ -R-e∨0≤ -1+R+e)
 (B5:0≤ -a+z+2*H∨0≤ -2+a-z-2*H)
 (E2:0≤ -a-z+2*H∨0≤ -2+a+z-2*H)
 (j6:0≤ -2-k+xr-rB∨0≤ k-xr+rB)
 (E4:0≤ a-i∨0≤ -1-a+i)
 (m3:0≤ -w-rA∨0≤ -1+w+rA)
 (q4:0≤ -m+rC∨0≤ -1+m-rC)
 (J4:0≤ -R+w∨0≤ -1+R-w)
 (M2:0≤ z-P∨0≤ -1-z+P)
 (z3:0≤ b-P∨0≤ -1-b+P)
 (g1:0≤ -i+H∨0≤ -1+i-H)
 (F3:0≤ -2-k-2*d∨0≤ k+2*d)
 (A1:0≤ -1-d-2*g∨0≤ d+2*g)
 (N4:0≤ -z-i∨0≤ -1+z+i)
 (E6:0≤ yr-uu∨0≤ -1-yr+uu)
 (K3:0≤ -xr-uu+rA∨0≤ -2+xr+uu-rA)
 (t1:0≤ -2-R+T+2*g∨0≤ R-T-2*g)
 (h2:0≤ -a+o∨0≤ -1+a-o)
 (K9:0≤ -1-R-g₁∨0≤ R+g₁)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (M3:0≤ d-o∨0≤ -1-d+o)
 (C6:0≤ -2-k-a+z∨0≤ k+a-z)
 (A0:0≤ -m-y∨0≤ -1+m+y)
 (N9:0≤ -1-d+rB∨0≤ d-rB)
 (y4:0≤ -4-k+2*z-6*rB∨0≤ k-2*z+6*rB)
 (P3:0≤ -4-k-2*o+2*T+2*rA∨0≤ k+2*o-2*T-2*rA)
 (F9:0≤ -4-k-14*o+2*T+2*rA∨0≤ k+14*o-2*T-2*rA)
 (P5:0≤ yy-g-rC∨0≤ -2-yy+g+rC)
 (s6:0≤ 2*a-2*z-2*i∨0≤ -2-2*a+2*z+2*i)
 (A5:0≤ -H-2*m∨0≤ -1+H+2*m)
 (n7:0≤ -i+2*P∨0≤ -1+i-2*P)
 (q9:0≤ -4-k-2*o+2*R+2*rA∨0≤ k+2*o-2*R-2*rA)
 (n2:0≤ -k+2*o+2*R-2*rA∨0≤ -4+k-2*o-2*R+2*rA)
 (t8:0≤ -i-P∨0≤ -1+i+P)
 (H7:0≤ -2-k-2*H∨0≤ k+2*H)
 (l1:0≤ -1+yr-uu∨0≤ -yr+uu)
 (j5:0≤ -2-l-o-2*R∨0≤ l+o+2*R)
 (R7:0≤ -2-l-o-R-T∨0≤ l+o+R+T)
 (s0:0≤ -2-yr+2*P+rD∨0≤ yr-2*P-rD)
 (R9:0≤ -k-2*z+6*rB∨0≤ -4+k+2*z-6*rB)
 (I4:0≤ -a+z+2*g₁∨0≤ -2+a-z-2*g₁)
 (B0:0≤ -4-2*k∨0≤ 2*k)
 (v5:0≤ -2-2*o-xr+rB∨0≤ 2*o+xr-rB)
 (n9:0≤ -i-g∨0≤ -1+i+g)
 (h1:0≤ -d-g∨0≤ -1+d+g)
 (f2:0≤ -d+y∨0≤ -1+d-y)
 (I6:0≤ -k-2*o-2*R+2*rA∨0≤ -4+k+2*o+2*R-2*rA)
 (x5:0≤ -xr-2*rA+rB∨0≤ -2+xr+2*rA-rB)
 (s1:0≤ -4-k+2*l+2*T+2*rA∨0≤ k-2*l-2*T-2*rA)
 (I7:0≤ -2-d+4*i-P∨0≤ d-4*i+P)
 (u0:0≤ -2+2*i-xr+rB∨0≤ -2*i+xr-rB)
 (B2:0≤ -1-e+rB∨0≤ e-rB)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (I9:0≤ -4-3*k+2*o+2*R+2*rA∨0≤ 3*k-2*o-2*R-2*rA)
 (U2:0≤ -xr-3*yr+rC-rE∨0≤ -2+xr+3*yr-rC+rE)
 (J0:0≤ -4-k-6*o-2*R+2*rA∨0≤ k+6*o+2*R-2*rA)
 (U5:0≤ -d+g₁∨0≤ -1+d-g₁)
 (s9:0≤ -1-i-w∨0≤ i+w)
 (J1:0≤ -1-i+rA∨0≤ i-rA)
 (y1:0≤ -2*T-xr-rB∨0≤ -2+2*T+xr+rB)
 (D1:0≤ -2*R-xr+rB∨0≤ -2+2*R+xr-rB)
 (B6:0≤ -k+2*o-2*T-2*rA∨0≤ -4+k-2*o+2*T+2*rA)
 (J5:0≤ -k-2*o+2*T-2*rA∨0≤ -4+k+2*o-2*T+2*rA)
 (u7:0≤ -m+xr∨0≤ -1+m-xr)
 (v1:0≤ -yr+2*uu+rD∨0≤ -2+yr-2*uu-rD)
 (f8:0≤ -k-4*H-yr-rD∨0≤ -2+k+4*H+yr+rD)
 (J6:0≤ -1-R-xr∨0≤ R+xr)
 (f3:0≤ -2-3*yy+g-rC∨0≤ 3*yy-g+rC)
 (k8:0≤ -d+2*R-P∨0≤ -2+d-2*R+P)
 (p2:0≤ -1-m-zz∨0≤ m+zz)
 (K2:0≤ -b-g∨0≤ -1+b+g)
 (j4:0≤ -g₁∨0≤ -1+g₁)
 (K7:0≤ -k+2*o-2*R+2*rA∨0≤ -4+k-2*o+2*R-2*rA)
 (u3:0≤ -2*s-xr-rB∨0≤ -2+2*s+xr+rB)
 (F0:0≤ -2-k-yy+g-rC∨0≤ k+yy-g+rC)
 (w0:0≤ -2-yy+g+rC∨0≤ yy-g-rC)
 (F1:0≤ -g-y∨0≤ -1+g+y)
 (t4:0≤ 2*g₁-P∨0≤ -1-2*g₁+P)
 (w3:0≤ 3*yy-g-rC∨0≤ -2-3*yy+g+rC)
 (s3:0≤ -k-g∨0≤ -1+k+g)
 (z8:0≤ -1-d+3*R∨0≤ d-3*R)
 (w4:0≤ -R-P∨0≤ -1+R+P)
 (z9:0≤ -d-2*T-P∨0≤ -2+d+2*T+P)
 (M7:0≤ -k-2*a+4*o-2*rB∨0≤ -4+k+2*a-4*o+2*rB)
 (M9:0≤ -2*yy-xr-rB∨0≤ -2+2*yy+xr+rB)
 (N1:0≤ -2-R+7*T∨0≤ R-7*T)
 (C7:0≤ -1-R-yr∨0≤ R+yr)
 (q0:0≤ k-yy-g-rC∨0≤ -2-k+yy+g+rC)
 (F6:0≤ -k+2*z+4*g-2*rB∨0≤ -4+k-2*z-4*g+2*rB)
 (P0:0≤ -yy-g+2*P-rC∨0≤ -2+yy+g-2*P+rC)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (n0:0≤ -o-g₁∨0≤ -1+o+g₁)
 (A3:0≤ yy-P∨0≤ -1-yy+P)
 (q1:0≤ -2-R+T+2*g₁∨0≤ R-T-2*g₁)
 (P9:0≤ 1-g∨0≤ -2+g)
 (Q0:0≤ yr-zz∨0≤ -1-yr+zz)
 (D2:0≤ -s+i∨0≤ -1+s-i)
 (j3:0≤ -a+z+2*m∨0≤ -2+a-z-2*m)
 (Q6:0≤ k+2*o+2*R+2*rA∨0≤ -4-k-2*o-2*R-2*rA)
 (R0:0≤ -4-k+2*o-4*i-2*R+2*rA∨0≤ k-2*o+4*i+2*R-2*rA)
 (A7:0≤ -2-l-d+o+P∨0≤ l+d-o-P)
 (x3:0≤ -2-l-2*s+o∨0≤ l+2*s-o)
 (l7:0≤ -1-o-g₁∨0≤ o+g₁)
 (h8:0≤ -k-2*a+4*xr-2*rB∨0≤ -4+k+2*a-4*xr+2*rB)
 (I3:0≤ -o-i∨0≤ -1+o+i)
 (I5:0≤ -1-s+y∨0≤ s-y)
 (T0:0≤ -4-k+10*o+2*T+2*rA∨0≤ k-10*o-2*T-2*rA)
 (T4:0≤ -1-s-R∨0≤ s+R)
 (l2:0≤ -1-s-T∨0≤ s+T)
 (B4:0≤ -1-a+i∨0≤ a-i)
 (T9:0≤ -k-4*s-2*o-2*T-2*rA∨0≤ -4+k+4*s+2*o+2*T+2*rA)
 (U0:0≤ -k-4*s-2*o-2*R-2*rA∨0≤ -4+k+4*s+2*o+2*R+2*rA)
 (U3:0≤ -4-k+4*d-2*o-2*T-2*rA∨0≤ k-4*d+2*o+2*T+2*rA)
 (V0:0≤ -k-2*i+R-T∨0≤ -2+k+2*i-R+T)
 (K5:0≤ -1+o-H∨0≤ -o+H)
 (l5:0≤ -4-k-2*z-2*xr∨0≤ k+2*z+2*xr)
 (w9:0≤ -l+o-2*H∨0≤ -2+l-o+2*H)
 (L0:0≤ -s+2*m∨0≤ -1+s-2*m)
 (t2:0≤ -2-yy+g-2*y-rC∨0≤ yy-g+2*y+rC)
 (x9:0≤ -H+P∨0≤ -1+H-P)
 (z6:0≤ 1-s-rC∨0≤ -2+s+rC)
 (C4:0≤ -1-d-yy∨0≤ d+yy)
 (t5:0≤ -2-k-d+2*o-P∨0≤ k+d-2*o+P)
 (y3:0≤ -4-k+14*o+2*T+2*rA∨0≤ k-14*o-2*T-2*rA)
 (N5:0≤ -4-3*k+2*o+2*T+2*rA∨0≤ 3*k-2*o-2*T-2*rA)
 (r5:0≤ -z-yy∨0≤ -1+z+yy)
 (n1:0≤ -R-xr∨0≤ -1+R+xr)
 (r7:0≤ -2-R+T+4*m∨0≤ R-T-4*m)
 (v2:0≤ -d+4*i-xr-P-rB∨0≤ -2+d-4*i+xr+P+rB)
 (H0:0≤ -z-g₁∨0≤ -1+z+g₁)
 (D4:0≤ -4-k+2*o+2*T+8*g₁+2*rA∨0≤ k-2*o-2*T-8*g₁-2*rA)
 (R3:0≤ -4-k+12*d-2*o+2*R+2*rA∨0≤ k-12*d+2*o-2*R-2*rA)
 (R6:0≤ -4-5*k+2*o+2*T+2*rA∨0≤ 5*k-2*o-2*T-2*rA)
 (I1:0≤ -2-l+o+4*e∨0≤ l-o-4*e)
 (n8:0≤ g-e∨0≤ -1-g+e)
 (p6:0≤ -i+2*g∨0≤ -1+i-2*g)
 (S4:0≤ -2-xr-2*P-rB∨0≤ xr+2*P+rB)
 (x4:0≤ -k-2*a+2*rB∨0≤ -4+k+2*a-2*rB)
 (m7:0≤ yy+g-rC∨0≤ -2-yy-g+rC)
 (z2:0≤ 3*yy+g-rC∨0≤ -2-3*yy-g+rC)
 (B1:0≤ -3*uu-rA-rB∨0≤ -2+3*uu+rA+rB)
 (T1:0≤ -k-2*s-yy-g-rC∨0≤ -2+k+2*s+yy+g+rC)
 (T3:0≤ -1+i-rB∨0≤ -i+rB)
 (U9:0≤ -1-l+d∨0≤ l-d)
 (u1:0≤ -2-k-l+2*a-o∨0≤ k+l-2*a+o)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (K8:0≤ -4-k+8*s+2*o+2*R+2*rA∨0≤ k-8*s-2*o-2*R-2*rA)
 (K0:0≤ -1-H-w∨0≤ H+w)
 (J9:0≤ -2-yy-g+2*y-rC∨0≤ yy+g-2*y+rC)
 (v9:0≤ -w-rC∨0≤ -1+w+rC)
 (C1:0≤ -o-3*P∨0≤ -1+o+3*P)
 (q5:0≤ -2+a+d+z+P∨0≤ -a-d-z-P)
 (z5:0≤ -2-l-o-2*H∨0≤ l+o+2*H)
 (M4:0≤ -1-zz+2*rC∨0≤ zz-2*rC)
 (q6:0≤ -2+k-2*zz∨0≤ -k+2*zz)
 (v3:0≤ -yy+g-2*e-rC∨0≤ -2+yy-g+2*e+rC)
 (y6:0≤ -xr+uu+rA∨0≤ -2+xr-uu-rA)
 (Q2:0≤ -2-2*o-yr-rD∨0≤ 2*o+yr+rD)
 (G4:0≤ -2-4*d-yr-rD∨0≤ 4*d+yr+rD)
 (G7:0≤ 2*k-xr-rB∨0≤ -2-2*k+xr+rB)
 (Q4:0≤ -k+2*o+2*R+2*rA∨0≤ -4+k-2*o-2*R-2*rA)
 (y7:0≤ -2-k+xr-uu+rA∨0≤ k-xr+uu-rA)
 (H2:0≤ -R+T+2*g∨0≤ -2+R-T-2*g)
 (R1:0≤ -R+T+2*y∨0≤ -2+R-T-2*y)
 (H4:0≤ -2-l+o+4*y∨0≤ l-o-4*y)
 (l3:0≤ -1-i+rB∨0≤ i-rB)
 (m6:0≤ -2+2*i-yy+g-rC∨0≤ -2*i+yy-g+rC)
 (z1:0≤ -a-z-4*yy-yr-rD∨0≤ -2+a+z+4*yy+yr+rD)
 (t9:0≤ -1-g+m∨0≤ g-m)
 (D7:0≤ -1-i+rC∨0≤ i-rC)
 (S8:0≤ -k-2*l-4*o-2*T+2*rA∨0≤ -4+k+2*l+4*o+2*T-2*rA)
 (S9:0≤ k+2*z+2*xr∨0≤ -4-k-2*z-2*xr)
 (T7:0≤ -1+H-zz∨0≤ -H+zz)
 (T8:0≤ -k-2*a+4*o-2*xr∨0≤ -4+k+2*a-4*o+2*xr)
 (U1:0≤ -2*k-2*T∨0≤ -2+2*k+2*T)
 (J3:0≤ yr-g₁∨0≤ -1-yr+g₁)
 (L1:0≤ -4+k-2*o-2*R-2*rA∨0≤ -k+2*o+2*R+2*rA)
 (m5:0≤ -2-l+o+4*P∨0≤ l-o-4*P)
 (G0:0≤ -2-d+R-T-P∨0≤ d-R+T+P)
 (J8:0≤ -k-2*o-4*i-2*R-2*rA∨0≤ -4+k+2*o+4*i+2*R+2*rA)
 (B8:0≤ -2-k-xr-3*rB∨0≤ k+xr+3*rB)
 (u2:0≤ 2*d-rA∨0≤ -1-2*d+rA)
 (m8:0≤ -d+H∨0≤ -1+d-H)
 (r3:0≤ -1-i+y∨0≤ i-y)
 (K4:0≤ -1-i+e∨0≤ i-e)
 (K6:0≤ -k-2*o+xr+rB∨0≤ -2+k+2*o-xr-rB)
 (E9:0≤ z-g∨0≤ -1-z+g)
 (t3:0≤ -1-2*d-R∨0≤ 2*d+R)
 (P1:0≤ -i-2*P∨0≤ -1+i+2*P)
 (n5:0≤ -i-2*g∨0≤ -1+i+2*g)
 (x0:0≤ 2*d-R+T∨0≤ -2-2*d+R-T)
 (R2:0≤ -l+o-yr+2*zz-rD∨0≤ -2+l-o+yr-2*zz+rD)
 (D5:0≤ -1+a-w∨0≤ -a+w)
 (q3:0≤ -xr+2*P-rB∨0≤ -2+xr-2*P+rB)
 (H8:0≤ -4-k+2*a+8*P+2*rB∨0≤ k-2*a-8*P-2*rB)
 (H9:0≤ -k-10*a-2*rB∨0≤ -4+k+10*a+2*rB)
 (z0:0≤ -2+2*i-uu-rA+rB∨0≤ -2*i+uu+rA-rB)
 (n3:0≤ uu-g₁∨0≤ -1-uu+g₁)
 (p8:0≤ -2*k-g₁∨0≤ -1+2*k+g₁)
 (N8:0≤ 2*o-yy+g-rC∨0≤ -2-2*o+yy-g+rC)
 (P4:0≤ -1-3*i-R∨0≤ 3*i+R)
 (v7:0≤ -1-H+g∨0≤ H-g)
 (y8:0≤ -2-k+xr+uu+rA∨0≤ k-xr-uu-rA)
 (B9:0≤ -yy-g-xr+3*yr-rE∨0≤ -2+yy+g+xr-3*yr+rE)
 (E8:0≤ -k+2*a+2*rB∨0≤ -4+k-2*a-2*rB)
 (C0:0≤ -k+xr-3*uu-rA∨0≤ -2+k-xr+3*uu+rA)
 (x8:0≤ -k-2*i+xr-rB∨0≤ -2+k+2*i-xr+rB)
 (L3:0≤ -i-uu∨0≤ -1+i+uu)
 (w2:0≤ -1+g-g₁∨0≤ -g+g₁)
 (s5:0≤ -1+k-m∨0≤ -k+m)
 (C5:0≤ -1+s-m∨0≤ -s+m)
 (M5:0≤ -k+2*zz∨0≤ -2+k-2*zz)
 (j2:0≤ -k+6*z+2*rB∨0≤ -4+k-6*z-2*rB)
 (m1:0≤ -2+a-2*o-z∨0≤ -a+2*o+z)
 (N0:0≤ -2-xr+4*g₁-rB∨0≤ xr-4*g₁+rB)
 (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P)
 (N7:0≤ -k+xr-2*rA-rB∨0≤ -2+k-xr+2*rA+rB)
 (P2:0≤ -1-g₁+2*rB∨0≤ g₁-2*rB)
 (C9:0≤ -xr-uu+2*P-rA∨0≤ -2+xr+uu-2*P+rA)
 (w8:0≤ -xr+4*g₁-rB∨0≤ -2+xr-4*g₁+rB)
 (A4:0≤ -g+2*rA∨0≤ -1+g-2*rA)
 (G6:0≤ -2-k+2*d+2*P∨0≤ k-2*d-2*P)
 (Q8:0≤ -k-T∨0≤ -1+k+T)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (q8:0≤ -1-yr-uu∨0≤ yr+uu)
 (x2:0≤ -w-y∨0≤ -1+w+y)
 (H3:0≤ 2*e-g₁∨0≤ -1-2*e+g₁)
 (H5:0≤ -1+k-s∨0≤ -k+s)
 (v4:0≤ -2-k+d-2*R+P∨0≤ k-d+2*R-P)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (s7:0≤ -d+4*y-P∨0≤ -2+d-4*y+P)
 (I0:0≤ -1-2*a-d∨0≤ 2*a+d)
 (S7:0≤ -2-k+d+2*g₁+P∨0≤ k-d-2*g₁-P)
 (T2:0≤ -k+R-T+4*y∨0≤ -2+k-R+T-4*y)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (J2:0≤ -a+rB∨0≤ -1+a-rB)
 (V1:0≤ -k+2*d+2*P∨0≤ -2+k-2*d-2*P)
 (L6:0≤ -1+2*o-xr∨0≤ -2*o+xr)
 (F2:0≤ -2+k-3*d-P∨0≤ -k+3*d+P)
 (A6:0≤ -1-g₁+rC∨0≤ g₁-rC)
 (R5:0≤ -k-2*a+2*xr-4*g₁∨0≤ -4+k+2*a-2*xr+4*g₁)
 (z4:0≤ -4-k-2*a+2*xr-4*g₁∨0≤ k+2*a-2*xr+4*g₁)
 (u4:0≤ -4-k-2*z+4*P+2*rB∨0≤ k+2*z-4*P-2*rB)
 (w1:0≤ -k+2*d+R-T∨0≤ -2+k-2*d-R+T)
 (C2:0≤ -2*s+2*R-2*T∨0≤ -2+2*s-2*R+2*T)
 (C3:0≤ -2*k+2*xr∨0≤ -2+2*k-2*xr)
 (L8:0≤ -1-zz+3*g₁∨0≤ zz-3*g₁)
 (M1:0≤ -k+4*i+xr-rB∨0≤ -2+k-4*i-xr+rB)
 (M8:0≤ -4-k-2*z+4*P-2*rB∨0≤ k+2*z-4*P+2*rB)
 (N3:0≤ -l-o+8*g₁∨0≤ -2+l+o-8*g₁)
 (w5:0≤ -1+2*z-g₁∨0≤ -2*z+g₁)
 (A2:0≤ -2-2*k-2*R-2*T-2*g₁∨0≤ 2*k+2*R+2*T+2*g₁)
 (y5:0≤ z-rB∨0≤ -1-z+rB)
 (P7:0≤ -k-2*d-R-T∨0≤ -2+k+2*d+R+T)
 (G2:0≤ k-3*d-P∨0≤ -2-k+3*d+P)
 (G3:0≤ -1+2*y-g₁∨0≤ -2*y+g₁)
 (Q3:0≤ H-uu∨0≤ -1-H+uu)
 (Q5:0≤ -2-d+xr-3*P+rB∨0≤ d-xr+3*P-rB)
 (j0:0≤ -d-yr∨0≤ -1+d+yr)
 (Q7:0≤ -d-2*g₁∨0≤ -1+d+2*g₁)
 (H1:0≤ -d+2*H-P∨0≤ -2+d-2*H+P)
 (A9:0≤ -z-2*w∨0≤ -1+z+2*w)
 (S5:0≤ -1+zz-g₁∨0≤ -zz+g₁)
 (n4:0≤ -1-y+rA∨0≤ y-rA)
 (r2:0≤ -b-y∨0≤ -1+b+y)
 (D8:0≤ -1-w-y∨0≤ w+y)
 (T6:0≤ -k-d-R-T-P∨0≤ -2+k+d+R+T+P)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (U6:0≤ a-2*o-z∨0≤ -2-a+2*o+z)
 (E3:0≤ -d+z∨0≤ -1+d-z)
 (P6:0≤ -k+l+o-2*g₁∨0≤ -2+k-l-o+2*g₁)
 (Q1:0≤ -2-k+xr+3*uu-rA∨0≤ k-xr-3*uu+rA)
 (m2:0≤ -2-k+l-o-2*H∨0≤ k-l+o+2*H)
 (S1:0≤ -k-R-T+2*e∨0≤ -2+k+R+T-2*e):0≤7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P:=by
 by_contra! he
 have f:7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P≤ -1:=by clear * - he;omega
 rcases J with J|J
 ·rcases a3 with a3|a3
  ·rcases a2 with a2|a2
   ·exact case_q0 f L V E5 F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h Q p e7 h9 I a5 A c8 k1 a1 G b6 q x b0 r d3 b8 a6 a8 K t c1 S u B c N D a4 b1 a7 c4 n b3 b4 E g2 d8 b9 a3 b7 f0 C M f6 Xh k4 d2 c6 e5 W e6 U v h5 d1 b5 V3 V2 J g0 g4 d5 l6 c7 p1 g8 f4 a2 e3 s2 f5 d6 k2 x7 f7 E7 e1 e9 d0 e4 j1 f9 m0 g5 c9 L4 L5 L7 p3 z7 f1 h0 j7 k6 e0 j8 p9 y2 C8 N6 t6 F7 r4 u8 u9 v0 l4 k9 r6 q7 G8 e8 n6 x1 j9 k3 q2 k0 y9 p5 R8 S0 r0 I2 S6 l8 r1 p7 I8 k7 d7 v6 h7 D9 U7 x6 E2 m3 J4 z3 g1 C6 A0 N9 y4 F9 s6 A5 q9 n2 t8 H7 j5 s0 I4 B0 n9 u0 I9 U2 J0 y1 B6 J5 v1 f8 J6 k8 p2 u3 s3 z8 z9 M9 N1 C7 q0 F6 A3 q1 D2 j3 Q6 R0 A7 x3 l7 h8 I5 T0 T9 U0 U3 K5 l5 w9 L0 z6 C4 t5 y3 n1 v2 H0 D4 R3 p6 x4 m7 T1 U9 u1 K8 J9 q5 z5
   ·rcases c with c|c|c
    {rcases b5 with b5|b5;{linarith only[J,V,Xh,a0,a2,a7,b2,b5,c,c3,d1,f,h,p,r,t,x]};{rcases t0 with t0|t0;{linarith only[A,E,G,I,Q,U,b2,b5,c,f,h,j,n,p,t,t0,x]};{rcases f9 with f9|f9;{rcases C with C|C<;>linarith only[C,E,G,L,Q,U,a2,b3,b5,c,f,f9,h,j,n,q,r,t,t0,x]};{linarith only[E,L,Q,U,a9,b5,c,f,f9,h,j,n,q,t,t0,x]}}}}
    ·linarith only[A,I,M,a1,a2,a3,b1,c,f,h,j,p,q,r,t,x]
    ·rcases D with D|D
     {rcases b9 with b9|b9;{rcases b7 with b7|b7;{linarith only[D,E,G,a2,b4,b7]};{rcases v with v|v;{linarith only[D,F,W,a2,a5,b1,b2,b9,c,c2,e7,f,h,j,n,q,r,t,v,x]};{rcases s4 with s4|s4<;>linarith only[D,E,G,U,a5,a9,b1,b4,b7,b9,c,f,h,j,n,q,r,s4,t,v,x]}}};{linarith only[D,F,M,a2,a3,a5,b1,b2,b9,c,c2,e7,f,j,n,q,r]}}
     ·rcases g3 with g3|g3
      ·rcases u with u|u|u
       ·linarith only[D,F,J,a2,a7,b2,c,d4,f,g3,h,p,q,r,t,u,x]
       ·rcases b9 with b9|b9<;>linarith only[D,F,a2,a3,a5,b1,b2,b9,c,c2,e7,f,g3,h,j,n,q,r,t,u]
       ·rcases C with C|C
        ·rcases a6 with a6|a6|a6
         ·linarith only[A,C,I,L,a2,a5,a6,a7,b2,b3,b8,c,c3,f,g3,n,p,r,u,x]
         ·rcases b5 with b5|b5
          {rcases d6 with d6|d6;{linarith only[A,C,I,J,a2,a5,a7,b2,b3,c,c3,d6,f,g3,n,p,r,u,x]};{rcases e1 with e1|e1;{linarith only[A,C,D,F,G,I,J,M,a6,a7,b2,b3,b8,c,c3,e1,e6,f,g3,h,j,n,p,x]};{rcases v with v|v;{rcases b6 with b6|b6;{linarith only[b6,u]};{rcases G4 with G4|G4;{rcases S with S|S<;>linarith only[A,C,D,F,G4,I,S,U,W,a2,a3,a5,a6,a7,b1,b2,b3,b5,b6,b8,c,c3,e1,f,h,j,n,p,r,u,v,x]};{rcases k0 with k0|k0;{linarith only[C,D,G4,a2,a6,a7,b2,b3,b8,c,c3,d1,f,g3,h,j,k0,n,p,r,u,x]};{rcases G7 with G7|G7;{rcases S with S|S<;>linarith only[C,D,F,G7,J,S,U,a3,a5,a6,b1,b3,b6,b8,c,d6,e1,f,g3,j,k0,n,q,r,v]};{linarith only[G7,W,a3,k0]}}}}};{rcases B with B|B|B;{linarith only[B,F,d6]};{rcases c7 with c7|c7;{linarith only[A,B,D,I,a2,a6,a7,b8,c,c2,c3,c7,d6,f,g3,r,t,x]};{rcases k0 with k0|k0;{linarith only[B,C,D,a2,a6,a7,b3,b8,c,c3,c7,f,g3,h,j,k0,n,p,r,u,x]};{rcases I1 with I1|I1;{linarith only[E,G,I1,U,a5,a6,b8,c,c2,d6,f,h,j,k0,n,p,q,v,x]};{rcases S with S|S<;>linarith only[A,B,C,D,F,I,I1,J,S,a3,a6,b1,b3,b8,d6,j,n,p,r]}}}};{linarith only[A,B,D,E,F,G,I,J,U,c,c2,f,h,j,n,r,t,v,x]}}}}}
          {rcases d6 with d6|d6;{linarith only[A,C,D,I,J,a2,a6,a7,b2,b3,b8,c,d4,d6,f,g3,h,n,p,u,x]};{rcases c7 with c7|c7;{linarith only[A,D,E,G,I,J,U,a6,b5,b8,c,c3,c7,f,h,j,n,t,x]};{rcases F3 with F3|F3;{linarith only[C,D,F3,a2,a6,a7,b2,b3,b8,c,c3,c7,f,g3,h,j,n,p,r,u,x]};{rcases F0 with F0|F0;{linarith only[A,C,D,E,F,F0,F3,G,I,a5,a6,b3,b5,b8,c,c2,e6,f,j,n,p,q,r]};{rcases B with B|B|B;{linarith only[B,F,d6]};{rcases b6 with b6|b6;{linarith only[b6,u]};{rcases S with S|S<;>linarith only[B,C,E,F,F0,J,S,U,a3,a5,a6,b1,b3,b5,b6,b8,c,d6,f,j,n,q,r]}};{linarith only[B,C,E,F,F3,G,J,U,b3,b5,c,c2,f,j,n,r,u,x]}}}}}}
         ·linarith only[A,C,I,J,a2,a5,a6,a7,b3,b8,c,c3,f,g3,h,n,p,u,x]
        ·linarith only[A,C,D,E,G,I,M,a2,a3,a5,b1,c,c2,e2,f,j,n,p,r,x]
      ·rcases v with v|v
       ·rcases B with B|B|B
        ·rcases a4 with a4|a4<;>linarith only[B,D,F,J,V,W,Xh,a0,a2,a4,b2,c,d4,f,n,p,q,r,t,v,x]
        {rcases e1 with e1|e1;{rcases C with C|C;{rcases a6 with a6|a6|a6<;>linarith only[A,B,C,D,E,F,G,I,J,W,a2,a5,a6,b3,b8,c,c2,e1,e2,e6,f,g3,h,j,n,p,q,r,v,x]};{linarith only[A,C,D,E,G,I,a2,a3,a5,b1,c,c2,e2,f,g3,j,n,p,r,x]}};{rcases C with C|C;{rcases a6 with a6|a6|a6;{linarith only[C,Q,W,a2,a5,a6,b3,b8,c,f,h,j,n,p,r,t,v,x]};{rcases c5 with c5|c5;{rcases u with u|u|u;{linarith only[C,D,F,J,W,a2,a6,b3,b8,c,c5,f,j,n,p,q,r,t,u,v,x]};{rcases S with S|S<;>linarith only[B,C,E,G,S,W,a2,a3,a5,a6,b1,b3,b8,c,c2,c5,f,g3,j,n,q,r,t,u,v,x]};{rcases b6 with b6|b6;{linarith only[b6,u]};{rcases d6 with d6|d6;{linarith only[C,D,J,W,a2,a5,a6,b2,b3,b8,c,d6,f,h,j,n,p,r,u,v,x]};{rcases S with S|S;{rcases f4 with f4|f4;{rcases S4 with S4|S4;{linarith only[C,D,S,S4,W,a5,a6,b1,b3,b8,c,f,h,j,n,p,q,r,v,x]};{rcases k0 with k0|k0<;>linarith only[B,C,E,F,S,S4,U,W,a2,a5,a6,a7,b3,b6,b8,c,c2,c3,c5,d6,e1,f,f4,g3,j,k0,n,q,r]}};{linarith only[C,D,E,S,U,W,a2,a5,a6,b3,b6,b8,c,e1,f,f4,g3,h,j,n,p,r,v]}};{linarith only[B,C,E,S,U,a2,a3,a5,a6,b1,b3,b6,b8,c,c2,c5,e1,f,g3,j,n,q,r]}}}}};{linarith only[B,D,E,F,G,J,c,c2,c5,f,g3,h,j,n,p,q,r,t]}};{linarith only[A,C,I,W,a2,a5,a6,b3,b8,c,f,h,j,n,p,q,r,t,v,x]}};{linarith only[A,C,D,E,G,I,a2,a3,a5,b1,c,c2,e2,f,g3,j,n,p,r,x]}}}
        ·linarith only[A,B,E,F,G,I,J,V,Xh,a0,c,c2,f,g3,j,n,r,x]
       ·rcases s4 with s4|s4
        ·rcases S with S|S<;>linarith only[D,E,G,Q,S,a2,a3,a5,a9,b1,c,c2,e2,f,j,n,q,r,s4,t,v,x]
        ·rcases b7 with b7|b7
         ·rcases C with C|C<;>linarith only[A,C,D,E,G,I,a2,a3,a5,b1,b7,c,c2,e2,f,g3,j,n,p,r,x]
         ·rcases C with C|C
          ·rcases c7 with c7|c7
           ·linarith only[A,D,E,F,G,I,J,c,c2,c7,f,g3,h,j,n,r,t,x]
           ·rcases B with B|B|B
            ·linarith only[B,C,E,F,G,J,U,a5,b3,c,c7,f,g3,j,n,p,r,s4,x]
            ·rcases u with u|u|u
             ·linarith only[C,E,F,G,J,U,a5,b3,c,c7,f,g3,j,n,p,r,s4,u,x]
             ·linarith only[B,E,U,a5,a9,c,f,g3,h,j,n,q,r,s4,t,u]
             ·rcases a6 with a6|a6|a6
              ·linarith only[A,C,E,G,I,a5,a6,b3,b8,c,c7,f,g3,j,n,p,r,u,x]
              {rcases z1 with z1|z1;{rcases d6 with d6|d6;{linarith only[C,E,G,J,a5,b3,c,c7,d6,f,g3,j,n,p,r,u,x]};{rcases S with S|S;{rcases F8 with F8|F8;{linarith only[C,E,F,F8,G,W,a0,a5,a6,b3,b8,c,c3,c7,f,g3,h,j,n,p,u,x]};{rcases R1 with R1|R1;{linarith only[C,E,F,F8,G,I,R1,a5,a6,b3,b8,c,c7,d6,e5,f,g3,h,h5,j,n,p,u,x,z1]};{rcases G1 with G1|G1;{rcases a4 with a4|a4<;>linarith only[B,D,E,F8,G,G1,J,R1,S,a4,a5,a6,b4,b7,b8,c,c2,c3,c4,c7,d6,e5,f,g3,h5,p,q,r,u,x,z1]};{linarith only[B,C,E,F,G,G1,J,S,a5,a6,b3,b8,c,d6,f,g3,j,n,q,r]}}}};{linarith only[B,C,D,E,G,S,a0,a2,a6,b3,b8,c,c2,d6,f,g3,h5,j,n,p,q,r,u,z1]}}};{rcases h7 with h7|h7;{linarith only[A,C,E,I,J,a2,a5,b3,c,c7,d1,d9,f,g3,h7,j,n,p,r,u,x,z1]};{rcases b6 with b6|b6;{linarith only[b6,u]};{rcases Q2 with Q2|Q2;{linarith only[A,I,Q2,b6,c3,h3,j,z1]};{rcases S8 with S8|S8;{rcases l9 with l9|l9;{linarith only[A,B,C,D,E,F,I,J,a6,b3,b6,b8,c,c2,e6,f,j,l9,n,p,q,r,v]};{rcases S9 with S9|S9;{rcases b9 with b9|b9;{rcases f5 with f5|f5<;>linarith only[B,D,E,G,S8,S9,U,a2,a5,a6,b1,b4,b7,b8,b9,c,c2,d2,f,f5,h3,h7,j,l9,n,p,q,r,v]};{linarith only[B,D,E,G,U,a2,a3,a6,b1,b8,b9,c,c2,f,j,l9,n,p,q,r,v]}};{linarith only[A,B,C,E,F,I,Q2,S9,U,a0,a2,a5,b1,b3,c,c2,d1,f,g3,j,l9,n,q,r,z1]}}};{linarith only[B,C,E,F,G,J,S8,a5,a6,b3,b8,c,c2,f,g3,h,j,k4,n,q,u]}}}}}}
              ·rcases a4 with a4|a4<;>linarith only[A,B,C,D,E,F,G,I,J,a2,a4,a5,a6,b3,b8,c,c2,c3,f,g3,h,n,p,q,r,u,x]
            ·linarith only[B,E,F,G,J,c,c2,c7,f,g3,h,j,n,r,t,x]
          ·linarith only[A,C,D,E,G,I,a2,a3,a5,b1,c,c2,e2,f,g3,j,n,p,r,x]
  ·exact case_q1 f L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h Q p e7 h9 I a5 A c8 k1 a1 G b6 q x b0 r d3 b8 a6 a8 K t c1 S u B c5 c N c0 D a4 b1 a7 c4 n b3 b4 E g2 d8 b9 a3 b7 f0 C M Xh k4 d2 c6 e5 W e6 U v h5 d1 b5 V3 V2 J g0 v8 g7 J7 g4 d5 l6 c7 g8 f4 a2 e3 f5 f7 e1 e9 d0 f9 L2 m0 g5 c9 y0 p3 M0 f1 h0 j7 e0 F4 M6 N2 F5 r4 w7 k9 D0 G5 e8 r8 r9 g9 q2 k0 h6 A8 r1 T5 d7 E1 m3 q4 M2 A1 E6 h2 m4 P3 P5 n7 q9 l1 j5 v5 h1 x5 j4 w0 t4 w3 M7 P0 t7 P9 Q0 T4 x9 N5 r7 R6 n8 x4 m7 B1 K0 v9 C1 v3 y6 H4 l3 m6 D7 T7 T8 m5 J8 B8 u2 r3 K4 K6 t3 P1 n5 x0 R2 D5 H8 H9 z0 n3 p8 N8 P4 v7 B9
 ·exact case_q2 f L V E5 F c2 j c3 d4 b2 d9 a0 h3 a9 h p e7 h9 I a5 A c8 a1 G b6 q x b0 r d3 b8 a6 a8 K t m9 c1 S u B c5 c N c0 D a4 b1 a7 c4 n b3 b4 E g2 b9 a3 b7 C M f6 g3 Xh k4 d2 c6 e5 W e6 U v h5 d1 b5 J g0 g4 k5 l6 c7 B7 f4 K1 a2 f5 h4 d6 k2 f7 e1 t0 d0 m0 l0 L9 g6 k6 u6 w6 p4 l4 k9 P8 e8 G9 r9 D3 j9 H6 p5 S2 r0 D6 S3 h7 B3 l9 U8 B5 j6 E4 N4 K3 t1 K9 m4 M3 R7 R9 h1 f2 I6 s1 I7 B2 s8 U5 s9 J1 D1 u7 f3 K2 j4 K7 F1 w4 n0 I3 l2 B4 V0 t2 r5 z2 T3 p0 M4 q6 Q4 y7 H2 l3 t9 U1 J3 L1 G0 m8 r3 E9 x0 q3 y8 E8 C0 x8 L3 w2 s5 C5 M5 j2 m1 N0 u5 N7 P2 C9 w8 A4 G6 Q8 Q9 q8 x2 H3 H5 v4 R4 s7 I0 S7 T2 E0 J2 V1 L6 F2 A6 R5 z4 u4 w1 C2 C3 L8 M1 M8 N3 w5 A2 y5 P7 G2 G3 Q3 Q5 j0 Q7 H1 A9 S5 n4 r2 D8 T6 U4 U6 E3 P6 Q1 m2 S1
end
section
set_option maxRecDepth 9200
set_option maxHeartbeats 19908000
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row_q (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v):
 0≤grade .nq k l s a d o (a%2) i b yy P R H T v w:=by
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
 suffices hsol:0≤7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P by simp only[grade];clear * - hsol;omega
 refine tree_q (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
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
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - red;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r7;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r21 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r0 r18 r27 r29;omega
 ·clear * - r0 r18 r28 r29;omega
 ·clear * - r0 r26 r5;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - tv;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nd;omega
 ·clear * - ne;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ne;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - na;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - na;omega
 ·clear * - na r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - r32 r45;omega
 ·clear * - r32 r45;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - r18 r30;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex na;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - na r18 r30;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - eu ex r18 r30;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na r32;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na r32;omega
 ·clear * - eu ex na;omega
 ·clear * - r18 r30 r45;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex;omega
 ·clear * - na r32;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex r32;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - r32;omega
 ·clear * - na;omega
 ·clear * - na;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex r18 r30;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - eu ex na r32;omega
 ·clear * - r18 r30;omega
 ·clear * - na r45;omega
 ·clear * - eu ex na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - ;omega
 ·clear * - ex r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - na r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - na r32;omega
 ·clear * - na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - na r32;omega
 ·clear * - ;omega
 ·clear * - na r32;omega
 ·clear * - r32 r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na r32 r45;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - r32;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - na r32;omega
