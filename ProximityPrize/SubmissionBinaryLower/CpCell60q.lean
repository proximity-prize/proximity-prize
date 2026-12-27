import ProximityPrize.SubmissionBinaryLower.CpTree60r
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false

open ProximityPrize.SubmissionBinaryLower.IntSum67.Short73

set_option linter.all false
private noncomputable abbrev ds730 : ProximityPrize.SubmissionBinaryLower.IntSum67.Proof := (kP 17 17 0xf044320215178e8fc94587a1213120c81cf05678211901858402cacba041f138f85d6432)
private noncomputable abbrev ds731 : ProximityPrize.SubmissionBinaryLower.IntSum67.Proof := (jP 29 (kP 16 16 0x4454842a241c183ac4241c18c04224ac4408244e442ec432408a243840702430) (kP 15 19 0x2110a2a242a307651f8a2c14241890c1086030c161958d0206271c2e8864422861c1070))
private noncomputable abbrev ds732 : ProximityPrize.SubmissionBinaryLower.IntSum67.Proof := (jP 68 (kP 18 18 0x112b08088201c0205621150544e051218042800f03c38610c84430210b9042a61090541a17060c408) (kP 17 18 0x895880884038411b840ac84542a27051230085003c1e1c610c88860842ec21215068b830c408))
private noncomputable abbrev ds733 : ProximityPrize.SubmissionBinaryLower.IntSum67.Proof := (jP 68 (kP 17 20 0x1a5618220c0e064541a2748108107b603c1a1c020d8186904321a18190b988540c2692121506888306408) (kP 17 20 0x1a5618220c0e0c46e322a0d13a4084083d501e0d0e0106c0c3482190d0c0c85c0c2692121506888306408))
private noncomputable abbrev ds734 : ProximityPrize.SubmissionBinaryLower.IntSum67.Proof := (jP 48 (kP 17 24 0xe13301706088340462150708908f0245e301b05128181cc450321a30109b814c0846236092b040c1541a6e0419138e83c6430) (kP 18 23 0x642640170604421150c404610a86422191e01836411401c34601090c0640211046c112b0806021020c44e21078642e890c86430))

set_option linter.all false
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
   ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
      (bR 15 (bR 7 (bR 3 (bR 1 (lR k) (bR 2 (lR l) (lR s))) (bR 5 (bR 4 (lR a) (lR d)) (bR 6 (lR o) (lR z)))) (bR 11 (bR 9 (bR 8 (lR i) (lR b)) (bR 10 (lR yy) (lR R))) (bR 13 (bR 12 (lR H) (lR T)) (bR 14 (lR w) (lR g))))) (bR 23 (bR 19 (bR 17 (bR 16 (lR e) (lR m)) (bR 18 (lR π₀) (lR xr))) (bR 21 (bR 20 (lR yr) (lR uu)) (bR 22 (lR zz) (lR y)))) (bR 27 (bR 25 (bR 24 (lR g₁) (lR zd)) (bR 26 (lR P) (lR rA))) (bR 29 (bR 28 (lR rB) (lR rC)) (bR 30 (lR rD) (lR rE))))))
      (bR 43 (bR 21 (bR 10 (bR 5 (bR 2 (bR 1 (lR (gF xV7)) (lR (gF xV8))) (bR 3 (lR (gF (aE (dE 7) xV15))) (bR 4 (lR (gF (sE (kE 1) xV15))) (lR (gF xV11))))) (bR 7 (bR 6 (lR (gF (sE (sE (kE 1) xV7) xV11))) (lR (gF (aE (dE 11) xV15)))) (bR 8 (lR (gF xV3)) (bR 9 (lR (gF (sE xV3 xV6))) (lR (gF xV6)))))) (bR 15 (bR 12 (bR 11 (lR (gF (sE (kE 1) xV6))) (lR (gF xV16))) (bR 13 (lR (gF (sE (aE (cE 2 5) (cE 4 14)) xV16))) (bR 14 (lR (gF (sE (aE xV0 (cE 2 7)) xV16))) (lR (gF (aE xV0 (cE 2 7))))))) (bR 18 (bR 16 (lR (gF (aE (mE (-2) xV4) xV5))) (bR 17 (lR (gF (sE (aE (kE 1) (cE 2 4)) xV5))) (lR (gF (sE (kE 1) xV22))))) (bR 19 (lR (gF xV23)) (bR 20 (lR (gF (aE (aE (aE (dE 3) (cE 2 5)) xV7) xV22))) (lR (gF xV24))))))) (bR 32 (bR 26 (bR 23 (bR 22 (lR (gF xV9)) (lR (oF (gF (dE 14)) (gF (dE 9))))) (bR 24 (lR (gF (aE (dE 4) xV25))) (bR 25 (lR (gF (aE xV4 xV25))) (lR (gF (aE (aE xV0 (cE 3 7)) xV12)))))) (bR 29 (bR 27 (lR (gF (aE (aE (kE 1) (cE 4 12)) xV17))) (bR 28 (lR (oF (gF (sE (aE xV3 (cE 3 7)) xV17)) (oF (gF (sE (aE (sE (cE 4 7) xV15) (cE 4 16)) xV17)) (gF (sE (sE (aE (aE (sE (cE 2 3) (cE 2 5)) (cE 2 7)) (cE 2 16)) xV17) xV22))))) (lR (gF (aE (aE (mE (-2) xV1) (cE 4 7)) (cE 3 16)))))) (bR 30 (lR (oF (gF (sE (aE (cE 2 5) (cE 4 14)) (cE 3 16))) (pF (gF (aE (sE (aE (aE (sE xV3 xV5) xV7) (cE 2 10)) (cE 2 14)) xV16)) (gF (sE (aE (sE (sE (aE (dE 3) xV5) xV7) (cE 2 10)) (cE 2 14)) xV16))))) (bR 31 (lR (oF (gF (dE 15)) (oF (pF (gF (dE 14)) (gF (dE 22))) (pF (gF (aE (nE (kE 1)) xV14)) (gF (aE (nE (kE 1)) xV22)))))) (lR (oF (gF (dE 15)) (oF (pF (gF (dE 23)) (gF (sE (cE 2 4) xV5))) (pF (gF (aE (nE (kE 1)) xV23)) (gF (aE (sE (nE (kE 1)) (cE 2 4)) xV5)))))))))) (bR 37 (bR 34 (bR 33 (lR (oF (gF (sE (aE (sE xV3 xV7) xV15) xV16)) (gF (aE (sE (aE (sE (nE (kE 2)) xV3) xV7) xV15) xV16)))) (lR (oF (gF (dE 2)) (oF (gF (sE (sE (dE 2) xV10) xV24)) (gF (sE (sE (dE 2) xV12) xV23)))))) (bR 35 (lR (oF (gF (dE 14)) (gF (aE (sE (aE (sE (aE xV3 (cE 2 4)) xV7) xV15) xV16) (cE 4 23))))) (bR 36 (lR (oF (gF (aE (sE (sE xV0 (cE 2 3)) (cE 4 10)) (cE 4 11))) (gF (sE (aE (sE (aE xV0 xV1) xV5) (cE 4 11)) (cE 2 14))))) (lR (gF (aE (sE (aE (aE (dE 0) (cE 2 3)) (cE 4 10)) (cE 4 11)) (cE 2 18))))))) (bR 40 (bR 38 (lR (gF (sE (aE (sE (sE xV0 (cE 2 3)) (cE 4 10)) (cE 4 11)) (cE 2 18)))) (bR 39 (lR (gF (aE (sE (aE (sE (aE xV1 (cE 2 3)) xV5) (cE 4 10)) (cE 2 14)) (cE 2 19)))) (lR (gF (sE (aE (sE (aE (sE (dE 1) (cE 2 3)) xV5) (cE 4 10)) (cE 2 14)) (cE 2 19)))))) (bR 41 (lR (gF (aE (sE (sE (aE (sE xV3 xV5) (cE 2 10)) xV12) (cE 2 14)) xV20))) (bR 42 (lR (gF (sE (aE (aE (sE (aE (dE 3) xV5) (cE 2 10)) xV12) (cE 2 14)) xV20))) (lR (gF (aE (sE (aE (sE (sE xV3 xV5) xV9) xV10) xV14) xV21))))))))) (bR 65 (bR 54 (bR 48 (bR 45 (bR 44 (lR (oF (gF (aE (dE 18) xV19)) (gF xV19))) (lR (gF (dE 18)))) (bR 46 (lR (oF (gF (sE xV20 xV21)) (gF (aE (dE 19) xV20)))) (bR 47 (lR (oF (gF (sE xV19 xV20)) (gF (sE xV19 xV21)))) (lR (gF (aE (kE 1) xV13)))))) (bR 51 (bR 49 (lR (oF (gF (aE (aE (kE 1) xV13) xV18)) (gF (sE (aE (aE (kE 1) xV13) xV19) xV21)))) (bR 50 (lR (gF (aE (sE (aE (sE (sE (aE (aE (sE (sE (cE 6 0) (cE 4 1)) (cE 2 2)) xV3) (cE 11 4)) (cE 4 5)) xV6) (cE 28 7)) (cE 6 8)) (cE 3 25)))) (lR (gF xV26)))) (bR 52 (lR (gF (sE (kE 1) xV26))) (bR 53 (lR (gF xV27)) (lR (gF (sE (kE 1) xV27))))))) (bR 59 (bR 56 (bR 55 (lR (gF xV28)) (lR (gF (sE (kE 1) xV28)))) (bR 57 (lR (oF (gF (aE (aE xV13 xV19) xV27)) (gF (aE (sE (aE xV13 xV19) xV21) xV28)))) (bR 58 (lR (gF xV29)) (lR (gF (sE (kE 1) xV29)))))) (bR 62 (bR 60 (lR (oF (gF (aE (aE xV13 xV18) xV29)) (gF (aE (sE (aE xV13 xV19) xV21) xV28)))) (bR 61 (lR (gF (dE 0))) (lR (oF (gF (sE (nE (kE 1)) xV4)) (gF xV4))))) (bR 63 (lR (oF (gF (dE 25)) (gF (aE (nE (kE 1)) xV25)))) (bR 64 (lR (gF (sE (aE (nE (kE 2)) xV10) xV12))) (lR (oF (gF (dE 4)) (gF (aE (nE (kE 1)) xV4))))))))) (bR 76 (bR 70 (bR 67 (bR 66 (lR (oF (gF (dE 7)) (gF (aE (nE (kE 1)) xV7)))) (lR (oF (gF (sE (aE (sE (nE (kE 2)) xV9) xV14) xV28)) (gF (aE (sE xV9 xV14) xV28))))) (bR 68 (lR (oF (gF (sE (nE (kE 1)) xV5)) (gF xV5))) (bR 69 (lR (oF (gF (sE (aE (dE 9) xV14) xV28)) (gF (aE (sE (aE (nE (kE 2)) xV9) xV14) xV28)))) (lR (oF (gF (sE (sE (dE 9) (cE 3 14)) xV28)) (gF (aE (aE (aE (nE (kE 2)) xV9) (cE 3 14)) xV28))))))) (bR 73 (bR 71 (lR (oF (gF (aE (sE (sE (nE (kE 4)) xV0) (cE 2 6)) (cE 2 27))) (gF (sE (aE xV0 (cE 2 6)) (cE 2 27))))) (bR 72 (lR (oF (gF (aE (sE (sE (nE (kE 2)) xV1) xV5) (cE 4 15))) (gF (sE (aE xV1 xV5) (cE 4 15))))) (lR (oF (gF (sE (nE (kE 2)) xV0)) (gF xV0))))) (bR 74 (lR (oF (gF (sE (dE 4) xV7)) (gF (aE (aE (nE (kE 1)) xV4) xV7)))) (bR 75 (lR (oF (gF (sE (aE (aE (nE (kE 2)) xV9) xV14) xV28)) (gF (aE (sE (dE 9) xV14) xV28)))) (lR (oF (gF (sE (sE (nE (kE 2)) xV0) (cE 2 4))) (gF (aE xV0 (cE 2 4))))))))) (bR 81 (bR 78 (bR 77 (lR (oF (gF (sE (aE (sE (sE (nE (kE 2)) xV0) xV9) xV14) xV28)) (gF (aE (sE (aE xV0 xV9) xV14) xV28)))) (lR (oF (gF (aE (aE (sE (nE (kE 2)) xV1) xV5) (cE 4 15))) (gF (sE (sE xV1 xV5) (cE 4 15)))))) (bR 79 (lR (oF (gF (sE (sE (sE (nE (kE 2)) xV18) (cE 2 25)) xV27)) (gF (aE (aE xV18 (cE 2 25)) xV27)))) (bR 80 (lR (oF (gF (sE (sE (sE (nE (kE 2)) (cE 2 5)) xV19) xV29)) (gF (aE (aE (cE 2 5) xV19) xV29)))) (lR (oF (gF (sE (sE (sE (nE (kE 2)) (cE 4 4)) xV19) xV29)) (gF (aE (aE (cE 4 4) xV19) xV29))))))) (bR 84 (bR 82 (lR (oF (gF (sE (sE (cE 2 0) xV18) xV27)) (gF (aE (aE (sE (nE (kE 2)) (cE 2 0)) xV18) xV27)))) (bR 83 (lR (oF (gF (aE (aE (dE 10) xV12) (cE 2 22))) (gF (sE (sE (aE (nE (kE 2)) xV10) xV12) (cE 2 22))))) (lR (oF (gF (sE (sE (sE (sE (dE 3) xV6) (cE 4 9)) xV19) xV29)) (gF (aE (aE (aE (aE (aE (nE (kE 2)) xV3) xV6) (cE 4 9)) xV19) xV29)))))) (bR 85 (lR (oF (gF (aE (sE (sE (sE (dE 0) (cE 2 1)) (cE 4 5)) (cE 2 12)) (cE 2 26))) (gF (sE (aE (aE (aE (aE (nE (kE 4)) xV0) (cE 2 1)) (cE 4 5)) (cE 2 12)) (cE 2 26))))) (bR 86 (lR (oF (gF (aE (aE xV0 (cE 2 6)) (cE 2 18))) (gF (sE (sE (sE (nE (kE 4)) xV0) (cE 2 6)) (cE 2 18))))) (lR (.le (aE (aE (aE (sE (aE (aE (sE (sE (sE (cE 7 0) (cE 3 1)) (cE 6 2)) xV4) (cE 2 5)) (cE 24 7)) (cE 2 10)) (cE 2 11)) (cE 2 13)) (cE 3 25)) (nE (kE 1)))))))))))
      (jP 33 (jP 46 (jP 56 (kP 16 18 0x24ac447e4070446a0c62405c4450444eb04284324c30641e341c0c123c0e440834024400) (jP 30 (jP 67 (kP 13 6 0x210c83c613308981cc04) (jP 68 (kP 15 18 0xa562088810cd1e1038205c48a891412276042187090c8a18242e8855b070e0d2408) (kP 15 16 0x29588221043207088dc9150a276042287050c12174c1c583430612046400))) (jP 30 (jP 68 (kP 16 19 0x24ac4088407014624454244ea042283d403c342e842a2c26541e841c14121c0e440864021c00) (kP 15 20 0x29588221038446e18c49150a275042107a30c0a170c26683d107060c0c1618249021a011c00)) (kP 15 19 0x52b1038246e80b89152228344ec08500f2219343048547098e11241e683870392044c00)))) (kP 15 17 0x14ac88fc917b02e6454689d810a2193430c8547098e11241e683870392044c00)) (jP 33 (kP 17 16 0x1a130d08948bde428723f0d1603891e0422a565b06a0810441e3217390c8f8709430) (jP 46 (jP 30 (jP 56 (kP 17 20 0x1256111f908f0407022350318880b8445022272c10ae079343226182d090c83c0c121e0711022e8083402) (jP 35 (kP 25 8 0x34323f209f1e034308da1803c3432190d0d038d0c819392404) (jP 67 (kP 13 6 0x210c83c613308981cc04) (jP 68 (kP 16 20 0x14ac208840862c782070205c24542450244e6042503c0c3884321430242e442a64241c1a24085404) (kP 15 19 0x52b1044208638f081c22372454289d810981e1438c86450c12176424583430612043404))))) (jP 31 (jP 70 (kP 13 6 0x111946a81f3072825404) (jP 65 (jP 56 (kP 17 18 0x4958208cb841111f948f0407006311017088a0444e58214d0c89860b424320f0f04088103402) (jP 35 (kP 15 7 0x1020923f2c78108c90c8a07240a) (jP 30 (jP 43 ds732 (jP 27 ds733 (jP 34 ds730 (jP 27 (kP 20 23 0x144ac3847e280702846e3445850056284543c44e1a448780427803c0283602c34a6432144302842e2842a784240a4181c40e19c0aa9c0802c04) (jP 48 (kP 17 17 0x64043a3f39161e8484c4832073c159e084640616100b2b0a0c174083e271f0bac864f03c) (jP 61 (kP 15 18 0xe13184448a850112151c2218f18109603707a29588180e0d2408289d90c8a1c3430) (jP 69 ds731 (kP 16 19 0x903e605c34549404142a4c78246e942464509042907a1cac306034084c4e7c1ef432208a4c30)))))))) (kP 16 20 0x14acb0824c782070246e505c245454503c4e08466042603cb4323430242a242664242422241e240e)))) (kP 12 3 0x83ec04882))) (jP 56 (jP 27 (kP 15 18 0x102e3c1c48d491fb212203648a090d302114ac38349021227241e486430e10383430) (jP 70 (kP 16 19 0x14ac488c247e2070b46a205c2450244e60420c38a43234306424241e1c1a9412240eb40ad408) (jP 72 (kP 16 18 0x14ac5890108c247e2070205c2450244e60420c38a43234306424241e1c1a2410b40ad408) (jP 65 (kP 17 18 0x4958208cb841111f948f0407006311017088a0444e58214d0c89860b424320f0f04088103402) (jP 27 (jP 81 (jP 43 (jP 34 (kP 17 20 0x682215010a8d4547e7a1211120a81c805678211501838402cac0e0d55020d89c6c2ea219030e0a0e01430) (jP 22 (kP 15 15 0x32b0446147e20e08158e271448608510c8e17302c68483080a085408) (jP 64 (jP 66 ds734 (jP 31 (jP 45 (kP 12 6 0x884c7ec6e85ac54c52) (kP 16 21 0xcac6090088cb084c0828080147e1070b46e405a605644521c4e34483042483f1c2eb02c34241410d408)) (kP 16 20 0x14ac088c20841070246e145e205c30562450344e1c486042103f603e84322430142e202c14108408))) (kP 16 20 0x14ac088c60801c781070145e305c20563450344e144860429432342e6424241e1410640834063404)))) (jP 34 ds730 (jP 22 (kP 15 16 0x19582230a3f107048b08158e271448608510c8e17302c68483080a085408) (jP 64 (jP 66 ds734 (jP 31 (jP 45 (kP 12 6 0x884c7ec6e85ac54c52) (kP 16 22 0xcac6090088cb084c0828080147e1070b46e405a6458605644521c4e34483042483f1c2eb02c34241410d408)) (kP 16 21 0x14ac088c20842070246e146a205c345820562450344e1c486042103f603e84322430142e202c14108408))) (kP 16 21 0x14ac088c60801c781070145e305c245820563450344e144860429432342e6424241e1410640834063404))))) (kP 13 4 0x45131a98b1090)) (kP 16 20 0x5426405c0c22446a447ec424483644504c34c04224acc41a4408444e341e142e2432143840705430)))))) (jP 31 (jP 61 (kP 14 7 0x207a40fcc263088c0e3018c04) (jP 66 (kP 15 19 0x32b1042307a38f041c0a36205c28a89140e273042a86470c1a153424583c5021a033404) (jP 45 (kP 12 6 0x884c7ec6e85ac54c52) (jP 30 (jP 43 ds732 (jP 27 ds733 (jP 27 (kP 20 23 0x144ac3847e280702846e3445850056284543c44e1a448780427803c0283602c34a6432144302842e2842a784240a4181c40e19c0aa9c0802c04) (jP 48 (kP 17 17 0x64043a3f39161e8484c4832073c159e084640616100b2b0a0c174083e271f0bac864f03c) (jP 34 ds730 (jP 69 ds731 (kP 15 16 0x107e5150a3734242830c1086561060183450206271c2e6864422861c703c))))))) (jP 70 (kP 15 20 0x1958623183d107028dcd1a902e145448a07139821203ca86470c0a153424583cd049a054408) (jP 27 (kP 17 22 0x6958108c3038191b848d0c05c322a31141289d2042601e0a0d8586944324a18190a8984d242426111907848206408) (jP 72 (kP 17 22 0x495878900c46101c088dc3468402e1115108a0644e6021200f28864643022150d09988483422220f0d041e8153408) (jP 34 (kP 12 2 0x84483c) (jP 22 (kP 12 2 0x82c83c) (jP 74 (kP 28 3 0x44948944494884892902c) (jP 81 (jP 65 (jP 48 (kP 17 19 0x7098c0b81c22423c091f8c848144a1e0719140c084240a8c41052b040c0344e120f390c8c0783430) (kP 15 17 0x205c28a850a8e3c342448a0c10983d308219584180a041c4e583d50c901e1c30)) (jP 43 (kP 15 18 0x65618904108c208838346e40ac5150e2714486084d0c8a180c2e2058d09060f5408) (jP 27 (kP 16 21 0x203e20442454642a646e447e2458083614480c34405660421c0614ac64084094344e141e342e84322070) (jP 48 (kP 15 19 0x1509b02e1c2228f091fb212383628959141e1a6042481452b1030741a689c907b01e3430) (jP 35 (kP 15 14 0xa13403e20885011e3c647e308c60d8e1a2406c8149068a0f083d) (kP 16 20 0x9426a05c4454442a4c221046c4244836a4504c34c04224ac4060941a744e341e142e4432c03c5430)))))) (kP 13 4 0x45131a98b1090)))))))))))) (jP 34 (jP 43 (kP 16 20 0x14ac2070246e205c205624542450344e14486042203f603e84323430242a0c260c220c0e0c0a6c08) ds730) (kP 16 20 0xc26703e383f084434545404342a0c222c78346e90425c061cac441a34081c4e94321c3830704c30)))))) (kP 18 20 0x152b0847e29179e05c19161e4543d13834487810a64323d0c1e42a1f099e4241f088a41e070396408070181c04))))
      ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,⟨c2,j⟩⟩⟩,⟨⟨c3,d4⟩,⟨b2,⟨d9,a0⟩⟩⟩⟩,⟨⟨⟨h3,e2⟩,⟨a9,⟨h,Q⟩⟩⟩,⟨⟨p,⟨e7,I⟩⟩,⟨a5,⟨A,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨G,b6⟩,⟨q,⟨x,r⟩⟩⟩,⟨⟨b8,⟨a6,t⟩⟩,⟨S,⟨u,B⟩⟩⟩⟩,⟨⟨⟨c5,c⟩,⟨D,⟨a4,b1⟩⟩⟩,⟨⟨a7,⟨c4,n⟩⟩,⟨b3,⟨b4,E⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b9,a3⟩,⟨b7,⟨C,M⟩⟩⟩,⟨⟨g3,⟨Xh,k4⟩⟩,⟨d2,⟨e5,W⟩⟩⟩⟩,⟨⟨⟨e6,U⟩,⟨v,⟨h5,d1⟩⟩⟩,⟨⟨b5,⟨J,c7⟩⟩,⟨f4,⟨a2,f5⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,e1⟩,⟨t0,⟨f9,s4⟩⟩⟩,⟨⟨F8,⟨G1,k0⟩⟩,⟨h7,⟨l9,F3⟩⟩⟩⟩,⟨⟨⟨F0,I1⟩,⟨S4,⟨Q2,G4⟩⟩⟩,⟨⟨G7,⟨R1,z1⟩⟩,⟨S8,⟨S9,f⟩⟩⟩⟩⟩⟩⟩
      (by decide +kernel)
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
