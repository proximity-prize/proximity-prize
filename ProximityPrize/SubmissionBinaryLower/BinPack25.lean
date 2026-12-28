import ProximityPrize.SubmissionBinaryLower.BinPack22
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
theorem uCD9 {i b v k r e w g a z u n D:ℤ} (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8≤1)
 (nd:u=0 → 0<n → 0<g → n-n%2≤D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (ds:z+a+2*g-w-r-e-1≤D+u) :
 0≤157*k+159*r-2*e+69*w-298*g+88*i+157*D
 := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 simp only [pow_zero,one_mul,cond_true] at cs
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,v3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : -1 ≤ D := by clear * - tw lo en eu;omega
  have h1 : -i ≤ k := by clear * - ki;omega
  have h2 : 0 ≤ a := by clear * - an;omega
  have h3 : 0 ≤ e := by clear * - en eu;omega
  have h4 : 0 ≤ v := by clear * - ii vn iv;omega
  have h5 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D ≤ -1 := by clear * - bad;omega
  have h6 : 4*v-3*i ≤ 2*k-w := by clear * - bn so vn;omega
  have h7 : 8*((e+u)/8)-2*e-u ≤ D := by clear * - tw lo en eu;omega
  have h8 : 8*((e+u)/8) ≤ e+u := by clear * - tw;omega
  have h10 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
  have h12 : e ≤ r := by clear * - er rn en eu;omega
  have h13 : g = 0 := by clear * - g0;omega
  have h14 : i ≤ 1 := by clear * - ii vn iv;omega
  have h15 : u = z+k-r+w := by clear * - ord;omega
  have h16 : w ≤ r+i := by clear * - wi;omega
  have h17 : z+a+2*g-w-r-e-1 ≤ D+u := by clear * - ds;omega
  have h18 : z = 32*(z/32) := by clear * - zd;omega
  have br2 : ((e+u)/8)-4*(z/32) ≤ -1 ∨ 0 ≤ ((e+u)/8)-4*(z/32) := by clear * - i;omega
  obtain a2_0_0|a2_1_0:=br2
  ·linarith only [a2_0_0, h0, h1, h10, h13, h14, h15, h17, h18, h2, h3, h5]
  ·have br3 : e ≤ 0 ∨ 1 ≤ e := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   ·linarith only [a2_1_0, a3_0_0, h12, h13, h15, h16, h18, h5, h7]
   ·linarith only [a2_1_0, a3_1_0, h0, h12, h13, h15, h18, h4, h5, h6, h8]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv⟩|⟨wm,wv,wp,va⟩
 ·have h0 : -1 ≤ D := by clear * - tw lo en eu;omega
  have h1 : -i ≤ k := by clear * - ki;omega
  have h2 : 0 ≤ a := by clear * - an;omega
  have h3 : 0 ≤ e := by clear * - en eu;omega
  have h4 : 0 ≤ r := by clear * - er rn en eu;omega
  have h5 : 0 ≤ v := by clear * - ii vn iv;omega
  have h6 : 0 ≤ z := by clear * - zn;omega
  have h7 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D ≤ -1 := by clear * - bad;omega
  have h8 : 2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have h9 : 32 ≤ g := by clear * - ge gd;omega
  have h10 : 4*v-3*i ≤ 2*k-w := by clear * - bn so vn;omega
  have h11 : 8*((e+u)/8)-2*e-u ≤ D := by clear * - tw lo en eu;omega
  have h12 : 8*((e+u)/8) ≤ e+u := by clear * - tw;omega
  have h17 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
  have h18 : e ≤ 1 := by clear * - en eu;omega
  have h19 : g = 32*(g/32) := by clear * - ge gd;omega
  have h20 : g ≤ r := by clear * - gr;omega
  have h21 : i ≤ 1 := by clear * - ii vn iv;omega
  have h22 : r = e+2*((r-e)/2) := by clear * - er rn en eu;omega
  have h23 : u+2*e-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
  have h24 : u = z+k-r+w := by clear * - ord;omega
  have h25 : z+a+2*g-w-r-e-1 ≤ D+u := by clear * - ds;omega
  have h26 : z = 0 := by clear * - zz;omega
  have br2 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - i;omega
  obtain a2_0_0|a2_1_0:=br2
  ·obtain a3_0_0|a3_1_0:=h8
   ·linarith only [a2_0_0, a3_0_0, h0, h10, h17, h21, h24, h3, h5, h6, h7, h9]
   ·linarith only [a2_0_0, a3_1_0, h0, h1, h17, h2, h21, h24, h25, h6, h7, h9]
  ·have br3 : (g/32) ≤ 1 ∨ 2 ≤ (g/32) := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   ·obtain a4_0_0|a4_1_0:=h8
    ·have br5 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - i;omega
     obtain a5_0_0|a5_1_0:=br5
     ·have br6 : ((r-e)/2) ≤ 17 ∨ 18 ≤ ((r-e)/2) := by clear * - i;omega
      obtain a6_0_0|a6_1_0:=br6
      ·linarith only [a4_0_0, a5_0_0, a6_0_0, h10, h18, h21, h22, h23, h24, h5, h6, h7, h9]
      ·linarith only [a2_1_0, a3_0_0, a6_1_0, h10, h11, h17, h19, h22, h24, h26, h5, h7]
     ·linarith only [a3_0_0, a5_1_0, h0, h10, h12, h18, h19, h20, h24, h26, h5, h7]
    ·linarith only [a2_1_0, a4_1_0, h0, h10, h12, h18, h21, h24, h26, h4, h5, h7]
   ·obtain a4_0_0|a4_1_0:=h8
    ·linarith only [a3_1_0, a4_0_0, h0, h10, h18, h19, h20, h21, h5, h7]
    ·linarith only [a2_1_0, a3_1_0, a4_1_0, h0, h10, h12, h18, h19, h21, h24, h26, h5, h7]
 ·obtain ⟨dn,de⟩:=nd un np (by clear * - ge;omega)
  have h0 : 0 ≤ D := by clear * - dn np;omega
  have h1 : 0 ≤ a := by clear * - an;omega
  have h2 : 0 ≤ e := by clear * - en eu;omega
  have h3 : 0 ≤ v := by clear * - ii vn iv;omega
  have h4 : 0 ≤ z := by clear * - zn;omega
  have h5 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D ≤ -1 := by clear * - bad;omega
  have h6 : 32 ≤ g := by clear * - ge gd;omega
  have h7 : 4*v-3*i ≤ 2*k-w := by clear * - bn so vn;omega
  have h8 : D+e ≤ 0 ∨ D+2*e = 8*((D+2*e)/8) := by clear * - de;omega
  have h17 : a+2*g-w-r ≤ n ∨ 2*g-r-i ≤ 2*n := by clear * - nv;omega
  have h19 : e ≤ 1 := by clear * - en eu;omega
  have h20 : g = 32*(g/32) := by clear * - ge gd;omega
  have h21 : i ≤ 1 := by clear * - ii vn iv;omega
  have h22 : n-1 ≤ D := by clear * - dn np;omega
  have h23 : r = e+2*((r-e)/2) := by clear * - er rn en eu;omega
  have h24 : u = 0 := by clear * - un;omega
  have h25 : u = z+k-r+w := by clear * - ord;omega
  have h26 : z+a+2*g-w-r-e-1 ≤ D+u := by clear * - ds;omega
  have h27 : z = 0 := by clear * - zz;omega
  obtain a2_0_0|a2_1_0:=h17
  ·linarith only [a2_0_0, h0, h1, h19, h21, h22, h24, h25, h3, h4, h5, h6, h7]
  ·obtain a3_0_0|a3_1_0:=h8
   ·linarith only [a2_1_0, a3_0_0, h2, h21, h22, h24, h25, h27, h3, h5, h6, h7]
   ·have br4 : e ≤ 0 ∨ 1 ≤ e := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    ·linarith only [a2_1_0, a4_0_0, h1, h21, h22, h24, h25, h26, h3, h4, h5, h6, h7]
    ·have br5 : ((D+2*e)/8) ≤ 2 ∨ 3 ≤ ((D+2*e)/8) := by clear * - i;omega
     obtain a5_0_0|a5_1_0:=br5
     ·linarith only [a2_1_0, a3_1_0, a4_1_0, a5_0_0, h21, h22, h24, h25, h27, h3, h5, h6, h7]
     ·have br6 : (g/32) ≤ 1 ∨ 2 ≤ (g/32) := by clear * - i;omega
      obtain a6_0_0|a6_1_0:=br6
      ·have br7 : ((r-e)/2) ≤ 11 ∨ 12 ≤ ((r-e)/2) := by clear * - i;omega
       obtain a7_0_0|a7_1_0:=br7
       ·have br8 : ((D+2*e)/8) ≤ 3 ∨ 4 ≤ ((D+2*e)/8) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        ·linarith only [a3_1_0, a7_0_0, a8_0_0, h1, h19, h21, h23, h24, h25, h26, h3, h4, h6, h7]
        ·have br9 : ((r-e)/2) ≤ 8 ∨ 9 ≤ ((r-e)/2) := by clear * - i;omega
         obtain a9_0_0|a9_1_0:=br9
         ·have br10 : ((D+2*e)/8) ≤ 4 ∨ 5 ≤ ((D+2*e)/8) := by clear * - i;omega
          obtain a10_0_0|a10_1_0:=br10
          ·linarith only [a10_0_0, a3_1_0, a9_0_0, h1, h19, h21, h23, h24, h25, h26, h3, h4, h6, h7]
          ·have br11 : ((r-e)/2) ≤ 6 ∨ 7 ≤ ((r-e)/2) := by clear * - i;omega
           obtain a11_0_0|a11_1_0:=br11
           ·have br12 : ((D+2*e)/8) ≤ 5 ∨ 6 ≤ ((D+2*e)/8) := by clear * - i;omega
            obtain a12_0_0|a12_1_0:=br12
            ·linarith only [a11_0_0, a12_0_0, a3_1_0, h1, h19, h21, h23, h24, h25, h26, h3, h4, h6, h7]
            ·linarith only [a12_1_0, a3_1_0, h1, h19, h21, h24, h25, h26, h3, h4, h5, h6, h7]
           ·linarith only [a10_1_0, a11_1_0, a3_1_0, a6_0_0, h19, h20, h23, h24, h25, h27, h3, h5, h7]
         ·linarith only [a3_1_0, a6_0_0, a8_1_0, a9_1_0, h19, h20, h23, h24, h25, h27, h3, h5, h7]
       ·linarith only [a3_1_0, a5_1_0, a6_0_0, a7_1_0, h19, h20, h23, h24, h25, h27, h3, h5, h7]
      ·linarith only [a6_1_0, h0, h1, h19, h20, h21, h24, h25, h26, h3, h4, h5, h7]
 ·have h0 : -1 ≤ D := by clear * - tw lo en eu;omega
  have h1 : 0 ≤ a := by clear * - an;omega
  have h2 : 0 ≤ e := by clear * - en eu;omega
  have h3 : 0 ≤ v := by clear * - ii vn iv;omega
  have h4 : 0 ≤ z := by clear * - zn;omega
  have h5 : 157*k+159*r-2*e+69*w-298*g+88*i+157*D ≤ -1 := by clear * - bad;omega
  have h6 : 32 ≤ g := by clear * - ge gd;omega
  have h7 : 4*v-3*i ≤ 2*k-w := by clear * - bn so vn;omega
  have h8 : 8*((e+u)/8)-2*e-u ≤ D := by clear * - tw lo en eu;omega
  have h9 : 8*((e+u)/8) ≤ e+u := by clear * - tw;omega
  have h23 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
  have h25 : e ≤ 1 := by clear * - en eu;omega
  have h26 : g = 32*(g/32) := by clear * - ge gd;omega
  have h28 : i ≤ 1 := by clear * - ii vn iv;omega
  have h29 : r = e+2*((r-e)/2) := by clear * - er rn en eu;omega
  have h30 : u+2*e-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
  have h31 : u = z+k-r+w := by clear * - ord;omega
  have h32 : w = 2*g+a-r := by clear * - wm;omega
  have h33 : w ≤ 2*r+i-4*v := by clear * - wv;omega
  have h35 : z = 0 := by clear * - zz;omega
  have br2 : ((e+u)/8) ≤ 5 ∨ 6 ≤ ((e+u)/8) := by clear * - i;omega
  obtain a2_0_0|a2_1_0:=br2
  ·have br3 : ((r-e)/2) ≤ 10 ∨ 11 ≤ ((r-e)/2) := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   ·linarith only [a2_0_0, a3_0_0, h1, h23, h25, h28, h29, h3, h31, h32, h4, h6, h7]
   ·have br4 : (g/32) ≤ 1 ∨ 2 ≤ (g/32) := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    ·have br5 : ((e+u)/8) ≤ 4 ∨ 5 ≤ ((e+u)/8) := by clear * - i;omega
     obtain a5_0_0|a5_1_0:=br5
     ·have br6 : e ≤ 0 ∨ 1 ≤ e := by clear * - i;omega
      obtain a6_0_0|a6_1_0:=br6
      ·have br7 : ((r-e)/2) ≤ 12 ∨ 13 ≤ ((r-e)/2) := by clear * - i;omega
       obtain a7_0_0|a7_1_0:=br7
       ·linarith only [a5_0_0, a6_0_0, a7_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
       ·have br8 : ((e+u)/8) ≤ 3 ∨ 4 ≤ ((e+u)/8) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        ·have br9 : ((r-e)/2) ≤ 13 ∨ 14 ≤ ((r-e)/2) := by clear * - i;omega
         obtain a9_0_0|a9_1_0:=br9
         ·linarith only [a6_0_0, a8_0_0, a9_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
         ·have br10 : w ≤ 36 ∨ 37 ≤ w := by clear * - i;omega
          obtain a10_0_0|a10_1_0:=br10
          ·have br11 : i ≤ 0 ∨ 1 ≤ i := by clear * - i;omega
           obtain a11_0_0|a11_1_0:=br11
           ·linarith only [a11_0_0, a8_0_0, h0, h1, h2, h3, h30, h31, h32, h4, h5, h6, h7]
           ·have br12 : ((e+u)/8) ≤ 2 ∨ 3 ≤ ((e+u)/8) := by clear * - i;omega
            obtain a12_0_0|a12_1_0:=br12
            ·have br13 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - i;omega
             obtain a13_0_0|a13_1_0:=br13
             ·linarith only [a12_0_0, a13_0_0, a6_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
             ·have br14 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - i;omega
              obtain a14_0_0|a14_1_0:=br14
              ·have br15 : ((r-e)/2) ≤ 17 ∨ 18 ≤ ((r-e)/2) := by clear * - i;omega
               obtain a15_0_0|a15_1_0:=br15
               ·linarith only [a14_0_0, a15_0_0, a6_0_0, h1, h23, h28, h29, h3, h31, h32, h4, h6, h7]
               ·linarith only [a14_0_0, a15_1_0, h0, h1, h2, h23, h28, h29, h3, h31, h32, h4, h5, h7]
              ·linarith only [a13_1_0, a14_1_0, a4_0_0, h0, h2, h26, h29, h3, h31, h35, h5, h7, h9]
            ·linarith only [a10_0_0, a11_1_0, a12_1_0, a4_0_0, a9_1_0, h26, h29, h31, h35, h5, h8]
          ·linarith only [a10_1_0, a4_0_0, a8_0_0, h23, h26, h28, h3, h31, h4, h5, h7, h8]
        ·linarith only [a4_0_0, a7_1_0, a8_1_0, h23, h26, h29, h3, h31, h35, h5, h7, h8]
      ·have br7 : ((e+u)/8) ≤ 3 ∨ 4 ≤ ((e+u)/8) := by clear * - i;omega
       obtain a7_0_0|a7_1_0:=br7
       ·have br8 : ((r-e)/2) ≤ 13 ∨ 14 ≤ ((r-e)/2) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        ·linarith only [a7_0_0, a8_0_0, h1, h25, h28, h29, h3, h30, h31, h32, h4, h5, h6, h7]
        ·have br9 : ((e+u)/8) ≤ 2 ∨ 3 ≤ ((e+u)/8) := by clear * - i;omega
         obtain a9_0_0|a9_1_0:=br9
         ·have br10 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - i;omega
          obtain a10_0_0|a10_1_0:=br10
          ·linarith only [a10_0_0, a9_0_0, h1, h25, h28, h29, h3, h30, h31, h32, h4, h5, h6, h7]
          ·have br11 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - i;omega
           obtain a11_0_0|a11_1_0:=br11
           ·linarith only [a11_0_0, a6_1_0, h1, h28, h3, h30, h31, h32, h4, h5, h6, h7, h9]
           ·linarith only [a10_1_0, a11_1_0, a4_0_0, a6_1_0, h26, h29, h3, h30, h31, h35, h5, h7, h9]
         ·linarith only [a4_0_0, a6_1_0, a8_1_0, a9_1_0, h26, h29, h3, h30, h31, h35, h5, h7, h9]
       ·have br8 : ((r-e)/2) ≤ 12 ∨ 13 ≤ ((r-e)/2) := by clear * - i;omega
        obtain a8_0_0|a8_1_0:=br8
        ·linarith only [a5_0_0, a8_0_0, h1, h25, h28, h29, h3, h30, h31, h32, h4, h5, h6, h7]
        ·linarith only [a4_0_0, a6_1_0, a7_1_0, a8_1_0, h26, h29, h3, h30, h31, h35, h5, h7, h9]
     ·linarith only [a3_1_0, a4_0_0, a5_1_0, h0, h2, h26, h29, h3, h31, h35, h5, h7, h8]
    ·linarith only [a2_0_0, a4_1_0, h1, h2, h26, h28, h3, h30, h31, h32, h4, h5, h7, h9]
  ·have br3 : ((e+u)/8) ≤ 10 ∨ 11 ≤ ((e+u)/8) := by clear * - i;omega
   obtain a3_0_0|a3_1_0:=br3
   ·have br4 : (g/32) ≤ 1 ∨ 2 ≤ (g/32) := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    ·linarith only [a2_1_0, a4_0_0, h0, h1, h25, h26, h28, h3, h31, h32, h33, h35, h5, h9]
    ·linarith only [a3_0_0, a4_1_0, h0, h1, h2, h23, h26, h28, h3, h31, h32, h4, h5, h7]
   ·have br4 : (g/32) ≤ 2 ∨ 3 ≤ (g/32) := by clear * - i;omega
    obtain a4_0_0|a4_1_0:=br4
    ·linarith only [a3_1_0, a4_0_0, h0, h1, h25, h26, h28, h3, h31, h32, h33, h35, h5, h9]
    ·linarith only [a4_1_0, h0, h1, h25, h26, h28, h3, h32, h33, h5, h7]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsTMiddle69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

structure Middle69 (i v k r e w g a:ℤ) : Prop where
  shift : a+2*g-2*w≤k ∨ r-2*w≤2*k
  three : g=0 → v=1 → k=1-2*w ∨ 2+r-2*w≤2*k
  small : g=0 → r=1 → w=1 → False
  large : w≤r+i ∨ 2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4

private theorem uCXR {i r w g e q t m f c j b:ℤ}
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i≤b)
    (h5:2*w-r≤max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2≤j+2*c)
    (full:r≤q) (spill:r+2*i<2*w) :
    2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4:=by
  have h:2*w-r≤2*m-q+2*i:=by omega
  clear h5
  by_cases hm:q≤(m+1)/2+b+i
  ·left;omega
  right;omega

private theorem uCXS {b:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n)
    (st:ugh.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (far:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection →
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)) :
    Middle69 kind.lowAllowance kind.threeCredit n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have pair:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
    have u:=p.w_eq
    have v:=p.phi_eq
    have q:=p.wronskian
    unfold w;omega
  have pm:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
    have a:=p.polar_eq
    unfold w;omega
  have nq:0≤n.wronskianOrder:=by
    have u:=p.effective_pole_nonneg
    have v:=p.effective_pole_cap
    omega
  have shift:2*w-r≤max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
    have h:=p.shift_cap
    have l:=p.loss
    have v:=p.phi_eq
    unfold w
    omega
  have cost:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
  rw [p.umD] at cost
  have fee : n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2≤n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w;omega
    rwa [eq]
  have apply_cost:=uCXR p.second_factor p.wronskian sr p.middle_lower shift fee
  have tri:=p.root_triangle
  change Middle69 _ _ _ r _ w _ _
  constructor
  ·omega
  ·intro g v
   have kt:kind=.three:=by clear * - v;cases kind <;> simp_all [TerminalSiteKind.threeCredit]
   have tp:=p.polar_triangle
   have a:=p.three_leading kt
   have cap:=p.three_effective_pole_cap kt
   have m:=p.effective_pole_nonneg
   omega
  ·intro g er ew
   have en:n.finalSource=1:=by
    have v:=p.second_source_simple
    unfold r at er
    omega
   have ho:kind.isNode=0:=by
    by_contra hn
    have ok:kind.isNode=1:=by clear * - hn;cases kind <;> simp_all [TerminalSiteKind.isNode]
    have he:=p.originY1 ok
    rw[if_neg (by omega)] at he
    omega
   have iz:kind.lowAllowance=0:=by
    clear * - ho;cases kind <;> simp_all [TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance]
   have qr:r≤n.wronskianOrder:=by
    have u:=p.uiX
    have a:=p.first_numerator_nonneg
    have b:=p.second_factor
    have q:=p.wronskian
    omega
   have c:=apply_cost qr (by omega)
   omega
  ·by_cases z:w≤r+kind.lowAllowance
   ·exact Or.inl z
   right
   have u:=far (by exact lt_of_not_ge z)
   change w=2*n.secondNumerator+n.leading-r at u
   have ki:=st.k
   have ii:=st.ii
   have rn:=st.rn
   change 0≤r at rn
   have h:=p.shift_triangle
   exact apply_cost (by omega) (by omega)

theorem uqy {strong:Bool} (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (fr:EFrame strong j l (ucY D x) (uem D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))) z u a d) :
    Middle69 (ucY D x) (udQ D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=ujT D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai,av] at fr ⊢
  apply uCXS p fr.st
  have kn:=fr.st.k
  have cs:=fr.cases
  dsimp only at cs
  change 2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))+kind.lowAllowance <
    ord x (ext (planeMap (A.secondG B)))-ord x (ext R) → _
  intro z0
  change ord x (ext (planeMap (A.secondG B)))-ord x (ext R) =
    2*ord x (ext (planeMap (A.secondG B)))+ord x (ext (planeMap (D.gj 2)))-
     (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
  rcases cs with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  ·omega
  ·exact u.resolve_left (not_le.mpr z0)
  ·omega
  ·exact u

end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTMiddle69

section ProofsTZ5Locator67
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative

/-- Retain only the low terms of the locator when bounding the degree
of a derivative. The other summand can be absorbed into a square. -/
structure Split (Y₀ : E) : Prop where
 nz : Y₀ ≠ 0
 dy : ∂ Y₀ ≠ 0
 simple : ∀ l : ℕ, l < 4 → ∃ V : E, ∂ V = 0 ∧ ∂ Y₀ = V^(2^l)
 split : ∀ l : ℕ, l < 4 → ∃ P V : E, P ≠ 0 ∧ (∀ x, 0 ≤ ord x P) ∧
   spatialDegree P < 2*(2:ℤ)^l ∧ Y₀/∂ Y₀ = P + (V^2)^(2^l)

lemma nz {A:E} (d : ∂ A ≠ 0) : A ≠ 0 := by
 intro h
 apply d
 rw[h, umm]

lemma uzS (A:E) : ∂ (A^2) = 0 := by
 rw[pow_two, ugO, mul_comm A, CharTwo.add_self_eq_zero]

lemma add_zero (A:E) : A + A = 0 := CharTwo.add_self_eq_zero _


lemma cancel_pow (a b:E) (d:ℕ) :
 (a+b)^(2^d) = a^(2^d)+b^(2^d) :=
 add_pow_char_pow _ _ 2 d

lemma ds_shift {A V:E} (dv:∂ V=0) : ∂ (A+V)=∂ A := by
 rw[ufR,dv, _root_.add_zero]

lemma uDIR {l:ℕ} (small:l<4) {p n a b:ℤ} (power:p=(2:ℤ)^l)
 (low:n-n%2 ≤ p*a) (hi:a-a%2 ≤ b) : max (n-n%16) (n+2-(n+2)%16-4) ≤ p*b := by
 rw[max_le_iff]
 subst p
 interval_cases l <;> norm_num at * <;> omega


lemma uAk3 {A:E} (an:A≠0) (da:∂ A≠0) (x:F) :
 ord x (A/∂ A)≤ord x A%2 := by
 rw[ord_div x an da]
 have:=ugV x an da
 omega

lemma uAk0 {A:E} (an:A≠0) (da:∂ A≠0) :
 1 ≤ spatialDegree (A/∂ A) := by
 rw[ufz an da]
 have:=ujh A da
 omega

variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}

lemma shifted (s:Split Y₀) (A:E) (sm:l<4)
 (eq:A+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 ∃ P W:E, P≠0 ∧ (∀x,0≤ord x P) ∧ spatialDegree P<2*(2:ℤ)^l ∧
  W≠0 ∧ ∂ W=∂ U ∧ A+P=W^(2^l) := by
 obtain ⟨P,V,pn,reg,hd,de⟩:=s.split l sm
 have ds:∂ (U+V^2)=∂ U:=by rw[ufR,uzS,_root_.add_zero]
 refine ⟨P,U+V^2,pn,reg,hd,nz (by rw[ds];exact du),ds,?_⟩
 rw[cancel_pow,←eq,de,←add_assoc,add_assoc (A+P),add_zero,_root_.add_zero]

lemma uBDf (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)^2) ≤ 0 := by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=ukm sn
 rw[e,udA wn,Nat.cast_pow,Nat.cast_ofNat] at deg
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ujh W dw'
 rw[dw] at b
 have lo:=uAk0 mn dm
 rw[ufz (pow_ne_zero _ du) (pow_ne_zero _ an),udA du,
   udA an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm hd deg b lo
 interval_cases l <;> norm_num at * <;> omega

lemma uAkz (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F) :
 -2*(ord x M%2) ≤ ord x ((∂ U)^(2^l)/(M/∂ M)^2) := by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=ulG x an pn sn
 rw[e,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at tr
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ugV x wn dw'
 rw[dw] at b
 have lo:=uAk3 mn dm x
 have r:=reg x
 rw[ord_div x (pow_ne_zero _ du) (pow_ne_zero _ an),ord_pow x du,
   ord_pow x an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm tr b lo r
 interval_cases l <;> norm_num at * <;> omega

variable {f:FractionRing (Polynomial F)}

lemma derivative_one : ∂ (1:E) = 0 := by
 rw[←one_pow (2:ℕ),uzS]

lemma near_order (df:∂ f≠0) (x:F) :
 ord x (f+1)-ord x (f+1)%2 ≤ ord x (∂ f) := by
 have dz:∂ (f+1)=∂ f:=ds_shift derivative_one
 have dn:∂ (f+1)≠0:=by rw[dz];exact df
 have b:=ugV x (nz dn) dn
 rwa[dz] at b

lemma near_unit (s:Split Y₀) (df:∂ f≠0) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:12≤ord x (f+1)) :
 ord x (∂ (Y₀*f))=0 := by
 have lo:=near_order df x
 have h:=uiJ x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[ord_mul x s.dy (nz df),ord_mul x s.nz df]
   omega)
 rw[ugO,h.2,ord_mul x s.dy (nz df),uy,fu,_root_.add_zero]

/-- With a unit derivative of the product, the shifted quotient measures
the logarithmic derivative exactly, including both locator factors. -/
lemma uAWf (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (x:F)
 (uy:ord x (∂ Y₀)=0) (fu:ord x f=0) (pos:0<ord x Y₀+ord x (∂ f/f)) :
 ord x (∂ (Y₀*f))=0 ∧
 ord x (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀)=ord x (∂ f/f)+2*ord x Y₀ := by
 rw[ord_div x df (nz df),fu,sub_zero] at pos ⊢
 have h:=uiJ x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[ord_mul x s.dy (nz df),ord_mul x s.nz df,uy,fu]
   omega)
 have unit:ord x (∂ (Y₀*f))=0:=by
  rw[ugO,h.2,ord_mul x s.dy (nz df),uy,fu,_root_.add_zero]
 refine ⟨unit,?_⟩
 have eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=Y₀^2*∂ f/(∂ (Y₀*f)*∂ Y₀):=by
  rw[div_add_div _ _ dm s.dy]
  congr 1
  rw[ugO]
  linear_combination (Y₀*f*∂ Y₀)*CharTwo.two_eq_zero (R:=E)
 rw[eq,ord_div x (mul_ne_zero (pow_ne_zero 2 s.nz) df) (mul_ne_zero dm s.dy),
   ord_mul x (pow_ne_zero 2 s.nz) df,ord_pow x s.nz,ord_mul x dm s.dy,unit,uy]
 norm_num
 omega

lemma uCa8 (df:∂ f≠0) (x:F) (fu:ord x f=0) (on1:ord x (f+1)%2=1) :
 ord x (∂ f/f)=ord x (f+1)-1:=by
 have dz:∂ (f+1)=∂ f:=ds_shift derivative_one
 have dn:∂ (f+1)≠0:=by rw[dz];exact df
 rw[ord_div x df (nz df),fu,sub_zero,←dz]
 exact (uq2 x (nz dn) on1).2

lemma near_D (df:∂ f≠0) (x:F) (fu:ord x f=0) :
 ord x (f+1)-ord x (f+1)%2≤ord x (∂ f/f):=by
 rw[ord_div x df (nz df),fu,sub_zero]
 exact near_order df x

/-- An odd multiple of the power is separated from any multiple of 32
by at least that power. -/
lemma uDF4 {g e D c b p:ℤ} (sm:l<4) (hp:p=(2:ℤ)^l) (gd:32∣g)
 (ord:p*c=D+2*e) (der:c-c%2≤b) :
 D-8≤p*b-2*e ∧ (g-2*e≤p*b-2*e ∨ 2*D-g+2*e≤p*b-2*e) := by
 subst p
 interval_cases l <;> norm_num at * <;> omega

def uAoj (e D y:ℤ) : Prop :=
 ∀g:ℤ, 32∣g → D-8≤y ∧ (g-2*e≤y ∨ 2*D-g+2*e≤y)

lemma ratio_near (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) :
 uAoj (ord x Y₀) (ord x (∂ f/f)) (ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f))^2)) := by
 have mn:=mul_ne_zero s.nz (nz df)
 intro g gd
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·obtain ⟨unit,ord⟩:=uAWf s df dm x uy fu pos
  rw[eq,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[ord_div x (pow_ne_zero _ du) (pow_ne_zero _ (div_ne_zero mn dm)),
     ord_pow x du,ord_pow x (div_ne_zero mn dm),ord_div x mn dm,unit,
     ord_mul x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  exact uDF4 sm rfl gd ord (ugV x (nz du) du)
 have lo:=near_D df x fu
 have bound:=uAkz s mn dm sm eq du x
 rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at bound
 omega

lemma uA8Q (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0)
 (R:E) (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=R^(16:ℕ)) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) :
 (ord x (∂ f/f)+2*ord x Y₀)%16=0 := by
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·have h:=(uAWf s df dm x uy fu pos).2
  have rn:R≠0:=by
   intro rz
   have z:ord x (0:E)=0:=by simp[ord]
   rw[eq,rz,zero_pow (by decide : (16:ℕ)≠0), z] at h
   omega
  rw[eq,ord_pow x rn] at h
  norm_num at h
  omega
 have lo:=near_D df x fu
 omega

lemma uDLl (s:Split Y₀) (df:∂ f≠0) (sm:l<4)
 (eq:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (nh:12≤ord x (f+1)) :
 max (ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16) (ord x Y₀+ord x (f+1)+2-(ord x Y₀+ord x (f+1)+2)%16-4) ≤ (2:ℤ)^l*ord x (∂ U) := by
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de:∂ (Y₀*(f+1))=(U+V)^(2^l):=by
  rw[cancel_pow,←hv,←eq,mul_add,mul_one,ufR]
 have dz:∂ (U+V)=∂ U:=ds_shift dv
 have dn:∂ (U+V)≠0:=by rw[dz];exact du
 have fn:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact df
 have nn:=nz dn
 have d0:∂ (Y₀*(f+1))≠0:=by rw[de];exact pow_ne_zero _ nn
 have h:=ugV x (mul_ne_zero s.nz (nz fn)) d0
 rw[de,ord_pow x nn,Nat.cast_pow,Nat.cast_ofNat,ord_mul x s.nz (nz fn)] at h
 have q:=ugV x nn dn
 rw[dz] at q
 exact uDIR sm rfl (by omega:ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%2 ≤ (2:ℤ)^l*ord x (U+V)) q

lemma uDPn (s:Split Y₀) (A R:E) (eq:A+Y₀/∂ Y₀=R^(16:ℕ))
 (an:A≠0) (x:F) (neg:ord x A<0) : 16 ∣ ord x A := by
 obtain ⟨P,V,pn,reg,_,de⟩:=s.split 3 (by decide)
 have h:A+P=(R+V)^(2^4):=by
  rw[cancel_pow,show 2^4=(16:ℕ) by decide,←eq,de,←add_assoc,
   add_assoc (A+P),←pow_mul,show 2*2^3=(16:ℕ) by decide,add_zero,_root_.add_zero]
 have z:=uiJ x an pn (neg.trans_le (reg x))
 have n:R+V≠0:=by
  intro hn; apply z.1
  rw[h,hn,zero_pow (by decide : 2^4≠(0:ℕ))]
 rw[←z.2,h,ord_pow x n]
 norm_num

def tariff (m:ℤ):ℤ := if 8≤m%16 then -8 else if 4≤m%16 then -4 else 0

lemma floor_log {a b t p:ℤ} (pos:0<l) (sm:l<4) (hp:p=(2:ℤ)^l) (h:t%4≤1)
 (lo:a-a%2≤b) (bd:t-p*a≤t%2) (dv:t-p*a<0 → 16 ∣ t-p*a) :
 tariff t≤p*(b-a) := by
 have alt:t-p*a=0 ∨ t-p*a=1 ∨ 16 ∣ t-p*a:=by
  by_cases n:t-p*a<0
  ·exact .inr (.inr (dv n))
  omega
 clear dv
 unfold tariff
 subst p
 interval_cases l <;> norm_num at * <;> split_ifs <;> omega

lemma uA8P (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0)
 (R:E) (eq:M/∂ M+Y₀/∂ Y₀=R^(16:ℕ)) (sm:l<4) (de:∂ M=U^(2^l)) (du:∂ U≠0)
 (x:F) (tw:ord x M%4≤1) :
 tariff (ord x M) ≤ ord x ((∂ U/U)^(2^l)) := by
 have un:=nz du
 have b:=uAk3 mn dm x
 have d:=uDPn s _ R eq (div_ne_zero mn dm) x
 rw[ord_div x mn dm,de,ord_pow x un,Nat.cast_pow,Nat.cast_ofNat] at b d
 rw[ord_pow x (div_ne_zero du un),ord_div x du un,Nat.cast_pow,Nat.cast_ofNat]
 have pos:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at de
  apply du
  rw[←de]
  exact uzS (rationalOdd M)
 exact floor_log pos sm rfl tw (ugV x un du) b d

lemma log_near (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (de:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (eu:ord x Y₀≤1) (uy:ord x (∂ Y₀)=0)
 (fu:ord x f=0) (nh:0<ord x (f+1))
 (lo:tariff (ord x (Y₀*f))≤ord x ((∂ U/U)^(2^l))) :
 max (ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16) (ord x Y₀+ord x (f+1)+2-(ord x Y₀+ord x (f+1)+2)%16-4)≤ord x ((∂ U/U)^(2^l)) := by
 by_cases h:ord x Y₀+ord x (f+1)<14
 ·rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at lo
  unfold tariff at lo
  rw[max_le_iff]
  split_ifs at lo <;> omega
 have q:=uDLl s df sm de du x ey (by omega)
 have z:=near_unit s df x ey uy fu (by omega)
 rw[de,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at z
 rw[ord_pow x (div_ne_zero du (nz du)),ord_div x du (nz du),Nat.cast_pow,Nat.cast_ofNat,mul_sub,z,sub_zero]
 exact q


def Near (Y₀ f:E) (x:F) : Prop :=
  0≤ord x Y₀ ∧ ord x Y₀≤1 ∧ ord x (∂ Y₀)=0 ∧ ord x f=0 ∧ 0<ord x (f+1)

def First (Y₀ f T:E) : Prop :=
  (∀x:F,-2*(ord x (Y₀*f)%2)≤ord x T) ∧
  ∀x:F, Near Y₀ f x → uAoj (ord x Y₀) (ord x (∂ f/f)) (ord x T)

def Second (Y₀ f T:E) : Prop :=
  (∀x:F,tariff (ord x (Y₀*f))≤ord x T) ∧
  ∀x:F, Near Y₀ f x → (ord x (∂ f/f)+2*ord x Y₀)%16=0 ∧
   max (ord x (f+1)+ord x Y₀-(ord x (f+1)+ord x Y₀)%16) (ord x (f+1)+ord x Y₀+2-(ord x (f+1)+ord x Y₀+2)%16-4)≤ord x T

/-- Three alternatives for the fifth power-of-two level. Removing the
simple locator contribution from the reciprocal logarithmic derivative
lets us distinguish the two charges without a degree loss at infinity. -/
theorem three (s:Split Y₀) (df:∂ f≠0) (tw:∀x:F,ord x (Y₀*f)%4≤1) :
 (∃R:E,∂ (Y₀*f)=R^(2^4)) ∨
 ∃ T:E, spatialDegree T≤0 ∧ (First Y₀ f T ∨ Second Y₀ f T) := by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases u84 (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 ·exact Or.inl ⟨R,dr⟩
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases u84 (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 ·have bound:=utG (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have pay:=fun x=>uA8P s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨pay,?_⟩⟩
  ·rw[udA wn]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩
  refine ⟨uA8Q s df dm R dr x ey uy fu nh,?_⟩
  rw[add_comm (ord x (f+1))]
  exact log_near s df dm sm de dw x ey eu uy fu nh (pay x)
 refine ⟨_,uBDf s mn dm hs eq du,Or.inl ⟨uAkz s mn dm hs eq du,?_⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩
 exact ratio_near s df dm hs eq du x ey uy fu nh
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
private lemma uAju {a:K[X]} (ha:a≠0) : planeMap a≠0 :=
 (_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr ha
theorem extN5 {a:K[X]} (ha:a≠0) : ext (planeMap a)≠0 :=
 (_root_.map_ne_zero_iff ext (ext).injective).mpr (uAju ha)

theorem z5dy67 : rationalDerivative (ext (A.terminalY B))=(ext (planeMap B.den))^4:=by
 have der₂ (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
 have dy₀:(alphaY (C A.eta) B.num B.den).derivative=B.den^4:=by
  simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change rationalDerivative (ext (algebraMap K[X] E (alphaY (C A.eta) B.num B.den)))=_
 rw[uh8,ufU,dy₀,map_pow,map_pow]

private lemma ratio5 {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (an:a≠0) (bn:b≠0) (h:u*b^128=a^4*v+c^128) :
 v / b^128=(u+(c/b)^128)/a^4:=by
 have nb:=pow_ne_zero 128 bn
 rw[div_pow,div_eq_div_iff nb (pow_ne_zero 4 an),add_mul,div_mul_cancel₀ _ nb,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]

theorem uAX9 (J e:K[X]) (en:e≠0) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) :
 Z5.Split (ext (A.terminalY B)) := by
 let j₀:=ext (planeMap J)
 let e₀:=ext (planeMap e)
 let a₀:=ext (planeMap (C A.gamma))
 let y₀:=ext (A.terminalY B)
 have an:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ee:=extN5 en
 have dy:rationalDerivative y₀=e₀^128:=by
  dsimp only[y₀,e₀]
  rw[z5dy67,dPow,map_pow,map_pow,←pow_mul]
  rfl
 refine ⟨(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B),?_,?_,?_⟩
 ·rw[dy]
  exact pow_ne_zero _ ee
 ·intro l sm
  refine ⟨(e₀^(2^(6-l)))^2,Z5.uzS _,?_⟩
  rw[dy,←pow_mul,←pow_mul,show (2:ℕ)^(6-l)*(2*2^l)=128 by interval_cases l <;> decide]
 intro l sm
 have loc:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
 rw[gPow,dPow,←pow_mul e,←pow_mul J,show (2:ℕ)^5*4=128 from rfl] at loc
 have h:=congrArg (fun p:K[X]=>ext (planeMap p)) loc
 simp only[map_mul,map_pow,map_add] at h
 have eq:y₀/rationalDerivative y₀=(ext (planeMap Ndom)+(j₀/e₀)^128)/a₀^4:=by
  rw[dy]
  apply ratio5 (a:=a₀) (b:=e₀) (c:=j₀) an ee
  dsimp only[y₀,NativeAlphaData.terminalY,j₀,a₀,e₀]
  rw[dPow]
  exact h
 obtain ⟨low,high,pos,deg,_,rep⟩:=usP (l+1) (by omega)
 have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
 obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(l+1)) (by positivity)
 let c:=algebraMap L[X] EL (C t)
 have hc:c^(2^(l+1))=a₀^4:=by
  change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
  rw[extend_algebraMap,Polynomial.map_C,←map_pow,←map_pow,ht,map_pow,map_pow]
 let V:=(ext (planeMap high)+(j₀/e₀)^(2^(6-l)))/c
 refine ⟨ext (planeMap low)/a₀^4,V,div_ne_zero (extN5 ln) (pow_ne_zero 4 an),?_,?_,?_⟩
 ·intro x
  rw[ord_div x (extN5 ln) (pow_ne_zero 4 an),ord_pow x an,uiZ,ucj]
  simp
 ·rw[ufz (extN5 ln) (pow_ne_zero 4 an),udA an,
     uec jK _ (uAju ln),uec jK _ (uAju (C_ne_zero.mpr A.gamma_ne))]
  simp only[planeMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
  rw[pow_succ'] at deg
  exact_mod_cast deg
 ·rw[eq,rep,map_add,map_add,map_pow,map_pow,←pow_mul V,←pow_succ' (2:ℕ)]
  dsimp only[V]
  rw[div_pow _ c,hc,Z5.cancel_pow,←pow_mul (j₀/e₀),show (2:ℕ)^(6-l)*2^(l+1)=128 by interval_cases l <;> decide,
      ←add_div,add_assoc]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Locator67
end
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq988_0:_F:=(_p (_s (_s _v4 _v7) (_m 2 _v12)))
private abbrev _cq988_1:_F:=(_p (_g (_s (_s _v4 _v7) (_m 2 _v12))))
private abbrev _cq988_2:_F:=(_p (_s _v1 (_m 8 _v2)))
private abbrev _cq988_3:_F:=(_p (_s (_a (_n 7) (_m 8 _v2)) _v1))
private abbrev _cq988_4:_F:=(_p (_s _v0 (_m 2 _v11)))
private abbrev _cq988_5:_F:=(_p (_s (_a (_n 1) (_m 2 _v11)) _v0))
private abbrev _cq988_6:_F:=(_p (_s (_s (_n 1) _v8) _v5))
private abbrev _cq988_7:_F:=(_p (_s (_a (_s (_s (_m 2 _v6) _v3) (_m 4 _v5)) (_m 3 _v8)) _v9))
private abbrev _cq988_8:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 _v6) (_m 3 _v4)) (_m 3 _v7)) (_m (-2) _v3)) (_m (-4) _v1)) (_m 12 _v8)) (_m (-1) _v9)) (_m (-11) _v5)) (_m 4 (_m 1 _v10))) (_m 1 (_m 2 _v11))) (_m 1 (_m 8 _v2)))))
private abbrev _cq988_9:_F:=(_p (_g (_s _v1 (_m 4 _v16))))
private abbrev _cq988_10:_F:=(_p (_s (_a (_s (_s (_m 1 _v13) _v15) _v6) _v4) _v3))
private abbrev _cq988_11:_F:=(_p (_g (_s (_a (_s (_s (_m 1 _v13) _v15) _v6) _v4) _v3)))
private abbrev _cq988_12:_F:=(_p (_s (_a _v10 _v13) (_m 2 _v14)))
private abbrev _cq988_13:_F:=(_p (_a (_s (_n 1) _v13) (_m 2 _v14)))
private abbrev _cq988_14:_F:=(_al (_p (_g _v5)) (_p (_s _v7 (_n 1))))
section ProofsThinSite69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

local notation "jK" => (algebraMap K L)
theorem uCcH (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.secondNumerator → n.finalSource=0 → 0<n.firstNumerator → n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1 → n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0∨kind.isNode=1:=by cases kind <;> decide
  omega
 have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
 have cp:IsCoprime A.G A.layer.den:=by
  obtain ⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold NativeAlphaData.G alphaG
  calc
   _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:Ndom≠0:=by
  intro z
  have h:=ucP.udu
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (planeMap Ndom))=0:=site.site_values.1.trans away
 change 0<ord x (ext (planeMap A.G)) at ha
 change ord x (ext (planeMap A.Y))=0
 rw[ucj] at ha O ⊢
 have gm:(A.G.map jK).eval x=0:=by
  by_contra nx
  rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
  exact lt_irrefl _ ha
 have dm:(A.layer.den.map jK).eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
  exact zero_ne_one H
 have mm:(Ndom.map jK).eval x≠0:=by
  intro z
  have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
  omega
 have ym:(A.Y.map jK).eval x≠0:=by
  intro z
  have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero mm (pow_ne_zero 4 dm) H
 rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]

private theorem uDiW {i r w g e q t m f c j b a y:ℤ}
    (it:0 ≤ i) (iu:i≤1) (et:0≤e) (eu:e≤1)
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i≤b)
    (h5:2*w-r≤max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2≤j+2*c)
    (h7:(m+1)/2>q-m → q-m-i-a=2*(g-w))
    (h8:a+b=2*t+y) (h9:y=0∨y=1)
    (out:0<g → e=0 → 0<f → y=0)
    (far:w=2*g+a-r) (hg:g=8) (hr:8≤r) : w≤r+4+i:=by
  by_contra! bad
  have hc:2*w-r≤2*m-q+2*i:=by omega
  clear h5
  have aux:0<f → e=0 → y=0:=fun fp e0=>out (by omega) e0 fp
  clear out
  by_cases hd:q≤(m+1)/2+b+i
  ·rw [max_eq_left (by omega)] at h6
   omega
  rw [max_eq_right (by omega)] at h6
  omega

structure Thin69 (i v k r e w g a:ℤ):Prop where
  node:0<g → i≤e
  width:g=8 → 8≤r → w≤r+4+i
private theorem uDiX {b:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n)
    (out:0<n.secondNumerator → n.finalSource=0 → 0<n.firstNumerator → n.initialSource=0)
    (st:ugh.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (far:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection →
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)) :
    Thin69 kind.lowAllowance kind.threeCredit n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have shift:2*w-r≤max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
    have h:=p.shift_cap
    have l:=p.loss
    have v:=p.phi_eq
    unfold w
    omega
  have cost:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
  rw [p.umD] at cost
  have fee : n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2≤n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w;omega
    rwa [eq]

  have ii:=st.ii
  have iu:kind.lowAllowance≤1:=by cases kind <;> decide
  change Thin69 _ _ _ r _ w _ _
  constructor
  ·intro hg
   by_cases o:kind.isNode=1
   ·rw [p.originY1 o,if_pos hg];exact iu
   have hz:kind.lowAllowance=0:=by clear * - o;cases kind <;> simp_all[TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance]
   rw[hz];exact st.en
  intro hg hr
  by_cases u:w≤r+kind.lowAllowance
  ·omega
  have h:=far (by exact lt_of_not_ge u)
  change w=2*n.secondNumerator+n.leading-r at h
  have ep:=p.polar_exact
  unfold TerminalPointNumbers.halfPole at ep
  have pol:(n.effectivePole+1)/2>n.wronskianOrder-n.effectivePole →
      n.wronskianOrder-n.effectivePole-kind.lowAllowance-n.leading=2*(n.secondNumerator-w):=by
    unfold w;rw[sub_sub_cancel];exact ep
  exact uDiW ii iu st.en st.eu p.second_factor p.wronskian sr p.middle_lower shift fee
    pol p.first_factor p.first_source_simple out h hg hr

theorem uAXn (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (fr:EFrame false j l (ucY D x) (uem D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))) z u a d) :
    Thin69 (ucY D x) (udQ D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=ujT D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai,av] at fr ⊢
  apply uDiX p (uCcH data x m h p) fr.st
  have kn:=fr.st.k
  have cs:=fr.cases
  dsimp only at cs
  change 2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))+kind.lowAllowance <
    ord x (ext (planeMap (A.secondG B)))-ord x (ext R) → _
  intro z0
  change ord x (ext (planeMap (A.secondG B)))-ord x (ext R) =
    2*ord x (ext (planeMap (A.secondG B)))+ord x (ext (planeMap (D.gj 2)))-
     (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
  rcases cs with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  ·omega
  ·exact u.resolve_left (not_le.mpr z0)
  ·omega
  ·exact u

end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsThinSite69

section ProofsTLocalF2Final70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Final70

section ProofsTZ5Plain67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Plain67

section ProofsTLocalF2Short70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Short70

section ProofsTLocalF2Wide70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Wide70

section ProofsTLocalF2Guard70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem uCGo (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 6*k+3*r+1*e-2*w-4*g+12*i-1*b-11*v+4*D+1*(a-a%2)+1*(g-g%8)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩;rw[if_neg (by omega : ¬0<g)]
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h8 : 0 ≤ k+i := by clear * - ki;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
 have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
 have h18 : 0 ≤ D+1 := by omega
 have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h20 : 0 ≤ r+i-w := by omega
 have h21 : 0 ≤ w ∨ 0 ≤ w+k := by omega
 have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
 by_contra! bad64
 have bad : 0 ≤ -1-((6)*k+(3)*r+(1)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _go 12 (_B 6 (_B 3 (_B 1 (_L a) (_B 2 (_L g) (_L (g/8)))) (_B 4 (_L w) (_B 5 (_L r) (_L v)))) (_B 9 (_B 7 (_L k) (_B 8 (_L e) (_L i))) (_B 11 (_B 10 (_L b) (_L D)) (_B 12 (_L (a/2)) (_L ((r-e)/2)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 _v6) (_m 3 _v4)) (_m 1 _v7)) (_m (-2) _v3)) (_m (-4) _v1)) (_m 12 _v8)) (_m (-1) _v9)) (_m (-11) _v5)) (_m 4 (_m 1 _v10))) (_m 1 (_m 2 _v11))) (_m 1 (_m 8 _v2)))))) (_B 2 (_L (_p _v8)) (_L (_p _v0)))) (_B 4 (_L _cq988_0) (_B 5 (_L _cq988_1) (_L _cq988_2)))) (_B 9 (_B 7 (_L _cq988_3) (_B 8 (_L _cq988_4) (_L _cq988_5))) (_B 10 (_L (_p (_a _v10 (_n 1)))) (_B 11 (_L (_p _v1)) (_L (_p (_g _v1))))))) (_B 18 (_B 15 (_B 13 (_L (_p _v9)) (_B 14 (_L (_p (_s (_a _v4 _v8) _v3))) (_L (_al (_p _v3) (_p (_a _v3 _v6)))))) (_B 16 (_L (_al (_p (_g _v5)) (_bo (_p (_s _v4 (_n 2))) (_p (_g _v3))))) (_B 17 (_L (_al (_p (_a (_s (_a (_m 1 _v10) _v6) _v4) _v3)) (_p (_s (_a (_s (_m 1 _v10) _v6) _v4) _v3)))) (_L _cq988_6)))) (_B 21 (_B 19 (_L (_p _v7)) (_B 20 (_L (_p _v4)) (_L (_p (_a _v6 _v8))))) (_B 23 (_B 22 (_L _cq988_7) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_C 11 (-1) (_V 3 0x21601080102) (_C 2 (-1) (_V 3 0x817010a0106) (_J 14 (_J 16 (_J 15 (_V 11 0x8170216011501120410070f020e070d040b02010100) (_V 11 0x817021601150112071104100518070f040b10010100)) (_C 12 0 (_V 12 0xa1828170a160d15181403111410170e080c140b05040500) (_V 13 0x1818201708160b1502141012030e070c100b10090c030d010400))) (_J 16 (_J 15 (_V 11 0x81702160115021301120410070f050d040b04010100) (_V 11 0x817021601150112071104100518070f040b10010100)) (_C 12 0 (_V 12 0x61818170616081501110c100e0e050c0c0b03040d010300) (_V 13 0x12181817061608150c120111020e050c0c0b0c0909030d010300)))))) 22 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨h11.1,⟨h11.2,h13.1⟩⟩⟩,⟨⟨h13.2,⟨h14.1,h14.2⟩⟩,⟨h18,⟨h19.1,h19.2⟩⟩⟩⟩,⟨⟨⟨h2,⟨h20,h21⟩⟩,⟨h22,⟨h24,h4⟩⟩⟩,⟨⟨h5,⟨h7,h8⟩⟩,⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩;rw[if_pos (by omega : 0<g)]
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - ki;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ z := by omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
 have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
 have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
 have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
 have h18 : 0 ≤ D+u-2*(u/2) := by omega
 have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
 have h20 : 0 ≤ D+1 := by omega
 have h21 : 0 ≤ g-4 := by omega
 have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h24 : 0 ≤ r-g := by omega
 have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
 by_contra! bad64
 have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L a) (_L g)) (_B 3 (_L (g/8)) (_L w))) (_B 6 (_B 5 (_L r) (_L v)) (_B 7 (_L k) (_L e)))) (_B 12 (_B 10 (_B 9 (_L i) (_L b)) (_B 11 (_L D) (_L (a/2)))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L u)) (_B 15 (_L (u/2)) (_B 16 (_L z) (_L (g/4))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq988_8) (_L (_p _v8))) (_B 3 (_L (_p (_s _v8 _v9))) (_B 4 (_L (_p _v0)) (_L (_p _v15))))) (_B 7 (_B 6 (_L _cq988_0) (_L _cq988_1)) (_B 8 (_L (_p (_s _v1 (_m 4 _v16)))) (_B 9 (_L _cq988_9) (_L _cq988_2))))) (_B 15 (_B 12 (_B 11 (_L _cq988_3) (_L _cq988_4)) (_B 13 (_L _cq988_5) (_B 14 (_L _cq988_10) (_L _cq988_11)))) (_B 18 (_B 16 (_L _cq988_12) (_B 17 (_L (_p (_s _v13 (_m 2 _v14)))) (_L _cq988_13))) (_B 19 (_L (_p _v9)) (_B 20 (_L (_p (_a _v10 (_n 1)))) (_L (_p (_s _v1 (_n 4))))))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L (_p _v15)) (_L (_p (_g _v15)))) (_B 24 (_L _cq988_14) (_B 25 (_L (_p (_s _v4 _v1))) (_L (_al (_p (_s (_a _v3 _v4) (_m 2 _v1))) (_p (_s (_a _v4 _v8) (_m 2 _v1)))))))) (_B 29 (_B 27 (_L (_al (_p (_s (_a _v4 _v8) _v3)) (_bo (_p (_a (_s (_s _v3 (_m 2 _v1)) _v0) _v4)) (_p (_s (_a (_a (_g _v3) (_m 2 _v1)) _v0) _v4))))) (_B 28 (_L (_p _v5)) (_L _cq988_6))) (_B 30 (_L (_p _v7)) (_B 31 (_L (_p (_a _v6 _v8))) (_L _cq988_7))))) (_B 37 (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_C 11 (-1) (_V 3 0x220010c0103) (_C 2 (-1) (_V 3 0x8210114010a) (_J 25 (_C 6 2 (_C 12 2 (_C 14 0 (_C 3 3 (_V 13 0x525062308210220031f011b0619081404130212030603010100) (_C 8 0 (_V 16 0x32605250824062308210220051f091b0219041304120411040d030604040100) (_C 6 0 (_V 6 0x2270125011f031c071b0112) (_V 16 0x52710260224042308210220011f011d071c041804130111010d020601040100)))) (_C 8 0 (_V 15 0x62508240a2208210220061f031d0d1b0718041603140512040f040e0100) (_V 16 0xd250424022318210620081f081d011c0c1802160a130512020f020e01060300))) (_C 16 1 (_V 14 0x824042308210220031f051d011b0119041302120208020503010100) (_V 13 0xc2404220220051f031d031c0c1b031904130412010a03070100))) (_J 26 (_J 23 (_C 12 2 (_V 12 0x623062208210220041a02190b1704130306010207010100) (_C 1 5 (_V 13 0x4240623022208210220021f061d031704130112030506010100) (_C 16 1 (_V 3 0x42501240108) (_C 2 0 (_V 4 0x8260425010a0107) (_V 11 0x8260220031f031d011b011a02190413021202010100))))) (_C 16 1 (_V 13 0x823042240211020161f091a0f19181720130e12020815010800) (_V 13 0x4230220031f011b011a0219031704130212010a010702010100))) (_C 11 0 (_C 14 1 (_C 12 2 (_J 23 (_V 15 0x626042508220821022004180b1704130211020d0306020401020b010100) (_V 13 0x2260222202108200b1f03190a180b171013071201060f010400)) (_C 16 1 (_V 14 0x282712260222202108200b1f151d0319101307120a0809050f010400) (_C 2 0 (_V 4 0x8280427010a0107) (_V 11 0x8280220031f031d011b011902180413021203010100)))) (_J 23 (_C 13 4 (_V 15 0xa26182510210620081f091d0b180117021605120c0f020e010a0c010300) (_C 4 6 (_V 15 0x32706260e240821031d082314180b1706160413060e080c01020b010100) (_C 3 7 (_V 14 0x627062608280220031d03180b1706160413060e010a01020b010100) (_C 16 1 (_V 7 0x1270224082901280123010c0208) (_C 2 0 (_V 4 0x82a0429010a0107) (_V 11 0x82a0220031f031d011b011902180413021203010100)))))) (_V 15 0x425182108200b1f01190d180c1702160e130712020f020e010a0f010400))) (_V 12 0x4240821031f031d011b011a021804130212010b03010100)))) (_V 12 0x8210220021f021e031d031c031902140413011204010100)))) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h11⟩⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h13.1,⟨h13.2,h14.1⟩⟩⟩⟩,⟨⟨⟨h14.2,h15.1⟩,⟨h15.2,⟨h17.1,h17.2⟩⟩⟩,⟨⟨h18,⟨h19.1,h19.2⟩⟩,⟨h2,⟨h20,h21⟩⟩⟩⟩⟩,⟨⟨⟨⟨h22.1,h22.2⟩,⟨h23,⟨h24,h25⟩⟩⟩,⟨⟨h27,⟨h3,h4⟩⟩,⟨h5,⟨h8,h9⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rw[if_pos (by omega : 0<g)]
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
 have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
 have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
 have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
 have h18 : 0 ≤ D+u-2*(u/2) := by omega
 have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
 have h21 : 0 ≤ g-4 := by omega
 have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h25 : 0 ≤ u ∧ 0 ≤ -(u) := by omega
 have h29 : 0 ≤ r+i-g+1*D := by omega
 by_contra! bad64
 have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L a) (_L g)) (_B 3 (_L (g/8)) (_L w))) (_B 6 (_B 5 (_L r) (_L v)) (_B 7 (_L k) (_L e)))) (_B 12 (_B 10 (_B 9 (_L i) (_L b)) (_B 11 (_L D) (_L (a/2)))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L u)) (_B 15 (_L (u/2)) (_B 16 (_L z) (_L (g/4))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq988_8) (_L (_p _v8))) (_B 3 (_L (_p (_s _v8 _v9))) (_B 4 (_L (_p _v0)) (_L _cq988_0)))) (_B 7 (_B 6 (_L _cq988_1) (_L (_p (_s _v1 (_m 4 _v16))))) (_B 8 (_L _cq988_9) (_B 9 (_L _cq988_2) (_L _cq988_3))))) (_B 15 (_B 12 (_B 11 (_L _cq988_4) (_L _cq988_5)) (_B 13 (_L _cq988_10) (_B 14 (_L _cq988_11) (_L _cq988_12)))) (_B 18 (_B 16 (_L (_p (_s _v13 (_m 2 _v14)))) (_B 17 (_L _cq988_13) (_L (_p _v9)))) (_B 19 (_L (_p (_s _v1 (_n 4)))) (_B 20 (_L (_p _v15)) (_L (_p (_g _v15)))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L _cq988_14) (_L (_p (_a (_s _v6 _v4) _v3)))) (_B 24 (_L (_p (_g (_a (_s _v6 _v4) _v3)))) (_B 25 (_L (_p _v13)) (_L (_p (_g _v13)))))) (_B 28 (_B 27 (_L (_p (_a (_s (_a _v4 _v8) _v1) (_m 1 _v10)))) (_L (_p _v5))) (_B 29 (_L _cq988_6) (_B 30 (_L (_p _v7)) (_L _cq988_7))))) (_B 36 (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0)))) (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))))))) (_C 11 (-1) (_V 3 0x21f010b0103) (_C 14 (-1) (_V 3 0x22001180110) (_C 2 (-1) (_V 3 0x82101120109) (_C 12 1 (_J 21 (_V 11 0x2221821061f081e081d0c1a02160115051101050300) (_V 12 0x2221821061f081e011c0c1a021608150511010501010300)) (_C 6 0 (_V 9 0x3230222011e011d031c071b011601110104) (_C 8 0 (_C 6 1 (_V 9 0x32503240222011e011d041b011601110104) (_J 21 (_C 4 5 (_V 11 0x82508210326021f031d041a02170b15010207010100) (_C 1 5 (_V 15 0x18210c270b261820061f081e091d0a190115021405110c0e020d0c010300) (_C 16 1 (_V 3 0x42801270107) (_C 2 0 (_V 4 0x829042801090106) (_V 14 0x10290220061f081e091d0b1a0119021601150511010e010901010300))))) (_V 15 0x10210220061f081e011c0b1a0116091501140511010e010d010902010300))) (_C 4 5 (_V 11 0x2250c2405230821021f011e031d071c041a01170100) (_C 1 6 (_V 14 0xc260b250d2418211820061f081e091d011c0c19021605110c0e0300) (_C 16 1 (_V 3 0x12604270107) (_C 2 0 (_V 4 0x828042701090106) (_V 15 0x22410280220061f081e091d011c0b1a011601140511010e010d01090300))))))))))) 31 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h12.1⟩⟩⟩,⟨⟨h12.2,h13.1⟩,⟨h13.2,⟨h14.1,h14.2⟩⟩⟩⟩,⟨⟨⟨h15.1,h15.2⟩,⟨h17.1,⟨h17.2,h18⟩⟩⟩,⟨⟨h19.1,⟨h19.2,h2⟩⟩,⟨h21,⟨h22.1,h22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨h23,h24.1⟩,⟨h24.2,⟨h25.1,h25.2⟩⟩⟩,⟨⟨h29,h3⟩,⟨h4,⟨h5,h9⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rw[if_pos (by omega : 0<g)]
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ z := by omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
 have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
 have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
 have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
 have h18 : 0 ≤ D+u-2*(u/2) := by omega
 have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
 have h20 : 0 ≤ D+1 := by omega
 have h21 : 0 ≤ g-4 := by omega
 have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h25 : 0 ≤ 2*r+i-4*v-w := by omega
 have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 by_contra! bad64
 have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L a) (_L g)) (_B 3 (_L (g/8)) (_L w))) (_B 6 (_B 5 (_L r) (_L v)) (_B 7 (_L k) (_L e)))) (_B 12 (_B 10 (_B 9 (_L i) (_L b)) (_B 11 (_L D) (_L (a/2)))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L u)) (_B 15 (_L (u/2)) (_B 16 (_L z) (_L (g/4))))))) (_B 28 (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq988_8) (_B 2 (_L (_p _v8)) (_L (_p (_s _v8 _v9))))) (_B 5 (_B 4 (_L (_p _v0)) (_L (_p _v15))) (_B 6 (_L _cq988_0) (_L _cq988_1)))) (_B 10 (_B 8 (_L (_p (_s _v1 (_m 4 _v16)))) (_B 9 (_L _cq988_9) (_L _cq988_2))) (_B 12 (_B 11 (_L _cq988_3) (_L _cq988_4)) (_B 13 (_L _cq988_5) (_L _cq988_10))))) (_B 21 (_B 17 (_B 15 (_L _cq988_11) (_B 16 (_L _cq988_12) (_L (_p (_s _v13 (_m 2 _v14)))))) (_B 19 (_B 18 (_L _cq988_13) (_L (_p _v9))) (_B 20 (_L (_p (_a _v10 (_n 1)))) (_L (_p (_s _v1 (_n 4))))))) (_B 24 (_B 22 (_L (_p _v15)) (_B 23 (_L (_p (_g _v15))) (_L _cq988_14))) (_B 26 (_B 25 (_L (_p (_a (_s (_s _v3 (_m 2 _v1)) _v0) _v4))) (_L (_p (_g (_a (_s (_s _v3 (_m 2 _v1)) _v0) _v4))))) (_B 27 (_L (_p (_s (_s (_a (_m 2 _v4) _v8) (_m 4 _v5)) _v3))) (_L (_p (_s (_a (_a (_s (_a (_m 4 _v1) (_m 4 _v4)) (_m 2 _v7)) (_m 5 _v8)) (_n 2)) (_m 5 _v3))))))))) (_B 42 (_B 35 (_B 31 (_B 29 (_L (_al (_p (_g _v5)) (_bo (_p (_s _v0 (_n 1))) (_p (_s (_n 1) _v0))))) (_B 30 (_L (_p _v5)) (_L _cq988_6))) (_B 33 (_B 32 (_L (_p _v7)) (_L (_p (_s (_n 1) _v7)))) (_B 34 (_L _cq988_7) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 40 (_B 39 (_L _0) (_L _0)) (_B 41 (_L _0) (_L _0))))) (_B 49 (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0)))) (_B 53 (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0))) (_B 55 (_B 54 (_L _0) (_L _0)) (_B 56 (_L _0) (_L _0))))))) (_C 11 (-1) (_V 3 0x222010c0103) (_C 2 (-1) (_V 3 0x8230114010a) (_C 4 2 (_V 7 0x324011e051d011a011802140103) (_C 12 1 (_C 14 1 (_V 16 0x4260625082302220421051d04180414041303120211020d0306020404030100) (_C 16 1 (_C 10 (-1) (_C 3 5 (_J 28 (_V 17 0xa2902280c2606250a24082302220b1c02180616060f060e0306020301020b010100) (_V 7 0x12902250120011c011802140106)) (_V 14 0x142980272a25182428230a220f21051d031b14130a12200815060500)) (_V 15 0x428082706250524082302220321011d0118021202080306010303010100)) (_V 10 0x82706250320011e051d011a0118020703060103))) (_C 6 2 (_C 7 0 (_C 4 4 (_C 14 0 (_C 8 0 (_V 12 0x32a042905280121041d0318061401120211020d02040303) (_C 6 0 (_V 9 0x22b01280121031e071d0118021401120103) (_V 16 0x72b102a06290228082302220121031f071e021804130311030d030402030100))) (_C 16 1 (_C 8 0 (_V 17 0xc2b08290e260a25082302220821081f151d021804160712040f040e050502030100) (_V 18 0x142b482a0829202518230721191f051e0319041608130412040f040e030c120810050300)) (_V 10 0x82a012802260121031e071d0118011202070103))) (_C 12 2 (_V 4 0x229012801270106) (_C 16 1 (_V 15 0x82a0429082302220321051f011d01180413021202080205010303010100) (_V 14 0xc2a042602220521031f031e0c1d031804130412010a030703030100)))) (_V 13 0x42702260225082302220421051d021804130312010502030100)) (_J 23 (_C 3 4 (_V 14 0x4270626022508230222041f02180b1704130105020301020b010100) (_C 0 0 (_C 1 4 (_V 7 0x229012801270225011f01190105) (_C 16 1 (_V 3 0x42a01290108) (_C 2 0 (_V 4 0x42a082b010a0107) (_C 3 10 (_V 14 0x82a022c082b02220321031f011d0318041302120207030303010100) (_C 4 5 (_V 13 0x52d022c082b02220321031f0d1d031a02180413021202030100) (_C 1 8 (_V 5 0x128022e012d012c0119) (_C 16 2 (_V 3 0x42f012e0108) (_C 6 8 (_C 4 7 (_V 8 0x331082f011e051d011a011802070103) (_C 6 6 (_V 14 0x432082f082b02220521031f031e0c1d031804130412020703030100) (_C 8 0 (_C 3 14 (_V 14 0x234082f082b02220321031f011d0318041302120207030303010100) (_C 6 7 (_V 6 0x235013403330121041d0112) (_C 14 7 (_C 4 8 (_V 10 0x23702360135082f01180111010d020701040103) (_C 16 3 (_V 14 0x228203805370635082b0222031f02190b170413080801020b010100) (_V 14 0xc380333043002220521031f091d031804130412010a030703030100))) (_V 16 0x10360e331230102b04220b21061f2a1d051a041808160912080f080e04030200)))) (_C 16 3 (_V 14 0x1281834093304320431082b02220121031f01190717041306080100) (_V 14 0xc34043002220521031f031e0c1d031804130412010a030703030100))))) (_C 4 8 (_V 13 0x7310630082b0222031f051d041a021804130203010207010100) (_C 16 3 (_V 14 0x228203205310630082b0222031f02190b170413080801020b010100) (_C 2 1 (_V 4 0x8330432010a0107) (_C 1 19 (_V 13 0x234183306220921091f0b1d021a05180c130612050307010300) (_C 4 13 (_V 13 0x7350434083302220321031f0d1d031a04180413021204030100) (_C 16 5 (_V 14 0x8360235083302220321031f011d0118041302120208010303010100) (_C 2 2 (_V 4 0x8370436010a0107) (_V 13 0x83706220921091f0b1d021a05180c130612020a050307010300)))))))))))))))) (_C 3 5 (_V 14 0x4290328062602250823041f02180b170413010c010501020b010100) (_C 11 0 (_C 1 4 (_V 8 0x22a01290225022b011f0119010c0105) (_C 16 1 (_V 3 0x42c012b0108) (_C 2 0 (_V 4 0x82d042c010a0107) (_C 16 2 (_V 14 0x1c28182e482d1b211f1f091d021b131824131212090c060811010900) (_C 12 4 (_C 13 16 (_V 16 0x4280230062f102e082d02220421051d041804130312020d0407030602040100) (_V 16 0x42802300a2f082d02220221011d011b011a0418021604130112020e05060100)) (_C 6 8 (_V 13 0x2280230022f082d02220421041f051d02180413031201050100) (_C 1 13 (_V 14 0x22a083106300a2f082d081f02190b170413020c050501020b010100) (_C 16 3 (_V 3 0x43201310108) (_C 2 1 (_V 4 0x8330432010a0107) (_C 16 5 (_V 14 0x13281834483312221b211f1f091d021b131824131212060811010900) (_C 12 8 (_V 15 0xa28103518340621061d011b011a081808130412020c020a060708060200) (_V 14 0x112806351221171f061d011b0b1818130c12060c060a03050d010600)))))))))))) (_C 6 3 (_V 13 0x62a0225022b08230421041f051d021804130312020b01050100) (_C 4 4 (_V 13 0x222a152c122b1823111f041b0e1821170c130e0b03020d010300) (_C 1 5 (_V 12 0x22a042d032c022b08230221031f03170413011206010100) (_C 16 1 (_V 3 0x42e012d0108) (_C 2 0 (_V 4 0x82f042e010a0107) (_V 13 0x382a182f1b211f1f091d021b131824131212130b060a11010900)))))))))) (_C 3 5 (_V 14 0x52702260825202308220b210818101710130712040508030f010400) (_C 1 5 (_V 13 0x1028032702261825202308220b211817101307120c050f010400) (_C 16 1 (_V 3 0x42901280108) (_C 2 0 (_V 4 0x82a0429010a0107) (_C 12 3 (_V 14 0x182a062b06220921031d011b081808170c1306120306080304010300) (_C 6 8 (_V 13 0x82a022c022b02220421051d0218041704130312010502030100) (_C 1 13 (_V 13 0x402a142d162c10220d21091a0618181720130512060330010800) (_C 16 3 (_V 3 0x42e012d0108) (_C 2 1 (_V 4 0x82f042e010a0107) (_V 13 0x182f12221b21091d021b13181f1724131212060a130311010900)))))))))))))))) 34 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h10,h11⟩,⟨h12.1,h12.2⟩⟩⟩,⟨⟨h13.1,⟨h13.2,h14.1⟩⟩,⟨⟨h14.2,h15.1⟩,⟨h15.2,h17.1⟩⟩⟩⟩,⟨⟨⟨h17.2,⟨h18,h19.1⟩⟩,⟨⟨h19.2,h2⟩,⟨h20,h21⟩⟩⟩,⟨⟨h22.1,⟨h22.2,h23⟩⟩,⟨⟨h24.1,h24.2⟩,⟨h25,h26⟩⟩⟩⟩⟩,⟨⟨⟨⟨h27,⟨h3,h4⟩⟩,⟨⟨h5,h6⟩,⟨h9,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Guard70
end
