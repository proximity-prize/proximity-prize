import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option Elab.async false

section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace

/-- Orders of the logarithmic derivative with the middle coefficient restored. -/
structure LogFee72 (i k r e w g a u h : ℤ) : Prop where
 low : -i-((-i-w)%2) ≤ h
 one : g=0 → r=1 → k=0 → w=0 → i=0 → 2≤h
 high : 0<u → r+i<2*g → min (u-1-i) (min (g-(r+i)/2-1-i) (2*r-e-a))≤h

theorem log_rate72 {i b v k r e w g a z u n D h:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (nd:u=0 → 0<n → n-n%2≤D)
 (fee:LogFee72 i k r e w g a u h) :
 0 ≤ 9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 have ff:=fee.low
 have sh:=mid.shift
 have mw:=mid.large
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 simp only [pow_zero,one_mul,cond_true] at cs
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,v3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have sp:r≤0 ∨ 2≤r ∨ k≤-1 ∨ 1≤k ∨ w≤-1 ∨ 1≤w ∨ i≤-1 ∨ 1 ≤ i ∨ 2≤h:=by
   by_contra! q
   have hp:=fee.one g0 (by clear * - q;omega) (by clear * - q;omega) (by clear * - q;omega) (by clear * - q;omega)
   clear * - q hp;omega
  have sm:r≤0 ∨ 2≤r ∨ w≤0 ∨ 2≤w:=by
   by_contra! q
   exact mid.small g0 (by clear * - q;omega) (by clear * - q;omega)
  have h0 : -1 ≤ D := by clear * - lo;omega
  have h1 : -i-w ≤ 2*((-i-w)/2)+1 := by clear * - ff;omega
  have h2 : -i ≤ k := by clear * - ki;omega
  have h3 : -k+r-w ≤ D ∨ k-r+w ≤ D := by clear * - zl;omega
  have h4 : 0 ≤ a := by clear * - an;omega
  have h5 : 0 ≤ e := by clear * - en eu;omega
  have h6 : 0 ≤ i := by clear * - ii vn iv;omega
  have h7 : 0 ≤ r := by clear * - er rn en eu;omega
  have h8 : 0 ≤ v := by clear * - ii vn iv;omega
  have h9 : 4*v-3*i ≤ 2*k-w := by clear * - bn so vn;omega
  have h10 : 9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h ≤ -1 := by clear * - bad;omega
  have h13 : a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have h14 : e ≤ 1 := by clear * - en eu;omega
  have h15 : e ≤ r := by clear * - er rn en eu;omega
  have h16 : g = 0 := by clear * - g0;omega
  have h18 : i+v ≤ 1 := by clear * - ii vn iv;omega
  have h19 : i ≤ 1 := by clear * - ii vn iv;omega
  have h20 : r = e+2*((r-e)/2) := by clear * - er rn en eu;omega
  have h21 : r ≤ 0 ∨ 2 ≤ r ∨ k ≤ -1 ∨ 1 ≤ k ∨ w ≤ -1 ∨ 1 ≤ w ∨ i ≤ -1 ∨ 1 ≤ i ∨ 2 ≤ h := by clear * - sp;omega
  have h22 : r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w := by clear * - sm;omega
  have h23 : v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 ∨ 2 ≤ v := by clear * - v3;omega
  have h24 : w+2*((-i-w)/2) ≤ h := by clear * - ff;omega
  have h27 : w ≤ r+i := by clear * - wi;omega
  rcases h3 with a2_0_0|a2_1_0
  ·have br3 : h ≤ -1 ∨ 0 ≤ h := by clear * - i;omega
   rcases br3 with a3_0_0|a3_1_0
   ·have br4 : ((-i-w)/2) ≤ -1 ∨ 0 ≤ ((-i-w)/2) := by clear * - i;omega
    rcases br4 with a4_0_0|a4_1_0
    ·rcases h23 with a5_0_0|⟨a5_1_0,a5_1_1⟩|a5_2_0
     ·linarith only [a2_0_0, a4_0_0, a5_0_0, h1, h10, h15, h16, h24, h27, h7]
     ·linarith only [a2_0_0, a5_1_0, a5_1_1, h1, h10, h15, h16, h18, h24, h6]
     ·linarith only [a5_2_0, h18, h6]
    ·rcases h23 with a5_0_0|⟨a5_1_0,a5_1_1⟩|a5_2_0
     ·linarith only [a2_0_0, a3_0_0, a4_1_0, a5_0_0, h10, h15, h16, h24, h6, h7]
     ·linarith only [a2_0_0, a3_0_0, a4_1_0, a5_1_0, h10, h15, h16, h18, h24, h6]
     ·linarith only [a5_2_0, h18, h6]
   ·rcases h23 with a4_0_0|⟨a4_1_0,a4_1_1⟩|a4_2_0
    ·linarith only [a2_0_0, a3_1_0, a4_0_0, h10, h15, h16, h27, h6, h7]
    ·linarith only [a2_0_0, a3_1_0, a4_1_0, a4_1_1, h10, h15, h16, h18, h6]
    ·linarith only [a4_2_0, h18, h6]
  ·have br3 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - i;omega
   rcases br3 with a3_0_0|a3_1_0
   ·rcases h23 with a4_0_0|⟨a4_1_0,a4_1_1⟩|a4_2_0
    ·rcases h13 with a5_0_0|a5_1_0
     ·rcases h21 with a6_0_0|a6_1_0|a6_2_0|a6_3_0|a6_4_0|a6_5_0|a6_6_0|a6_7_0|a6_8_0
      ·have br7 : w ≤ 0 ∨ 1 ≤ w := by clear * - i;omega
       rcases br7 with a7_0_0|a7_1_0
       ·have br8 : ((-i-w)/2) ≤ -1 ∨ 0 ≤ ((-i-w)/2) := by clear * - i;omega
        rcases br8 with a8_0_0|a8_1_0
        ·linarith only [a2_1_0, a4_0_0, a5_0_0, a6_0_0, a7_0_0, a8_0_0, h1, h10, h15, h16, h24, h4]
        ·linarith only [a2_1_0, a4_0_0, a5_0_0, a6_0_0, a7_0_0, a8_1_0, h10, h15, h16, h24, h4, h6]
       ·linarith only [a2_1_0, a6_0_0, a7_1_0, h1, h10, h15, h16, h19, h24, h8, h9]
      ·linarith only [a3_0_0, a6_1_0, h14, h20]
      ·rcases h22 with a7_0_0|a7_1_0|a7_2_0|a7_3_0
       ·have br8 : w ≤ 0 ∨ 1 ≤ w := by clear * - i;omega
        rcases br8 with a8_0_0|a8_1_0
        ·linarith only [a5_0_0, a6_2_0, a8_0_0, h16, h4]
        ·linarith only [a2_1_0, a7_0_0, a8_1_0, h1, h10, h15, h16, h19, h24, h8, h9]
       ·linarith only [a3_0_0, a7_1_0, h14, h20]
       ·linarith only [a5_0_0, a6_2_0, a7_2_0, h16, h4]
       ·linarith only [a6_2_0, a7_3_0, h19, h8, h9]
      ·linarith only [a2_1_0, a4_0_0, a6_3_0, h0, h1, h10, h14, h16, h24, h6, h7]
      ·linarith only [a2_1_0, a3_0_0, a4_0_0, a5_0_0, a6_4_0, h1, h10, h14, h16, h20, h24, h4, h6]
      ·rcases h22 with a7_0_0|a7_1_0|a7_2_0|a7_3_0
       ·linarith only [a2_1_0, a6_5_0, a7_0_0, h1, h10, h14, h16, h19, h24, h8, h9]
       ·linarith only [a3_0_0, a7_1_0, h14, h20]
       ·linarith only [a6_5_0, a7_2_0]
       ·linarith only [a2_1_0, a3_0_0, a7_3_0, h1, h10, h14, h16, h19, h20, h24, h8, h9]
      ·linarith only [a6_6_0, h6]
      ·rcases h22 with a7_0_0|a7_1_0|a7_2_0|a7_3_0
       ·have br8 : w ≤ 0 ∨ 1 ≤ w := by clear * - i;omega
        rcases br8 with a8_0_0|a8_1_0
        ·linarith only [a4_0_0, a5_0_0, a6_7_0, a8_0_0, h0, h1, h10, h14, h16, h24, h4, h7]
        ·linarith only [a2_1_0, a7_0_0, a8_1_0, h1, h10, h14, h16, h19, h24, h8, h9]
       ·linarith only [a3_0_0, a7_1_0, h14, h20]
       ·linarith only [a4_0_0, a5_0_0, a6_7_0, a7_2_0, h0, h1, h10, h14, h16, h24, h4, h7]
       ·linarith only [a4_0_0, a7_3_0, h0, h1, h10, h14, h16, h19, h24, h27, h9]
      ·linarith only [a2_1_0, a4_0_0, a5_0_0, a6_8_0, h0, h10, h15, h16, h2, h4, h6]
     ·rcases h21 with a6_0_0|a6_1_0|a6_2_0|a6_3_0|a6_4_0|a6_5_0|a6_6_0|a6_7_0|a6_8_0
      ·have br7 : ((-i-w)/2) ≤ -1 ∨ 0 ≤ ((-i-w)/2) := by clear * - i;omega
       rcases br7 with a7_0_0|a7_1_0
       ·linarith only [a2_1_0, a4_0_0, a5_1_0, a6_0_0, a7_0_0, h1, h10, h15, h16, h2, h24]
       ·linarith only [a2_1_0, a4_0_0, a5_1_0, a7_1_0, h10, h15, h16, h2, h24, h6, h7]
      ·linarith only [a3_0_0, a6_1_0, h14, h20]
      ·linarith only [a2_1_0, a4_0_0, a5_1_0, a6_2_0, h1, h10, h15, h16, h24, h7, h9]
      ·linarith only [a2_1_0, a4_0_0, a5_1_0, a6_3_0, h1, h10, h15, h16, h24, h6, h9]
      ·linarith only [a2_1_0, a4_0_0, a5_1_0, a6_4_0, h1, h10, h15, h16, h24, h6, h7]
      ·linarith only [a2_1_0, a4_0_0, a5_1_0, a6_5_0, h1, h10, h15, h16, h24, h9]
      ·linarith only [a6_6_0, h6]
      ·linarith only [a2_1_0, a4_0_0, a5_1_0, a6_7_0, h1, h10, h15, h16, h24, h7, h9]
      ·linarith only [a2_1_0, a4_0_0, a5_1_0, a6_8_0, h10, h15, h16, h6, h7, h9]
    ·linarith only [a3_0_0, a4_1_0, h14, h20]
    ·linarith only [a4_2_0, h18, h6]
   ·have br4 : w ≤ -1 ∨ 0 ≤ w := by clear * - i;omega
    rcases br4 with a4_0_0|a4_1_0
    ·rcases h13 with a5_0_0|a5_1_0
     ·linarith only [a3_1_0, a4_0_0, a5_0_0, h0, h1, h10, h16, h18, h20, h24, h4, h5, h6]
     ·linarith only [a3_1_0, a4_0_0, a5_1_0, h0, h1, h10, h16, h18, h20, h24, h5, h6]
    ·linarith only [a2_1_0, a3_1_0, a4_1_0, h0, h1, h10, h16, h19, h20, h24, h5, h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv⟩|⟨wm,wv,wp,va⟩
 ·have h0 : -1 ≤ D := by clear * - lo;omega
  have h1 : -i-w ≤ 2*((-i-w)/2)+1 := by clear * - ff;omega
  have h2 : -i ≤ k := by clear * - ki;omega
  have h3 : 0 ≤ i := by clear * - ii vn iv;omega
  have h4 : 2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have h5 : 32 ≤ g := by clear * - ge gd;omega
  have h6 : 4*v-3*i ≤ 2*k-w := by clear * - bn so vn;omega
  have h7 : 9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h ≤ -1 := by clear * - bad;omega
  have h9 : e ≤ 1 := by clear * - en eu;omega
  have h10 : g ≤ r := by clear * - gr;omega
  have h11 : i+v ≤ 1 := by clear * - ii vn iv;omega
  have h12 : r = e+2*((r-e)/2) := by clear * - er rn en eu;omega
  have h13 : w+2*((-i-w)/2) ≤ h := by clear * - ff;omega
  rcases h4 with a2_0_0|a2_1_0
  ·have br3 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - i;omega
   rcases br3 with a3_0_0|a3_1_0
   ·linarith only [a3_0_0, h10, h12, h5, h9]
   ·linarith only [a2_0_0, a3_1_0, h0, h1, h10, h11, h12, h13, h3, h6, h7, h9]
  ·linarith only [a2_1_0, h0, h1, h11, h13, h2, h3, h5, h6, h7, h9]
 ·have dn:=nd un np
  have h0 : -i-w ≤ 2*((-i-w)/2)+1 := by clear * - ff;omega
  have h1 : 0 ≤ D := by clear * - un lo;omega
  have h2 : 0 ≤ a := by clear * - an;omega
  have h3 : 0 ≤ i := by clear * - ii vn iv;omega
  have h4 : 0 ≤ r := by clear * - er rn en eu;omega
  have h5 : 0 ≤ v := by clear * - ii vn iv;omega
  have h6 : 0 ≤ z := by clear * - zn;omega
  have h7 : 2*((n-g)/2)+g ≤ D := by clear * - dn gd;omega
  have h8 : 32 ≤ g := by clear * - ge gd;omega
  have h9 : 4*v-3*i ≤ 2*k-w := by clear * - bn so vn;omega
  have h10 : 9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h ≤ -1 := by clear * - bad;omega
  have h17 : a+2*g-w-r ≤ n ∨ 2*g-r-i ≤ 2*n := by clear * - nv;omega
  have h19 : e ≤ 1 := by clear * - en eu;omega
  have h20 : e ≤ r := by clear * - er rn en eu;omega
  have h21 : g-D ≤ r+i := by clear * - lg;omega
  have h22 : i+v ≤ 1 := by clear * - ii vn iv;omega
  have h24 : i ≤ 1 := by clear * - ii vn iv;omega
  have h25 : n-1 ≤ D := by clear * - dn np;omega
  have h26 : n ≤ 2*((n-g)/2)+g+1 := by clear * - dn gd;omega
  have h27 : r = e+2*((r-e)/2) := by clear * - er rn en eu;omega
  have h30 : u = 0 := by clear * - un;omega
  have h31 : u = z+k-r+w := by clear * - ord;omega
  have h33 : v ≤ e := by clear * - ve en eu vn iv ii;omega
  have h34 : w+2*((-i-w)/2) ≤ h := by clear * - ff;omega
  have h39 : z = 0 := by clear * - zz;omega
  rcases h17 with a2_0_0|a2_1_0
  ·linarith only [a2_0_0, h0, h1, h10, h19, h2, h22, h25, h30, h31, h34, h4, h6, h8, h9]
  ·have br3 : ((n-g)/2) ≤ -1 ∨ 0 ≤ ((n-g)/2) := by clear * - i;omega
   rcases br3 with a3_0_0|a3_1_0
   ·have br4 : w ≤ 1 ∨ 2 ≤ w := by clear * - i;omega
    rcases br4 with a4_0_0|a4_1_0
    ·have br5 : ((-i-w)/2) ≤ -2 ∨ -1 ≤ ((-i-w)/2) := by clear * - i;omega
     rcases br5 with a5_0_0|a5_1_0
     ·linarith only [a4_0_0, a5_0_0, h0, h24]
     ·have br6 : i ≤ 0 ∨ 1 ≤ i := by clear * - i;omega
      rcases br6 with a6_0_0|a6_1_0
      ·have br7 : v ≤ 0 ∨ 1 ≤ v := by clear * - i;omega
       rcases br7 with a7_0_0|a7_1_0
       ·have br8 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - i;omega
        rcases br8 with a8_0_0|a8_1_0
        ·linarith only [a2_1_0, a3_0_0, a6_0_0, a8_0_0, h19, h26, h27]
        ·linarith only [a2_1_0, a3_0_0, a4_0_0, a5_1_0, a7_0_0, a8_1_0, h10, h21, h26, h27, h3, h30, h31, h34, h39]
       ·have br8 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - i;omega
        rcases br8 with a8_0_0|a8_1_0
        ·linarith only [a2_1_0, a3_0_0, a6_0_0, a8_0_0, h19, h26, h27]
        ·have br9 : w ≤ 0 ∨ 1 ≤ w := by clear * - i;omega
         rcases br9 with a9_0_0|a9_1_0
         ·linarith only [a2_1_0, a8_1_0, a9_0_0, h0, h10, h22, h25, h27, h3, h30, h31, h33, h34, h39]
         ·have br10 : r ≤ 3 ∨ 4 ≤ r := by clear * - i;omega
          rcases br10 with a10_0_0|a10_1_0
          ·linarith only [a10_0_0, a6_0_0, a7_1_0, a9_1_0, h30, h31, h6, h9]
          ·linarith only [a10_1_0, a2_1_0, a4_0_0, h0, h10, h19, h22, h25, h3, h30, h31, h34, h39]
      ·linarith only [a2_1_0, a3_0_0, a4_0_0, a5_1_0, a6_1_0, h10, h20, h21, h22, h26, h30, h31, h34, h39]
    ·have br5 : r ≤ 1 ∨ 2 ≤ r := by clear * - i;omega
     rcases br5 with a5_0_0|a5_1_0
     ·linarith only [a4_1_0, a5_0_0, h24, h30, h31, h5, h6, h9]
     ·have br6 : w ≤ 2 ∨ 3 ≤ w := by clear * - i;omega
      rcases br6 with a6_0_0|a6_1_0
      ·have br7 : D-g ≤ -3 ∨ -2 ≤ D-g := by clear * - i;omega
       rcases br7 with a7_0_0|a7_1_0
       ·have br8 : i ≤ 0 ∨ 1 ≤ i := by clear * - i;omega
        rcases br8 with a8_0_0|a8_1_0
        ·linarith only [a2_1_0, a4_1_0, a7_0_0, a8_0_0, h0, h10, h19, h25, h30, h31, h34, h6, h9]
        ·linarith only [a2_1_0, a6_0_0, a7_0_0, a8_1_0, h0, h10, h19, h22, h25, h30, h31, h34, h39]
       ·have br8 : i ≤ 0 ∨ 1 ≤ i := by clear * - i;omega
        rcases br8 with a8_0_0|a8_1_0
        ·linarith only [a4_1_0, a7_1_0, a8_0_0, h0, h10, h19, h30, h31, h34, h5, h6, h9]
        ·linarith only [a5_1_0, a6_0_0, a7_1_0, a8_1_0, h0, h10, h19, h22, h30, h31, h34, h39]
      ·have br7 : ((n-g)/2) ≤ -2 ∨ -1 ≤ ((n-g)/2) := by clear * - i;omega
       rcases br7 with a7_0_0|a7_1_0
       ·linarith only [a2_1_0, a6_1_0, a7_0_0, h0, h10, h19, h24, h25, h26, h30, h31, h34, h6, h9]
       ·linarith only [a6_1_0, a7_1_0, h0, h10, h19, h24, h30, h31, h34, h5, h6, h7, h9]
   ·have br4 : i ≤ 0 ∨ 1 ≤ i := by clear * - i;omega
    rcases br4 with a4_0_0|a4_1_0
    ·have br5 : ((-i-w)/2) ≤ -1 ∨ 0 ≤ ((-i-w)/2) := by clear * - i;omega
     rcases br5 with a5_0_0|a5_1_0
     ·linarith only [a3_1_0, a4_0_0, a5_0_0, h0, h10, h19, h30, h31, h34, h5, h6, h7, h9]
     ·have br6 : e ≤ 0 ∨ 1 ≤ e := by clear * - i;omega
      rcases br6 with a6_0_0|a6_1_0
      ·linarith only [a3_1_0, a5_1_0, a6_0_0, h10, h20, h3, h30, h31, h33, h34, h39, h7, h9]
      ·have br7 : v ≤ 0 ∨ 1 ≤ v := by clear * - i;omega
       rcases br7 with a7_0_0|a7_1_0
       ·linarith only [a3_1_0, a5_1_0, a6_1_0, a7_0_0, h10, h20, h3, h30, h31, h34, h39, h7, h9]
       ·have br8 : w ≤ -1 ∨ 0 ≤ w := by clear * - i;omega
        rcases br8 with a8_0_0|a8_1_0
        ·linarith only [a3_1_0, a5_1_0, a6_1_0, a8_0_0, h10, h20, h22, h3, h30, h31, h34, h39, h7]
        ·linarith only [a3_1_0, a4_0_0, a5_1_0, a7_1_0, a8_1_0, h10, h19, h30, h31, h34, h6, h7, h9]
    ·linarith only [a3_1_0, a4_1_0, h0, h10, h20, h22, h30, h31, h34, h39, h4, h7, h9]
 ·have high:u≤0 ∨ 2*g≤r+i ∨ u-1-i≤h ∨ g-(r+i)/2-1-i≤h ∨ 2*r-e-a≤h:=by
   by_contra! q
   have hp:=fee.high (by clear * - q;omega) (by clear * - q;omega)
   clear * - hp q;omega
  have h0 : -1 ≤ D := by clear * - lo;omega
  have h1 : -i-w ≤ 2*((-i-w)/2)+1 := by clear * - ff;omega
  have h2 : -i ≤ k := by clear * - ki;omega
  have h3 : 0 ≤ a := by clear * - an;omega
  have h4 : 0 ≤ i := by clear * - ii vn iv;omega
  have h5 : 0 ≤ r := by clear * - er rn en eu;omega
  have h6 : 0 ≤ v := by clear * - ii vn iv;omega
  have h7 : 0 ≤ z := by clear * - zn;omega
  have h8 : 2*((r+i)/2) ≤ r+i := by clear * - high;omega
  have h9 : 2*(u/2)-u ≤ D := by clear * - lo;omega
  have h10 : 32 ≤ g := by clear * - ge gd;omega
  have h11 : 4*v-3*i ≤ 2*k-w := by clear * - bn so vn;omega
  have h12 : 9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h ≤ -1 := by clear * - bad;omega
  have h16 : e ≤ 1 := by clear * - en eu;omega
  have h17 : g = 32*(g/32) := by clear * - ge gd;omega
  have h18 : i+v ≤ 1 := by clear * - ii vn iv;omega
  have h19 : i ≤ 1 := by clear * - ii vn iv;omega
  have h21 : r = e+2*((r-e)/2) := by clear * - er rn en eu;omega
  have h23 : u = z+k-r+w := by clear * - ord;omega
  have h24 : u ≤ 0 ∨ 2*g ≤ r+i ∨ u-1-i ≤ h ∨ g-((r+i)/2)-1-i ≤ h ∨ 2*r-e-a ≤ h := by clear * - high;omega
  have h25 : u ≤ 2*(u/2)+1 := by clear * - lo;omega
  have h26 : v ≤ e := by clear * - ve en eu vn iv ii;omega
  have h27 : w+2*((-i-w)/2) ≤ h := by clear * - ff;omega
  have h28 : w = 2*g+a-r := by clear * - wm;omega
  have h29 : w ≤ 2*r+i-4*v := by clear * - wv;omega
  have h30 : z = 0 := by clear * - zz;omega
  rcases h24 with a2_0_0|a2_1_0|a2_2_0|a2_3_0|a2_4_0
  ·linarith only [a2_0_0, h0, h1, h10, h11, h12, h16, h18, h23, h27, h28, h3, h5, h7]
  ·linarith only [a2_1_0, h0, h1, h10, h11, h12, h16, h18, h2, h27, h4]
  ·linarith only [a2_2_0, h0, h1, h10, h11, h12, h16, h18, h23, h27, h28, h3, h5, h7]
  ·have br3 : k ≤ 20 ∨ 21 ≤ k := by clear * - i;omega
   rcases br3 with a3_0_0|a3_1_0
   ·have br4 : r ≤ 21 ∨ 22 ≤ r := by clear * - i;omega
    rcases br4 with a4_0_0|a4_1_0
    ·have br5 : (u/2) ≤ 20 ∨ 21 ≤ (u/2) := by clear * - i;omega
     rcases br5 with a5_0_0|a5_1_0
     ·linarith only [a4_0_0, a5_0_0, h10, h11, h19, h23, h25, h28, h3, h6, h7]
     ·linarith only [a2_3_0, a3_0_0, a5_1_0, h10, h11, h12, h16, h19, h23, h28, h3, h30, h6, h8, h9]
    ·linarith only [a2_3_0, a3_0_0, a4_1_0, h0, h11, h12, h16, h19, h28, h3, h8]
   ·have br4 : ((r-e)/2) ≤ 10 ∨ 11 ≤ ((r-e)/2) := by clear * - i;omega
    rcases br4 with a4_0_0|a4_1_0
    ·linarith only [a2_3_0, a3_1_0, a4_0_0, h0, h10, h12, h16, h21, h28, h29, h3, h6, h8]
    ·have br5 : (g/32) ≤ 1 ∨ 2 ≤ (g/32) := by clear * - i;omega
     rcases br5 with a5_0_0|a5_1_0
     ·linarith only [a2_3_0, a4_1_0, a5_0_0, h0, h11, h12, h17, h18, h21, h26, h28, h3, h4, h8]
     ·linarith only [a2_3_0, a5_1_0, h0, h11, h12, h16, h17, h19, h28, h29, h3, h6, h8]
  ·linarith only [a2_4_0, h0, h10, h11, h12, h16, h28, h29, h3, h4, h6]
end ProximityPrize.SubmissionBinaryLower.T60
end

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace

private theorem log_middle72 {kind:TerminalSiteKind} {s:TerminalPointNumbers}
 (pr:TerminalPointRows kind s)
 (gz:s.secondNumerator=0) (r:2*s.terminalDenominator+s.finalSource=1)
 (k:s.determinantRoot=0) (w:s.secondNumerator-s.firstDirection=0)
 (i:kind.lowAllowance=0) : 2≤s.middle:=by
 have h0:=pr.source_lower
 have h1:=pr.first_factor
 have h2:=pr.second_factor
 have h3:=pr.first_source_simple
 have h4:=pr.D_eq
 have h5:=pr.cross_polynomial_nonneg
 have h6:=pr.w_eq
 have h7:=pr.phi_eq
 have h8:=pr.polar_eq
 have h9:=pr.polar_triangle
 have h10:=pr.root_triangle
 have h11:=pr.shift_triangle
 have h12:=pr.first_numerator_nonneg
 clear * - h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 gz r k w i
 omega

theorem log_toll72 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D h:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (nd:u=0 → 0<n → n-n%2≤D)
  (dbn:0≤db)
  (fee:∀ l:ℤ,l≤s.middle →
    l-(l-(s.secondNumerator-s.firstDirection))%2≤h ∧
    (0<u → 2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator →
     min (min (l+u-1) (l+s.secondNumerator-(2*s.terminalDenominator+s.finalSource+kind.lowAllowance)/2-1))
       (2*(2*s.terminalDenominator+s.finalSource)-s.finalSource-s.leading)≤h)) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  27*db+16*dp-32*dt≤9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 dsimp only
 have ok:=log_rate72 ft mid nd (h:=h) (by
   have lm:=fee _ pr.middle_lower
   refine ⟨lm.1,?_,?_⟩
   ·intro gz r k w i
    have pp:=(fee 2 (log_middle72 pr gz r k w i)).1
    rw[w] at pp
    exact pp
   ·intro up rg
    have pp:=lm.2 up rg
    clear * - pp
    omega)
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 ·simpa using ok
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have an:=ft.an
  have lm:=raw.middle
  have hh:=(fee _ (le_of_eq lm.symm)).1
  clear * - k r w e ou zd hd gg lo three an lm hh dbn
  omega
 clear * - ok;omega
end ProximityPrize.SubmissionBinaryLower.T60
