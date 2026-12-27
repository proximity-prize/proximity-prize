import ProximityPrize.SubmissionBinaryLower.FlatCuts72
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i b v k r e w g a z u n D c d χ : ℤ}

private theorem costCaseA (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:FlatCuts72 i r e w g a z u D χ)
 (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl:-(k-r+w)≤D ∨ k-r+w≤D) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sm0:=mid.small g0
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a6 : -i ≤ k := ki
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a14 : 2*c ≤ k+i := by clear * - ck;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a17 : e ≤ r := by clear * - er en eu rn;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a19 : c ≤ 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) ≤ a := by clear * - ca;omega
 have a21 : 3*c-2*(c/2) ≤ k+i := by clear * - ck;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) ≤ r := by clear * - er cr en eu;omega
 have a24 : 3*c+c-2*(c/2)-e ≤ r := by clear * - er cr en eu;omega
 have a25 : -1 ≤ D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) ≤ D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
 have a29 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : g = 0 := g0
 have a32 : w ≤ r+i := wi
 have a34 : v = 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 vn iv ii;omega
 have a36 : -(k-r+w) ≤ D ∨ k-r+w ≤ D := by clear * - zl;omega
 have a37 : 0 ≤ k+w+i := by clear * - zero ki ii;omega
 have a38 : 0 ≤ xx := by clear * - xn;omega
 have a39 : 2*xx ≤ r+i := xu
 have a41 : y0 ≤ 1 := yu
 have a43 : -xx-1 ≤ χ := xl
 have a48 : 0 ≤ χ ∨ 2 ≤ r+i := by clear * - xe xl xu;omega
 have a49 : 0 ≤ χ ∨ 1 ≤ xx := by clear * - xe xl;omega
 have a50 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a51 : 2*(((g-z)/32)/2) ≤ ((g-z)/32) := by clear * - gd;omega
 have a52 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a53 : 4458*(((g-z)/32)/2)-4458*((g-z)/32)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay gd zd g0;omega
 have a54 : 0 ≤ d+200*(e+u-8*((e+u)/8)) := by clear * - pay gd zd g0 zn;omega
 have a55 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 have y1 : ((e+u)/8) ≤ -1 ∨ 0 ≤ ((e+u)/8) := by clear * - cn;omega
 rcases y1 with b1x0y0|b1x1y0
 ·rcases a50 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·linarith only [a0, a10, a11, a13, a14, a2, a25, a29, a3, a31, a41, a43, a5, a54, a55, a8, b1x0y0, b2x0y0]
  ·rcases a15 with b3x0y0|b3x1y0
   ·linarith only [a0, a11, a14, a2, a29, a3, a31, a39, a43, a5, a54, a55, a8, b1x0y0, b2x1y0, b3x0y0]
   ·linarith only [a0, a10, a11, a14, a25, a29, a31, a39, a4, a43, a54, a55, a8, b1x0y0, b2x1y0, b3x1y0]
  ·linarith only [a0, a10, a11, a12, a13, a2, a25, a29, a31, a37, a4, a41, a43, a54, a55, a8, b1x0y0, b2x2y1]
 ·rcases a34 with b2x0y0|⟨b2x1y0,b2x1y1⟩
  ·rcases a48 with b3x0y0|b3x1y0
   ·have y4 : (((g-z)/32)/2) ≤ -1 ∨ 0 ≤ (((g-z)/32)/2) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·have y5 : ((e+u)/8) ≤ 3 ∨ 4 ≤ ((e+u)/8) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·linarith only [a0, a10, a11, a12, a14, a27, a3, a30, a31, a5, a52, a54, a55, b2x0y0, b3x0y0, b4x0y0, b5x0y0]
     ·have y6 : (((g-z)/32)/2) ≤ -2 ∨ -1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·linarith only [a0, a10, a12, a14, a25, a27, a3, a31, a52, a53, a55, a6, b2x0y0, b3x0y0, b6x0y0]
      ·rcases a50 with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·linarith only [a0, a10, a11, a12, a17, a25, a30, a31, a4, a53, a55, a8, b2x0y0, b3x0y0, b5x1y0, b6x1y0, b7x0y1]
       ·linarith only [a0, a10, a11, a12, a17, a25, a30, a31, a4, a53, a55, a8, b2x0y0, b3x0y0, b5x1y0, b6x1y0, b7x1y0]
       ·linarith only [a0, a12, a13, a20, a23, a25, a27, a30, a31, a32, a38, a4, a41, a52, a53, a55, b2x0y0, b3x0y0, b4x0y0, b7x2y0]
    ·have y5 : d ≤ -1 ∨ 0 ≤ d := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·rcases a36 with b7x0y0|b7x1y0
       ·have y8 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·linarith only [a0, a11, a16, a24, a30, a31, a32, a51, a53, a55, b1x1y0, b2x0y0, b3x0y0, b4x1y0, b6x0y0, b7x0y0, b8x0y0, b9x0y0]
         ·linarith only [a0, a11, a16, a22, a24, a25, a27, a30, a31, a53, a55, a8, b1x1y0, b2x0y0, b3x0y0, b4x1y0, b6x0y0, b8x0y0, b9x1y0]
        ·have y9 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·linarith only [a0, a11, a17, a21, a22, a23, a25, a27, a30, a31, a53, a55, a8, b2x0y0, b3x0y0, b4x1y0, b8x1y0, b9x0y0]
         ·linarith only [a0, a10, a11, a17, a22, a23, a25, a27, a30, a31, a53, a55, a8, b2x0y0, b3x0y0, b4x1y0, b8x1y0, b9x1y0]
       ·linarith only [a0, a10, a11, a17, a21, a22, a23, a30, a31, a51, a53, a55, b1x1y0, b2x0y0, b3x0y0, b4x1y0, b5x0y0, b7x1y0]
      ·linarith only [a0, a10, a11, a12, a23, a25, a27, a3, a30, a31, a53, a55, a8, b1x1y0, b2x0y0, b3x0y0, b4x1y0, b6x1y0]
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·rcases a36 with b7x0y0|b7x1y0
       ·have y8 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·linarith only [a0, a10, a22, a24, a31, a32, a55, b2x0y0, b3x0y0, b5x1y0, b6x0y0, b7x0y0, b8x0y0]
        ·have y9 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·linarith only [a0, a11, a17, a21, a22, a23, a25, a27, a31, a55, a8, b2x0y0, b3x0y0, b5x1y0, b8x1y0, b9x0y0]
         ·linarith only [a0, a10, a11, a12, a19, a26, a30, a31, a32, a4, a51, a55, b2x0y0, b3x0y0, b4x1y0, b5x1y0, b6x0y0, b9x1y0]
       ·linarith only [a0, a14, a21, a23, a3, a31, a37, a55, b2x0y0, b3x0y0, b5x1y0, b6x0y0, b7x1y0]
      ·linarith only [a0, a12, a14, a21, a23, a25, a3, a31, a55, b2x0y0, b3x0y0, b5x1y0, b6x1y0]
   ·rcases a50 with ⟨b4x0y0,b4x0y1⟩|⟨b4x1y0,b4x1y1⟩|⟨b4x2y0,b4x2y1⟩
    ·rcases a49 with b5x0y0|b5x1y0
     ·have y6 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·linarith only [a0, a11, a21, a22, a24, a25, a27, a31, a54, a55, a8, b2x0y0, b3x1y0, b5x0y0, b6x0y0, b7x0y0]
       ·linarith only [a0, a10, a12, a14, a18, a25, a27, a3, a31, a54, a55, b2x0y0, b5x0y0, b7x1y0]
      ·linarith only [a0, a10, a11, a12, a14, a25, a31, a4, a5, a54, a55, a8, b2x0y0, b4x0y1, b6x1y0]
     ·linarith only [a0, a11, a12, a20, a23, a25, a27, a3, a31, a39, a41, a54, a55, a7, a8, b2x0y0, b4x0y0, b4x0y1, b5x1y0]
    ·have y5 : (((g-z)/32)/2) ≤ -1 ∨ 0 ≤ (((g-z)/32)/2) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·linarith only [a0, a10, a11, a14, a25, a27, a30, a31, a4, a5, a52, a54, a55, b1x1y0, b2x0y0, b4x1y0, b5x0y0]
     ·have y6 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·linarith only [a16, a4, b3x1y0, b6x0y0, b8x0y0]
        ·rcases a36 with b9x0y0|b9x1y0
         ·linarith only [a0, a11, a16, a22, a24, a25, a27, a3, a30, a31, a53, a55, a8, b2x0y0, b4x1y0, b5x1y0, b7x0y0, b8x1y0, b9x0y0]
         ·linarith only [a0, a11, a16, a21, a22, a26, a30, a31, a4, a51, a53, a55, b1x1y0, b2x0y0, b4x1y0, b5x1y0, b7x0y0, b8x1y0, b9x1y0]
       ·linarith only [a0, a10, a11, a12, a14, a23, a25, a30, a31, a4, a53, a55, a8, b1x1y0, b2x0y0, b4x1y0, b5x1y0, b7x1y0]
      ·linarith only [a11, a17, a21, a22, a23, a25, a26, a30, a31, a4, a53, a55, a8, b1x1y0, b2x0y0, b4x1y0, b5x1y0, b6x1y0]
    ·have y5 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·rcases a49 with b6x0y0|b6x1y0
      ·have y7 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·linarith only [a0, a11, a21, a22, a24, a25, a27, a31, a54, a55, a8, b2x0y0, b3x1y0, b5x0y0, b6x0y0, b7x0y0]
       ·linarith only [a0, a10, a12, a14, a18, a25, a27, a3, a31, a54, a55, b2x0y0, b6x0y0, b7x1y0]
      ·linarith only [a0, a1, a11, a12, a13, a27, a3, a31, a41, a5, a54, a55, a6, a7, a8, b4x2y0, b5x0y0, b6x1y0]
     ·linarith only [a0, a11, a20, a22, a23, a25, a27, a3, a31, a32, a38, a41, a43, a5, a54, a55, b2x0y0, b4x2y0, b5x1y0]
  ·have y3 : (((g-z)/32)/2) ≤ -1 ∨ 0 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·have y4 : ((e+u)/8) ≤ 3 ∨ 4 ≤ ((e+u)/8) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·rcases a15 with b5x0y0|b5x1y0
     ·linarith only [a0, a11, a14, a2, a27, a29, a3, a30, a31, a37, a39, a43, a52, a54, a55, b3x0y0, b4x0y0, b5x0y0]
     ·rcases a50 with ⟨b6x0y0,b6x0y1⟩|⟨b6x1y0,b6x1y1⟩|⟨b6x2y0,b6x2y1⟩
      ·linarith only [a0, a10, a11, a13, a14, a27, a29, a3, a30, a31, a39, a41, a43, a52, a54, a55, b3x0y0, b4x0y0, b5x1y0, b6x0y0]
      ·linarith only [a0, a10, a11, a14, a25, a27, a3, a30, a31, a39, a43, a52, a54, a55, b3x0y0, b4x0y0, b5x1y0, b6x1y0]
      ·linarith only [a0, a10, a11, a13, a14, a27, a3, a30, a31, a39, a41, a43, a52, a54, a55, b2x1y1, b3x0y0, b4x0y0, b5x1y0, b6x2y1]
    ·have y5 : (((g-z)/32)/2) ≤ -2 ∨ -1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·linarith only [a0, a10, a12, a14, a2, a25, a27, a3, a31, a39, a43, a52, a53, a55, b2x1y1, b5x0y0]
     ·rcases a15 with b6x0y0|b6x1y0
      ·rcases a50 with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·linarith only [a0, a11, a2, a25, a27, a30, a31, a4, a52, a53, a55, a6, b2x1y0, b3x0y0, b4x1y0, b6x0y0, b7x0y1]
       ·linarith only [a0, a11, a2, a25, a27, a30, a31, a4, a52, a53, a55, a6, b2x1y0, b3x0y0, b4x1y0, b6x0y0, b7x1y0]
       ·linarith only [a0, a12, a13, a2, a25, a27, a30, a31, a38, a4, a41, a52, a53, a55, b2x1y0, b2x1y1, b3x0y0, b6x0y0, b7x2y0]
      ·rcases a50 with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·linarith only [a0, a11, a21, a23, a25, a3, a30, a31, a52, a53, a55, a6, b2x1y0, b2x1y1, b3x0y0, b4x1y0, b6x1y0, b7x0y1]
       ·linarith only [a0, a11, a21, a23, a25, a3, a30, a31, a52, a53, a55, a6, b2x1y0, b2x1y1, b3x0y0, b4x1y0, b6x1y0, b7x1y0]
       ·linarith only [a0, a10, a11, a13, a14, a25, a27, a30, a31, a4, a41, a43, a53, a55, b2x1y0, b2x1y1, b4x1y0, b5x1y0, b6x1y0, b7x2y0]
   ·have y4 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·rcases a15 with b5x0y0|b5x1y0
     ·rcases a50 with ⟨b6x0y0,b6x0y1⟩|⟨b6x1y0,b6x1y1⟩|⟨b6x2y0,b6x2y1⟩
      ·rcases a49 with b7x0y0|b7x1y0
       ·linarith only [a0, a11, a12, a2, a25, a27, a30, a31, a4, a53, a55, a8, b1x1y0, b2x1y0, b3x1y0, b5x0y0, b7x0y0]
       ·linarith only [a0, a1, a11, a12, a27, a30, a31, a41, a53, a55, a7, a8, b2x1y0, b2x1y1, b3x1y0, b4x0y0, b5x0y0, b6x0y0, b6x0y1, b7x1y0]
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·linarith only [a16, a4, b2x1y0, b7x0y0]
       ·linarith only [a0, a11, a12, a16, a2, a25, a26, a30, a31, a4, a53, a55, a8, b1x1y0, b3x1y0, b5x0y0, b6x1y0, b7x1y0]
      ·rcases a49 with b7x0y0|b7x1y0
       ·linarith only [a0, a11, a12, a2, a25, a27, a30, a31, a4, a53, a55, a8, b1x1y0, b2x1y0, b3x1y0, b5x0y0, b7x0y0]
       ·linarith only [a0, a1, a11, a12, a25, a27, a3, a30, a31, a41, a53, a55, a7, a8, b2x1y0, b3x1y0, b4x0y0, b5x0y0, b6x2y0, b7x1y0]
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·linarith only [a16, a4, b2x1y0, b7x0y0]
       ·rcases a36 with b8x0y0|b8x1y0
        ·linarith only [a0, a11, a16, a21, a24, a27, a30, a31, a39, a43, a53, a55, a8, b1x1y0, b2x1y1, b3x1y0, b5x1y0, b6x0y0, b7x1y0, b8x0y0]
        ·linarith only [a0, a11, a16, a21, a24, a27, a30, a31, a39, a43, a53, a55, a8, b1x1y0, b2x1y1, b3x1y0, b5x1y0, b6x0y0, b7x1y0, b8x1y0]
      ·linarith only [a0, a10, a11, a23, a26, a30, a31, a39, a4, a43, a51, a53, a55, b1x1y0, b2x1y1, b3x1y0, b5x1y0, b6x1y0]
    ·linarith only [a0, a10, a11, a2, a26, a30, a31, a39, a4, a43, a51, a53, a55, b2x1y0, b2x1y1, b3x1y0, b4x1y0]

private theorem costCaseT (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:FlatCuts72 i r e w g a z u D χ)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 obtain ⟨nr,pt⟩:=near un np gp
 have ndi:=nd un np gp
 have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n := by
  by_cases h:2*g+3*c≤r+i
  ·right;clear * - h np;omega
  by_cases hp:a+2*g≤w+r
  ·left;clear * - hp np;omega
  exact (strong gp (by omega) (by omega)).2.2

 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a9 : 0 ≤ c := by clear * - cn;omega
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a17 : e ≤ r := by clear * - er en eu rn;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a21 : 3*c-2*(c/2) ≤ k+i := by clear * - ck;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) ≤ r := by clear * - er cr en eu;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 ≤ g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a35 : u = 0 := un
 have a37 : g-D ≤ r+i := lg
 have a38 : 2*v ≤ r := by clear * - vr vn iv ii rn;omega
 have a39 : 1 ≤ n := by clear * - np;omega
 have a40 : e = 0 ∨ 1 ≤ e := by clear * - en;omega
 have a41 : n+e ≤ 8*((n+e)/8)+1 := by clear * - nr;omega
 have a42 : 8*((n+e)/8) ≤ n+e := by clear * - nr;omega
 have a43 : n-1 ≤ D := by clear * - ndi;omega
 have a47 : 0 ≤ D := by clear * - np ndi;omega
 have a49 : 8*((n+e)/8)-2*e ≤ D := by clear * - nr ndi en eu;omega
 have a50 : a+2*g-w-r ≤ n ∨ 2*g+3*c-r-i ≤ 2*n := ch
 have a52 : 4*c+2*g-w-r ≤ D+1 ∨ 2 ≤ r+i-3*c ∨ g ≤ D := by clear * - ch ndi ca gd;omega
 have a53 : ((e+u)/8) = 0 := by clear * - tw un en eu;omega
 have a58 : 2*(((n+e)/8)/2) ≤ ((n+e)/8) := by clear * - nr;omega
 have a59 : ((n+e)/8) ≤ 2*(((n+e)/8)/2)+1 := by clear * - nr;omega
 have a60 : 2229*(2*(((g-z)/32)/2)+2*((-((g-z)/32))+((g-z)/32)))+1600*(((n+e)/8)/2)-200*e ≤ d := by clear * - pt zz;omega
 have a61 : 0 ≤ xx := by clear * - xn;omega
 have a62 : 2*xx ≤ r+i := xu
 have a64 : y0 ≤ 1 := yu
 have a66 : -xx-1 ≤ χ := xl
 have a73 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a75 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a76 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay zz;omega
 have a78 : 1 ≤ ((g-z)/32) := by clear * - gd ge zz;omega
 have a79 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 rcases a50 with b1x0y0|b1x1y0
 ·rcases a73 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·linarith only [a0, a1, a11, a12, a13, a31, a35, a4, a43, a47, a53, a62, a64, a66, a75, a76, a78, a79, a8, b1x0y0, b2x0y0]
  ·linarith only [a0, a1, a11, a12, a13, a31, a35, a4, a43, a47, a53, a62, a66, a75, a76, a78, a79, a8, b1x0y0, b2x1y0]
  ·linarith only [a0, a1, a11, a12, a13, a31, a35, a4, a43, a47, a53, a62, a64, a66, a75, a76, a78, a79, a8, b1x0y0, b2x2y1]
 ·rcases a73 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·linarith only [a0, a1, a11, a12, a13, a31, a35, a4, a47, a53, a61, a64, a66, a7, a75, a76, a78, a79, a8, b2x0y0]
  ·have y3 : (((n+e)/8)/2) ≤ 1 ∨ 2 ≤ (((n+e)/8)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·linarith only [a0, a11, a12, a2, a3, a31, a32, a35, a41, a43, a59, a60, a62, a66, a75, a78, a79, b1x1y0, b2x1y0, b3x0y0]
   ·have y4 : ((g-z)/32) ≤ 1 ∨ 2 ≤ ((g-z)/32) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·rcases a15 with b5x0y0|b5x1y0
     ·rcases a52 with b6x0y0|b6x1y0|b6x2y0
      ·linarith only [a0, a1, a11, a12, a30, a35, a4, a47, a60, a75, a78, a79, a8, a9, b2x1y0, b3x1y0, b6x0y0]
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : w ≤ 1 ∨ 2 ≤ w := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·linarith only [a11, a16, a2, a30, a32, a35, a37, a4, a60, a75, a79, a9, b2x1y0, b3x1y0, b4x0y0, b6x1y0, b7x0y0, b8x0y0]
        ·linarith only [a1, a11, a12, a16, a2, a35, a4, a8, a9, b7x0y0, b8x1y0]
       ·have y8 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·linarith only [a0, a11, a12, a16, a30, a32, a35, a4, a42, a43, a58, a60, a75, a79, b2x1y0, b3x1y0, b4x0y0, b5x0y0, b7x1y0, b8x0y0]
        ·have y9 : w ≤ 0 ∨ 1 ≤ w := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·linarith only [a0, a11, a16, a2, a3, a30, a32, a35, a42, a43, a58, a60, a75, a79, b2x1y0, b3x1y0, b4x0y0, b5x0y0, b7x1y0, b9x0y0]
         ·linarith only [a11, a12, a2, a30, a32, a35, a4, a42, a43, a58, a60, a75, a79, b2x1y0, b3x1y0, b4x0y0, b5x0y0, b8x1y0, b9x1y0]
      ·linarith only [a0, a1, a11, a12, a17, a30, a32, a35, a38, a60, a75, a79, b2x1y0, b3x1y0, b4x0y0, b5x0y0, b6x2y0]
     ·rcases a40 with b6x0y0|b6x1y0
      ·linarith only [a0, a10, a11, a22, a23, a30, a32, a35, a37, a49, a58, a60, a75, a79, b2x1y0, b3x1y0, b4x0y0, b5x1y0, b6x0y0]
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : w ≤ 1 ∨ 2 ≤ w := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·rcases a52 with b9x0y0|b9x1y0|b9x2y0
         ·linarith only [a0, a11, a30, a32, a35, a37, a4, a5, a60, a75, a78, a79, b2x1y0, b3x1y0, b5x1y0, b8x0y0, b9x0y0]
         ·linarith only [a11, a16, a2, a30, a32, a35, a37, a4, a60, a75, a79, b2x1y0, b3x1y0, b4x0y0, b5x1y0, b7x0y0, b8x0y0, b9x1y0]
         ·linarith only [a0, a11, a17, a21, a22, a23, a30, a32, a35, a60, a75, a79, b2x1y0, b3x1y0, b4x0y0, b5x1y0, b6x1y0, b9x2y0]
        ·linarith only [a1, a11, a12, a16, a2, a35, a4, a8, a9, b7x0y0, b8x1y0]
       ·rcases a52 with b8x0y0|b8x1y0|b8x2y0
        ·linarith only [a0, a1, a11, a12, a30, a35, a4, a47, a60, a75, a78, a79, a8, a9, b2x1y0, b3x1y0, b8x0y0]
        ·have y9 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·linarith only [a0, a11, a16, a22, a30, a32, a35, a4, a49, a58, a60, a75, a79, b10x0y0, b2x1y0, b3x1y0, b4x0y0, b5x1y0, b7x1y0, b9x0y0]
          ·linarith only [a0, a11, a21, a30, a35, a4, a43, a5, a60, a75, a79, a8, b10x1y0, b1x1y0, b2x1y0, b3x1y0, b4x0y0, b5x1y0, b9x0y0]
         ·linarith only [a0, a11, a12, a18, a30, a32, a35, a4, a43, a60, a75, a79, b1x1y0, b2x1y0, b3x1y0, b4x0y0, b5x1y0, b8x1y0, b9x1y0]
        ·linarith only [a0, a11, a12, a16, a21, a23, a30, a32, a35, a60, a75, a79, b2x1y0, b3x1y0, b4x0y0, b5x1y0, b6x1y0, b7x1y0, b8x2y0]
    ·linarith only [a0, a10, a11, a12, a2, a32, a35, a4, a41, a43, a5, a59, a60, a75, a79, b1x1y0, b2x1y0, b4x1y0]
  ·linarith only [a0, a1, a11, a12, a13, a30, a35, a39, a4, a41, a47, a59, a60, a61, a64, a66, a7, a75, a78, a79, a8, b2x2y1]

private theorem costCaseL (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:FlatCuts72 i r e w g a z u D χ)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (wm:w=2*g+a-r) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a9 : 0 ≤ c := by clear * - cn;omega
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a19 : c ≤ 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) ≤ a := by clear * - ca;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a23 : 3*c+e-c+2*(c/2) ≤ r := by clear * - er cr en eu;omega
 have a25 : -1 ≤ D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) ≤ D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
 have a28 : 8*((e+u)/8) ≤ e+u := by clear * - tw;omega
 have a29 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 ≤ g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a33 : i ≤ e := ni
 have a34 : v ≤ e := by clear * - ve vn iv ii en;omega
 have a35 : w = 2*g+a-r := wm
 have a36 : 5*w ≤ 4*g+4*r-2*e+5*i+2 := wp
 have a38 : 2*xx ≤ r+i := xu
 have a39 : 0 ≤ y0 := yn
 have a40 : y0 ≤ 1 := yu
 have a41 : χ = 2*(χ/2) := by clear * - xe;omega
 have a42 : -xx-1 ≤ χ := xl
 have a44 : 2*(xx/2) ≤ xx := by clear * - xn;omega
 have a45 : xx ≤ 2*(xx/2)+1 := by clear * - xn;omega
 have a46 : xx ≤ 0 ∨ g ≤ xx ∨ xx = 2*(xx/2) ∨ χ = -xx-1 := by clear * - odd; by_contra! h; exact h.2.2.2 (odd (by omega) (by omega) (by omega))
 have a50 : D+u ≤ χ+g ∨ w+1 ≤ 2*g+a-r ∨ 2*g+a-r+1 ≤ w ∨ 64 ≤ g ∨ -2*e ≤ χ := by
  by_contra! h
  have sg:g=32:=by clear * - ge gd h;omega
  have x7:xx=7:=by clear * - h sg tie en eu yn yu xl xe zz;omega
  have use:=odd (by clear * - x7;omega) (by clear * - x7 sg;omega) (by clear * - x7;omega)
  clear * - h sg tie en eu yn yu zz x7 use
  omega
 have a51 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a53 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a54 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay zz;omega
 have a56 : 1 ≤ ((g-z)/32) := by clear * - gd ge zz;omega
 have a57 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 rcases a51 with ⟨b1x0y0,b1x0y1⟩|⟨b1x1y0,b1x1y1⟩|⟨b1x2y0,b1x2y1⟩
 ·linarith only [a0, a1, a11, a12, a13, a25, a27, a3, a31, a35, a40, a42, a53, a54, a56, a57, a7, a8, b1x0y0, b1x0y1]
 ·have y2 : ((e+u)/8) ≤ 2 ∨ 3 ≤ ((e+u)/8) := by clear * - cn;omega
  rcases y2 with b2x0y0|b2x1y0
  ·have y3 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·linarith only [a1, a11, a12, a16, a2, a29, a31, a35, a4, a7, a8, a9, b2x0y0, b3x0y0]
   ·have y4 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·have y5 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·have y6 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·linarith only [a0, a11, a12, a19, a20, a29, a3, a30, a34, a35, a38, a42, a53, a54, a56, a57, a8, b1x1y0, b5x0y0, b6x0y0]
      ·have y7 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·linarith only [a0, a1, a11, a12, a13, a25, a27, a3, a30, a35, a38, a42, a53, a54, a56, a57, a8, b1x1y0, b7x0y0]
       ·have y8 : ((r-e)/2) ≤ 23 ∨ 24 ≤ ((r-e)/2) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·linarith only [a1, a11, a12, a13, a16, a18, a27, a30, a33, a35, a53, a54, a56, a57, a8, b1x1y0, b5x0y0, b6x1y0, b8x0y0, b9x0y0]
         ·have y10 : d ≤ -139 ∨ -138 ≤ d := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·linarith only [a1, a11, a12, a13, a16, a18, a27, a30, a35, a53, a54, a56, a57, a8, b10x0y0, b1x1y0, b5x0y0, b6x1y0, b8x0y0, b9x1y0]
          ·have y11 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·linarith only [a1, a11, a12, a13, a16, a18, a27, a30, a35, a4, a56, a57, a8, b10x1y0, b11x0y0, b1x1y0, b5x0y0, b6x1y0, b8x0y0]
           ·linarith only [a1, a11, a12, a13, a16, a27, a30, a35, a38, a42, a53, a54, a56, a57, a8, b11x1y0, b1x1y0, b5x0y0, b8x0y0, b9x1y0]
        ·have y9 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·rcases a15 with b10x0y0|b10x1y0
          ·linarith only [a0, a11, a12, a16, a2, a27, a3, a30, a32, a38, a42, a53, a54, a57, b10x0y0, b1x1y0, b4x0y0, b5x0y0, b8x1y0]
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·linarith only [a0, a11, a16, a20, a22, a25, a26, a30, a32, a35, a53, a54, a57, b10x1y0, b11x0y0, b1x1y0, b4x0y0, b7x1y0, b8x1y0, b9x0y0]
           ·linarith only [a0, a11, a16, a20, a22, a27, a30, a32, a35, a38, a42, a53, a54, a56, a57, b10x1y0, b11x1y0, b1x1y0, b5x0y0, b8x1y0, b9x0y0]
         ·linarith only [a0, a1, a11, a12, a13, a18, a25, a27, a30, a35, a4, a53, a54, a56, a57, a8, b1x1y0, b7x1y0, b9x1y0]
     ·have y6 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : ((r-e)/2) ≤ 18 ∨ 19 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·have y12 : w ≤ 32 ∨ 33 ≤ w := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·linarith only [a0, a11, a16, a26, a30, a32, a35, a53, a54, a57, a7, b10x0y0, b11x0y0, b12x0y0, b1x1y0, b3x1y0, b5x1y0, b9x0y0]
            ·have y13 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·linarith only [a1, a11, a12, a16, a29, a33, a8, a9, b11x0y0, b12x1y0, b13x0y0, b2x0y0]
             ·linarith only [a0, a11, a12, a16, a25, a3, a30, a32, a53, a54, a57, b10x0y0, b12x1y0, b13x1y0, b1x1y0, b4x0y0, b5x1y0, b9x0y0]
           ·have y12 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·have y13 : (xx/2) ≤ 7 ∨ 8 ≤ (xx/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·linarith only [a0, a11, a12, a16, a29, a30, a32, a35, a42, a45, a53, a54, a57, a7, b10x0y0, b11x1y0, b13x0y0, b1x1y0, b2x0y0, b3x1y0, b9x0y0]
             ·rcases a46 with b14x0y0|b14x1y0|b14x2y0|b14x3y0
              ·linarith only [a0, a11, a12, a16, a27, a30, a32, a42, a53, a54, a57, b10x0y0, b11x1y0, b14x0y0, b1x1y0, b2x0y0, b3x1y0, b4x0y0, b9x0y0]
              ·linarith only [a16, a30, a38, a4, a56, a8, b12x0y0, b14x1y0, b7x0y0]
              ·have y15 : (xx/2) ≤ 8 ∨ 9 ≤ (xx/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·linarith only [a41, a42, b14x2y0, b15x0y0, b16x0y0]
                ·linarith only [a0, a11, a12, a16, a27, a30, a32, a41, a53, a54, a57, b10x0y0, b11x1y0, b16x1y0, b1x1y0, b2x0y0, b3x1y0, b4x0y0, b9x0y0]
               ·linarith only [a0, a11, a12, a25, a26, a30, a32, a38, a4, a44, a53, a54, a57, b10x0y0, b15x1y0, b1x1y0, b4x0y0, b5x1y0, b9x0y0]
              ·have y15 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·linarith only [a16, a38, a4, a41, a42, b12x0y0, b15x0y0, b16x0y0]
                ·linarith only [a41, a44, b13x1y0, b14x3y0, b16x1y0]
               ·linarith only [a0, a11, a12, a16, a25, a26, a30, a32, a4, a53, a54, a57, b10x0y0, b15x1y0, b1x1y0, b4x0y0, b5x1y0, b9x0y0]
            ·linarith only [a11, a12, a16, a25, a26, a30, a32, a4, a53, a54, a57, b10x0y0, b12x1y0, b1x1y0, b3x1y0, b4x0y0, b5x1y0, b9x0y0]
          ·have y11 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·have y12 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·linarith only [a11, a12, a16, a2, a27, a30, a35, a4, a41, a56, a7, a8, a9, b10x1y0, b11x0y0, b12x0y0, b1x1y0, b2x0y0]
            ·have y13 : w ≤ 31 ∨ 32 ≤ w := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·linarith only [a0, a11, a16, a2, a30, a35, a41, a53, a54, a56, a57, a7, a8, b12x1y0, b13x0y0, b1x1y0, b3x1y0, b5x1y0, b9x0y0]
             ·linarith only [a11, a12, a16, a2, a29, a8, a9, b10x1y0, b11x0y0, b13x1y0, b2x0y0]
           ·linarith only [a0, a11, a12, a16, a2, a25, a26, a30, a32, a4, a53, a54, a57, b11x1y0, b1x1y0, b4x0y0, b5x1y0, b9x0y0]
         ·linarith only [a0, a1, a11, a16, a20, a22, a25, a27, a30, a35, a4, a53, a54, a57, a8, b1x1y0, b3x1y0, b5x1y0, b8x0y0, b9x1y0]
        ·linarith only [a1, a11, a12, a13, a16, a18, a2, a29, a30, a35, a4, a56, a8, b2x0y0, b7x0y0, b8x1y0]
       ·rcases a15 with b8x0y0|b8x1y0
        ·linarith only [a0, a11, a12, a16, a2, a25, a26, a30, a32, a4, a53, a54, a57, b1x1y0, b4x0y0, b5x1y0, b7x1y0, b8x0y0]
        ·have y9 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·linarith only [a0, a11, a16, a22, a25, a26, a30, a32, a4, a53, a54, a57, b1x1y0, b4x0y0, b5x1y0, b6x0y0, b7x1y0, b8x1y0, b9x0y0]
         ·linarith only [a0, a1, a11, a20, a22, a25, a27, a30, a35, a4, a53, a54, a56, a57, a8, b1x1y0, b5x1y0, b6x0y0, b9x1y0]
      ·linarith only [a0, a1, a11, a12, a13, a18, a25, a27, a30, a35, a4, a53, a54, a56, a57, a8, b1x1y0, b5x1y0, b6x1y0]
    ·linarith only [a0, a1, a11, a12, a13, a25, a27, a3, a35, a38, a42, a5, a54, a57, a7, a8, b1x1y0, b4x1y0]
  ·linarith only [a0, a1, a11, a12, a13, a25, a27, a30, a35, a4, a53, a54, a56, a57, a7, a8, b1x1y0, b2x1y0]
 ·rcases a50 with b2x0y0|b2x1y0|b2x2y0|b2x3y0|b2x4y0
  ·linarith only [a0, a1, a11, a12, a13, a25, a27, a3, a30, a35, a40, a42, a53, a54, a56, a57, a7, a8, b1x2y0, b2x0y0]
  ·linarith only [a35, b2x1y0]
  ·linarith only [a35, b2x2y0]
  ·have y3 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·linarith only [a30, a32, a53, b2x3y0, b3x0y0]
   ·have y4 : ((g-z)/32) ≤ 2 ∨ 3 ≤ ((g-z)/32) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·linarith only [a0, a12, a13, a2, a25, a27, a30, a34, a35, a36, a40, a42, a54, a57, a7, a8, b1x2y0, b3x1y0, b4x0y0]
    ·have y5 : ((e+u)/8) ≤ 15 ∨ 16 ≤ ((e+u)/8) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·linarith only [a0, a1, a11, a12, a13, a27, a29, a30, a34, a35, a40, a42, a54, a57, a7, a8, b1x2y0, b3x1y0, b4x1y0, b5x0y0]
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : ((r-e)/2) ≤ 32 ∨ 33 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : w ≤ 128 ∨ 129 ≤ w := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·linarith only [a0, a11, a13, a26, a30, a34, a35, a39, a42, a45, a54, a57, a7, a8, b1x2y0, b3x1y0, b4x1y0, b5x1y0, b8x0y0, b9x0y0]
         ·linarith only [a16, a2, a20, a22, a25, a27, a32, a33, a35, a36, a39, a42, a45, a54, a57, b1x2y0, b3x1y0, b6x0y0, b7x0y0, b8x0y0, b9x1y0]
        ·have y9 : (((g-z)/32)/2) ≤ 1 ∨ 2 ≤ (((g-z)/32)/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·linarith only [a0, a20, a22, a25, a27, a30, a34, a35, a36, a40, a44, a53, a54, a57, a7, a8, b10x0y0, b1x2y0, b6x0y0, b8x1y0, b9x0y0]
          ·have y11 : ((e+u)/8) ≤ 16 ∨ 17 ≤ ((e+u)/8) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·linarith only [a0, a1, a11, a20, a22, a27, a30, a35, a36, a40, a44, a53, a54, a57, a7, a8, b10x1y0, b11x0y0, b1x2y0, b6x0y0, b8x1y0, b9x0y0]
           ·linarith only [a0, a11, a2, a20, a22, a25, a30, a32, a35, a36, a4, a40, a44, a53, a54, a57, a7, b11x1y0, b1x2y0, b6x0y0, b8x1y0, b9x0y0]
         ·linarith only [a0, a11, a16, a2, a20, a22, a25, a35, a36, a4, a40, a44, a54, a57, a7, a8, b1x2y0, b5x1y0, b6x0y0, b7x0y0, b8x1y0, b9x1y0]
       ·have y8 : (((g-z)/32)/2) ≤ 1 ∨ 2 ≤ (((g-z)/32)/2) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : ((e+u)/8) ≤ 16 ∨ 17 ≤ ((e+u)/8) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·linarith only [a0, a11, a16, a20, a22, a25, a27, a3, a30, a32, a34, a35, a42, a45, a53, a54, a57, b10x0y0, b11x0y0, b6x0y0, b7x1y0, b8x0y0]
           ·linarith only [a0, a1, a11, a12, a13, a25, a29, a30, a35, a40, a44, a53, a54, a57, a7, a8, b10x0y0, b11x1y0, b1x2y0, b3x1y0, b9x0y0]
          ·linarith only [a0, a11, a16, a19, a22, a25, a27, a3, a30, a32, a34, a35, a40, a42, a53, a54, a57, b10x1y0, b1x2y0, b6x0y0, b7x1y0, b8x0y0]
         ·linarith only [a0, a16, a19, a20, a22, a25, a27, a30, a32, a34, a35, a40, a42, a53, a54, a57, b1x2y0, b6x0y0, b7x1y0, b8x0y0, b9x1y0]
        ·linarith only [a0, a13, a2, a22, a25, a27, a3, a30, a35, a36, a40, a42, a53, a54, a57, a7, a8, b1x2y0, b6x0y0, b8x1y0]
      ·have y7 : (((g-z)/32)/2) ≤ 1 ∨ 2 ≤ (((g-z)/32)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : ((e+u)/8) ≤ 16 ∨ 17 ≤ ((e+u)/8) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : ((r-e)/2) ≤ 34 ∨ 35 ≤ ((r-e)/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·linarith only [a1, a11, a12, a13, a16, a18, a2, a29, a30, a35, a4, a8, b4x1y0, b6x1y0, b8x0y0, b9x0y0]
         ·linarith only [a0, a1, a11, a12, a13, a16, a18, a27, a3, a30, a35, a40, a42, a54, a57, a8, b1x2y0, b3x1y0, b4x1y0, b6x1y0, b8x0y0, b9x1y0]
        ·have y9 : ((e+u)/8) ≤ 20 ∨ 21 ≤ ((e+u)/8) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : (c/2) ≤ 8 ∨ 9 ≤ (c/2) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : ((e+u)/8) ≤ 19 ∨ 20 ≤ ((e+u)/8) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·have y12 : (c/2) ≤ 6 ∨ 7 ≤ (c/2) := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·have y13 : ((e+u)/8) ≤ 18 ∨ 19 ≤ ((e+u)/8) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·have y14 : (c/2) ≤ 4 ∨ 5 ≤ (c/2) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : ((e+u)/8) ≤ 17 ∨ 18 ≤ ((e+u)/8) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·have y17 : ((r-e)/2) ≤ 36 ∨ 37 ≤ ((r-e)/2) := by clear * - cn;omega
                 rcases y17 with b17x0y0|b17x1y0
                 ·have y18 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                  rcases y18 with b18x0y0|b18x1y0
                  ·linarith only [a0, a11, a13, a16, a26, a30, a32, a34, a35, a36, a40, a42, a53, a54, a57, b17x0y0, b18x0y0, b1x2y0, b7x0y0, b8x1y0]
                  ·have y19 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·linarith only [a30, a35, a39, a42, a45, b18x1y0, b19x0y0, b1x2y0, b4x1y0]
                   ·linarith only [a0, a11, a12, a13, a2, a25, a27, a30, a32, a35, a36, a4, a40, a44, a53, a54, a57, b19x1y0, b1x2y0, b7x0y0, b8x1y0]
                 ·have y18 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                  rcases y18 with b18x0y0|b18x1y0
                  ·have y19 : c ≤ 4 ∨ 5 ≤ c := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·linarith only [a0, a11, a16, a2, a22, a25, a27, a3, a30, a32, a42, a45, a53, a54, a57, b16x0y0, b17x1y0, b18x0y0, b19x0y0, b7x0y0, b8x1y0]
                   ·linarith only [a0, a1, a11, a20, a22, a27, a29, a3, a30, a35, a42, a45, a54, a57, a8, b15x0y0, b16x0y0, b18x0y0, b19x1y0, b3x1y0, b4x1y0]
                  ·linarith only [a0, a1, a11, a12, a13, a16, a18, a27, a3, a30, a35, a40, a44, a53, a54, a57, a8, b15x0y0, b17x1y0, b18x1y0, b1x2y0, b6x1y0, b7x0y0]
                ·linarith only [a0, a1, a11, a12, a13, a18, a27, a29, a3, a30, a35, a40, a42, a54, a57, a8, b15x0y0, b16x1y0, b1x2y0, b3x1y0, b4x1y0]
               ·have y16 : ((r-e)/2) ≤ 40 ∨ 41 ≤ ((r-e)/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·have y17 : (c/2) ≤ 3 ∨ 4 ≤ (c/2) := by clear * - cn;omega
                 rcases y17 with b17x0y0|b17x1y0
                 ·rcases a15 with b18x0y0|b18x1y0
                  ·linarith only [a18, b18x0y0, b6x1y0]
                  ·linarith only [a0, a11, a12, a19, a20, a25, a30, a32, a35, a36, a4, a40, a42, a53, a54, a57, b15x1y0, b17x0y0, b18x1y0, b1x2y0, b7x0y0]
                 ·linarith only [a1, a13, a16, a18, a2, a30, a35, a36, a4, a8, b16x0y0, b17x1y0, b4x1y0]
                ·have y17 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                 rcases y17 with b17x0y0|b17x1y0
                 ·have y18 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                  rcases y18 with b18x0y0|b18x1y0
                  ·have y19 : ((r-e)/2) ≤ 41 ∨ 42 ≤ ((r-e)/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·linarith only [a0, a11, a16, a20, a26, a30, a32, a34, a35, a36, a42, a45, a53, a54, a57, b14x0y0, b15x1y0, b17x0y0, b18x0y0, b19x0y0, b7x0y0]
                   ·linarith only [a0, a11, a13, a16, a2, a22, a25, a27, a3, a30, a35, a42, a45, a53, a54, a57, a8, b13x0y0, b14x0y0, b18x0y0, b19x1y0, b3x1y0]
                  ·linarith only [a0, a11, a13, a16, a2, a22, a25, a27, a3, a30, a35, a40, a44, a53, a54, a57, a8, b13x0y0, b14x0y0, b16x1y0, b18x1y0, b1x2y0, b7x0y0]
                 ·linarith only [a0, a11, a13, a16, a2, a22, a25, a27, a30, a35, a40, a42, a53, a54, a57, a8, b13x0y0, b14x0y0, b16x1y0, b17x1y0, b1x2y0, b7x0y0]
              ·linarith only [a0, a1, a11, a12, a13, a18, a27, a29, a3, a30, a35, a40, a42, a54, a57, a8, b13x0y0, b14x1y0, b1x2y0, b3x1y0, b4x1y0]
             ·rcases a15 with b14x0y0|b14x1y0
              ·linarith only [a18, b14x0y0, b6x1y0]
              ·have y15 : ((r-e)/2) ≤ 44 ∨ 45 ≤ ((r-e)/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·linarith only [a0, a11, a13, a16, a26, a30, a32, a35, a36, a4, a40, a42, a53, a54, a57, b13x1y0, b14x1y0, b15x0y0, b1x2y0, b7x0y0]
               ·have y16 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·linarith only [a0, a11, a12, a20, a22, a25, a30, a32, a35, a36, a39, a42, a45, a53, a54, a57, b12x0y0, b13x1y0, b14x1y0, b16x0y0, b1x2y0, b7x0y0]
                ·linarith only [a0, a11, a16, a20, a22, a25, a27, a3, a30, a32, a35, a40, a44, a53, a54, a57, b11x0y0, b12x0y0, b14x1y0, b15x1y0, b16x1y0, b1x2y0, b7x0y0]
            ·linarith only [a0, a1, a11, a12, a13, a18, a27, a29, a3, a30, a35, a40, a42, a54, a57, a8, b11x0y0, b12x1y0, b1x2y0, b3x1y0, b4x1y0]
           ·rcases a15 with b12x0y0|b12x1y0
            ·linarith only [a18, b12x0y0, b6x1y0]
            ·have y13 : (c/2) ≤ 7 ∨ 8 ≤ (c/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·linarith only [a0, a11, a20, a22, a25, a26, a30, a32, a35, a36, a4, a40, a42, a53, a54, a57, b11x1y0, b12x1y0, b13x0y0, b1x2y0, b7x0y0]
             ·have y14 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : ((r-e)/2) ≤ 49 ∨ 50 ≤ ((r-e)/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·linarith only [a1, a11, a12, a13, a16, a18, a29, a30, a35, a4, a8, b13x1y0, b14x0y0, b15x0y0, b4x1y0, b9x0y0]
               ·linarith only [a0, a11, a16, a20, a22, a25, a27, a30, a32, a35, a36, a40, a42, a53, a54, a57, b10x0y0, b11x1y0, b12x1y0, b15x1y0, b1x2y0, b7x0y0]
              ·linarith only [a11, a12, a20, a22, a25, a30, a32, a35, a36, a4, a40, a42, a53, a54, a57, b10x0y0, b11x1y0, b12x1y0, b14x1y0, b1x2y0, b7x0y0]
          ·linarith only [a0, a1, a11, a12, a13, a18, a27, a29, a3, a30, a35, a40, a42, a54, a57, a8, b10x1y0, b1x2y0, b3x1y0, b4x1y0, b9x0y0]
         ·rcases a15 with b10x0y0|b10x1y0
          ·linarith only [a18, b10x0y0, b6x1y0]
          ·linarith only [a0, a11, a12, a13, a25, a27, a3, a30, a32, a35, a36, a40, a42, a53, a54, a57, b10x1y0, b1x2y0, b3x1y0, b9x1y0]
       ·linarith only [a0, a12, a13, a18, a2, a25, a27, a3, a30, a35, a36, a40, a42, a53, a54, a57, a8, b1x2y0, b6x1y0, b7x1y0]
  ·have y3 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·have y4 : ((e+u)/8) ≤ 5 ∨ 6 ≤ ((e+u)/8) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·have y5 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·linarith only [a0, a1, a11, a12, a13, a27, a29, a30, a35, a53, a54, a56, a57, a7, a8, b2x4y0, b4x0y0, b5x0y0]
     ·have y6 : ((e+u)/8) ≤ 4 ∨ 5 ≤ ((e+u)/8) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·linarith only [a0, a1, a11, a12, a13, a27, a29, a30, a35, a4, a53, a54, a56, a57, a7, a8, b2x4y0, b6x0y0]
      ·have y7 : ((r-e)/2) ≤ 10 ∨ 11 ≤ ((r-e)/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·linarith only [a1, a11, a12, a16, a2, a29, a30, a35, a4, a56, a7, a8, a9, b4x0y0, b7x0y0]
       ·have y8 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : w ≤ 41 ∨ 42 ≤ w := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·linarith only [a0, a11, a16, a26, a30, a32, a35, a4, a53, a54, a57, a7, b10x0y0, b11x0y0, b2x4y0, b6x1y0, b7x1y0, b8x0y0]
           ·linarith only [a0, a1, a11, a12, a16, a27, a30, a32, a53, a54, a57, b10x0y0, b11x1y0, b2x4y0, b3x0y0, b4x0y0, b5x1y0, b7x1y0]
          ·linarith only [a0, a1, a11, a16, a20, a22, a27, a30, a35, a4, a53, a54, a56, a57, a8, b10x1y0, b2x4y0, b4x0y0, b7x1y0, b9x0y0]
         ·linarith only [a0, a1, a11, a12, a13, a18, a27, a29, a30, a35, a4, a53, a54, a56, a57, a8, b2x4y0, b4x0y0, b9x1y0]
        ·rcases a15 with b9x0y0|b9x1y0
         ·have y10 : ((r-e)/2) ≤ 11 ∨ 12 ≤ ((r-e)/2) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·linarith only [a11, a12, a13, a16, a2, a29, a30, a35, a4, a56, a8, a9, b10x0y0, b4x0y0, b8x1y0]
          ·linarith only [a0, a11, a12, a16, a27, a30, a35, a4, a53, a54, a56, a57, a7, a8, b10x1y0, b2x4y0, b4x0y0, b8x1y0, b9x0y0]
         ·linarith only [b8x1y0, b9x1y0]
    ·rcases a15 with b5x0y0|b5x1y0
     ·linarith only [a0, a11, a2, a26, a30, a32, a35, a36, a4, a53, a54, a57, a7, b2x4y0, b3x0y0, b4x1y0, b5x0y0]
     ·have y6 : ((e+u)/8) ≤ 11 ∨ 12 ≤ ((e+u)/8) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : (c/2) ≤ 11 ∨ 12 ≤ (c/2) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·have y8 : ((e+u)/8) ≤ 10 ∨ 11 ≤ ((e+u)/8) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·have y9 : (c/2) ≤ 9 ∨ 10 ≤ (c/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : ((e+u)/8) ≤ 9 ∨ 10 ≤ ((e+u)/8) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : (c/2) ≤ 7 ∨ 8 ≤ (c/2) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·have y12 : ((e+u)/8) ≤ 8 ∨ 9 ≤ ((e+u)/8) := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·have y13 : (c/2) ≤ 5 ∨ 6 ≤ (c/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·have y14 : ((e+u)/8) ≤ 7 ∨ 8 ≤ ((e+u)/8) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : (c/2) ≤ 4 ∨ 5 ≤ (c/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : ((r-e)/2) ≤ 19 ∨ 20 ≤ ((r-e)/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·have y17 : (c/2) ≤ 3 ∨ 4 ≤ (c/2) := by clear * - cn;omega
                 rcases y17 with b17x0y0|b17x1y0
                 ·have y18 : ((e+u)/8) ≤ 6 ∨ 7 ≤ ((e+u)/8) := by clear * - cn;omega
                  rcases y18 with b18x0y0|b18x1y0
                  ·have y19 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·have y20 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
                    rcases y20 with b20x0y0|b20x1y0
                    ·have y21 : d ≤ -125 ∨ -124 ≤ d := by clear * - cn;omega
                     rcases y21 with b21x0y0|b21x1y0
                     ·have y22 : ((r-e)/2) ≤ 12 ∨ 13 ≤ ((r-e)/2) := by clear * - cn;omega
                      rcases y22 with b22x0y0|b22x1y0
                      ·linarith only [a0, a11, a16, a20, a27, a30, a32, a35, a36, a4, a53, a54, a57, b20x0y0, b21x0y0, b22x0y0, b2x4y0, b3x0y0, b4x1y0, b5x1y0]
                      ·have y23 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
                       rcases y23 with b23x0y0|b23x1y0
                       ·linarith only [a0, a11, a16, a27, a30, a32, a36, a4, a53, a54, a57, b21x0y0, b22x1y0, b23x0y0, b2x4y0, b3x0y0, b4x1y0, b5x1y0]
                       ·linarith only [a0, a1, a11, a20, a22, a27, a29, a30, a35, a4, a53, a54, a56, a57, a8, b18x0y0, b20x0y0, b23x1y0, b2x4y0]
                     ·have y22 : ((r-e)/2) ≤ 12 ∨ 13 ≤ ((r-e)/2) := by clear * - cn;omega
                      rcases y22 with b22x0y0|b22x1y0
                      ·have y23 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
                       rcases y23 with b23x0y0|b23x1y0
                       ·linarith only [a0, a11, a12, a19, a20, a25, a30, a32, a35, a36, a4, a53, a54, a57, b23x0y0, b2x4y0, b3x0y0, b4x1y0, b5x1y0]
                       ·linarith only [a1, a13, a16, a18, a2, a30, a35, a36, a4, a56, a8, b22x0y0, b23x1y0]
                      ·have y23 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
                       rcases y23 with b23x0y0|b23x1y0
                       ·linarith only [a0, a11, a16, a26, a28, a30, a32, a36, a4, a53, a57, b21x1y0, b22x1y0, b23x0y0, b2x4y0, b3x0y0, b4x1y0, b5x1y0]
                       ·linarith only [a0, a1, a11, a20, a22, a25, a27, a30, a35, a4, a56, a57, a8, b18x0y0, b20x0y0, b21x1y0, b23x1y0, b2x4y0]
                    ·have y21 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
                     rcases y21 with b21x0y0|b21x1y0
                     ·linarith only [a1, a11, a12, a13, a16, a18, a29, a30, a35, a4, a56, a8, b18x0y0, b19x0y0, b20x1y0, b21x0y0]
                     ·linarith only [a1, a11, a12, a13, a18, a27, a29, a30, a35, a4, a53, a54, a56, a57, a8, b18x0y0, b20x1y0, b21x1y0, b2x4y0]
                   ·linarith only [a0, a1, a11, a12, a13, a16, a25, a27, a30, a35, a4, a53, a54, a56, a57, a8, b18x0y0, b19x1y0, b2x4y0]
                  ·have y19 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·linarith only [a0, a11, a12, a16, a20, a25, a30, a32, a35, a36, a4, a53, a54, a57, b16x0y0, b18x1y0, b19x0y0, b2x4y0, b3x0y0, b5x1y0]
                   ·have y20 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
                    rcases y20 with b20x0y0|b20x1y0
                    ·linarith only [a1, a13, a16, a18, a2, a30, a35, a36, a4, a56, a8, b19x1y0, b20x0y0]
                    ·have y21 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
                     rcases y21 with b21x0y0|b21x1y0
                     ·have y22 : w ≤ 53 ∨ 54 ≤ w := by clear * - cn;omega
                      rcases y22 with b22x0y0|b22x1y0
                      ·linarith only [a0, a11, a16, a20, a26, a30, a32, a35, a4, a53, a54, a56, a57, b17x0y0, b18x1y0, b20x1y0, b22x0y0, b2x4y0, b5x1y0]
                      ·have y23 : ((r-e)/2) ≤ 17 ∨ 18 ≤ ((r-e)/2) := by clear * - cn;omega
                       rcases y23 with b23x0y0|b23x1y0
                       ·linarith only [a16, a30, a32, a36, a4, a53, b21x0y0, b22x1y0, b23x0y0, b3x0y0]
                       ·linarith only [a0, a11, a16, a20, a22, a25, a27, a30, a32, a35, a4, a53, a54, a57, b14x0y0, b17x0y0, b23x1y0, b2x4y0, b3x0y0, b5x1y0]
                     ·have y22 : c ≤ 6 ∨ 7 ≤ c := by clear * - cn;omega
                      rcases y22 with b22x0y0|b22x1y0
                      ·linarith only [a11, a12, a16, a25, a27, a30, a32, a4, a53, a54, a57, b18x1y0, b20x1y0, b21x1y0, b22x0y0, b2x4y0, b3x0y0, b5x1y0]
                      ·linarith only [a1, a11, a20, a22, a27, a29, a30, a35, a4, a53, a54, a56, a57, a8, b14x0y0, b17x0y0, b21x1y0, b22x1y0, b2x4y0]
                 ·linarith only [a1, a11, a12, a13, a16, a18, a2, a29, a30, a35, a4, a56, a8, b14x0y0, b16x0y0, b17x1y0]
                ·linarith only [a0, a11, a12, a16, a20, a22, a25, a27, a30, a32, a35, a4, a53, a54, a57, b14x0y0, b15x0y0, b16x1y0, b2x4y0, b5x1y0]
               ·linarith only [a0, a1, a11, a12, a13, a18, a27, a29, a30, a35, a4, a53, a54, a56, a57, a8, b14x0y0, b15x1y0, b2x4y0]
              ·have y15 : ((r-e)/2) ≤ 22 ∨ 23 ≤ ((r-e)/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : c ≤ 10 ∨ 11 ≤ c := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·linarith only [a0, a11, a13, a26, a30, a32, a35, a36, a4, a53, a54, a57, b14x1y0, b16x0y0, b2x4y0, b3x0y0, b5x1y0]
                ·linarith only [a11, a16, a2, a20, a26, a30, a32, a35, a36, a4, a53, a54, a57, b13x0y0, b14x1y0, b15x0y0, b16x1y0, b2x4y0, b5x1y0]
               ·linarith only [a0, a11, a12, a16, a20, a22, a25, a27, a30, a32, a35, a4, a53, a54, a57, b12x0y0, b13x0y0, b15x1y0, b2x4y0, b5x1y0]
             ·linarith only [a0, a1, a11, a12, a13, a18, a27, a29, a30, a35, a4, a53, a54, a56, a57, a8, b12x0y0, b13x1y0, b2x4y0]
            ·have y13 : ((r-e)/2) ≤ 26 ∨ 27 ≤ ((r-e)/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·linarith only [a0, a11, a16, a20, a26, a30, a32, a35, a36, a4, a53, a54, a57, b11x0y0, b12x1y0, b13x0y0, b2x4y0, b3x0y0, b5x1y0]
             ·linarith only [a0, a11, a12, a16, a20, a22, a25, a27, a30, a32, a35, a4, a53, a54, a57, b10x0y0, b11x0y0, b13x1y0, b2x4y0, b5x1y0]
           ·linarith only [a0, a1, a11, a12, a13, a18, a27, a29, a30, a35, a4, a53, a54, a56, a57, a8, b10x0y0, b11x1y0, b2x4y0]
          ·linarith only [a0, a11, a20, a22, a25, a26, a30, a32, a35, a36, a4, a53, a54, a57, b10x1y0, b2x4y0, b3x0y0, b5x1y0, b9x0y0]
         ·linarith only [a0, a1, a11, a12, a13, a18, a27, a29, a30, a35, a4, a53, a54, a56, a57, a8, b2x4y0, b8x0y0, b9x1y0]
        ·linarith only [a0, a11, a12, a13, a20, a25, a27, a30, a32, a35, a36, a4, a53, a54, a57, b2x4y0, b5x1y0, b7x0y0, b8x1y0]
       ·linarith only [a0, a1, a10, a11, a12, a13, a18, a27, a30, a35, a4, a53, a54, a56, a57, a8, b2x4y0, b6x0y0, b7x1y0]
      ·linarith only [a0, a11, a12, a13, a20, a23, a25, a27, a30, a32, a35, a36, a4, a53, a54, a57, b2x4y0, b5x1y0, b6x1y0]
   ·linarith only [a0, a12, a13, a2, a25, a27, a30, a35, a36, a4, a5, a54, a56, a57, a8, b2x4y0, b3x1y0]

private theorem costCaseB (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:FlatCuts72 i r e w g a z u D χ)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r)
 (wi:w≤r+i) (wc:w≤2*r+i) (away:2*g+3*c≤r+i ∨ a+2*g≤w+r) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0 : 0 ≤ i := ii
 have a1 : 0 ≤ v := vn
 have a2 : i+v ≤ 1 := iv
 have a3 : 0 ≤ e := en
 have a4 : e ≤ 1 := eu
 have a5 : 0 ≤ r := rn
 have a6 : -i ≤ k := ki
 have a7 : 0 ≤ a := an
 have a8 : 0 ≤ z := zn
 have a9 : 0 ≤ c := by clear * - cn;omega
 have a10 : 3*c ≤ r := cr
 have a11 : u = z+k-r+w := ord
 have a12 : 4*v-3*i+3*c ≤ 2*k-w := by clear * - cw bn;omega
 have a13 : 4*c ≤ a := by clear * - ca;omega
 have a14 : 2*c ≤ k+i := by clear * - ck;omega
 have a15 : c = 0 ∨ v = 0 := cv
 have a16 : r-e = 2*((r-e)/2) := by clear * - er;omega
 have a18 : 2*(c/2) ≤ c := by clear * - cn;omega
 have a19 : c ≤ 2*(c/2)+1 := by clear * - cn;omega
 have a20 : 5*c-2*(c/2) ≤ a := by clear * - ca;omega
 have a22 : 4*v-3*i+4*c-2*(c/2) ≤ 2*k-w := by clear * - cw bn;omega
 have a25 : -1 ≤ D := by clear * - lo;omega
 have a26 : -e-e-u+8*((e+u)/8) ≤ D := by clear * - tw lo en eu;omega
 have a27 : e+e+u-8*((e+u)/8)-2 ≤ D := by clear * - tw lo en eu;omega
 have a29 : e+u ≤ 8*((e+u)/8)+1 := by clear * - tw;omega
 have a30 : 32*((g-z)/32) = g-z := by clear * - gd zd;omega
 have a31 : 32 ≤ g := by clear * - gd ge;omega
 have a32 : z = 0 := zz
 have a33 : i ≤ e := ni
 have a34 : v ≤ e := by clear * - ve vn iv ii en;omega
 have a35 : g ≤ r := gr
 have a36 : 2*g ≤ w+r ∨ 2*g-i ≤ r := far
 have a39 : 2*g+3*c ≤ r+i ∨ a+2*g ≤ w+r := away
 have a41 : 2*xx ≤ r+i := xu
 have a43 : y0 ≤ 1 := yu
 have a44 : χ = 2*(χ/2) := by clear * - xe;omega
 have a45 : -xx-1 ≤ χ := xl
 have a47 : 2*(xx/2) ≤ xx := by clear * - xn;omega
 have a48 : xx ≤ 2*(xx/2)+1 := by clear * - xn;omega
 have a49 : xx ≤ 0 ∨ g ≤ xx ∨ xx = 2*(xx/2) ∨ χ = -xx-1 := by clear * - odd; by_contra! h; exact h.2.2.2 (odd (by omega) (by omega) (by omega))
 have a52 : D+u ≤ χ+g ∨ z+a+g-w-r-e-5 ≤ 5*χ := by clear * - tie xl yu;omega
 have a53 : D+u ≤ χ+g ∨ w+1 ≤ 2*g+a-r ∨ 2*g+a-r+1 ≤ w ∨ 64 ≤ g ∨ -2*e ≤ χ := by
  by_contra! h
  have sg:g=32:=by clear * - ge gd h;omega
  have x7:xx=7:=by clear * - h sg tie en eu yn yu xl xe zz;omega
  have use:=odd (by clear * - x7;omega) (by clear * - x7 sg;omega) (by clear * - x7;omega)
  clear * - h sg tie en eu yn yu zz x7 use
  omega
 have a54 : D+u = (z+a+2*g-w-r+4*xx-e-y0) ∧ D+u ≤ χ+g ∨ χ+g = D+u ∧ D+u ≤ (z+a+2*g-w-r+4*xx-e-y0) ∨ χ+g = (z+a+2*g-w-r+4*xx-e-y0) ∧ (z+a+2*g-w-r+4*xx-e-y0) ≤ D+u := tie
 have a55 : 2*(((g-z)/32)/2) ≤ ((g-z)/32) := by clear * - gd;omega
 have a56 : ((g-z)/32) ≤ 2*(((g-z)/32)/2)+1 := by clear * - gd;omega
 have a57 : 4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8)) ≤ d := by clear * - pay zz;omega
 have a59 : 1 ≤ ((g-z)/32) := by clear * - gd ge zz;omega
 have a60 : 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c ≤ -1 := by clear * - bad;omega
 have a61 : w ≤ r+i := wi
 rcases a36 with b1x0y0|b1x1y0
 ·rcases a54 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·rcases a15 with b3x0y0|b3x1y0
   ·linarith only [a0, a11, a12, a2, a25, a27, a31, a35, a4, a43, a45, a56, a57, a59, a60, a61, a7, b2x0y0, b3x0y0]
   ·rcases a39 with b4x0y0|b4x1y0
    ·linarith only [a0, a11, a12, a13, a25, a27, a31, a35, a4, a43, a45, a56, a57, a59, a60, a61, b2x0y0, b3x1y0, b4x0y0]
    ·linarith only [a0, a11, a12, a13, a25, a27, a3, a31, a43, a45, a56, a57, a59, a60, a61, a8, b2x0y0, b2x0y1, b3x1y0, b4x1y0]
  ·have y3 : ((e+u)/8) ≤ 2 ∨ 3 ≤ ((e+u)/8) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·have y4 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
    rcases y4 with b4x0y0|b4x1y0
    ·have y5 : ((r-e)/2) ≤ 18 ∨ 19 ≤ ((r-e)/2) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·have y7 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
       rcases y7 with b7x0y0|b7x1y0
       ·linarith only [a0, a11, a19, a22, a29, a31, a32, a34, a35, a41, a45, a56, a57, a59, a60, b1x0y0, b2x1y0, b6x0y0, b7x0y0]
       ·rcases a39 with b8x0y0|b8x1y0
        ·linarith only [a1, a16, a2, a31, a4, a9, b5x0y0, b8x0y0]
        ·have y9 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : d ≤ -3 ∨ -2 ≤ d := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·have y12 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·have y13 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·have y14 : (xx/2) ≤ 7 ∨ 8 ≤ (xx/2) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·have y16 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·linarith only [a16, a30, a35, a4, a59, a8, b16x0y0]
                ·linarith only [a0, a11, a16, a22, a29, a30, a32, a45, a48, a56, a57, a60, a61, b12x0y0, b14x0y0, b15x0y0, b16x1y0, b2x1y0, b6x0y0, b7x1y0, b9x0y0]
               ·linarith only [a1, a11, a16, a20, a22, a29, a30, a4, a59, a8, b10x0y0, b13x0y0, b15x1y0, b3x0y0, b6x0y0, b8x1y0]
              ·rcases a49 with b15x0y0|b15x1y0|b15x2y0|b15x3y0
               ·linarith only [a47, b14x1y0, b15x0y0]
               ·linarith only [a16, a30, a4, a41, a59, a8, b10x0y0, b13x0y0, b15x1y0]
               ·have y16 : (xx/2) ≤ 8 ∨ 9 ≤ (xx/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·have y17 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
                 rcases y17 with b17x0y0|b17x1y0
                 ·have y18 : d ≤ -139 ∨ -138 ≤ d := by clear * - cn;omega
                  rcases y18 with b18x0y0|b18x1y0
                  ·have y19 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·linarith only [a1, a11, a16, a22, a29, a30, a4, a59, a7, a8, a9, b13x0y0, b19x0y0, b3x0y0, b6x0y0, b8x1y0]
                   ·have y20 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                    rcases y20 with b20x0y0|b20x1y0
                    ·linarith only [a0, a11, a16, a26, a30, a32, a56, a57, a60, a61, b12x0y0, b17x0y0, b19x1y0, b20x0y0, b2x1y0, b7x1y0, b9x0y0]
                    ·linarith only [a0, a11, a12, a16, a27, a30, a32, a56, a57, a60, b12x0y0, b17x0y0, b18x0y0, b19x1y0, b20x1y0, b2x1y0, b7x1y0, b9x0y0]
                  ·have y19 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                   rcases y19 with b19x0y0|b19x1y0
                   ·linarith only [a44, a45, b15x2y0, b16x0y0, b19x0y0]
                   ·have y20 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                    rcases y20 with b20x0y0|b20x1y0
                    ·linarith only [a0, a11, a26, a30, a32, a35, a44, a56, a57, a60, a61, b12x0y0, b17x0y0, b19x1y0, b20x0y0, b2x1y0, b7x1y0]
                    ·have y21 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                     rcases y21 with b21x0y0|b21x1y0
                     ·linarith only [a16, a30, a35, a4, a59, a8, b21x0y0]
                     ·linarith only [a0, a11, a12, a16, a29, a32, a35, a44, a60, b12x0y0, b17x0y0, b18x1y0, b19x1y0, b20x1y0, b21x1y0, b2x1y0, b3x0y0]
                 ·linarith only [a1, a11, a16, a20, a22, a29, a30, a4, a59, a8, b10x0y0, b13x0y0, b17x1y0, b3x0y0, b6x0y0, b8x1y0]
                ·linarith only [a16, a4, a41, a47, b10x0y0, b13x0y0, b16x1y0]
               ·have y16 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                rcases y16 with b16x0y0|b16x1y0
                ·linarith only [a16, a4, a41, a44, a45, b10x0y0, b13x0y0, b16x0y0]
                ·linarith only [a44, a47, b14x1y0, b15x3y0, b16x1y0]
             ·have y14 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·linarith only [a27, a30, a32, a44, a56, a57, b11x0y0, b14x0y0, b2x1y0, b7x1y0, b9x0y0]
              ·linarith only [a11, a20, a22, a27, a30, a33, a35, a44, a56, a57, a59, a60, a8, b12x0y0, b13x1y0, b14x1y0, b2x1y0, b3x0y0, b6x0y0, b8x1y0]
            ·have y13 : (χ/2) ≤ -8 ∨ -7 ≤ (χ/2) := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·have y14 : w ≤ 31 ∨ 32 ≤ w := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·linarith only [a11, a12, a16, a2, a27, a30, a4, a44, a59, a7, a8, a9, b10x0y0, b12x1y0, b15x0y0, b2x1y0, b3x0y0, b8x1y0]
               ·linarith only [a0, a11, a13, a2, a30, a4, a44, a56, a57, a59, a60, a7, a8, b14x0y0, b15x1y0, b2x1y0, b7x1y0, b8x1y0]
              ·linarith only [a11, a16, a2, a22, a27, a4, a44, a7, a8, a9, b10x0y0, b12x1y0, b13x0y0, b14x1y0, b2x1y0, b3x0y0, b6x0y0, b8x1y0]
             ·linarith only [a11, a16, a2, a22, a29, a30, a4, a44, a56, a57, a59, a60, a7, a8, b10x0y0, b12x1y0, b13x1y0, b2x1y0, b3x0y0, b6x0y0, b8x1y0]
           ·have y12 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·linarith only [a1, a11, a16, a2, a22, a27, a30, a4, a59, a60, a7, a8, a9, b11x1y0, b12x0y0, b2x1y0, b3x0y0, b6x0y0, b8x1y0]
            ·have y13 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·have y14 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·have y15 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·linarith only [a11, a16, a2, a22, a27, a30, a32, a41, a44, a45, a56, a57, a60, b10x0y0, b13x0y0, b14x0y0, b15x0y0, b2x1y0, b3x0y0, b6x0y0, b9x0y0]
               ·linarith only [a1, a11, a16, a2, a20, a22, a25, a26, a4, a44, a8, b10x0y0, b14x0y0, b15x1y0, b2x1y0, b6x0y0, b7x1y0, b8x1y0]
              ·have y15 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
               rcases y15 with b15x0y0|b15x1y0
               ·linarith only [a0, a11, a12, a16, a20, a26, a32, a60, a61, a7, b10x0y0, b11x1y0, b13x0y0, b15x0y0, b2x1y0, b6x0y0, b7x1y0, b8x1y0]
               ·linarith only [a0, a11, a16, a19, a20, a22, a27, a44, a60, a8, b11x1y0, b12x1y0, b13x0y0, b14x1y0, b15x1y0, b2x1y0, b3x0y0, b6x0y0, b8x1y0]
             ·have y14 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
              rcases y14 with b14x0y0|b14x1y0
              ·linarith only [a11, a12, a16, a2, a27, a30, a4, a44, a59, a7, a8, a9, b10x0y0, b13x1y0, b14x0y0, b2x1y0, b3x0y0, b8x1y0]
              ·linarith only [a0, a11, a16, a20, a22, a27, a30, a34, a44, a59, a60, a8, b11x1y0, b12x1y0, b13x1y0, b14x1y0, b2x1y0, b3x0y0, b6x0y0, b8x1y0]
          ·have y11 : (xx/2) ≤ 8 ∨ 9 ≤ (xx/2) := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·rcases a15 with b12x0y0|b12x1y0
            ·linarith only [a0, a11, a16, a2, a22, a25, a3, a30, a32, a45, a48, a56, a57, a60, b10x1y0, b11x0y0, b12x0y0, b2x1y0, b6x0y0, b7x1y0, b9x0y0]
            ·have y13 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
             rcases y13 with b13x0y0|b13x1y0
             ·linarith only [a0, a11, a16, a22, a25, a26, a30, a32, a4, a56, a57, a60, b10x1y0, b12x1y0, b13x0y0, b2x1y0, b6x0y0, b7x1y0, b9x0y0]
             ·linarith only [a0, a1, a11, a20, a22, a25, a27, a30, a4, a56, a57, a59, a60, a8, b13x1y0, b2x1y0, b6x0y0, b7x1y0, b8x1y0]
           ·linarith only [a0, a11, a2, a20, a22, a25, a26, a30, a32, a4, a41, a47, a56, a57, a60, b11x1y0, b2x1y0, b6x0y0, b7x1y0, b8x1y0, b9x0y0]
         ·linarith only [a16, a30, a35, a4, a55, a8, b5x0y0, b9x1y0]
      ·rcases a39 with b7x0y0|b7x1y0
       ·linarith only [a1, a16, a18, a2, a30, a4, a59, a8, b5x0y0, b6x1y0, b7x0y0]
       ·linarith only [a1, a11, a12, a13, a16, a18, a2, a27, a30, a4, a56, a57, a59, a60, a8, b2x1y0, b3x0y0, b5x0y0, b6x1y0, b7x1y0]
     ·have y6 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
      rcases y6 with b6x0y0|b6x1y0
      ·rcases a39 with b7x0y0|b7x1y0
       ·linarith only [a0, a11, a12, a14, a2, a25, a29, a30, a4, a41, a45, a56, a57, a59, a60, a8, b2x1y0, b7x0y0]
       ·have y8 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·linarith only [a0, a11, a19, a2, a20, a22, a29, a3, a30, a41, a45, a56, a57, a59, a60, a8, b2x1y0, b4x0y0, b7x1y0, b8x0y0]
        ·rcases a15 with b9x0y0|b9x1y0
         ·linarith only [a0, a11, a12, a16, a2, a25, a26, a30, a32, a4, a56, a57, a60, b2x1y0, b5x1y0, b6x0y0, b8x1y0, b9x0y0]
         ·have y10 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·linarith only [a0, a11, a16, a22, a25, a26, a30, a32, a4, a56, a57, a60, b10x0y0, b2x1y0, b4x0y0, b5x1y0, b6x0y0, b8x1y0, b9x1y0]
          ·linarith only [a0, a1, a11, a20, a22, a25, a27, a30, a4, a56, a57, a59, a60, a8, b10x1y0, b2x1y0, b4x0y0, b7x1y0, b8x1y0]
      ·linarith only [a0, a11, a16, a19, a2, a22, a29, a3, a32, a35, a41, a45, a57, a60, b2x1y0, b3x0y0, b4x0y0, b5x1y0, b6x1y0]
    ·have y5 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
     rcases y5 with b5x0y0|b5x1y0
     ·rcases a15 with b6x0y0|b6x1y0
      ·linarith only [a18, b4x1y0, b6x0y0]
      ·rcases a39 with b7x0y0|b7x1y0
       ·linarith only [a0, a11, a12, a14, a25, a27, a3, a30, a41, a45, a56, a57, a59, a60, a8, b2x1y0, b6x1y0, b7x0y0]
       ·have y8 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
        rcases y8 with b8x0y0|b8x1y0
        ·linarith only [a0, a1, a11, a12, a13, a25, a27, a3, a30, a41, a45, a56, a57, a59, a60, a8, b2x1y0, b7x1y0, b8x0y0]
        ·have y9 : ((r-e)/2) ≤ 23 ∨ 24 ≤ ((r-e)/2) := by clear * - cn;omega
         rcases y9 with b9x0y0|b9x1y0
         ·have y10 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·linarith only [a1, a11, a12, a13, a16, a18, a27, a30, a33, a56, a57, a59, a60, a8, b10x0y0, b11x0y0, b2x1y0, b4x1y0, b7x1y0, b9x0y0]
           ·have y12 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
            rcases y12 with b12x0y0|b12x1y0
            ·linarith only [a1, a11, a12, a13, a16, a18, a29, a30, a4, a59, a8, b10x0y0, b12x0y0, b4x1y0, b7x1y0, b9x0y0]
            ·linarith only [a1, a11, a12, a13, a16, a27, a30, a41, a45, a56, a57, a59, a60, a8, b10x0y0, b11x1y0, b12x1y0, b2x1y0, b7x1y0, b9x0y0]
          ·linarith only [a0, a1, a10, a11, a12, a13, a18, a25, a27, a30, a4, a56, a57, a60, a8, b10x1y0, b2x1y0, b4x1y0, b7x1y0]
         ·have y10 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
          rcases y10 with b10x0y0|b10x1y0
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           rcases y11 with b11x0y0|b11x1y0
           ·linarith only [a0, a11, a16, a20, a22, a25, a26, a30, a32, a56, a57, a60, b10x0y0, b11x0y0, b2x1y0, b5x0y0, b6x1y0, b7x1y0, b8x1y0, b9x1y0]
           ·linarith only [a0, a11, a16, a20, a22, a25, a27, a30, a32, a41, a45, a56, a57, a60, b10x0y0, b11x1y0, b2x1y0, b5x0y0, b6x1y0, b7x1y0, b9x1y0]
          ·linarith only [a0, a1, a11, a12, a13, a18, a25, a27, a30, a4, a56, a57, a59, a60, a8, b10x1y0, b2x1y0, b7x1y0, b8x1y0]
     ·rcases a15 with b6x0y0|b6x1y0
      ·linarith only [a18, b4x1y0, b6x0y0]
      ·rcases a39 with b7x0y0|b7x1y0
       ·linarith only [a0, a11, a12, a14, a25, a29, a30, a4, a41, a45, a55, a57, a60, a8, b2x1y0, b5x1y0, b6x1y0, b7x0y0]
       ·linarith only [a0, a1, a10, a11, a12, a13, a18, a25, a27, a3, a41, a45, a57, a60, a8, b2x1y0, b4x1y0, b5x1y0, b7x1y0]
   ·rcases a39 with b4x0y0|b4x1y0
    ·linarith only [a0, a11, a12, a2, a25, a26, a30, a4, a56, a57, a59, a60, a8, a9, b2x1y0, b3x1y0, b4x0y0]
    ·linarith only [a0, a1, a11, a12, a13, a25, a27, a30, a35, a4, a56, a57, a60, a7, a8, b2x1y0, b3x1y0, b4x1y0]
  ·rcases a15 with b3x0y0|b3x1y0
   ·linarith only [a0, a12, a2, a25, a27, a3, a30, a35, a43, a45, a56, a57, a59, a6, a60, a7, a8, b2x2y0, b3x0y0]
   ·rcases a39 with b4x0y0|b4x1y0
    ·linarith only [a0, a12, a13, a25, a27, a3, a30, a43, a45, a5, a56, a57, a59, a6, a60, a8, b2x2y0, b3x1y0, b4x0y0]
    ·linarith only [a0, a10, a12, a13, a25, a27, a3, a30, a43, a45, a56, a57, a59, a60, a61, a8, b2x2y0, b3x1y0, b4x1y0]
 ·rcases a53 with b2x0y0|b2x1y0|b2x2y0|b2x3y0|b2x4y0
  ·rcases a39 with b3x0y0|b3x1y0
   ·linarith only [a0, a11, a12, a14, a2, a25, a27, a30, a34, a41, a45, a56, a57, a59, a60, a8, b2x0y0, b3x0y0]
   ·linarith only [a0, a1, a11, a12, a13, a25, a27, a30, a34, a41, a45, a56, a57, a59, a60, a8, b1x1y0, b2x0y0, b3x1y0]
  ·rcases a15 with b3x0y0|b3x1y0
   ·linarith only [a0, a12, a2, a25, a27, a3, a30, a41, a45, a56, a57, a59, a6, a60, a8, b1x1y0, b3x0y0]
   ·rcases a39 with b4x0y0|b4x1y0
    ·rcases a52 with b5x0y0|b5x1y0
     ·linarith only [a0, a11, a12, a14, a25, a27, a3, a30, a41, a45, a56, a57, a59, a60, a8, b3x1y0, b4x0y0, b5x0y0]
     ·linarith only [a0, a12, a14, a25, a27, a3, a30, a41, a45, a56, a57, a59, a60, a8, b2x1y0, b3x1y0, b4x0y0, b5x1y0]
    ·linarith only [b2x1y0, b4x1y0]
  ·rcases a52 with b3x0y0|b3x1y0
   ·linarith only [a0, a1, a11, a12, a13, a25, a27, a3, a30, a41, a45, a56, a57, a59, a60, a8, b1x1y0, b2x2y0, b3x0y0]
   ·linarith only [a0, a10, a12, a13, a2, a25, a27, a30, a34, a56, a57, a59, a60, a61, a8, b2x2y0, b3x1y0]
  ·have y3 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   rcases y3 with b3x0y0|b3x1y0
   ·linarith only [a30, a32, a56, b2x3y0, b3x0y0]
   ·rcases a52 with b4x0y0|b4x1y0
    ·rcases a39 with b5x0y0|b5x1y0
     ·linarith only [a0, a11, a12, a14, a2, a25, a27, a34, a41, a45, a57, a60, a8, b2x3y0, b3x1y0, b4x0y0, b5x0y0]
     ·linarith only [a0, a1, a11, a12, a13, a25, a27, a34, a41, a45, a5, a57, a60, a7, a8, b3x1y0, b4x0y0, b5x1y0]
    ·rcases a39 with b5x0y0|b5x1y0
     ·linarith only [a0, a12, a13, a2, a25, a27, a33, a57, a6, a60, a8, b1x1y0, b2x3y0, b3x1y0, b4x1y0, b5x0y0]
     ·linarith only [a0, a10, a12, a13, a2, a25, a27, a34, a57, a60, a61, a8, b2x3y0, b3x1y0, b4x1y0, b5x1y0]
  ·rcases a39 with b3x0y0|b3x1y0
   ·linarith only [a0, a12, a14, a2, a25, a27, a30, a4, a56, a57, a59, a6, a60, a8, b2x4y0, b3x0y0]
   ·linarith only [a0, a10, a12, a13, a2, a25, a27, a30, a4, a56, a57, a59, a60, a61, a8, b2x4y0, b3x1y0]

theorem flatCost72 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)≤d)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e≤d)
 (cuts:FlatCuts72 i r e w g a z u D χ) :
 1946*c ≤ 522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 · exact costCaseA ft tw nd no ca cn ck cw cr cv mid strong pay near cuts g0 wi zero z3 zl
 have gp:0<g:=by omega
 have help:=costCaseT ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 · by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
   · by_cases wi:w≤r+i
     · exact costCaseB ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w≤4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact costCaseL ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve wm wp
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np
 · exact help kn lg vr un np
 · exact costCaseL ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve wm wp

end ProximityPrize.SubmissionBinaryLower.T60
