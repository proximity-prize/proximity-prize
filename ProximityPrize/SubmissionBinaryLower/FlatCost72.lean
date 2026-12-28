import ProximityPrize.SubmissionBinaryLower.FlatRatio72
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.FlatCuts72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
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
 (cuts:ush i r e w g a z u D χ)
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
 obtain b1x0y0|b1x1y0:=y1
 ·rcases a50 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·exfalso;linarith only[a0,a10,a11,a13,a14,a2,a25,a29,a3,a31,a41,a43,a5,a54,a55,a8,b1x0y0,b2x0y0]
  ·obtain b3x0y0|b3x1y0:=a15
   ·exfalso;linarith only[a0,a11,a14,a2,a29,a3,a31,a39,a43,a5,a54,a55,a8,b1x0y0,b2x1y0,b3x0y0]
   ·exfalso;linarith only[a0,a10,a11,a14,a25,a29,a31,a39,a4,a43,a54,a55,a8,b1x0y0,b2x1y0,b3x1y0]
  ·exfalso;linarith only[a0,a10,a11,a12,a13,a2,a25,a29,a31,a37,a4,a41,a43,a54,a55,a8,b1x0y0,b2x2y1]
 ·rcases a34 with b2x0y0|⟨b2x1y0,b2x1y1⟩
  ·obtain b3x0y0|b3x1y0:=a48
   ·have y4 : (((g-z)/32)/2) ≤ -1 ∨ 0 ≤ (((g-z)/32)/2) := by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·have y5 : ((e+u)/8) ≤ 3 ∨ 4 ≤ ((e+u)/8) := by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·exfalso;linarith only[a0,a10,a11,a12,a14,a27,a3,a30,a31,a5,a52,a54,a55,b2x0y0,b3x0y0,b4x0y0,b5x0y0]
     ·have y6 : (((g-z)/32)/2) ≤ -2 ∨ -1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·exfalso;linarith only[a0,a10,a12,a14,a25,a27,a3,a31,a52,a53,a55,a6,b2x0y0,b3x0y0,b6x0y0]
      ·rcases a50 with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·exfalso;linarith only[a0,a10,a11,a12,a17,a25,a30,a31,a4,a53,a55,a8,b2x0y0,b3x0y0,b5x1y0,b6x1y0,b7x0y1]
       ·exfalso;linarith only[a0,a10,a11,a12,a17,a25,a30,a31,a4,a53,a55,a8,b2x0y0,b3x0y0,b5x1y0,b6x1y0,b7x1y0]
       ·exfalso;linarith only[a0,a12,a13,a20,a23,a25,a27,a30,a31,a32,a38,a4,a41,a52,a53,a55,b2x0y0,b3x0y0,b4x0y0,b7x2y0]
    ·have y5 : d ≤ -1 ∨ 0 ≤ d := by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·obtain b7x0y0|b7x1y0:=a36
       ·have y8 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a16,a24,a30,a31,a32,a51,a53,a55,b1x1y0,b2x0y0,b3x0y0,b4x1y0,b6x0y0,b7x0y0,b8x0y0,b9x0y0]
         ·exfalso;linarith only[a0,a11,a16,a22,a24,a25,a27,a30,a31,a53,a55,a8,b1x1y0,b2x0y0,b3x0y0,b4x1y0,b6x0y0,b8x0y0,b9x1y0]
        ·have y9 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a17,a21,a22,a23,a25,a27,a30,a31,a53,a55,a8,b2x0y0,b3x0y0,b4x1y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a10,a11,a17,a22,a23,a25,a27,a30,a31,a53,a55,a8,b2x0y0,b3x0y0,b4x1y0,b8x1y0,b9x1y0]
       ·exfalso;linarith only[a0,a10,a11,a17,a21,a22,a23,a30,a31,a51,a53,a55,b1x1y0,b2x0y0,b3x0y0,b4x1y0,b5x0y0,b7x1y0]
      ·exfalso;linarith only[a0,a10,a11,a12,a23,a25,a27,a3,a30,a31,a53,a55,a8,b1x1y0,b2x0y0,b3x0y0,b4x1y0,b6x1y0]
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·obtain b7x0y0|b7x1y0:=a36
       ·have y8 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a0,a10,a22,a24,a31,a32,a55,b2x0y0,b3x0y0,b5x1y0,b6x0y0,b7x0y0,b8x0y0]
        ·have y9 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a17,a21,a22,a23,a25,a27,a31,a55,a8,b2x0y0,b3x0y0,b5x1y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a10,a11,a12,a19,a26,a30,a31,a32,a4,a51,a55,b2x0y0,b3x0y0,b4x1y0,b5x1y0,b6x0y0,b9x1y0]
       ·exfalso;linarith only[a0,a14,a21,a23,a3,a31,a37,a55,b2x0y0,b3x0y0,b5x1y0,b6x0y0,b7x1y0]
      ·exfalso;linarith only[a0,a12,a14,a21,a23,a25,a3,a31,a55,b2x0y0,b3x0y0,b5x1y0,b6x1y0]
   ·rcases a50 with ⟨b4x0y0,b4x0y1⟩|⟨b4x1y0,b4x1y1⟩|⟨b4x2y0,b4x2y1⟩
    ·obtain b5x0y0|b5x1y0:=a49
     ·have y6 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a0,a11,a21,a22,a24,a25,a27,a31,a54,a55,a8,b2x0y0,b3x1y0,b5x0y0,b6x0y0,b7x0y0]
       ·exfalso;linarith only[a0,a10,a12,a14,a18,a25,a27,a3,a31,a54,a55,b2x0y0,b5x0y0,b7x1y0]
      ·exfalso;linarith only[a0,a10,a11,a12,a14,a25,a31,a4,a5,a54,a55,a8,b2x0y0,b4x0y1,b6x1y0]
     ·exfalso;linarith only[a0,a11,a12,a20,a23,a25,a27,a3,a31,a39,a41,a54,a55,a7,a8,b2x0y0,b4x0y0,b4x0y1,b5x1y0]
    ·have y5 : (((g-z)/32)/2) ≤ -1 ∨ 0 ≤ (((g-z)/32)/2) := by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·exfalso;linarith only[a0,a10,a11,a14,a25,a27,a30,a31,a4,a5,a52,a54,a55,b1x1y0,b2x0y0,b4x1y0,b5x0y0]
     ·have y6 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a16,a4,b3x1y0,b6x0y0,b8x0y0]
        ·obtain b9x0y0|b9x1y0:=a36
         ·exfalso;linarith only[a0,a11,a16,a22,a24,a25,a27,a3,a30,a31,a53,a55,a8,b2x0y0,b4x1y0,b5x1y0,b7x0y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a11,a16,a21,a22,a26,a30,a31,a4,a51,a53,a55,b1x1y0,b2x0y0,b4x1y0,b5x1y0,b7x0y0,b8x1y0,b9x1y0]
       ·exfalso;linarith only[a0,a10,a11,a12,a14,a23,a25,a30,a31,a4,a53,a55,a8,b1x1y0,b2x0y0,b4x1y0,b5x1y0,b7x1y0]
      ·exfalso;linarith only[a11,a17,a21,a22,a23,a25,a26,a30,a31,a4,a53,a55,a8,b1x1y0,b2x0y0,b4x1y0,b5x1y0,b6x1y0]
    ·have y5 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·obtain b6x0y0|b6x1y0:=a49
      ·have y7 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a0,a11,a21,a22,a24,a25,a27,a31,a54,a55,a8,b2x0y0,b3x1y0,b5x0y0,b6x0y0,b7x0y0]
       ·exfalso;linarith only[a0,a10,a12,a14,a18,a25,a27,a3,a31,a54,a55,b2x0y0,b6x0y0,b7x1y0]
      ·exfalso;linarith only[a0,a1,a11,a12,a13,a27,a3,a31,a41,a5,a54,a55,a6,a7,a8,b4x2y0,b5x0y0,b6x1y0]
     ·exfalso;linarith only[a0,a11,a20,a22,a23,a25,a27,a3,a31,a32,a38,a41,a43,a5,a54,a55,b2x0y0,b4x2y0,b5x1y0]
  ·have y3 : (((g-z)/32)/2) ≤ -1 ∨ 0 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·have y4 : ((e+u)/8) ≤ 3 ∨ 4 ≤ ((e+u)/8) := by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·obtain b5x0y0|b5x1y0:=a15
     ·exfalso;linarith only[a0,a11,a14,a2,a27,a29,a3,a30,a31,a37,a39,a43,a52,a54,a55,b3x0y0,b4x0y0,b5x0y0]
     ·rcases a50 with ⟨b6x0y0,b6x0y1⟩|⟨b6x1y0,b6x1y1⟩|⟨b6x2y0,b6x2y1⟩
      ·exfalso;linarith only[a0,a10,a11,a13,a14,a27,a29,a3,a30,a31,a39,a41,a43,a52,a54,a55,b3x0y0,b4x0y0,b5x1y0,b6x0y0]
      ·exfalso;linarith only[a0,a10,a11,a14,a25,a27,a3,a30,a31,a39,a43,a52,a54,a55,b3x0y0,b4x0y0,b5x1y0,b6x1y0]
      ·exfalso;linarith only[a0,a10,a11,a13,a14,a27,a3,a30,a31,a39,a41,a43,a52,a54,a55,b2x1y1,b3x0y0,b4x0y0,b5x1y0,b6x2y1]
    ·have y5 : (((g-z)/32)/2) ≤ -2 ∨ -1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·exfalso;linarith only[a0,a10,a12,a14,a2,a25,a27,a3,a31,a39,a43,a52,a53,a55,b2x1y1,b5x0y0]
     ·obtain b6x0y0|b6x1y0:=a15
      ·rcases a50 with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·exfalso;linarith only[a0,a11,a2,a25,a27,a30,a31,a4,a52,a53,a55,a6,b2x1y0,b3x0y0,b4x1y0,b6x0y0,b7x0y1]
       ·exfalso;linarith only[a0,a11,a2,a25,a27,a30,a31,a4,a52,a53,a55,a6,b2x1y0,b3x0y0,b4x1y0,b6x0y0,b7x1y0]
       ·exfalso;linarith only[a0,a12,a13,a2,a25,a27,a30,a31,a38,a4,a41,a52,a53,a55,b2x1y0,b2x1y1,b3x0y0,b6x0y0,b7x2y0]
      ·rcases a50 with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·exfalso;linarith only[a0,a11,a21,a23,a25,a3,a30,a31,a52,a53,a55,a6,b2x1y0,b2x1y1,b3x0y0,b4x1y0,b6x1y0,b7x0y1]
       ·exfalso;linarith only[a0,a11,a21,a23,a25,a3,a30,a31,a52,a53,a55,a6,b2x1y0,b2x1y1,b3x0y0,b4x1y0,b6x1y0,b7x1y0]
       ·exfalso;linarith only[a0,a10,a11,a13,a14,a25,a27,a30,a31,a4,a41,a43,a53,a55,b2x1y0,b2x1y1,b4x1y0,b5x1y0,b6x1y0,b7x2y0]
   ·have y4 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·obtain b5x0y0|b5x1y0:=a15
     ·rcases a50 with ⟨b6x0y0,b6x0y1⟩|⟨b6x1y0,b6x1y1⟩|⟨b6x2y0,b6x2y1⟩
      ·obtain b7x0y0|b7x1y0:=a49
       ·exfalso;linarith only[a0,a11,a12,a2,a25,a27,a30,a31,a4,a53,a55,a8,b1x1y0,b2x1y0,b3x1y0,b5x0y0,b7x0y0]
       ·exfalso;linarith only[a0,a1,a11,a12,a27,a30,a31,a41,a53,a55,a7,a8,b2x1y0,b2x1y1,b3x1y0,b4x0y0,b5x0y0,b6x0y0,b6x0y1,b7x1y0]
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a16,a4,b2x1y0,b7x0y0]
       ·exfalso;linarith only[a0,a11,a12,a16,a2,a25,a26,a30,a31,a4,a53,a55,a8,b1x1y0,b3x1y0,b5x0y0,b6x1y0,b7x1y0]
      ·obtain b7x0y0|b7x1y0:=a49
       ·exfalso;linarith only[a0,a11,a12,a2,a25,a27,a30,a31,a4,a53,a55,a8,b1x1y0,b2x1y0,b3x1y0,b5x0y0,b7x0y0]
       ·exfalso;linarith only[a0,a1,a11,a12,a25,a27,a3,a30,a31,a41,a53,a55,a7,a8,b2x1y0,b3x1y0,b4x0y0,b5x0y0,b6x2y0,b7x1y0]
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a16,a4,b2x1y0,b7x0y0]
       ·obtain b8x0y0|b8x1y0:=a36
        ·exfalso;linarith only[a0,a11,a16,a21,a24,a27,a30,a31,a39,a43,a53,a55,a8,b1x1y0,b2x1y1,b3x1y0,b5x1y0,b6x0y0,b7x1y0,b8x0y0]
        ·exfalso;linarith only[a0,a11,a16,a21,a24,a27,a30,a31,a39,a43,a53,a55,a8,b1x1y0,b2x1y1,b3x1y0,b5x1y0,b6x0y0,b7x1y0,b8x1y0]
      ·exfalso;linarith only[a0,a10,a11,a23,a26,a30,a31,a39,a4,a43,a51,a53,a55,b1x1y0,b2x1y1,b3x1y0,b5x1y0,b6x1y0]
    ·exfalso;linarith only[a0,a10,a11,a2,a26,a30,a31,a39,a4,a43,a51,a53,a55,b2x1y0,b2x1y1,b3x1y0,b4x1y0]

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
 (cuts:ush i r e w g a z u D χ)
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
 obtain b1x0y0|b1x1y0:=a50
 ·rcases a73 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·exfalso;linarith only[a0,a1,a11,a12,a13,a31,a35,a4,a43,a47,a53,a62,a64,a66,a75,a76,a78,a79,a8,b1x0y0,b2x0y0]
  ·exfalso;linarith only[a0,a1,a11,a12,a13,a31,a35,a4,a43,a47,a53,a62,a66,a75,a76,a78,a79,a8,b1x0y0,b2x1y0]
  ·exfalso;linarith only[a0,a1,a11,a12,a13,a31,a35,a4,a43,a47,a53,a62,a64,a66,a75,a76,a78,a79,a8,b1x0y0,b2x2y1]
 ·rcases a73 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·exfalso;linarith only[a0,a1,a11,a12,a13,a31,a35,a4,a47,a53,a61,a64,a66,a7,a75,a76,a78,a79,a8,b2x0y0]
  ·have y3 : (((n+e)/8)/2) ≤ 1 ∨ 2 ≤ (((n+e)/8)/2) := by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·exfalso;linarith only[a0,a11,a12,a2,a3,a31,a32,a35,a41,a43,a59,a60,a62,a66,a75,a78,a79,b1x1y0,b2x1y0,b3x0y0]
   ·have y4 : ((g-z)/32) ≤ 1 ∨ 2 ≤ ((g-z)/32) := by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·obtain b5x0y0|b5x1y0:=a15
     ·obtain b6x0y0|b6x1y0|b6x2y0:=a52
      ·exfalso;linarith only[a0,a1,a11,a12,a30,a35,a4,a47,a60,a75,a78,a79,a8,a9,b2x1y0,b3x1y0,b6x0y0]
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8 : w ≤ 1 ∨ 2 ≤ w := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a11,a16,a2,a30,a32,a35,a37,a4,a60,a75,a79,a9,b2x1y0,b3x1y0,b4x0y0,b6x1y0,b7x0y0,b8x0y0]
        ·exfalso;linarith only[a1,a11,a12,a16,a2,a35,a4,a8,a9,b7x0y0,b8x1y0]
       ·have y8 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a0,a11,a12,a16,a30,a32,a35,a4,a42,a43,a58,a60,a75,a79,b2x1y0,b3x1y0,b4x0y0,b5x0y0,b7x1y0,b8x0y0]
        ·have y9 : w ≤ 0 ∨ 1 ≤ w := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a16,a2,a3,a30,a32,a35,a42,a43,a58,a60,a75,a79,b2x1y0,b3x1y0,b4x0y0,b5x0y0,b7x1y0,b9x0y0]
         ·exfalso;linarith only[a11,a12,a2,a30,a32,a35,a4,a42,a43,a58,a60,a75,a79,b2x1y0,b3x1y0,b4x0y0,b5x0y0,b8x1y0,b9x1y0]
      ·exfalso;linarith only[a0,a1,a11,a12,a17,a30,a32,a35,a38,a60,a75,a79,b2x1y0,b3x1y0,b4x0y0,b5x0y0,b6x2y0]
     ·obtain b6x0y0|b6x1y0:=a40
      ·exfalso;linarith only[a0,a10,a11,a22,a23,a30,a32,a35,a37,a49,a58,a60,a75,a79,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b6x0y0]
      ·have y7 : ((r-e)/2) ≤ 0 ∨ 1 ≤ ((r-e)/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8 : w ≤ 1 ∨ 2 ≤ w := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·obtain b9x0y0|b9x1y0|b9x2y0:=a52
         ·exfalso;linarith only[a0,a11,a30,a32,a35,a37,a4,a5,a60,a75,a78,a79,b2x1y0,b3x1y0,b5x1y0,b8x0y0,b9x0y0]
         ·exfalso;linarith only[a11,a16,a2,a30,a32,a35,a37,a4,a60,a75,a79,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b7x0y0,b8x0y0,b9x1y0]
         ·exfalso;linarith only[a0,a11,a17,a21,a22,a23,a30,a32,a35,a60,a75,a79,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b6x1y0,b9x2y0]
        ·exfalso;linarith only[a1,a11,a12,a16,a2,a35,a4,a8,a9,b7x0y0,b8x1y0]
       ·obtain b8x0y0|b8x1y0|b8x2y0:=a52
        ·exfalso;linarith only[a0,a1,a11,a12,a30,a35,a4,a47,a60,a75,a78,a79,a8,a9,b2x1y0,b3x1y0,b8x0y0]
        ·have y9 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have y10 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·exfalso;linarith only[a0,a11,a16,a22,a30,a32,a35,a4,a49,a58,a60,a75,a79,b10x0y0,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b7x1y0,b9x0y0]
          ·exfalso;linarith only[a0,a11,a21,a30,a35,a4,a43,a5,a60,a75,a79,a8,b10x1y0,b1x1y0,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a11,a12,a18,a30,a32,a35,a4,a43,a60,a75,a79,b1x1y0,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b8x1y0,b9x1y0]
        ·exfalso;linarith only[a0,a11,a12,a16,a21,a23,a30,a32,a35,a60,a75,a79,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b6x1y0,b7x1y0,b8x2y0]
    ·exfalso;linarith only[a0,a10,a11,a12,a2,a32,a35,a4,a41,a43,a5,a59,a60,a75,a79,b1x1y0,b2x1y0,b4x1y0]
  ·exfalso;linarith only[a0,a1,a11,a12,a13,a30,a35,a39,a4,a41,a47,a59,a60,a61,a64,a66,a7,a75,a78,a79,a8,b2x2y1]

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
 (cuts:ush i r e w g a z u D χ)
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
 ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a27,a3,a31,a35,a40,a42,a53,a54,a56,a57,a7,a8,b1x0y0,b1x0y1]
 ·have y2 : ((e+u)/8) ≤ 2 ∨ 3 ≤ ((e+u)/8) := by clear * - cn;omega
  obtain b2x0y0|b2x1y0:=y2
  ·have y3 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·exfalso;linarith only[a1,a11,a12,a16,a2,a29,a31,a35,a4,a7,a8,a9,b2x0y0,b3x0y0]
   ·have y4 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·have y5 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·have y6 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·exfalso;linarith only[a0,a11,a12,a19,a20,a29,a3,a30,a34,a35,a38,a42,a53,a54,a56,a57,a8,b1x1y0,b5x0y0,b6x0y0]
      ·have y7 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a27,a3,a30,a35,a38,a42,a53,a54,a56,a57,a8,b1x1y0,b7x0y0]
       ·have y8 : ((r-e)/2) ≤ 23 ∨ 24 ≤ ((r-e)/2) := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a27,a30,a33,a35,a53,a54,a56,a57,a8,b1x1y0,b5x0y0,b6x1y0,b8x0y0,b9x0y0]
         ·have y10 : d ≤ -139 ∨ -138 ≤ d := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a27,a30,a35,a53,a54,a56,a57,a8,b10x0y0,b1x1y0,b5x0y0,b6x1y0,b8x0y0,b9x1y0]
          ·have y11 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a27,a30,a35,a4,a56,a57,a8,b10x1y0,b11x0y0,b1x1y0,b5x0y0,b6x1y0,b8x0y0]
           ·exfalso;linarith only[a1,a11,a12,a13,a16,a27,a30,a35,a38,a42,a53,a54,a56,a57,a8,b11x1y0,b1x1y0,b5x0y0,b8x0y0,b9x1y0]
        ·have y9 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·obtain b10x0y0|b10x1y0:=a15
          ·exfalso;linarith only[a0,a11,a12,a16,a2,a27,a3,a30,a32,a38,a42,a53,a54,a57,b10x0y0,b1x1y0,b4x0y0,b5x0y0,b8x1y0]
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·exfalso;linarith only[a0,a11,a16,a20,a22,a25,a26,a30,a32,a35,a53,a54,a57,b10x1y0,b11x0y0,b1x1y0,b4x0y0,b7x1y0,b8x1y0,b9x0y0]
           ·exfalso;linarith only[a0,a11,a16,a20,a22,a27,a30,a32,a35,a38,a42,a53,a54,a56,a57,b10x1y0,b11x1y0,b1x1y0,b5x0y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a25,a27,a30,a35,a4,a53,a54,a56,a57,a8,b1x1y0,b7x1y0,b9x1y0]
     ·have y6 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7 : ((r-e)/2) ≤ 18 ∨ 19 ≤ ((r-e)/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have y10 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·have y12 : w ≤ 32 ∨ 33 ≤ w := by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=y12
            ·exfalso;linarith only[a0,a11,a16,a26,a30,a32,a35,a53,a54,a57,a7,b10x0y0,b11x0y0,b12x0y0,b1x1y0,b3x1y0,b5x1y0,b9x0y0]
            ·have y13 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·exfalso;linarith only[a1,a11,a12,a16,a29,a33,a8,a9,b11x0y0,b12x1y0,b13x0y0,b2x0y0]
             ·exfalso;linarith only[a0,a11,a12,a16,a25,a3,a30,a32,a53,a54,a57,b10x0y0,b12x1y0,b13x1y0,b1x1y0,b4x0y0,b5x1y0,b9x0y0]
           ·have y12 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=y12
            ·have y13 : (xx/2) ≤ 7 ∨ 8 ≤ (xx/2) := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·exfalso;linarith only[a0,a11,a12,a16,a29,a30,a32,a35,a42,a45,a53,a54,a57,a7,b10x0y0,b11x1y0,b13x0y0,b1x1y0,b2x0y0,b3x1y0,b9x0y0]
             ·obtain b14x0y0|b14x1y0|b14x2y0|b14x3y0:=a46
              ·exfalso;linarith only[a0,a11,a12,a16,a27,a30,a32,a42,a53,a54,a57,b10x0y0,b11x1y0,b14x0y0,b1x1y0,b2x0y0,b3x1y0,b4x0y0,b9x0y0]
              ·exfalso;linarith only[a16,a30,a38,a4,a56,a8,b12x0y0,b14x1y0,b7x0y0]
              ·have y15 : (xx/2) ≤ 8 ∨ 9 ≤ (xx/2) := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·have y16 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=y16
                ·exfalso;linarith only[a41,a42,b14x2y0,b15x0y0,b16x0y0]
                ·exfalso;linarith only[a0,a11,a12,a16,a27,a30,a32,a41,a53,a54,a57,b10x0y0,b11x1y0,b16x1y0,b1x1y0,b2x0y0,b3x1y0,b4x0y0,b9x0y0]
               ·exfalso;linarith only[a0,a11,a12,a25,a26,a30,a32,a38,a4,a44,a53,a54,a57,b10x0y0,b15x1y0,b1x1y0,b4x0y0,b5x1y0,b9x0y0]
              ·have y15 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·have y16 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=y16
                ·exfalso;linarith only[a16,a38,a4,a41,a42,b12x0y0,b15x0y0,b16x0y0]
                ·exfalso;linarith only[a41,a44,b13x1y0,b14x3y0,b16x1y0]
               ·exfalso;linarith only[a0,a11,a12,a16,a25,a26,a30,a32,a4,a53,a54,a57,b10x0y0,b15x1y0,b1x1y0,b4x0y0,b5x1y0,b9x0y0]
            ·exfalso;linarith only[a11,a12,a16,a25,a26,a30,a32,a4,a53,a54,a57,b10x0y0,b12x1y0,b1x1y0,b3x1y0,b4x0y0,b5x1y0,b9x0y0]
          ·have y11 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·have y12 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=y12
            ·exfalso;linarith only[a11,a12,a16,a2,a27,a30,a35,a4,a41,a56,a7,a8,a9,b10x1y0,b11x0y0,b12x0y0,b1x1y0,b2x0y0]
            ·have y13 : w ≤ 31 ∨ 32 ≤ w := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·exfalso;linarith only[a0,a11,a16,a2,a30,a35,a41,a53,a54,a56,a57,a7,a8,b12x1y0,b13x0y0,b1x1y0,b3x1y0,b5x1y0,b9x0y0]
             ·exfalso;linarith only[a11,a12,a16,a2,a29,a8,a9,b10x1y0,b11x0y0,b13x1y0,b2x0y0]
           ·exfalso;linarith only[a0,a11,a12,a16,a2,a25,a26,a30,a32,a4,a53,a54,a57,b11x1y0,b1x1y0,b4x0y0,b5x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a16,a20,a22,a25,a27,a30,a35,a4,a53,a54,a57,a8,b1x1y0,b3x1y0,b5x1y0,b8x0y0,b9x1y0]
        ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a2,a29,a30,a35,a4,a56,a8,b2x0y0,b7x0y0,b8x1y0]
       ·obtain b8x0y0|b8x1y0:=a15
        ·exfalso;linarith only[a0,a11,a12,a16,a2,a25,a26,a30,a32,a4,a53,a54,a57,b1x1y0,b4x0y0,b5x1y0,b7x1y0,b8x0y0]
        ·have y9 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a16,a22,a25,a26,a30,a32,a4,a53,a54,a57,b1x1y0,b4x0y0,b5x1y0,b6x0y0,b7x1y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a20,a22,a25,a27,a30,a35,a4,a53,a54,a56,a57,a8,b1x1y0,b5x1y0,b6x0y0,b9x1y0]
      ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a25,a27,a30,a35,a4,a53,a54,a56,a57,a8,b1x1y0,b5x1y0,b6x1y0]
    ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a27,a3,a35,a38,a42,a5,a54,a57,a7,a8,b1x1y0,b4x1y0]
  ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a27,a30,a35,a4,a53,a54,a56,a57,a7,a8,b1x1y0,b2x1y0]
 ·obtain b2x0y0|b2x1y0|b2x2y0|b2x3y0|b2x4y0:=a50
  ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a27,a3,a30,a35,a40,a42,a53,a54,a56,a57,a7,a8,b1x2y0,b2x0y0]
  ·exfalso;linarith only[a35,b2x1y0]
  ·exfalso;linarith only[a35,b2x2y0]
  ·have y3 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·exfalso;linarith only[a30,a32,a53,b2x3y0,b3x0y0]
   ·have y4 : ((g-z)/32) ≤ 2 ∨ 3 ≤ ((g-z)/32) := by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·exfalso;linarith only[a0,a12,a13,a2,a25,a27,a30,a34,a35,a36,a40,a42,a54,a57,a7,a8,b1x2y0,b3x1y0,b4x0y0]
    ·have y5 : ((e+u)/8) ≤ 15 ∨ 16 ≤ ((e+u)/8) := by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·exfalso;linarith only[a0,a1,a11,a12,a13,a27,a29,a30,a34,a35,a40,a42,a54,a57,a7,a8,b1x2y0,b3x1y0,b4x1y0,b5x0y0]
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7 : ((r-e)/2) ≤ 32 ∨ 33 ≤ ((r-e)/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9 : w ≤ 128 ∨ 129 ≤ w := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a13,a26,a30,a34,a35,a39,a42,a45,a54,a57,a7,a8,b1x2y0,b3x1y0,b4x1y0,b5x1y0,b8x0y0,b9x0y0]
         ·exfalso;linarith only[a16,a2,a20,a22,a25,a27,a32,a33,a35,a36,a39,a42,a45,a54,a57,b1x2y0,b3x1y0,b6x0y0,b7x0y0,b8x0y0,b9x1y0]
        ·have y9 : (((g-z)/32)/2) ≤ 1 ∨ 2 ≤ (((g-z)/32)/2) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have y10 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·exfalso;linarith only[a0,a20,a22,a25,a27,a30,a34,a35,a36,a40,a44,a53,a54,a57,a7,a8,b10x0y0,b1x2y0,b6x0y0,b8x1y0,b9x0y0]
          ·have y11 : ((e+u)/8) ≤ 16 ∨ 17 ≤ ((e+u)/8) := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·exfalso;linarith only[a0,a1,a11,a20,a22,a27,a30,a35,a36,a40,a44,a53,a54,a57,a7,a8,b10x1y0,b11x0y0,b1x2y0,b6x0y0,b8x1y0,b9x0y0]
           ·exfalso;linarith only[a0,a11,a2,a20,a22,a25,a30,a32,a35,a36,a4,a40,a44,a53,a54,a57,a7,b11x1y0,b1x2y0,b6x0y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a11,a16,a2,a20,a22,a25,a35,a36,a4,a40,a44,a54,a57,a7,a8,b1x2y0,b5x1y0,b6x0y0,b7x0y0,b8x1y0,b9x1y0]
       ·have y8 : (((g-z)/32)/2) ≤ 1 ∨ 2 ≤ (((g-z)/32)/2) := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have y10 : ((e+u)/8) ≤ 16 ∨ 17 ≤ ((e+u)/8) := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·have y11 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·exfalso;linarith only[a0,a11,a16,a20,a22,a25,a27,a3,a30,a32,a34,a35,a42,a45,a53,a54,a57,b10x0y0,b11x0y0,b6x0y0,b7x1y0,b8x0y0]
           ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a29,a30,a35,a40,a44,a53,a54,a57,a7,a8,b10x0y0,b11x1y0,b1x2y0,b3x1y0,b9x0y0]
          ·exfalso;linarith only[a0,a11,a16,a19,a22,a25,a27,a3,a30,a32,a34,a35,a40,a42,a53,a54,a57,b10x1y0,b1x2y0,b6x0y0,b7x1y0,b8x0y0]
         ·exfalso;linarith only[a0,a16,a19,a20,a22,a25,a27,a30,a32,a34,a35,a40,a42,a53,a54,a57,b1x2y0,b6x0y0,b7x1y0,b8x0y0,b9x1y0]
        ·exfalso;linarith only[a0,a13,a2,a22,a25,a27,a3,a30,a35,a36,a40,a42,a53,a54,a57,a7,a8,b1x2y0,b6x0y0,b8x1y0]
      ·have y7 : (((g-z)/32)/2) ≤ 1 ∨ 2 ≤ (((g-z)/32)/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8 : ((e+u)/8) ≤ 16 ∨ 17 ≤ ((e+u)/8) := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9 : ((r-e)/2) ≤ 34 ∨ 35 ≤ ((r-e)/2) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a2,a29,a30,a35,a4,a8,b4x1y0,b6x1y0,b8x0y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a12,a13,a16,a18,a27,a3,a30,a35,a40,a42,a54,a57,a8,b1x2y0,b3x1y0,b4x1y0,b6x1y0,b8x0y0,b9x1y0]
        ·have y9 : ((e+u)/8) ≤ 20 ∨ 21 ≤ ((e+u)/8) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have y10 : (c/2) ≤ 8 ∨ 9 ≤ (c/2) := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·have y11 : ((e+u)/8) ≤ 19 ∨ 20 ≤ ((e+u)/8) := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·have y12 : (c/2) ≤ 6 ∨ 7 ≤ (c/2) := by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=y12
            ·have y13 : ((e+u)/8) ≤ 18 ∨ 19 ≤ ((e+u)/8) := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·have y14 : (c/2) ≤ 4 ∨ 5 ≤ (c/2) := by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=y14
              ·have y15 : ((e+u)/8) ≤ 17 ∨ 18 ≤ ((e+u)/8) := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·have y16 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=y16
                ·have y17 : ((r-e)/2) ≤ 36 ∨ 37 ≤ ((r-e)/2) := by clear * - cn;omega
                 obtain b17x0y0|b17x1y0:=y17
                 ·have y18 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                  obtain b18x0y0|b18x1y0:=y18
                  ·exfalso;linarith only[a0,a11,a13,a16,a26,a30,a32,a34,a35,a36,a40,a42,a53,a54,a57,b17x0y0,b18x0y0,b1x2y0,b7x0y0,b8x1y0]
                  ·have y19 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=y19
                   ·exfalso;linarith only[a30,a35,a39,a42,a45,b18x1y0,b19x0y0,b1x2y0,b4x1y0]
                   ·exfalso;linarith only[a0,a11,a12,a13,a2,a25,a27,a30,a32,a35,a36,a4,a40,a44,a53,a54,a57,b19x1y0,b1x2y0,b7x0y0,b8x1y0]
                 ·have y18 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                  obtain b18x0y0|b18x1y0:=y18
                  ·have y19 : c ≤ 4 ∨ 5 ≤ c := by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=y19
                   ·exfalso;linarith only[a0,a11,a16,a2,a22,a25,a27,a3,a30,a32,a42,a45,a53,a54,a57,b16x0y0,b17x1y0,b18x0y0,b19x0y0,b7x0y0,b8x1y0]
                   ·exfalso;linarith only[a0,a1,a11,a20,a22,a27,a29,a3,a30,a35,a42,a45,a54,a57,a8,b15x0y0,b16x0y0,b18x0y0,b19x1y0,b3x1y0,b4x1y0]
                  ·exfalso;linarith only[a0,a1,a11,a12,a13,a16,a18,a27,a3,a30,a35,a40,a44,a53,a54,a57,a8,b15x0y0,b17x1y0,b18x1y0,b1x2y0,b6x1y0,b7x0y0]
                ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a27,a29,a3,a30,a35,a40,a42,a54,a57,a8,b15x0y0,b16x1y0,b1x2y0,b3x1y0,b4x1y0]
               ·have y16 : ((r-e)/2) ≤ 40 ∨ 41 ≤ ((r-e)/2) := by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=y16
                ·have y17 : (c/2) ≤ 3 ∨ 4 ≤ (c/2) := by clear * - cn;omega
                 obtain b17x0y0|b17x1y0:=y17
                 ·obtain b18x0y0|b18x1y0:=a15
                  ·exfalso;linarith only[a18,b18x0y0,b6x1y0]
                  ·exfalso;linarith only[a0,a11,a12,a19,a20,a25,a30,a32,a35,a36,a4,a40,a42,a53,a54,a57,b15x1y0,b17x0y0,b18x1y0,b1x2y0,b7x0y0]
                 ·exfalso;linarith only[a1,a13,a16,a18,a2,a30,a35,a36,a4,a8,b16x0y0,b17x1y0,b4x1y0]
                ·have y17 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                 obtain b17x0y0|b17x1y0:=y17
                 ·have y18 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                  obtain b18x0y0|b18x1y0:=y18
                  ·have y19 : ((r-e)/2) ≤ 41 ∨ 42 ≤ ((r-e)/2) := by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=y19
                   ·exfalso;linarith only[a0,a11,a16,a20,a26,a30,a32,a34,a35,a36,a42,a45,a53,a54,a57,b14x0y0,b15x1y0,b17x0y0,b18x0y0,b19x0y0,b7x0y0]
                   ·exfalso;linarith only[a0,a11,a13,a16,a2,a22,a25,a27,a3,a30,a35,a42,a45,a53,a54,a57,a8,b13x0y0,b14x0y0,b18x0y0,b19x1y0,b3x1y0]
                  ·exfalso;linarith only[a0,a11,a13,a16,a2,a22,a25,a27,a3,a30,a35,a40,a44,a53,a54,a57,a8,b13x0y0,b14x0y0,b16x1y0,b18x1y0,b1x2y0,b7x0y0]
                 ·exfalso;linarith only[a0,a11,a13,a16,a2,a22,a25,a27,a30,a35,a40,a42,a53,a54,a57,a8,b13x0y0,b14x0y0,b16x1y0,b17x1y0,b1x2y0,b7x0y0]
              ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a27,a29,a3,a30,a35,a40,a42,a54,a57,a8,b13x0y0,b14x1y0,b1x2y0,b3x1y0,b4x1y0]
             ·obtain b14x0y0|b14x1y0:=a15
              ·exfalso;linarith only[a18,b14x0y0,b6x1y0]
              ·have y15 : ((r-e)/2) ≤ 44 ∨ 45 ≤ ((r-e)/2) := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·exfalso;linarith only[a0,a11,a13,a16,a26,a30,a32,a35,a36,a4,a40,a42,a53,a54,a57,b13x1y0,b14x1y0,b15x0y0,b1x2y0,b7x0y0]
               ·have y16 : (xx/2) ≤ 9 ∨ 10 ≤ (xx/2) := by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=y16
                ·exfalso;linarith only[a0,a11,a12,a20,a22,a25,a30,a32,a35,a36,a39,a42,a45,a53,a54,a57,b12x0y0,b13x1y0,b14x1y0,b16x0y0,b1x2y0,b7x0y0]
                ·exfalso;linarith only[a0,a11,a16,a20,a22,a25,a27,a3,a30,a32,a35,a40,a44,a53,a54,a57,b11x0y0,b12x0y0,b14x1y0,b15x1y0,b16x1y0,b1x2y0,b7x0y0]
            ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a27,a29,a3,a30,a35,a40,a42,a54,a57,a8,b11x0y0,b12x1y0,b1x2y0,b3x1y0,b4x1y0]
           ·obtain b12x0y0|b12x1y0:=a15
            ·exfalso;linarith only[a18,b12x0y0,b6x1y0]
            ·have y13 : (c/2) ≤ 7 ∨ 8 ≤ (c/2) := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·exfalso;linarith only[a0,a11,a20,a22,a25,a26,a30,a32,a35,a36,a4,a40,a42,a53,a54,a57,b11x1y0,b12x1y0,b13x0y0,b1x2y0,b7x0y0]
             ·have y14 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=y14
              ·have y15 : ((r-e)/2) ≤ 49 ∨ 50 ≤ ((r-e)/2) := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a29,a30,a35,a4,a8,b13x1y0,b14x0y0,b15x0y0,b4x1y0,b9x0y0]
               ·exfalso;linarith only[a0,a11,a16,a20,a22,a25,a27,a30,a32,a35,a36,a40,a42,a53,a54,a57,b10x0y0,b11x1y0,b12x1y0,b15x1y0,b1x2y0,b7x0y0]
              ·exfalso;linarith only[a11,a12,a20,a22,a25,a30,a32,a35,a36,a4,a40,a42,a53,a54,a57,b10x0y0,b11x1y0,b12x1y0,b14x1y0,b1x2y0,b7x0y0]
          ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a27,a29,a3,a30,a35,a40,a42,a54,a57,a8,b10x1y0,b1x2y0,b3x1y0,b4x1y0,b9x0y0]
         ·obtain b10x0y0|b10x1y0:=a15
          ·exfalso;linarith only[a18,b10x0y0,b6x1y0]
          ·exfalso;linarith only[a0,a11,a12,a13,a25,a27,a3,a30,a32,a35,a36,a40,a42,a53,a54,a57,b10x1y0,b1x2y0,b3x1y0,b9x1y0]
       ·exfalso;linarith only[a0,a12,a13,a18,a2,a25,a27,a3,a30,a35,a36,a40,a42,a53,a54,a57,a8,b1x2y0,b6x1y0,b7x1y0]
  ·have y3 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·have y4 : ((e+u)/8) ≤ 5 ∨ 6 ≤ ((e+u)/8) := by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·have y5 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·exfalso;linarith only[a0,a1,a11,a12,a13,a27,a29,a30,a35,a53,a54,a56,a57,a7,a8,b2x4y0,b4x0y0,b5x0y0]
     ·have y6 : ((e+u)/8) ≤ 4 ∨ 5 ≤ ((e+u)/8) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·exfalso;linarith only[a0,a1,a11,a12,a13,a27,a29,a30,a35,a4,a53,a54,a56,a57,a7,a8,b2x4y0,b6x0y0]
      ·have y7 : ((r-e)/2) ≤ 10 ∨ 11 ≤ ((r-e)/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a1,a11,a12,a16,a2,a29,a30,a35,a4,a56,a7,a8,a9,b4x0y0,b7x0y0]
       ·have y8 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have y10 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·have y11 : w ≤ 41 ∨ 42 ≤ w := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·exfalso;linarith only[a0,a11,a16,a26,a30,a32,a35,a4,a53,a54,a57,a7,b10x0y0,b11x0y0,b2x4y0,b6x1y0,b7x1y0,b8x0y0]
           ·exfalso;linarith only[a0,a1,a11,a12,a16,a27,a30,a32,a53,a54,a57,b10x0y0,b11x1y0,b2x4y0,b3x0y0,b4x0y0,b5x1y0,b7x1y0]
          ·exfalso;linarith only[a0,a1,a11,a16,a20,a22,a27,a30,a35,a4,a53,a54,a56,a57,a8,b10x1y0,b2x4y0,b4x0y0,b7x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a27,a29,a30,a35,a4,a53,a54,a56,a57,a8,b2x4y0,b4x0y0,b9x1y0]
        ·obtain b9x0y0|b9x1y0:=a15
         ·have y10 : ((r-e)/2) ≤ 11 ∨ 12 ≤ ((r-e)/2) := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·exfalso;linarith only[a11,a12,a13,a16,a2,a29,a30,a35,a4,a56,a8,a9,b10x0y0,b4x0y0,b8x1y0]
          ·exfalso;linarith only[a0,a11,a12,a16,a27,a30,a35,a4,a53,a54,a56,a57,a7,a8,b10x1y0,b2x4y0,b4x0y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[b8x1y0,b9x1y0]
    ·obtain b5x0y0|b5x1y0:=a15
     ·exfalso;linarith only[a0,a11,a2,a26,a30,a32,a35,a36,a4,a53,a54,a57,a7,b2x4y0,b3x0y0,b4x1y0,b5x0y0]
     ·have y6 : ((e+u)/8) ≤ 11 ∨ 12 ≤ ((e+u)/8) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7 : (c/2) ≤ 11 ∨ 12 ≤ (c/2) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8 : ((e+u)/8) ≤ 10 ∨ 11 ≤ ((e+u)/8) := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9 : (c/2) ≤ 9 ∨ 10 ≤ (c/2) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have y10 : ((e+u)/8) ≤ 9 ∨ 10 ≤ ((e+u)/8) := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·have y11 : (c/2) ≤ 7 ∨ 8 ≤ (c/2) := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·have y12 : ((e+u)/8) ≤ 8 ∨ 9 ≤ ((e+u)/8) := by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=y12
            ·have y13 : (c/2) ≤ 5 ∨ 6 ≤ (c/2) := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·have y14 : ((e+u)/8) ≤ 7 ∨ 8 ≤ ((e+u)/8) := by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=y14
              ·have y15 : (c/2) ≤ 4 ∨ 5 ≤ (c/2) := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·have y16 : ((r-e)/2) ≤ 19 ∨ 20 ≤ ((r-e)/2) := by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=y16
                ·have y17 : (c/2) ≤ 3 ∨ 4 ≤ (c/2) := by clear * - cn;omega
                 obtain b17x0y0|b17x1y0:=y17
                 ·have y18 : ((e+u)/8) ≤ 6 ∨ 7 ≤ ((e+u)/8) := by clear * - cn;omega
                  obtain b18x0y0|b18x1y0:=y18
                  ·have y19 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=y19
                   ·have y20 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
                    obtain b20x0y0|b20x1y0:=y20
                    ·have y21 : d ≤ -125 ∨ -124 ≤ d := by clear * - cn;omega
                     obtain b21x0y0|b21x1y0:=y21
                     ·have y22 : ((r-e)/2) ≤ 12 ∨ 13 ≤ ((r-e)/2) := by clear * - cn;omega
                      obtain b22x0y0|b22x1y0:=y22
                      ·exfalso;linarith only[a0,a11,a16,a20,a27,a30,a32,a35,a36,a4,a53,a54,a57,b20x0y0,b21x0y0,b22x0y0,b2x4y0,b3x0y0,b4x1y0,b5x1y0]
                      ·have y23 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
                       obtain b23x0y0|b23x1y0:=y23
                       ·exfalso;linarith only[a0,a11,a16,a27,a30,a32,a36,a4,a53,a54,a57,b21x0y0,b22x1y0,b23x0y0,b2x4y0,b3x0y0,b4x1y0,b5x1y0]
                       ·exfalso;linarith only[a0,a1,a11,a20,a22,a27,a29,a30,a35,a4,a53,a54,a56,a57,a8,b18x0y0,b20x0y0,b23x1y0,b2x4y0]
                     ·have y22 : ((r-e)/2) ≤ 12 ∨ 13 ≤ ((r-e)/2) := by clear * - cn;omega
                      obtain b22x0y0|b22x1y0:=y22
                      ·have y23 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
                       obtain b23x0y0|b23x1y0:=y23
                       ·exfalso;linarith only[a0,a11,a12,a19,a20,a25,a30,a32,a35,a36,a4,a53,a54,a57,b23x0y0,b2x4y0,b3x0y0,b4x1y0,b5x1y0]
                       ·exfalso;linarith only[a1,a13,a16,a18,a2,a30,a35,a36,a4,a56,a8,b22x0y0,b23x1y0]
                      ·have y23 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
                       obtain b23x0y0|b23x1y0:=y23
                       ·exfalso;linarith only[a0,a11,a16,a26,a28,a30,a32,a36,a4,a53,a57,b21x1y0,b22x1y0,b23x0y0,b2x4y0,b3x0y0,b4x1y0,b5x1y0]
                       ·exfalso;linarith only[a0,a1,a11,a20,a22,a25,a27,a30,a35,a4,a56,a57,a8,b18x0y0,b20x0y0,b21x1y0,b23x1y0,b2x4y0]
                    ·have y21 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
                     obtain b21x0y0|b21x1y0:=y21
                     ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a29,a30,a35,a4,a56,a8,b18x0y0,b19x0y0,b20x1y0,b21x0y0]
                     ·exfalso;linarith only[a1,a11,a12,a13,a18,a27,a29,a30,a35,a4,a53,a54,a56,a57,a8,b18x0y0,b20x1y0,b21x1y0,b2x4y0]
                   ·exfalso;linarith only[a0,a1,a11,a12,a13,a16,a25,a27,a30,a35,a4,a53,a54,a56,a57,a8,b18x0y0,b19x1y0,b2x4y0]
                  ·have y19 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=y19
                   ·exfalso;linarith only[a0,a11,a12,a16,a20,a25,a30,a32,a35,a36,a4,a53,a54,a57,b16x0y0,b18x1y0,b19x0y0,b2x4y0,b3x0y0,b5x1y0]
                   ·have y20 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
                    obtain b20x0y0|b20x1y0:=y20
                    ·exfalso;linarith only[a1,a13,a16,a18,a2,a30,a35,a36,a4,a56,a8,b19x1y0,b20x0y0]
                    ·have y21 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
                     obtain b21x0y0|b21x1y0:=y21
                     ·have y22 : w ≤ 53 ∨ 54 ≤ w := by clear * - cn;omega
                      obtain b22x0y0|b22x1y0:=y22
                      ·exfalso;linarith only[a0,a11,a16,a20,a26,a30,a32,a35,a4,a53,a54,a56,a57,b17x0y0,b18x1y0,b20x1y0,b22x0y0,b2x4y0,b5x1y0]
                      ·have y23 : ((r-e)/2) ≤ 17 ∨ 18 ≤ ((r-e)/2) := by clear * - cn;omega
                       obtain b23x0y0|b23x1y0:=y23
                       ·exfalso;linarith only[a16,a30,a32,a36,a4,a53,b21x0y0,b22x1y0,b23x0y0,b3x0y0]
                       ·exfalso;linarith only[a0,a11,a16,a20,a22,a25,a27,a30,a32,a35,a4,a53,a54,a57,b14x0y0,b17x0y0,b23x1y0,b2x4y0,b3x0y0,b5x1y0]
                     ·have y22 : c ≤ 6 ∨ 7 ≤ c := by clear * - cn;omega
                      obtain b22x0y0|b22x1y0:=y22
                      ·exfalso;linarith only[a11,a12,a16,a25,a27,a30,a32,a4,a53,a54,a57,b18x1y0,b20x1y0,b21x1y0,b22x0y0,b2x4y0,b3x0y0,b5x1y0]
                      ·exfalso;linarith only[a1,a11,a20,a22,a27,a29,a30,a35,a4,a53,a54,a56,a57,a8,b14x0y0,b17x0y0,b21x1y0,b22x1y0,b2x4y0]
                 ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a2,a29,a30,a35,a4,a56,a8,b14x0y0,b16x0y0,b17x1y0]
                ·exfalso;linarith only[a0,a11,a12,a16,a20,a22,a25,a27,a30,a32,a35,a4,a53,a54,a57,b14x0y0,b15x0y0,b16x1y0,b2x4y0,b5x1y0]
               ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a27,a29,a30,a35,a4,a53,a54,a56,a57,a8,b14x0y0,b15x1y0,b2x4y0]
              ·have y15 : ((r-e)/2) ≤ 22 ∨ 23 ≤ ((r-e)/2) := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·have y16 : c ≤ 10 ∨ 11 ≤ c := by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=y16
                ·exfalso;linarith only[a0,a11,a13,a26,a30,a32,a35,a36,a4,a53,a54,a57,b14x1y0,b16x0y0,b2x4y0,b3x0y0,b5x1y0]
                ·exfalso;linarith only[a11,a16,a2,a20,a26,a30,a32,a35,a36,a4,a53,a54,a57,b13x0y0,b14x1y0,b15x0y0,b16x1y0,b2x4y0,b5x1y0]
               ·exfalso;linarith only[a0,a11,a12,a16,a20,a22,a25,a27,a30,a32,a35,a4,a53,a54,a57,b12x0y0,b13x0y0,b15x1y0,b2x4y0,b5x1y0]
             ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a27,a29,a30,a35,a4,a53,a54,a56,a57,a8,b12x0y0,b13x1y0,b2x4y0]
            ·have y13 : ((r-e)/2) ≤ 26 ∨ 27 ≤ ((r-e)/2) := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·exfalso;linarith only[a0,a11,a16,a20,a26,a30,a32,a35,a36,a4,a53,a54,a57,b11x0y0,b12x1y0,b13x0y0,b2x4y0,b3x0y0,b5x1y0]
             ·exfalso;linarith only[a0,a11,a12,a16,a20,a22,a25,a27,a30,a32,a35,a4,a53,a54,a57,b10x0y0,b11x0y0,b13x1y0,b2x4y0,b5x1y0]
           ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a27,a29,a30,a35,a4,a53,a54,a56,a57,a8,b10x0y0,b11x1y0,b2x4y0]
          ·exfalso;linarith only[a0,a11,a20,a22,a25,a26,a30,a32,a35,a36,a4,a53,a54,a57,b10x1y0,b2x4y0,b3x0y0,b5x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a27,a29,a30,a35,a4,a53,a54,a56,a57,a8,b2x4y0,b8x0y0,b9x1y0]
        ·exfalso;linarith only[a0,a11,a12,a13,a20,a25,a27,a30,a32,a35,a36,a4,a53,a54,a57,b2x4y0,b5x1y0,b7x0y0,b8x1y0]
       ·exfalso;linarith only[a0,a1,a10,a11,a12,a13,a18,a27,a30,a35,a4,a53,a54,a56,a57,a8,b2x4y0,b6x0y0,b7x1y0]
      ·exfalso;linarith only[a0,a11,a12,a13,a20,a23,a25,a27,a30,a32,a35,a36,a4,a53,a54,a57,b2x4y0,b5x1y0,b6x1y0]
   ·exfalso;linarith only[a0,a12,a13,a2,a25,a27,a30,a35,a36,a4,a5,a54,a56,a57,a8,b2x4y0,b3x1y0]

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
 (cuts:ush i r e w g a z u D χ)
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
 obtain b1x0y0|b1x1y0:=a36
 ·rcases a54 with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·obtain b3x0y0|b3x1y0:=a15
   ·exfalso;linarith only[a0,a11,a12,a2,a25,a27,a31,a35,a4,a43,a45,a56,a57,a59,a60,a61,a7,b2x0y0,b3x0y0]
   ·obtain b4x0y0|b4x1y0:=a39
    ·exfalso;linarith only[a0,a11,a12,a13,a25,a27,a31,a35,a4,a43,a45,a56,a57,a59,a60,a61,b2x0y0,b3x1y0,b4x0y0]
    ·exfalso;linarith only[a0,a11,a12,a13,a25,a27,a3,a31,a43,a45,a56,a57,a59,a60,a61,a8,b2x0y0,b2x0y1,b3x1y0,b4x1y0]
  ·have y3 : ((e+u)/8) ≤ 2 ∨ 3 ≤ ((e+u)/8) := by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·have y4 : (c/2) ≤ 1 ∨ 2 ≤ (c/2) := by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·have y5 : ((r-e)/2) ≤ 18 ∨ 19 ≤ ((r-e)/2) := by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·have y6 : (c/2) ≤ 0 ∨ 1 ≤ (c/2) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a0,a11,a19,a22,a29,a31,a32,a34,a35,a41,a45,a56,a57,a59,a60,b1x0y0,b2x1y0,b6x0y0,b7x0y0]
       ·obtain b8x0y0|b8x1y0:=a39
        ·exfalso;linarith only[a1,a16,a2,a31,a4,a9,b5x0y0,b8x0y0]
        ·have y9 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have y10 : ((r-e)/2) ≤ 16 ∨ 17 ≤ ((r-e)/2) := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·have y11 : d ≤ -3 ∨ -2 ≤ d := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·have y12 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=y12
            ·have y13 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·have y14 : (xx/2) ≤ 7 ∨ 8 ≤ (xx/2) := by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=y14
              ·have y15 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·have y16 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=y16
                ·exfalso;linarith only[a16,a30,a35,a4,a59,a8,b16x0y0]
                ·exfalso;linarith only[a0,a11,a16,a22,a29,a30,a32,a45,a48,a56,a57,a60,a61,b12x0y0,b14x0y0,b15x0y0,b16x1y0,b2x1y0,b6x0y0,b7x1y0,b9x0y0]
               ·exfalso;linarith only[a1,a11,a16,a20,a22,a29,a30,a4,a59,a8,b10x0y0,b13x0y0,b15x1y0,b3x0y0,b6x0y0,b8x1y0]
              ·obtain b15x0y0|b15x1y0|b15x2y0|b15x3y0:=a49
               ·exfalso;linarith only[a47,b14x1y0,b15x0y0]
               ·exfalso;linarith only[a16,a30,a4,a41,a59,a8,b10x0y0,b13x0y0,b15x1y0]
               ·have y16 : (xx/2) ≤ 8 ∨ 9 ≤ (xx/2) := by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=y16
                ·have y17 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
                 obtain b17x0y0|b17x1y0:=y17
                 ·have y18 : d ≤ -139 ∨ -138 ≤ d := by clear * - cn;omega
                  obtain b18x0y0|b18x1y0:=y18
                  ·have y19 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=y19
                   ·exfalso;linarith only[a1,a11,a16,a22,a29,a30,a4,a59,a7,a8,a9,b13x0y0,b19x0y0,b3x0y0,b6x0y0,b8x1y0]
                   ·have y20 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                    obtain b20x0y0|b20x1y0:=y20
                    ·exfalso;linarith only[a0,a11,a16,a26,a30,a32,a56,a57,a60,a61,b12x0y0,b17x0y0,b19x1y0,b20x0y0,b2x1y0,b7x1y0,b9x0y0]
                    ·exfalso;linarith only[a0,a11,a12,a16,a27,a30,a32,a56,a57,a60,b12x0y0,b17x0y0,b18x0y0,b19x1y0,b20x1y0,b2x1y0,b7x1y0,b9x0y0]
                  ·have y19 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=y19
                   ·exfalso;linarith only[a44,a45,b15x2y0,b16x0y0,b19x0y0]
                   ·have y20 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
                    obtain b20x0y0|b20x1y0:=y20
                    ·exfalso;linarith only[a0,a11,a26,a30,a32,a35,a44,a56,a57,a60,a61,b12x0y0,b17x0y0,b19x1y0,b20x0y0,b2x1y0,b7x1y0]
                    ·have y21 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
                     obtain b21x0y0|b21x1y0:=y21
                     ·exfalso;linarith only[a16,a30,a35,a4,a59,a8,b21x0y0]
                     ·exfalso;linarith only[a0,a11,a12,a16,a29,a32,a35,a44,a60,b12x0y0,b17x0y0,b18x1y0,b19x1y0,b20x1y0,b21x1y0,b2x1y0,b3x0y0]
                 ·exfalso;linarith only[a1,a11,a16,a20,a22,a29,a30,a4,a59,a8,b10x0y0,b13x0y0,b17x1y0,b3x0y0,b6x0y0,b8x1y0]
                ·exfalso;linarith only[a16,a4,a41,a47,b10x0y0,b13x0y0,b16x1y0]
               ·have y16 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=y16
                ·exfalso;linarith only[a16,a4,a41,a44,a45,b10x0y0,b13x0y0,b16x0y0]
                ·exfalso;linarith only[a44,a47,b14x1y0,b15x3y0,b16x1y0]
             ·have y14 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=y14
              ·exfalso;linarith only[a27,a30,a32,a44,a56,a57,b11x0y0,b14x0y0,b2x1y0,b7x1y0,b9x0y0]
              ·exfalso;linarith only[a11,a20,a22,a27,a30,a33,a35,a44,a56,a57,a59,a60,a8,b12x0y0,b13x1y0,b14x1y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
            ·have y13 : (χ/2) ≤ -8 ∨ -7 ≤ (χ/2) := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·have y14 : w ≤ 31 ∨ 32 ≤ w := by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=y14
              ·have y15 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·exfalso;linarith only[a11,a12,a16,a2,a27,a30,a4,a44,a59,a7,a8,a9,b10x0y0,b12x1y0,b15x0y0,b2x1y0,b3x0y0,b8x1y0]
               ·exfalso;linarith only[a0,a11,a13,a2,a30,a4,a44,a56,a57,a59,a60,a7,a8,b14x0y0,b15x1y0,b2x1y0,b7x1y0,b8x1y0]
              ·exfalso;linarith only[a11,a16,a2,a22,a27,a4,a44,a7,a8,a9,b10x0y0,b12x1y0,b13x0y0,b14x1y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
             ·exfalso;linarith only[a11,a16,a2,a22,a29,a30,a4,a44,a56,a57,a59,a60,a7,a8,b10x0y0,b12x1y0,b13x1y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
           ·have y12 : ((r-e)/2) ≤ 15 ∨ 16 ≤ ((r-e)/2) := by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=y12
            ·exfalso;linarith only[a1,a11,a16,a2,a22,a27,a30,a4,a59,a60,a7,a8,a9,b11x1y0,b12x0y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
            ·have y13 : v ≤ 0 ∨ 1 ≤ v := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·have y14 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=y14
              ·have y15 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·exfalso;linarith only[a11,a16,a2,a22,a27,a30,a32,a41,a44,a45,a56,a57,a60,b10x0y0,b13x0y0,b14x0y0,b15x0y0,b2x1y0,b3x0y0,b6x0y0,b9x0y0]
               ·exfalso;linarith only[a1,a11,a16,a2,a20,a22,a25,a26,a4,a44,a8,b10x0y0,b14x0y0,b15x1y0,b2x1y0,b6x0y0,b7x1y0,b8x1y0]
              ·have y15 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=y15
               ·exfalso;linarith only[a0,a11,a12,a16,a20,a26,a32,a60,a61,a7,b10x0y0,b11x1y0,b13x0y0,b15x0y0,b2x1y0,b6x0y0,b7x1y0,b8x1y0]
               ·exfalso;linarith only[a0,a11,a16,a19,a20,a22,a27,a44,a60,a8,b11x1y0,b12x1y0,b13x0y0,b14x1y0,b15x1y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
             ·have y14 : (χ/2) ≤ -9 ∨ -8 ≤ (χ/2) := by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=y14
              ·exfalso;linarith only[a11,a12,a16,a2,a27,a30,a4,a44,a59,a7,a8,a9,b10x0y0,b13x1y0,b14x0y0,b2x1y0,b3x0y0,b8x1y0]
              ·exfalso;linarith only[a0,a11,a16,a20,a22,a27,a30,a34,a44,a59,a60,a8,b11x1y0,b12x1y0,b13x1y0,b14x1y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
          ·have y11 : (xx/2) ≤ 8 ∨ 9 ≤ (xx/2) := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·obtain b12x0y0|b12x1y0:=a15
            ·exfalso;linarith only[a0,a11,a16,a2,a22,a25,a3,a30,a32,a45,a48,a56,a57,a60,b10x1y0,b11x0y0,b12x0y0,b2x1y0,b6x0y0,b7x1y0,b9x0y0]
            ·have y13 : c ≤ 0 ∨ 1 ≤ c := by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=y13
             ·exfalso;linarith only[a0,a11,a16,a22,a25,a26,a30,a32,a4,a56,a57,a60,b10x1y0,b12x1y0,b13x0y0,b2x1y0,b6x0y0,b7x1y0,b9x0y0]
             ·exfalso;linarith only[a0,a1,a11,a20,a22,a25,a27,a30,a4,a56,a57,a59,a60,a8,b13x1y0,b2x1y0,b6x0y0,b7x1y0,b8x1y0]
           ·exfalso;linarith only[a0,a11,a2,a20,a22,a25,a26,a30,a32,a4,a41,a47,a56,a57,a60,b11x1y0,b2x1y0,b6x0y0,b7x1y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a16,a30,a35,a4,a55,a8,b5x0y0,b9x1y0]
      ·obtain b7x0y0|b7x1y0:=a39
       ·exfalso;linarith only[a1,a16,a18,a2,a30,a4,a59,a8,b5x0y0,b6x1y0,b7x0y0]
       ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a2,a27,a30,a4,a56,a57,a59,a60,a8,b2x1y0,b3x0y0,b5x0y0,b6x1y0,b7x1y0]
     ·have y6 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·obtain b7x0y0|b7x1y0:=a39
       ·exfalso;linarith only[a0,a11,a12,a14,a2,a25,a29,a30,a4,a41,a45,a56,a57,a59,a60,a8,b2x1y0,b7x0y0]
       ·have y8 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a0,a11,a19,a2,a20,a22,a29,a3,a30,a41,a45,a56,a57,a59,a60,a8,b2x1y0,b4x0y0,b7x1y0,b8x0y0]
        ·obtain b9x0y0|b9x1y0:=a15
         ·exfalso;linarith only[a0,a11,a12,a16,a2,a25,a26,a30,a32,a4,a56,a57,a60,b2x1y0,b5x1y0,b6x0y0,b8x1y0,b9x0y0]
         ·have y10 : c ≤ 2 ∨ 3 ≤ c := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·exfalso;linarith only[a0,a11,a16,a22,a25,a26,a30,a32,a4,a56,a57,a60,b10x0y0,b2x1y0,b4x0y0,b5x1y0,b6x0y0,b8x1y0,b9x1y0]
          ·exfalso;linarith only[a0,a1,a11,a20,a22,a25,a27,a30,a4,a56,a57,a59,a60,a8,b10x1y0,b2x1y0,b4x0y0,b7x1y0,b8x1y0]
      ·exfalso;linarith only[a0,a11,a16,a19,a2,a22,a29,a3,a32,a35,a41,a45,a57,a60,b2x1y0,b3x0y0,b4x0y0,b5x1y0,b6x1y0]
    ·have y5 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·obtain b6x0y0|b6x1y0:=a15
      ·exfalso;linarith only[a18,b4x1y0,b6x0y0]
      ·obtain b7x0y0|b7x1y0:=a39
       ·exfalso;linarith only[a0,a11,a12,a14,a25,a27,a3,a30,a41,a45,a56,a57,a59,a60,a8,b2x1y0,b6x1y0,b7x0y0]
       ·have y8 : ((e+u)/8) ≤ 0 ∨ 1 ≤ ((e+u)/8) := by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a27,a3,a30,a41,a45,a56,a57,a59,a60,a8,b2x1y0,b7x1y0,b8x0y0]
        ·have y9 : ((r-e)/2) ≤ 23 ∨ 24 ≤ ((r-e)/2) := by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have y10 : ((e+u)/8) ≤ 1 ∨ 2 ≤ ((e+u)/8) := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a27,a30,a33,a56,a57,a59,a60,a8,b10x0y0,b11x0y0,b2x1y0,b4x1y0,b7x1y0,b9x0y0]
           ·have y12 : i ≤ 0 ∨ 1 ≤ i := by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=y12
            ·exfalso;linarith only[a1,a11,a12,a13,a16,a18,a29,a30,a4,a59,a8,b10x0y0,b12x0y0,b4x1y0,b7x1y0,b9x0y0]
            ·exfalso;linarith only[a1,a11,a12,a13,a16,a27,a30,a41,a45,a56,a57,a59,a60,a8,b10x0y0,b11x1y0,b12x1y0,b2x1y0,b7x1y0,b9x0y0]
          ·exfalso;linarith only[a0,a1,a10,a11,a12,a13,a18,a25,a27,a30,a4,a56,a57,a60,a8,b10x1y0,b2x1y0,b4x1y0,b7x1y0]
         ·have y10 : (c/2) ≤ 2 ∨ 3 ≤ (c/2) := by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=y10
          ·have y11 : e ≤ 0 ∨ 1 ≤ e := by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=y11
           ·exfalso;linarith only[a0,a11,a16,a20,a22,a25,a26,a30,a32,a56,a57,a60,b10x0y0,b11x0y0,b2x1y0,b5x0y0,b6x1y0,b7x1y0,b8x1y0,b9x1y0]
           ·exfalso;linarith only[a0,a11,a16,a20,a22,a25,a27,a30,a32,a41,a45,a56,a57,a60,b10x0y0,b11x1y0,b2x1y0,b5x0y0,b6x1y0,b7x1y0,b9x1y0]
          ·exfalso;linarith only[a0,a1,a11,a12,a13,a18,a25,a27,a30,a4,a56,a57,a59,a60,a8,b10x1y0,b2x1y0,b7x1y0,b8x1y0]
     ·obtain b6x0y0|b6x1y0:=a15
      ·exfalso;linarith only[a18,b4x1y0,b6x0y0]
      ·obtain b7x0y0|b7x1y0:=a39
       ·exfalso;linarith only[a0,a11,a12,a14,a25,a29,a30,a4,a41,a45,a55,a57,a60,a8,b2x1y0,b5x1y0,b6x1y0,b7x0y0]
       ·exfalso;linarith only[a0,a1,a10,a11,a12,a13,a18,a25,a27,a3,a41,a45,a57,a60,a8,b2x1y0,b4x1y0,b5x1y0,b7x1y0]
   ·obtain b4x0y0|b4x1y0:=a39
    ·exfalso;linarith only[a0,a11,a12,a2,a25,a26,a30,a4,a56,a57,a59,a60,a8,a9,b2x1y0,b3x1y0,b4x0y0]
    ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a27,a30,a35,a4,a56,a57,a60,a7,a8,b2x1y0,b3x1y0,b4x1y0]
  ·obtain b3x0y0|b3x1y0:=a15
   ·exfalso;linarith only[a0,a12,a2,a25,a27,a3,a30,a35,a43,a45,a56,a57,a59,a6,a60,a7,a8,b2x2y0,b3x0y0]
   ·obtain b4x0y0|b4x1y0:=a39
    ·exfalso;linarith only[a0,a12,a13,a25,a27,a3,a30,a43,a45,a5,a56,a57,a59,a6,a60,a8,b2x2y0,b3x1y0,b4x0y0]
    ·exfalso;linarith only[a0,a10,a12,a13,a25,a27,a3,a30,a43,a45,a56,a57,a59,a60,a61,a8,b2x2y0,b3x1y0,b4x1y0]
 ·obtain b2x0y0|b2x1y0|b2x2y0|b2x3y0|b2x4y0:=a53
  ·obtain b3x0y0|b3x1y0:=a39
   ·exfalso;linarith only[a0,a11,a12,a14,a2,a25,a27,a30,a34,a41,a45,a56,a57,a59,a60,a8,b2x0y0,b3x0y0]
   ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a27,a30,a34,a41,a45,a56,a57,a59,a60,a8,b1x1y0,b2x0y0,b3x1y0]
  ·obtain b3x0y0|b3x1y0:=a15
   ·exfalso;linarith only[a0,a12,a2,a25,a27,a3,a30,a41,a45,a56,a57,a59,a6,a60,a8,b1x1y0,b3x0y0]
   ·obtain b4x0y0|b4x1y0:=a39
    ·obtain b5x0y0|b5x1y0:=a52
     ·exfalso;linarith only[a0,a11,a12,a14,a25,a27,a3,a30,a41,a45,a56,a57,a59,a60,a8,b3x1y0,b4x0y0,b5x0y0]
     ·exfalso;linarith only[a0,a12,a14,a25,a27,a3,a30,a41,a45,a56,a57,a59,a60,a8,b2x1y0,b3x1y0,b4x0y0,b5x1y0]
    ·exfalso;linarith only[b2x1y0,b4x1y0]
  ·obtain b3x0y0|b3x1y0:=a52
   ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a27,a3,a30,a41,a45,a56,a57,a59,a60,a8,b1x1y0,b2x2y0,b3x0y0]
   ·exfalso;linarith only[a0,a10,a12,a13,a2,a25,a27,a30,a34,a56,a57,a59,a60,a61,a8,b2x2y0,b3x1y0]
  ·have y3 : (((g-z)/32)/2) ≤ 0 ∨ 1 ≤ (((g-z)/32)/2) := by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·exfalso;linarith only[a30,a32,a56,b2x3y0,b3x0y0]
   ·obtain b4x0y0|b4x1y0:=a52
    ·obtain b5x0y0|b5x1y0:=a39
     ·exfalso;linarith only[a0,a11,a12,a14,a2,a25,a27,a34,a41,a45,a57,a60,a8,b2x3y0,b3x1y0,b4x0y0,b5x0y0]
     ·exfalso;linarith only[a0,a1,a11,a12,a13,a25,a27,a34,a41,a45,a5,a57,a60,a7,a8,b3x1y0,b4x0y0,b5x1y0]
    ·obtain b5x0y0|b5x1y0:=a39
     ·exfalso;linarith only[a0,a12,a13,a2,a25,a27,a33,a57,a6,a60,a8,b1x1y0,b2x3y0,b3x1y0,b4x1y0,b5x0y0]
     ·exfalso;linarith only[a0,a10,a12,a13,a2,a25,a27,a34,a57,a60,a61,a8,b2x3y0,b3x1y0,b4x1y0,b5x1y0]
  ·obtain b3x0y0|b3x1y0:=a39
   ·exfalso;linarith only[a0,a12,a14,a2,a25,a27,a30,a4,a56,a57,a59,a6,a60,a8,b2x4y0,b3x0y0]
   ·exfalso;linarith only[a0,a10,a12,a13,a2,a25,a27,a30,a4,a56,a57,a59,a60,a61,a8,b2x4y0,b3x1y0]

theorem uAu7 (ft:Frame 5 0 i b v k r e w g a z u n D)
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
 (cuts:ush i r e w g a z u D χ) :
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

set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
open ucl
variable {d₁ d₂ middle:ℤ}
namespace FC75A
open ugQ
private def tbl : Lean.RArray Formula := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3)))))) (.branch 7 (.leaf (.le (.num 0) (.var 4))) (.branch 8 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.var 6))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 3))) (.mulL (-2) (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 3)) (.mulL (2) (.var 7)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.var 8) (.var 0)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.add (.var 10) (.mulL (-32) (.var 11))))) (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.mulL (32) (.var 11)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.var 6) (.mulL (-32) (.var 12))))) (.branch 17 (.leaf (.le (.num 0) (.add (.neg (.var 6)) (.mulL (32) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.var 11) (.neg (.var 12))) (.mulL (-2) (.var 13)))))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 11))) (.var 12)) (.mulL (2) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 8) (.neg (.var 4))) (.var 9)) (.var 6)) (.neg (.var 14)))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.var 4)) (.neg (.var 9))) (.neg (.var 6))) (.var 14)))) (.leaf (.le (.num 0) (.add (.num 1) (.var 15)))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.var 3) (.var 14)) (.mulL (-8) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 14))) (.mulL (8) (.var 16)))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.var 15)) (.neg (.var 14))) (.mulL (8) (.var 16))))) (.branch 26 (.leaf (.le (.num 0) (.add (.add (.var 17) (.mulL (-2) (.var 12))) (.mulL (-2) (.var 13))))) (.leaf (.le (.num 0) (.var 18))))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.add (.add (.var 4) (.var 0)) (.mulL (-2) (.var 18))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 19)))))) (.branch 30 (.leaf (.le (.num 0) (.add (.var 20) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.neg (.var 20)) (.mulL (2) (.var 21))))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 20)) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 3))) (.neg (.var 9))) (.mulL (2) (.var 10))) (.neg (.var 15))) (.var 6)) (.var 5)) (.neg (.var 14))) (.mulL (4) (.var 18))) (.neg (.var 19)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 3))) (.neg (.var 9))) (.var 10)) (.var 6)) (.var 5)) (.neg (.var 20))) (.mulL (4) (.var 18))) (.neg (.var 19))))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 3)) (.var 9)) (.neg (.var 10))) (.neg (.var 6))) (.neg (.var 5))) (.var 20)) (.mulL (-4) (.var 18))) (.var 19))) (.le (.num 0) (.add (.add (.add (.var 10) (.neg (.var 15))) (.neg (.var 14))) (.var 20))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 3)) (.var 9)) (.mulL (-2) (.var 10))) (.var 15)) (.neg (.var 6))) (.neg (.var 5))) (.var 14)) (.mulL (-4) (.var 18))) (.var 19))) (.le (.num 0) (.add (.add (.add (.neg (.var 10)) (.var 15)) (.var 14)) (.neg (.var 20)))))) (.leaf (.le (.num 0) (.var 10))))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.neg (.var 10)))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 9))) (.var 0))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.var 9)) (.le (.num 0) (.add (.var 8) (.var 9))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 4))) (.le (.num 0) (.neg (.var 9)))))))) (.branch 42 (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 8) (.neg (.var 4))) (.var 9)) (.var 15))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.var 4)) (.neg (.var 9))) (.var 15))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 0))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.var 0)) (.neg (.var 2)))))) (.branch 44 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.add (.add (.var 8) (.var 9)) (.var 0)))))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.mulL (2) (.var 14))) (.mulL (-16) (.var 16))) (.var 22)))) (.leaf (.le (.num 0) (.add (.num 2) (.var 22))))) (.branch 48 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.var 15)) (.var 14)) (.mulL (-8) (.var 16))))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-3) (.var 23))))))) (.branch 51 (.branch 50 (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-4) (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.var 8) (.var 0)) (.mulL (-2) (.var 23)))))) (.branch 52 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (-3) (.var 23))))) (.branch 53 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 3))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-12) (.var 8))) (.mulL (-11) (.var 4))) (.mulL (7) (.var 3))) (.mulL (13) (.var 9))) (.mulL (7) (.var 10))) (.mulL (-16) (.var 0))) (.mulL (-16) (.var 1))) (.mulL (16) (.var 2))) (.mulL (-4) (.var 15))) (.mulL (-120) (.var 17))) (.mulL (-16) (.var 6))) (.mulL (-9) (.var 5))) (.mulL (-3) (.var 20))) (.mulL (-36) (.var 18))) (.mulL (9) (.var 19))) (.mulL (-4) (.var 22))) (.mulL (62) (.var 23)))))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 13)))) (.le (.num 0) (.var 13)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 22)))) (.le (.num 0) (.add (.num 1) (.var 22)))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 16)))) (.le (.num 0) (.var 16)))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))))) (.branch 60 (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 1)) (.var 8)))))) (.branch 61 (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 1)) (.var 21))))) (.branch 62 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 20)))) (.le (.num 0) (.var 20)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 21)))) (.le (.num 0) (.var 21))))) (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 8)))) (.le (.num 0) (.var 8)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 22)))) (.le (.num 0) (.var 22)))))) (.branch 69 (.branch 68 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 15)))) (.le (.num 0) (.var 15)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 14)))) (.le (.num 0) (.var 14))))) (.branch 70 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 15))))) (.branch 71 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 40 (.step 32 (.step 33 (.step 55 (.step 56 (.sum 22 20 0xa601c004c6a015198524640651881245c06d1621c4560861403ec4803e1000dc3e0650e056c3414d0b862c2826d040434080d10184d402) (.step 41 (.step 39 (.sum 20 17 0x6007001c6a094681f4600645ab445610052180501804e0844a2a44804842120400642810c101840210400) (.sum 20 16 0x1c6a06466194600645cb4456180500604f0b04e2a4480484212040124281cc10034081e40206400)) (.step 41 (.step 42 (.step 57 (.sum 20 18 0xe0726007001c6a1f4600645ab44561005418052180501844a2a4480484212040064280741410c101840618402) (.sum 20 17 0x1207201c6a08466174600645cb4456140502a44804842120400442a12428094121cc100c4080840420402)) (.sum 12 3 0x854852c04)) (.step 42 (.step 39 (.step 58 (.step 57 (.sum 20 17 0xe0726007001c6a1f4600645ab445610054180501804e1844a2a4480484212040064280741410c1018402) (.sum 21 18 0x450e88007201a35041198458c40c45cb422b0a0140a889009042120200210a848850404121ca081190202080840402)) (.step 57 (.sum 20 20 0x12074560726007001c6a1f4600645ab445646054060500604e2a44a064480484212438484340c4262b41410c101240618402) (.sum 20 17 0x1207201c6a08466174600645cb4456140502a44804842120400442a12428094121cc100c4080840420402))) (.sum 20 16 0x1c6a06466194600645cb4456180500604f0b04e2a4480484212040124281cc10034081e40206400)) (.step 59 (.sum 23 20 0x3ae0ed5601c018c3700946a1a88d02e91982ae2d4384564240a80ec1482a82807444a10c89006c1081882003b4381d88681e909a3520214a402) (.step 57 (.sum 20 21 0x1c0761e0720206e01c6a1f4600845ab445618054040520405022448048420e0400443810434104300e4280f4141cc101840230400) (.sum 20 18 0x1207201c6a08466174600445e0645cb4456140502a44804842120400442e12428094121cc10084080840420402))))))) (.step 60 (.step 56 (.sum 22 20 0xa601c01206e0131a8054661491901946206d1621c4560861403ec4803e1000dc3e0650e056c3414d0b862c2826d040434080d10184d402) (.step 41 (.step 39 (.sum 20 17 0x6007001c6a094681f4600645ab445610052180501804e0844a2a44804842120400642810c101840210400) (.sum 20 16 0x606e01c6a0646619460b4456180500604f0b04e2a4480484212040124281cc10034081e40206400)) (.step 41 (.step 42 (.step 57 (.sum 20 18 0xe0726007001c6a1f4600645ab44561005418052180501844a2a4480484212040064280741410c101840618402) (.sum 20 18 0x120720606e01c6a08466174600445eb4456140502a44804842120400442e12428094121cc10084080840420402)) (.sum 12 3 0x854852c04)) (.step 42 (.step 57 (.sum 20 20 0xc0786e0726007001c6a1f4600645ab44565805418052060503044a0a8420643c18438604340c4263741416c101840618402) (.sum 20 18 0x120720606e01c6a08466174600445eb4456140502a44804842120400442e12428094121cc10084080840420402)) (.step 59 (.sum 21 21 0x30782b83b1801c0038d41cc680fa33019169688ac6a85409c29018140098900604200e1e04f0e09c8680c4260660c0490420180843c02) (.sum 20 17 0x50760606e01c6a03c661bc60b44560a0541805008c4a2a4480484212040124281cc10034081bc020f400)))))) (.sum 20 16 0x90780606e01c6a014661e460b4456138500644a25c480d84004c3a0dc280541818410034081e402))) (.step 55 (.step 56 (.sum 22 20 0xa601c004c6a015198524640651881245c06d1621c4560861403ec4803e1000dc3e0650e056c3414d0b862c2826d040434080d10184d402) (.step 41 (.step 39 (.sum 20 17 0x6007001c6a094681f4600645ab445610052180501804e0844a2a448048420d8400642810c101840210400) (.sum 20 16 0x1c6a06466194600645cb4456180500604f0b04e2a448048420d840124281cc10034081e40206400)) (.step 41 (.step 42 (.step 57 (.sum 20 18 0xe0726007001c6a1f4600645ab44561005418052180501844a2a448048420d840064280741410c101840618402) (.sum 20 18 0x1207201c6a08466174600445e0645cb4456140502a448048420d8400442e12428094121cc10084080840420402)) (.sum 12 3 0x854852c04)) (.step 42 (.step 62 (.step 39 (.sum 20 16 0x707c6007001c6a1f4600645ab445609054180501804e1844a2a448048420d8400642810c1018402) (.sum 12 2 0x87c84e)) (.step 57 (.sum 13 4 0x43e41c90a8c14) (.sum 20 18 0x1207201c6a08466174600445e0645cb4456140502a448048420d8400442e12428094121cc10084080840420402))) (.step 59 (.sum 23 20 0x3ae0ed5601c018c3700946a1a88d02e91982ae2d4384564240a80ec1482a82807444a10c89006c1080b02003b4381d88681e909a3520214a402) (.step 57 (.sum 20 21 0x1c0761e0720206e01c6a1f4600845ab44561805404052040502244804842098400443810434104300e4280f4141cc101840230400) (.sum 20 18 0x1207201c6a08466174600445e0645cb4456140502a448048420d8400442e12428094121cc10084080840420402))))))) (.step 56 (.sum 22 20 0xa601c01206e0131a8054661491901946206d1621c4560861403ec4803e1000dc3e0650e056c3414d0b862c2826d040434080d10184d402) (.step 41 (.step 39 (.sum 20 17 0x6007001c6a094681f4600645ab445610052180501804e0844a2a448048420d8400642810c101840210400) (.sum 20 16 0x606e01c6a0646619460b4456180500604f0b04e2a448048420d840124281cc10034081e40206400)) (.step 41 (.step 42 (.step 57 (.sum 20 18 0xe0726007001c6a1f4600645ab44561005418052180501844a2a448048420d840064280741410c101840618402) (.sum 20 18 0x120720606e01c6a08466174600445eb4456140502a448048420d8400442e12428094121cc10084080840420402)) (.sum 12 3 0x854852c04)) (.step 42 (.step 57 (.step 39 (.sum 20 17 0xe0726007001c6a1f4600645ab445610054180501804e1844a2a448048420d840064280741410c1018402) (.sum 13 4 0x839215109cc14)) (.sum 20 18 0x120720606e01c6a08466174600445eb4456140502a448048420d8400442e12428094121cc10084080840420402)) (.step 59 (.sum 21 20 0x3883b3001c0068d42d4681c633017180188b5684564602a06c1482a0a012c4a0f224024108368706c43407a130850427c80868c02) (.sum 20 17 0x50760606e01c6a03c661bc60b44560a0541805008c4a2a448048420d840124281cc10034081bc020f400)))))))) (.step 33 (.step 34 (.step 41 (.step 54 (.sum 23 20 0xe400d80071a807a340064660248c40051800322e0b445602c0a401814001225016c460090840490e02421a39042403983c0730700f201004400) (.step 59 (.step 38 (.step 56 (.sum 24 20 0x87007000cc6a00646613ec6401e46203245c027c585dc45603205006a84c0aa44805284007843e01e43810e42e10e428183c101094080b04060ce402) (.step 63 (.step 64 (.sum 21 21 0x1280800403b1001c0028d40446606631011168f08ac2c052020280411182e0848043e4a21e0810e01084c1f41009e070990282880404400) (.sum 13 3 0x42010fcc3a)) (.sum 20 20 0x1207e0c076600703006c01c6a094681f4600645a9c4560c052060500644a184480d840184320c42601c20064180240c1e402))) (.step 56 (.sum 25 20 0x8103b4a401c00378d401d466152a3201091880dc8b8ce445603702805441302ec8900b584008421f01090e04a485c2524281aa608091d02028880c1d5402) (.step 63 (.step 64 (.sum 21 21 0x1280800403b1001c0028d40446606631011168f08ac2c052020280411182e0848043e4a21e0810e01084c1f41009e070990282880404400) (.sum 13 3 0x42010fcc3a)) (.sum 20 20 0x1207e0c076600703006c01c6a094681f4600645a9c4560c052060500644a184480d840184320c42601c20064180240c1e402)))) (.step 63 (.step 62 (.step 64 (.sum 15 11 0x1420083e0c6810a43118421243e587830e06080c0e) (.sum 13 3 0x42010fcc3a)) (.step 61 (.sum 22 19 0x6a07c0ca1e8020760151a8144660fb1881345c00516a5845607814812050111120210400c10f80c4380090c02f41019100814400) (.step 64 (.sum 20 18 0xd80800b87a0146a044660cc620445c784561c05204050084460f0426043e6c43c184381f4101640a1440204400) (.sum 13 3 0x42010fcc3a)))) (.step 39 (.sum 20 16 0x1207e0c07601c6a1f4600645cb445607052060501804e0544a184480d8400ac10034081840213400) (.sum 20 15 0x1207e01c6a06466194600645cb4456060500604f0b04e184480d8400ac10034081e40206400))))) (.step 41 (.step 54 (.sum 22 21 0x24006c0031a8034660171880145c0051683c45601312806c4600410800c3e0170e015c340090c1204240250780941c00b02805c060270100b402) (.step 56 (.sum 19 20 0x980e0031a8563202c62048b80d161e22b02852040a017120102003c3e058701b0d04e1709c281f82021020420308402) (.step 65 (.step 64 (.sum 21 21 0x60082940401001c0028d40fc620222d1e1158080a0104460b8212010f92887820438042130c10603e82010c0e1320520101a6080840402) (.sum 20 21 0x1008224080600703006c01c6a0946808466174600645a9c456060501044a184480d8401243a184320c42601c20104061840420402)) (.step 42 (.step 63 (.step 64 (.sum 18 19 0x2b080031a8346617188145c0516bc4560a1504c4a0b1201042590f95c3c170e02430250405c0627010b402) (.sum 13 3 0x42010fcc3a)) (.step 57 (.sum 20 17 0xc0821207e0e07201c6a1f4600645cb44560405424052060500c44a184480d840074140ac101840618402) (.sum 20 16 0x1207e1207201c6a08466174600645cb445602050184480d8400442a094120ac100c4080840420402))) (.sum 12 3 0x854852c04))))) (.step 63 (.step 42 (.step 64 (.sum 18 19 0x2b080031a8346617188145c0516bc4560a1504c4a0b1201042590f95c3c170e02430250405c0627010b402) (.sum 13 3 0x42010fcc3a)) (.step 64 (.sum 18 19 0x2b080031a8346617188145c0516bc456161504c4a0b1201042590f95c3c170e02430250402c0a27010b402) (.sum 13 3 0x42010fcc3a))) (.step 42 (.step 56 (.sum 22 20 0xbc1fa980700131a805466149190194620491701b4588711581d448048110218400650e06443414d0b8414281e7040434080d10184d402) (.step 57 (.sum 20 19 0x6e0726007001c6a1f4600645ab445658054180523044a0644606044048421843860434124263741410c101840618402) (.sum 20 16 0x1207e1207201c6a08466174600645cb445602050184480d8400442a094120ac100c4080840420402))) (.step 59 (.sum 20 19 0x307e3307601c6a10c681f4660645cb4456468541385201850048440184213c384e43404c2600c1819c10acc0437c02) (.step 57 (.sum 22 20 0xd01f8360760c81c804c6a1751800945c02516a1c456120150020520511284644809a100024380210d01243006505021c101210087c400) (.sum 20 16 0x1207e1207201c6a08466174600645cb445602050184480d8400442a094120ac100c4080840420402))))))) (.step 41 (.step 54 (.sum 23 20 0xe400d80071a807a340064660248c40051800322e0b445602c0a401814001225016c460090840490e02421a39042403983c0730700f201004400) (.step 63 (.step 56 (.sum 22 20 0xa601c004c6a015198524640651881245c06d1621c4560481402f44803e1001d43e0650e04743414d0b85342822f040434080d10184d402) (.step 59 (.step 64 (.sum 21 21 0x1280800403b1001c0028d40fc620222d1e1158580a4040500822305c1090087c9443c1021c021098088301f410086070990282880404400) (.sum 13 3 0x42010fcc3a)) (.step 39 (.step 64 (.sum 20 19 0xd8080080760146a0fc620445c7845620052040501004e084460f0426043e6c43c184381f41008c0e1640a1040210400) (.sum 13 3 0x42010fcc3a)) (.step 42 (.sum 19 17 0x87e028d41119866310445cf08ac2a15020281084f1709c0f1201c210cc38648684f040a20104400) (.sum 22 19 0x1e007001f1a81246220d1801e45ae11158780540781408a04f16c138664480c61004843e0490e03c42602b0403f40a1e1008f0400))))) (.step 56 (.sum 22 20 0xbc1fa980700131a805466149190194620491701b4588711581d4480481100f8400650e06443414d0b8414281e7040434080d10184d402) (.step 39 (.sum 20 19 0x1207e600703006c01c6a094681f4600645a9c45610052060501804e0844a184480d840184320c42601c201840210400) (.sum 20 16 0x1807e01c6a06466194600645cb44560604f0b04e12448060440d8400642604c10034081e40206400))))) (.step 41 (.step 54 (.sum 22 21 0x24006c0031a8034660171880145c0051683c45601312806c4600410800c3e0170e015c340090c1204240250780941c00b02805c060270100b402) (.step 56 (.sum 19 20 0x980e0031a8563202c62048b80d161e22b02852040a017120102003c3e058701b0d04e1709c281f82021020420308402) (.step 65 (.step 63 (.step 64 (.sum 21 21 0x60082940401001c0028d40fc620222d1e1158080a0104460b8212010f92887820438042130c10603e82010c0e1320520101a6080840402) (.sum 13 3 0x42010fcc3a)) (.sum 20 20 0x100821207e600703006c01c6a0946808466174600645a9c456060501044a184480d840184320c42601c20104061840420402)) (.step 42 (.step 63 (.step 64 (.sum 18 19 0x2b080031a8346617188145c0516bc4560a1504c4a0b1201042590f95c3c170e02430250405c0627010b402) (.sum 13 3 0x42010fcc3a)) (.step 57 (.sum 20 17 0xc0821207e0e07201c6a1f4600645cb44560405424052060500c44a184480d840074140ac101840618402) (.sum 20 17 0x1207e1207201c6a08466174600445e0645cb445602050184480d8400442e094120ac10084080840420402))) (.sum 12 3 0x854852c04))))) (.step 62 (.step 56 (.sum 15 9 0x87c80e031606170c28182030206030c04) (.sum 20 18 0x5807c6007001c6a214681f4600645ab4456180523044a06446060440a84218438604341242610c101840618402)) (.step 42 (.step 57 (.sum 13 4 0x43e41c90a8c14) (.step 64 (.sum 18 19 0x2b080031a8346617188145c0516bc4560a1504c4a0b1201042590f95c3c170e02430250405c0627010b402) (.sum 20 18 0x240801207201c6a08466174600445e0645cb445602050184480d8401243a0442e094120ac10084080840420402))) (.step 56 (.sum 19 20 0x980e0031a8563202c62048b80d161e22b08054040a017120102003c3e058701b0d04e1709c281f82021020420102c00) (.step 55 (.step 57 (.step 59 (.sum 22 20 0x1e81f1030767601c00586e0191a8404681f11981dc5ab41159140540441481805013d120250400dd0f8114380350d03b426a91010dc402) (.step 64 (.sum 15 14 0x2840207210a821486250c46108490f961e0c3828283040e050c04) (.sum 20 18 0x240800e07c060761207201c6a06466194600345c0345ab4456184480d8401243a06430094140ac101e40206400))) (.step 64 (.sum 18 19 0x2b080031a8346617188145c0516bc456161504c4a0b1201042590f95c3c170e02430250402c0a27010b402) (.sum 20 17 0x240801207201c6a08466174600645cb445602050184480d8401243a0442a094120ac100c4080840420402))) (.step 57 (.step 59 (.sum 21 18 0x6a0f8468760503700b1a8028d01a466136324b1158990a80605205028089120210801843e0321c05f0411980842402) (.step 67 (.step 63 (.step 64 (.sum 15 14 0x2840207210a821486250c46108490f961e0c3828283040e050c04) (.sum 13 3 0x42010fcc3a)) (.sum 20 17 0x60861207e1407c060761e07201c6a06466194600645ab4456184480d8400c4300f4140ac101e40206400)) (.step 64 (.sum 15 14 0x2840207210a821486250c46108490f961e0c3828283040e050c04) (.sum 20 17 0x6086240800807c06076060720606e01c6a0646619460b4456184480d8401243a034140ac101e40206400)))) (.step 64 (.sum 18 19 0x2b080041b80c6a0d1985c620516bc456161504c4a0b1201042590f95c3c170e02430250402c0a27010b402) (.sum 20 18 0x24080120720606e01c6a08466174600245eb445602050184480d8401243a02430094120ac100c4080840420402)))))))))) (.step 66 (.step 56 (.sum 22 20 0xa601c004c6a015198524640651881245c06d1621c4560481402f44803e1001d43e0650e04743414d0b85342822f040434080d10184d402) (.step 41 (.step 39 (.sum 20 17 0x6007001c6a094681f4600645ab445610052180501804e0844a2a448120420d8400642810c101840210400) (.sum 20 16 0x1c6a06466194600645cb4456180500604f0b04e2a448120420d840124281cc10034081e40206400)) (.step 41 (.step 42 (.step 57 (.sum 20 18 0xe0726007001c6a1f4600645ab44561005418052180501844a2a448120420d840064280741410c101840618402) (.sum 20 18 0x1207201c6a08466174600445e0645cb4456140502a448120420d8400442e12428094121cc10084080840420402)) (.sum 12 3 0x854852c04)) (.step 42 (.step 57 (.step 39 (.sum 20 17 0xe0726007001c6a1f4600645ab445610054180501804e1844a2a448120420d840064280741410c1018402) (.sum 13 4 0x839215109cc14)) (.sum 20 18 0x1207201c6a08466174600445e0645cb4456140502a448120420d8400442e12428094121cc10084080840420402)) (.step 55 (.step 59 (.sum 23 20 0x3ae0ed5601c018c3700946a1a88d02e91982ae2d4384564240a80ec1482a82807444a10c8900c41080b02003b4381d88681e909a3520214a402) (.step 57 (.sum 20 21 0x1c0761e0720206e01c6a1f4600845ab4456180540405204050224480e042098400443810434104300e4280f4141cc101840230400) (.sum 20 18 0x1207201c6a08466174600445e0645cb4456140502a448120420d8400442e12428094121cc10084080840420402))) (.step 59 (.sum 22 20 0x42210c90767201c00346a1391a03e466073169684563901501b0520541401844a0791200904206d0e06c4340c10981641881101084402) (.sum 20 17 0x50760606e01c6a03c661bc60b44560a0541805008c4a2a448120420d840124281cc10034081bc020f400))))))) (.sum 20 15 0x608401c6a014661e460b4456180500644a2a448120420d84012428054181cc10034081e402)))) (.step 32 (.step 54 (.sum 26 23 0x200006c00211a8039c64009118804f460005917000a45a0f01158009050009010001843e00910e007843400510c002742a00910a1000424020107808041c005d060025c160091018097402) (.step 34 (.step 33 (.step 67 (.step 39 (.step 42 (.step 56 (.sum 22 20 0x6301c004c6a0ef190284620491721c456083120008400370f82843824b0d012c3007d0b8324280210601cc161e7040254080a101850402) (.sum 20 22 0x2d086d4070f006c0146a0f4640846212c5e0445a33054228500804e0c448030420404008438204347843216c2607c20094160840610402)) (.step 55 (.step 41 (.step 56 (.sum 23 20 0x6e00e00291a8092330c24640598c40a11725822b0580540040a41191200f21f05a4382948681b90b81421506e42821c8200b7038142040b2402) (.sum 22 20 0x2c021aac07012e1b804c6a015198524640651885dc5a06d1621c4560d0150798501311200d842074100194381910d065c300e30984d402)) (.step 41 (.sum 12 3 0x854852c04) (.step 56 (.sum 23 20 0x6300e00251a8082330b046404f8c40911721c22b0500540510a41051200082001b43e0a08704950d031a1702542a0c88503cd04012a040a0402) (.sum 23 20 0x33810d5601c05303700946a0208cc2c119013e310ca45a8708ac140150144290f30500b889006c1080e0200504382808683a50c047a130a0402)))) (.step 56 (.sum 23 20 0x6300e00901b804a350104661608c809f18a1c22b0500540828900041000da1f05043824a8680950c01f2170644281e68200a3038252040a0402) (.step 59 (.step 63 (.step 64 (.sum 22 21 0x580867a02000546a0c119829c6205116a5845610015034050040110030424010f8f443c1010e0284300410985341005b0380e40a2c101080402) (.sum 13 3 0x42010fcc3a)) (.sum 18 17 0x187e1e1da0070031a834683f190245a15163c456321506850331204840030a04410130108402)) (.step 57 (.sum 19 21 0x248863f0ec781c80a350fc62088b5e1158d0281004e0c88c1a1101a1f0fc3876868210c036130f4142082053028820110400) (.sum 19 21 0x5086180e4b01c00a35154640a8c41116bc22b05054150a02c1387a24040400687c150e08a1a02c300384c19048560810402)))))) (.step 56 (.sum 21 19 0x3701c0058d40cc6410631029172588ac1284f016230281100f87c20c383d61a06f0b82385006c180b20b10f0401c80c2ec02) (.step 42 (.sum 20 20 0x17086980700146a044660cc620b45e0445a78456288540f8501084f0b84e0344800844030420cc383243413c261440204400) (.step 57 (.sum 13 4 0x8392139828c0a) (.sum 19 20 0xa10c841c960380146a1f8c41116bc22b100543f09e1911834220343e1f870ed0d016180c426218242b040820120400))))) (.step 55 (.step 56 (.sum 23 20 0x4a10cc601c004a350b04640678c40911721c22b04144800208006d0f82821c1254340c685c1910a00820c0f341003981c095020282030a0402) (.sum 18 16 0x2021b0070041b80c6a0d1a024660919074600d16bc456391201842181003c1009028a402)) (.step 38 (.step 39 (.step 56 (.sum 19 20 0xa10d601c020370146a308c80f18bc22b0804e12890041001a1f084383a8682d0b862141b4100981c15020420310402) (.sum 18 15 0x8086801c00c6a0d1a0846415180245af1158804e391201842181002428170408402)) (.step 42 (.sum 19 17 0x4086080dc051a8223304464158c5e1158442a0a84f1309c171200c2101c3e15870a30d08e0814402) (.sum 20 19 0x150860606e01c6a214640346205460b4456180540704e0604c24448048420f040034380c4340f4281cc10184020f400))) (.step 56 (.sum 22 20 0x7a2198c0700481b804c6a02d1984346407118a1c45606c13038c480321000dc3e0710e062c340c70b83e4281e70401ec0807101853402) (.step 39 (.sum 18 15 0x8086801c00c6a0d1a0846415180245af1158804e391201842181002428170408402) (.sum 20 19 0x18886840700246a084660846401c621a4600845af04560184f0c84e2f448108400643e01c3800c2c0fc100e40a28402)))))) (.step 67 (.step 39 (.step 42 (.step 56 (.sum 22 20 0x6301c004c6a0ef190284620491721c456083120008400370f82843824b0d012c3007d0b8324280210601cc161e7040254080a101850402) (.sum 20 22 0x2d086d4070f006c0146a0f4640846212c5e0445a33054228500804e0c448030420104008438204347843216c2607c20094160840610402)) (.step 55 (.step 41 (.step 56 (.sum 23 20 0x6e00e00291a8092330c24640598c40a11725822b0580540040a41191200f21f05a4382948681b90b81421506e42821c8200b7038142040b2402) (.sum 22 20 0x2c021aac07012e1b804c6a015198524640651885dc5a06d1621c4560d0150798501311200d84203e100194381910d065c300e30984d402)) (.step 41 (.sum 12 3 0x854852c04) (.step 56 (.sum 23 20 0x6300e00251a8082330b046404f8c40911721c22b0500540510a41051200082001b43e0a08704950d031a1702542a0c88503cd04012a040a0402) (.sum 23 20 0x33810d5601c05303700946a0208cc2c119013e310ca45a8708ac140150144290f30500b889006c108008200504382808683a50c047a130a0402)))) (.step 56 (.sum 23 20 0x6300e00901b804a350104661608c809f18a1c22b0500540828900041000da1f05043824a8680950c01f2170644281e68200a3038252040a0402) (.step 59 (.step 63 (.step 64 (.sum 22 21 0x580867a02000546a0c119829c6205116a584561001503405004c110030424010f8f443c1010e0284300410985341005b0380e40a2c101080402) (.sum 13 3 0x42010fcc3a)) (.sum 18 17 0x187e1e1da0070031a834683f190245a15163c456321506850331204840030a04410130108402)) (.step 57 (.sum 19 21 0x248863f0ec781c80a350fc62088b5e1158d0281004e0c88c1a1101a1f0fc3876868210c036130f4142082053028820110400) (.sum 19 21 0x5086180e4b01c00a35154640a8c41116bc22b05054150a02c1387a24040400687c150e08a1a02c300384c19048560810402)))))) (.step 56 (.sum 21 19 0x3701c0058d40cc6410631029172588ac1284f016230281100f87c20c383d61a06f0b82385006c180b20b10f0401c80c2ec02) (.step 42 (.sum 20 20 0x17086980700146a044660cc620b45e0445a78456288540f8501084f0b84e0344803844030420cc383243413c261440204400) (.step 57 (.sum 13 4 0x8392139828c0a) (.sum 19 20 0xa10c841c960380146a1f8c41116bc22b100543f09e1911834220343e1f870ed0d016180c426218242b040820120400))))) (.step 55 (.step 56 (.sum 23 20 0x4a10cc601c004a350b04640678c40911721c22b04144800208006d0f82821c1254340c685c1910a00820c0f341003981c095020282030a0402) (.sum 18 16 0x2021b0070041b80c6a0d1a024660919074600d16bc456391201842121003c1009028a402)) (.step 38 (.step 39 (.step 56 (.sum 19 20 0xa10d601c020370146a308c80f18bc22b0804e12890041001a1f084383a8682d0b862141b4100981c15020420310402) (.sum 18 15 0x8086801c00c6a0d1a0846415180245af1158804e391201842121002428170408402)) (.step 42 (.sum 19 18 0x20430406e028d41119822320ac62f08ac2215054278984e0b890061100c2101c3e15870a30d08e0814402) (.sum 20 19 0x150860606e01c6a214640346205460b4456180540704e0604c24448048420a840034380c4340f4281cc10184020f400))) (.step 56 (.sum 22 20 0x7a2198c0700481b804c6a02d1984346407118a1c45606c13038c480321000dc3e0710e062c340c70b83e4281e70401ec0807101853402) (.step 39 (.sum 18 15 0x8086801c00c6a0d1a0846415180245af1158804e391201842121002428170408402) (.sum 20 19 0x18886840700246a084660846401c621a4600845af04560184f0c84e2f448108400643e01c3800c2c0fc100e40a28402))))))) (.step 33 (.step 66 (.step 56 (.sum 22 20 0xa601c004c6a015198524640651881245c06d1621c4560751202184403e1002f43e0650e03543414d0b8414281e7040434080d10184d402) (.step 39 (.step 41 (.step 59 (.sum 19 12 0x1108041d840384006c028d0031680829014480284c810880a100141a) (.step 55 (.sum 20 18 0x11076b80700f86e01c6a1f46015c5ab445607052040501804e2a4480484212040144300542605c101840218400) (.step 64 (.sum 21 21 0x8848c0400841d8048d41f4620462d3c11583c0a42004e05224058108120807c43e4621e07d0e022860094281b2080290284080420400) (.sum 20 19 0x2808011076180700486e01c6a1f46001c5ab445607052040501804e164480f8440d8401443a0542605c101840218400)))) (.step 41 (.step 42 (.sum 19 19 0x1021300385006c018d40d1a04232054600c8b451158402a080501009c391200c21060405086419098161008402) (.sum 12 3 0x854852c04)) (.step 58 (.step 59 (.step 42 (.sum 23 20 0x8f109ee01c006a3501e4680568cc1cd1904aa3007bc5ac308ac38c150120290ac05024889009c1083c0200244381208681fd098122030fb402) (.sum 21 20 0x30421ec1d9800e001c6a1463407d198188b4b44564742a04e1480388c06044030210130f82787049c340f213063062a98084fc02)) (.step 55 (.sum 18 18 0x121db4070101b80c6a0f19084601916bc4560a140804e391201842181005c30030983410210084c00) (.step 57 (.sum 20 20 0x240763e0720606e01c6a1f460b44560c0520c0501804e1244804842060400c43830434064281f4141cc102840a1840218400) (.sum 22 20 0x222100307609c1d0940728001c00446a041198104640a91880f45e063169e04560881405e4480841000c43e00d0e01f42612904850402)))) (.step 42 (.sum 22 20 0x8421018874e401c00646a09b19855c600e516ad04561fa15047850015128774480481082f8400630e06243410b09818c0614b01086c02) (.step 55 (.sum 19 17 0x40070080dc031a81a34084640a8c019169e22b040501009c391200c210604008860090980e0808402) (.step 57 (.sum 20 20 0xc0740e0720606e01c6a2446407460b44560c0540c0500c04e1244804842060400c4383043406428074141cc101040a18402) (.sum 21 21 0x1e072400380081b8058d42c46402231045180108b52c4560202a0501404809c2e4480442204a1002087c044380321303d0481f82028402))))))) (.step 42 (.sum 20 20 0x5884980700146a0446606c620846009c5a7845617854098500a84f0984e0f448030420584006c381a4340dc261440204400) (.sum 21 20 0xc0424801c1e00d801c6a0fa30079168788ac180540c0278441385489004842090201e10c8308601242603e100250283080430400)))) (.step 39 (.step 62 (.step 56 (.sum 15 9 0x87c80e031606170c28182030206030c04) (.sum 18 16 0x8210807cc01c00c6a2d1a0846415180645ef1158205020138e4480610860400f0408402)) (.step 57 (.step 59 (.step 41 (.step 42 (.sum 13 4 0x43e41c90a8c14) (.sum 24 19 0x6e08421b07c1db07601bc6a02146802546626d464058462ce445612405410f0520f244810d84409f84016043e05843806e4260aac101dd402)) (.step 41 (.step 42 (.sum 13 4 0x43e41c90a8c14) (.sum 12 3 0x854852c04)) (.step 42 (.sum 13 4 0x43e41c90a8c14) (.sum 21 19 0x28210620f8478760163500d1a0388cc23c649622b13e150100a4164480c42203a1004087c084380521303f0412f80844402)))) (.sum 23 20 0x841084b01d865039010c6a0488c4495183de22b05405021009c3d91202f42207084012087c0910e0092140654141538201a102884201108400)) (.step 56 (.sum 19 20 0x4109301c006350ac64058c40d161e22b0284e0789010110102005c3e05870130d04e1707c281b820210202e0308402) (.sum 21 21 0xa0840f0391001c0058d42c46402231045180108bd2c456060280901385c89008844094200410f8088700242807a0905f0400880c28402)))) (.sum 21 18 0x1410802c6a052330211883e8c12c456090278541382c89018844074200810f8108700a42607e0800d028648040a400))) (.step 61 (.step 56 (.sum 25 20 0x27c3d41001c00328d40104660d8232027f1880c88b81004585dc22b03711201ea0880910400a021f01410e041085c1a4428151a0807a90202a080c1a0402) (.step 63 (.step 62 (.sum 15 7 0x21f883e407028d031786240842) (.step 41 (.sum 22 20 0x1a81f03287a2801c00546a0091a0144660fb1881445a96115820052111120210440841003043e0310e0144300510981b41019100814400) (.step 41 (.step 42 (.sum 15 6 0x43f407018bc41506240842) (.sum 12 3 0x854852c04)) (.sum 12 2 0x87a852)))) (.sum 18 16 0x141fa0070031a834680919824641d180245af1158305025120384412100342603040a402))) (.step 56 (.sum 22 20 0xa601c004c6a015198524640651881245c06d1621c4560751202184403e1002f43e0650e03543414d0b8414281e7040434080d10184d402) (.step 39 (.step 59 (.step 63 (.step 41 (.step 62 (.sum 15 7 0x21f883e407028d031786240842) (.step 42 (.sum 15 6 0x43f407018bc41506240842) (.sum 22 20 0x1b81f01087a2801d9340700171a826c68005198a946405916a944561501505c8520dd120318440841004243e0430e005c300dd09859402))) (.step 41 (.step 42 (.sum 15 6 0x43f407018bc41506240842) (.sum 12 3 0x854852c04)) (.step 42 (.sum 15 6 0x43f407018bc41506240842) (.sum 19 19 0x7e1da00380146a1e8d0451982e320445af08aca21504829040500e8900d0f84a1c214341084c21042e60221402)))) (.sum 18 16 0x141fa0070031a834680919824641d180245af1158305025120384412100342603040a402)) (.step 55 (.sum 18 18 0x121db4070101b80c6a0f19084601916bc4560a140804e391201842121005c30030983410210084c00) (.step 68 (.sum 21 20 0x1804405a1d9400e002c6a0ce32021188308c00a45a9622b0a01382c89018844074200810f8108701242815e0805d028508040ec00) (.sum 21 20 0x1c04406c1d8100e00b86e01a350691900a8c4264600062d5a1158560a03004e252240241082c080054380a21a0690986080416400)))) (.step 42 (.sum 20 20 0xe407001c6a0646601c621746010c5e0645ab44562b854060500784f0b84e27448048420c04001c38064340c4261e40206400) (.sum 20 21 0xa00709006c02c6a08462294600a45ae4456280543004f1f04e16448188440e8402043e08438484321e42604c201740a2840250400)))))))) (.step 33 (.step 34 (.step 62 (.step 54 (.sum 24 21 0x2207c98006c00246a01446800246601c46400fc6200845c0f045600805001644a01e4460060420184380604344c042402641e02641c008c0e018406022402) (.step 56 (.sum 15 9 0x87c80e031606170c28182030206030c04) (.step 64 (.sum 15 13 0x508030f831a06250c46108490f961e0c38182030386030c04) (.sum 20 19 0x240800407c600703006c01c6a0946806466194600645a9c456060500644a184480d8401243a184320c42601c201e402)))) (.step 41 (.step 56 (.sum 22 20 0xa601c004c6a015198524640651881245c06d1621c456075120120440861002f43e0650e03543414d0b8414281e7040434080d10184d402) (.step 59 (.step 39 (.step 42 (.sum 19 20 0x360f84a1dba0380146a208c81f188222f0445af08ac60150d0291004e1189006100261f07c38338680b0b0761310402) (.sum 22 20 0x1b81f0820764d01c005c6a09b1a0074661fd19010c6205916a944560f0150568520dd120108440c61004243e0430e005c300dd0985f402)) (.sum 22 20 0x2081d9340700171a8074661fd19010c6205916a9445615a13c9484e0dd120108440c61004243e0430e005c300dd09826c0a0f10185f402)) (.step 57 (.step 61 (.sum 22 20 0x1301f03287a0801d8180700151a8144660fb1881045c01116a5845603c140444480841003043e0310e00543000d0982c41019100814400) (.step 64 (.sum 15 12 0xa10021e88390852188c210921f2c3c18703050608140a) (.sum 20 19 0x2a0800807c060760607201c6a06466194600645cb4456030501544803044108401543a034260341407c101e40206400))) (.sum 22 20 0x1e81c9d807001f1a81e4660491886546007916b844560c01481d050199120318401210f8124380050c03b4260f50480bc102590081e400)))) (.step 41 (.step 56 (.sum 19 20 0x980e0031a8563202c62048b80d161e22b028520789008110202005c3e05870130d04e1707c281b82021020420308402) (.step 42 (.step 57 (.sum 13 4 0x43e41c90a8c14) (.step 58 (.step 59 (.sum 21 21 0x350760403a1e81c9780e002c6a10a33039188078bc0a45a9622b01a14044890108400c21f0190e02f84c3d41210a040ed0192e80849402) (.sum 22 19 0x500761061d0700720151a84dc620511725845625014814050031128444480841003043e0310e0384120bd0403640814101850402)) (.step 59 (.sum 21 21 0x510760303a1e81c9780e002c6a10a33071190078bc0a45a9622b01a14044890108400c21f0190e02f84c3d41210a0415d0196680849402) (.step 69 (.step 64 (.sum 22 19 0x1008a820200168740151a8304660a71881445c961158360540901401044804c1090043e4110f04043818d040404062c101080402) (.sum 21 19 0x120200360ec3807001a3501d1986e8c008c5c01e2d5a1158020a82f052060280c1120360802443a03a130390402880c37402)) (.step 64 (.sum 19 19 0x180200143a0146a108cc27188222e78456140a81014022250444806084c10f9821e0c4382682031018e20218402) (.sum 20 17 0x608a24080060760a07201c6a06466194600645cb445606052184480d8401243a054120ac10084081e402)))))) (.sum 12 3 0x854852c04))) (.step 54 (.sum 23 20 0x9800d80051a804233009c620088b81e11580142900405000889403d1180182100c43806086898109009a0f01341c0148140310180e202018402) (.step 56 (.sum 22 20 0xa601c004c6a015198524640651881245c06d1621c456075120120440861002f43e0650e03543414d0b8414281e7040434080d10184d402) (.step 55 (.step 59 (.step 42 (.step 57 (.sum 13 4 0x43e41c90a8c14) (.sum 25 23 0xc581d89880e4a9007002c8374b001b00288d418246600a63102a51680370a4050050088224021010018087c0304384b0219054909812c8402624120842040d1901901c8082c2402)) (.sum 22 20 0x1881f0f70768e01c01786e0191a8404681f11982fc5ab4115914054074148434480641002b43e0750e0494340610c047426a91010dc402)) (.step 64 (.sum 18 19 0x2b080081d80c6a0d1985c6209173c456081402c4a0b1201042590f95c3c170e09410130283c061f010b402) (.sum 20 19 0x270800507c060761807001c6a064661946004c5c01c5ab44560485016c48018440f04013c3a04c26064101e40206400))) (.step 57 (.step 59 (.step 42 (.sum 13 4 0x43e41c90a8c14) (.sum 22 20 0x1881f0bd8763e01c00486e0151a82546815d19818c6403f16a58456336150100520b1120140440c41004043e0410e033426767010a7402)) (.step 64 (.sum 15 14 0x2840207210a431286230842487cb0f061c1414182070286030c04) (.sum 20 19 0x2a0800807c06076060720606e01c6a0646619460b4456030501544803044108401543a034260341407c101e40206400))) (.step 58 (.sum 23 21 0x7f8744100e47001c01003700f46a0b88cc28f1880e22d7084560780a03311203182009043e0488700e10988220905541018c8100910185220214c402) (.step 70 (.step 42 (.step 59 (.sum 21 21 0x510760303a1e81c9780e002c6a10a33071190078bc0a45a9622b01a14044890108400c21f0190e02f84c3d41210a0415d0196680849402) (.sum 21 21 0x1008c0303b0181d00c0e4a007001635029198148c8234600522d4b1158240a81a050112240421003087c064380a21300d0480782032402)) (.step 64 (.sum 22 19 0x1008c820200168740501b80546a0c119829c62961158400540901401044804c1090043e4110f04043818d0403640a2c101080402) (.sum 19 19 0xc230c0400c072700e0021b80a3504466088c8391801e2d784560e0a04112048200c43a0e84c190480a0414402))) (.step 64 (.sum 20 20 0x63080100720606e01c6a0c4660dc6201460b44560605001c4a0ac483643e31c3c0dc38084121841002c0a0dc0625c0424402) (.sum 18 16 0x8230c080181c8206e031a82466091907460f1158844812100643a0d0483c1011020a402))))))))))) (.step 54 (.sum 22 21 0x20006c0031a80246800d198024640131880245c0f11580205000712804c460070f804c380430d1004240210780841c00702804c060230100b402) (.step 62 (.step 56 (.sum 15 9 0x87c80e031606170c28182030206030c04) (.step 64 (.sum 15 13 0x508030f831a06250c46108490f961e0c38182030386030c04) (.sum 20 19 0x240800407c600703006c01c6a0946806466194600645a9c456060500644a184480d8401243a184320c42601c201e402))) (.step 41 (.step 56 (.sum 22 20 0xa601c004c6a015198524640651881245c06d1621c4560751201204403e1002f43e0650e03543414d0b8414281e7040434080d10184d402) (.step 59 (.step 39 (.step 42 (.sum 19 20 0x360f84a1dba0380146a208c81f188222f0445af08ac60150d0291004e1189006100261f07c38338680b0b0761310402) (.sum 22 20 0x1b81f0820764d01c005c6a09b1a0074661fd19010c6205916a944560f0150568520dd120108440841004243e0430e005c300dd0985f402)) (.sum 22 20 0x2081d9340700171a8074661fd19010c6205916a9445615a13c9484e0dd120108440841004243e0430e005c300dd09826c0a0f10185f402)) (.step 57 (.step 61 (.sum 22 20 0x1301f03287a0801d8180700151a8144660fb1881045c01116a5845603c140444480841003043e0310e00543000d0982c41019100814400) (.step 64 (.sum 15 12 0xa10021e88390852188c210921f2c3c18703050608140a) (.sum 20 19 0x2a0800807c060760607201c6a06466194600645cb44560305015448030440d8401543a034260341407c101e40206400))) (.sum 22 20 0x1e81c9d807001f1a81e4660491886546007916b844560c01481d050199120318401210f8124380050c03b4260f50480bc102590081e400)))) (.step 41 (.step 56 (.sum 19 20 0x980e0031a8563202c62048b80d161e22b028520789008110102005c3e05870130d04e1707c281b82021020420308402) (.step 42 (.step 57 (.sum 13 4 0x43e41c90a8c14) (.step 59 (.sum 21 21 0x450763d0392f01c0058d42146608232019188078bc0a45a9622b01a14044890108400c21f0190e02f84c3d41210a0412d0194e80849402) (.step 58 (.sum 22 19 0x500761061d0700720151a84dc620511725845625014814050031128444480841003043e0310e0384120bd0403640814101850402) (.step 64 (.sum 19 19 0x180200143a0146a108cc27188222e78456140a81014022250444806084c10f9821e0c4382682031018e20218402) (.sum 21 19 0x120200360ec3807001a3501d1986e8c008c5c01e2d5a1158020a82f052060280c1120360802443a03a130390402880c37402))))) (.sum 12 3 0x854852c04))) (.step 59 (.step 42 (.step 56 (.sum 21 20 0x3c3b5101c0048d42f46403e31021170228b0f0456086240201101508018c3e03e1c0170d05185c20c281b2080950204080c20402) (.step 57 (.sum 13 4 0x43e41c90a8c14) (.sum 21 21 0x450763d0392f01c0058d42146608232019188078bc0a45a9622b01a14044890108400c21f0190e02f84c3d41210a0412d0194e80849402))) (.sum 19 20 0x280f86c1d80a350a466208c80f170062d784563c0a80c1485224030440c080310f81a1c014300684c1d041b2021a402)) (.step 63 (.step 64 (.sum 18 19 0x2b080081d80c6a0d1985c6209173c456081402c4a0b1201042590f95c3c170e09410130283c061f010b402) (.sum 13 3 0x42010fcc3a)) (.sum 20 17 0x1507e0507c0607601c6a06466194600645cb44560305015448030440d8400342607c10034081e40206400)))))))) (.step 39 (.step 71 (.step 34 (.step 56 (.sum 19 20 0xb11d301c006350ac64058c4091701a2c3c4561009c0f1201022040400b87c0b0e0261a09c2e0f85037040420408402) (.step 62 (.sum 18 18 0x28238a07c801c00c6a0d1a0246609190746009168a458f1158805039120604212100242817040a402) (.step 41 (.step 57 (.step 59 (.sum 18 20 0x1e238a07c321d9c070031a83c68091989c6407188245af1158685215120184412100643e070e00c3015098a402) (.step 64 (.sum 21 22 0x35010038076400390051a81f8c40445a3c22b0501402009c1f0441b8212810f9a887828438042180610a080828474100c6071790282080410400) (.sum 20 19 0x28080140760607201c6a1f4600645cb445604052040501804e16448020440f8401443a024260341408c101840218400))) (.sum 18 20 0x381ca0070031a8446215180245af1158c052201382448081102840110f84438310d064261d0481c10210088400)) (.step 41 (.sum 12 2 0x88e852) (.step 59 (.sum 19 20 0x5111c501f12c3b38070028d41d1a08a3305c64088b5e115818290a4480608824100621f034380286029099a20221402) (.step 57 (.sum 20 21 0x200762e07201c6a1f4600645ab445608052040501804e1a4480a0420584008438204340c4300a428174141cc101040a1840218400) (.sum 22 21 0x808e1081c9400700171a8604640211882746005916a944560b01405804e1a91201a0420a61002043e0210e0044300390982141208304058402))))))) (.step 56 (.sum 19 20 0xb11d301c006350ac64058c4091701a2c3c4561009c0f1201022020400b87c0b0e0261a09c2e0f85037040420408402) (.step 62 (.sum 18 18 0x28238a07c801c00c6a0d1a0246609190746009168a458f1158805039120604212100242817040a402) (.step 41 (.step 57 (.step 59 (.sum 18 20 0x1e238a07c321d9c070031a83c68091989c6407188245af115868521512018440c100643e070e00c3015098a402) (.step 64 (.sum 21 22 0x3721004b0765003900d1a8368c41a4600622d5a11581b0a03004e176240661099887cdcc3c0da1c0c10d83086019c282820a1270409a81430402) (.sum 20 19 0x28080140760607201c6a1f4600645cb445604052040501804e16448020440d8401443a024260341408c101840218400))) (.sum 18 20 0x381ca0070031a8446215180245af1158c052201382448081100840110f84438310d064261d0481c10210088400)) (.step 41 (.sum 12 2 0x88e852) (.step 55 (.sum 18 17 0x307cd01c0406e031a8846415180645af1158285020138e448181084840170c00c260d0408402) (.step 57 (.step 59 (.sum 22 20 0x3362386207c2f61d8f80700121b80546a0951a0574660631900fc5a961158100520b1120140440741004043e0410e033426431010a7402) (.sum 20 20 0x240763e0720606e01c6a1f460b44560c0520c0501804e1244806042018400c43830434064281f4141cc102840a1840218400)) (.sum 21 21 0x408e0f0392001c0040dc02c6a16232011188228c00845a9622b0501405009c2e4480502104a1002087c044380321303d0481f82028402)))))))) (.step 34 (.step 42 (.step 56 (.sum 19 20 0x980e0031a8563202c62048b80d161e22b0284e0789008110202005c3e05870130d04e1707c281b820210202e0308402) (.sum 19 17 0x40070018d40d1a0423205460088bc09169e22b08054080a02013872240604209080090980e0808402)) (.sum 12 3 0x88e854c04)) (.step 56 (.sum 19 20 0x980e0031a8563202c62048b80d161e22b0284e0789008110102005c3e05870130d04e1707c281b820210202e0308402) (.step 42 (.sum 19 17 0x40070018d40d1a0423205460088bc09169e22b08054080a02013872240604209080090980e0808402) (.sum 12 3 0x88e854c04))))) (.step 34 (.step 64 (.sum 20 21 0xbc0800246a084660146418c6207c5c00c5af04562004f1604e070446443e5e43c1943801430074262041000c0e1440a2840207400) (.sum 20 17 0x3008001c6a06466194600645cb44560604f0b04e1244806044138401843a0642604c10034081e40206400)) (.step 64 (.sum 22 21 0x1890800171a8134660ad19031c6200f17012c5aa511582584f0b613835c4803c108c643e3130f031c380950c00f42819d04001c0a0310186b402) (.sum 20 17 0x3008001c6a06466194600645cb44560604f0b04e12448060440d8401843a0642604c10034081e40206400)))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
 (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)≤d₁)
 (pay2:-2*((e+u)%8)≤d₂)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  8*((n+e)/8-((n+e)/8)%2)-2*e≤d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl:-(k-r+w)≤D ∨ k-r+w≤D) :
 0≤(12)*k+(11)*r+(-7)*e+(-13)*w+(-7)*g+(16)*i+(16)*b+(-16)*v+(4)*D+(3)*χ+(120)*d₁+(16)*z+(4)*d₂+(-24)*(2*c)+(-14)*c+(9)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0≤uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 have sz:uhd i v r w g=0:=by simp [uhd,g0]
 have mthree:=mid.three g0
 by_contra! bad
 have f0 : 0 ≤ i := by clear * - ii;omega
 have f1 : 0 ≤ b := by clear * - bn;omega
 have f2 : 0 ≤ v := by clear * - vn;omega
 have f3 : 0 ≤ (1)+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 ≤ e := by clear * - en;omega
 have f5 : 0 ≤ (1)+(-e) := by clear * - eu;omega
 have f6 : 0 ≤ r := by clear * - rn;omega
 have f7 : 0 ≤ a := by clear * - an;omega
 have f8 : 0 ≤ z := by clear * - zn;omega
 have f9 : 0 ≤ r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f10 : 0 ≤ (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f11 : 0 ≤ k+i := by clear * - ki;omega
 have f12 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f13 : 0 ≤ g+(-32)*(g/32) := by clear * - gd;omega
 have f14 : 0 ≤ (-g)+(32)*(g/32) := by clear * - gd;omega
 have f15 : 0 ≤ z+(-32)*(z/32) := by clear * - zd;omega
 have f16 : 0 ≤ (-z)+(32)*(z/32) := by clear * - zd;omega
 have f17 : 0 ≤ (g/32)+(-(z/32))+(-2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f18 : 0 ≤ (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f19 : 0 ≤ k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f20 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f21 : 0 ≤ (1)+D := by clear * - lo;omega
 have f22 : 0 ≤ e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f23 : 0 ≤ (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f24 : 0 ≤ (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f25 : 0 ≤ d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f26 : 0 ≤ xx := by clear * - xn;omega
 have f27 : 0 ≤ r+i+(-2)*xx := by clear * - xu;omega
 have f28 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f29 : 0 ≤ χ+(-2)*(χ/2) := by clear * - xe;omega
 have f30 : 0 ≤ (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f31 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f32 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f33 : (0 ≤ r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 ∨ 0 ≤ g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f34 : (0 ≤ r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 ∨ 0 ≤ (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f35 : 0 ≤ g := by clear * - g0;omega
 have f36 : 0 ≤ (-g) := by clear * - g0;omega
 have f37 : 0 ≤ r+(-w)+i := by clear * - wi;omega
 have f38 : (0 ≤ w ∨ 0 ≤ k+w) := by clear * - zero;omega
 have f39 : (0 ≤ (-v) ∨ (0 ≤ (-2)+r ∧ 0 ≤ (-w))) := by clear * - z3 vn iv ii;omega
 have f40 : (0 ≤ k+(-r)+w+D ∨ 0 ≤ (-k)+r+(-w)+D) := by clear * - zl;omega
 have f41 : (0 ≤ (-w) ∨ (0 ≤ (-1)+i ∨ 0 ≤ (-2)+a)) := by clear * - pol g0;omega
 have f42 : (0 ≤ (-e) ∨ 0 ≤ (-i)+(-v)) := by clear * - src g0 eu;omega
 have f43 : 0 ≤ d₁ := by clear * - pay1 g0 gd zd zn;omega
 have f44 : 0 ≤ k+w+i := by clear * - zero ki ii;omega
 have f45 : 0 ≤ (2)*e+(2)*u+(-16)*((e+u)/8)+d₂ := by clear * - pay2;omega
 have f46 : 0 ≤ (2)+d₂ := by clear * - pay2 tw;omega
 have f47 : 0 ≤ (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f48 : 0 ≤ r+(-3)*c := by clear * - cr;omega
 have f49 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f50 : 0 ≤ k+i+(-2)*c := by clear * - ck;omega
 have f51 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f52 : 0 ≤ r+(-e) := by clear * - er en eu rn;omega
 have f53 : 0 ≤ (-1)+(-12)*k+(-11)*r+(7)*e+(13)*w+(7)*g+(-16)*i+(-16)*b+(16)*v+(-4)*D+(-120)*d₁+(-16)*z+(-9)*a+(-3)*χ+(-36)*xx+(9)*y0+(-4)*d₂+(62)*c := by clear * - bad mix;omega
 have f54 : (0 ≤ (-1)+(-(((g-z)/32)/2)) ∨ 0 ≤ (((g-z)/32)/2)) := by clear * - ii;omega
 have f55 : (0 ≤ (-2)+(-d₂) ∨ 0 ≤ (1)+d₂) := by clear * - ii;omega
 have f56 : (0 ≤ (-1)+(-((e+u)/8)) ∨ 0 ≤ ((e+u)/8)) := by clear * - ii;omega
 have f57 : (0 ≤ (-((r-e)/2)) ∨ 0 ≤ (-1)+((r-e)/2)) := by clear * - ii;omega
 have f58 : (0 ≤ (2)+(-a) ∨ 0 ≤ (-3)+a) := by clear * - ii;omega
 have f59 : (0 ≤ (-k) ∨ 0 ≤ (-1)+k) := by clear * - ii;omega
 have f60 : (0 ≤ (-(χ/2)) ∨ 0 ≤ (-1)+(χ/2)) := by clear * - ii;omega
 have f61 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := by clear * - ii;omega
 have f62 : (0 ≤ (-r) ∨ 0 ≤ (-1)+r) := by clear * - ii;omega
 have f63 : (0 ≤ (-1)+(-χ) ∨ 0 ≤ χ) := by clear * - ii;omega
 have f64 : (0 ≤ (-1)+(-(χ/2)) ∨ 0 ≤ (χ/2)) := by clear * - ii;omega
 have f65 : (0 ≤ (-1)+(-k) ∨ 0 ≤ k) := by clear * - ii;omega
 have f66 : (0 ≤ (-1)+(-d₂) ∨ 0 ≤ d₂) := by clear * - ii;omega
 have f67 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := by clear * - ii;omega
 have f68 : (0 ≤ (-1)+(-u) ∨ 0 ≤ u) := by clear * - ii;omega
 have f69 : (0 ≤ (1)+(-D) ∨ 0 ≤ (-2)+D) := by clear * - ii;omega
 have f70 : (0 ≤ (-D) ∨ 0 ≤ (-1)+D) := by clear * - ii;omega
 have f71 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf r) (.leaf a)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 10 (.leaf w) (.branch 11 (.leaf g) (.leaf (g/32)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (z/32)) (.branch 14 (.leaf (((g-z)/32)/2)) (.leaf u))) (.branch 16 (.leaf D) (.branch 17 (.leaf ((e+u)/8)) (.leaf d₁)))) (.branch 21 (.branch 19 (.leaf xx) (.branch 20 (.leaf y0) (.leaf χ))) (.branch 22 (.leaf (χ/2)) (.branch 23 (.leaf d₂) (.leaf c)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f36,f37⟩,⟨f38,f39⟩⟩,⟨⟨f40,f41⟩,⟨f42,⟨f43,f44⟩⟩⟩⟩,⟨⟨⟨f45,f46⟩,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,⟨f52,f53⟩⟩⟩⟩⟩,⟨⟨⟨⟨f54,f55⟩,⟨f56,f57⟩⟩,⟨⟨f58,f59⟩,⟨f60,⟨f61,f62⟩⟩⟩⟩,⟨⟨⟨f63,f64⟩,⟨f65,f66⟩⟩,⟨⟨f67,f68⟩,⟨f69,⟨f70,f71⟩⟩⟩⟩⟩⟩⟩
end FC75A
namespace FC75B
open ugQ
private def tbl : Lean.RArray Formula := (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 2))) (.neg (.var 1))))) (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.le (.num 0) (.var 4)))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 5))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 7))) (.mulL (3) (.var 2))) (.neg (.var 0))) (.mulL (-4) (.var 1))))) (.leaf (.le (.num 0) (.add (.neg (.var 8)) (.mulL (32) (.var 9))))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 6) (.neg (.var 10))) (.var 7)) (.var 5)) (.neg (.var 11))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 6)) (.var 10)) (.neg (.var 7))) (.neg (.var 5))) (.var 11)))) (.leaf (.le (.num 0) (.add (.num 1) (.var 12)))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.var 3) (.var 11)) (.mulL (-8) (.var 13))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 11))) (.mulL (8) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.var 12)) (.neg (.var 11))) (.mulL (8) (.var 13))))))) (.branch 15 (.leaf (.le (.num 0) (.var 14))) (.branch 16 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 15)))))))) (.branch 20 (.branch 18 (.leaf (.le (.num 0) (.add (.var 16) (.mulL (-2) (.var 17))))) (.branch 19 (.leaf (.le (.num 0) (.add (.neg (.var 16)) (.mulL (2) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 16)) (.var 14)))))) (.branch 21 (.leaf (.le (.num 0) (.add (.var 14) (.mulL (-2) (.var 18))))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 14))) (.mulL (2) (.var 18))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.alt (.le (.num 0) (.add (.neg (.var 8)) (.var 14))) (.alt (.le (.num 0) (.add (.neg (.var 14)) (.mulL (2) (.var 18)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 16))) (.neg (.var 14))))))))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 10)) (.neg (.var 3))) (.neg (.var 7))) (.mulL (2) (.var 8))) (.neg (.var 12))) (.var 5)) (.var 4)) (.neg (.var 11))) (.mulL (4) (.var 14))) (.neg (.var 15)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 10)) (.neg (.var 3))) (.neg (.var 7))) (.var 8)) (.var 5)) (.var 4)) (.neg (.var 16))) (.mulL (4) (.var 14))) (.neg (.var 15)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 10) (.var 3)) (.var 7)) (.mulL (-2) (.var 8))) (.var 12)) (.neg (.var 5))) (.neg (.var 4))) (.var 11)) (.mulL (-4) (.var 14))) (.var 15))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.var 12)) (.var 11)) (.neg (.var 16)))))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 8)))))) (.branch 27 (.leaf (.le (.num 0) (.neg (.var 5)))) (.branch 28 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.neg (.var 7))) (.var 2))))))) (.branch 32 (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 10) (.mulL (-2) (.var 8))) (.var 2)) (.mulL (-3) (.var 19)))) (.le (.num 0) (.add (.add (.add (.var 10) (.var 7)) (.mulL (-2) (.var 8))) (.neg (.var 4)))))) (.branch 31 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 20)) (.neg (.var 9))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.mulL (2) (.var 11))) (.mulL (-16) (.var 13))) (.var 21)))))) (.branch 33 (.leaf (.le (.num 0) (.add (.num 2) (.var 21)))) (.branch 34 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.var 12)) (.var 11)) (.mulL (-8) (.var 13))))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-4) (.var 19))))))))) (.branch 41 (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 7))) (.mulL (3) (.var 2))) (.neg (.var 0))) (.mulL (-4) (.var 1))) (.mulL (-3) (.var 19))))) (.branch 37 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-12) (.var 6))) (.mulL (-11) (.var 10))) (.mulL (7) (.var 3))) (.mulL (13) (.var 7))) (.mulL (7) (.var 8))) (.mulL (-16) (.var 2))) (.mulL (-16) (.var 0))) (.mulL (16) (.var 1))) (.mulL (-4) (.var 12))) (.mulL (-120) (.var 20))) (.mulL (-16) (.var 5))) (.mulL (-9) (.var 4))) (.mulL (-3) (.var 16))) (.mulL (-36) (.var 14))) (.mulL (9) (.var 15))) (.mulL (-4) (.var 21))) (.mulL (62) (.var 19))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 17)))) (.le (.num 0) (.var 17)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 2) (.var 16))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 17)))) (.le (.num 0) (.add (.num 1) (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.num 12) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 13)) (.var 6)))))))) (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.add (.neg (.num 1)) (.var 18))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13))))) (.leaf (.alt (.le (.num 0) (.add (.num 38) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 39)) (.var 10))))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.add (.neg (.num 1)) (.var 19)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 24 (.step 29 (.step 23 (.sum 23 21 0xa44809488c0451100322002243e9608781b80e80d21b083c3203805c0790981f2100da41c08883407104812e070a040a05a8102490108d2010ea400) (.sum 24 20 0x1e44806844603c44003c43ee1043c20403a00c43806c4362e0c320c602e12042604842007841a070c0e04c40c11a40a0484081e04042d0402294400)) (.step 37 (.step 23 (.step 38 (.step 39 (.sum 23 22 0x2a02700a4480c088c14d1101421f4b043c0dc0741490d815e1904802e09084c0a90900921005041a04082812104812e070a040a05a8100b901087201100400) (.sum 13 3 0x4139098c22)) (.step 40 (.step 41 (.step 42 (.sum 23 22 0x1b802a3c404a01489018111829a220284409608780110d815e1902603040084c7890904021000241a0d883012104812e0710e40a05a8101f1010ae201100400) (.sum 15 9 0x405480a4310841d0c34105c90a860f0c06)) (.sum 23 21 0x2700522a00a00481300322407c446030880b410f02101d0a0c320300604e10a02721001841002d81c1110303020509040808480c78101240201120400)) (.step 41 (.step 42 (.sum 21 22 0x2c00a81f050a80250111203488c2ac44082207810f01c86c05432048182d1099508482d42003a0d095060468240f40e3620500b020508045a400) (.sum 15 9 0x405480a4310841d0c34105c90a860f0c06)) (.sum 23 22 0x4002902e0500540980391203a22308244407087da410f04d01d07c4360558641b80b8202140104200e08340d905037209034c0e1c08140a102078201154400)))) (.sum 23 19 0x291201e22306e4440288800510fa5821e05603a0b48700910d824e1904202e0c084c0610801420d025c0e0bc8141290104d2010dc400)) (.step 43 (.step 23 (.step 40 (.step 41 (.step 22 (.step 42 (.step 44 (.sum 14 10 0x6160856414083a70d94323030c089008c00) (.step 45 (.sum 14 9 0x105a215883a50c8c0c3021c04f008c00) (.sum 15 13 0x105a30b0815a02a183a486420b90160c1e183450486051408))) (.sum 15 8 0x80a8310841d0c34105c80b060f0c06)) (.step 22 (.sum 13 4 0x82930c9058c2a) (.step 22 (.step 42 (.step 44 (.sum 14 10 0x6160856414083a70d94323030c089008c00) (.step 45 (.sum 14 9 0x105a215883a50c8c0c3021c04f008c00) (.sum 15 14 0x82d185840ad0152029183a486420b90160c1e183450486051408))) (.sum 15 9 0x405480a420e861a082e4058307860b0c14)) (.sum 13 4 0x82520b1844c1c)))) (.sum 23 22 0x1380291500500480940191203e2230184405a08781080e8506190180302708500490882721001841002d81c1110303020509040808480c78101240201120400)) (.sum 20 18 0x120500c04a024480c4461644408440f043c1603a0443601c321202e064221a4141241207c0e2040a104022c400)) (.sum 20 20 0xa0564004a02448084461944408440f043c1903a214380443621c32080301a02e204220841007c0e0640a154041540228400)) (.step 23 (.step 44 (.sum 23 22 0x1f02c03a0560c00940411204722308dc4408087de010f03b01d0aa4360b805c0c10881a2100d041c1008340710502e20903c40e2008140730209c20118e400) (.step 45 (.sum 22 21 0xcc05a1081582404a0191207c446061102d043c0730c8180300490884e4204e10701841005b0380240c1810284e4081090191a404ac9008de400) (.step 46 (.sum 21 21 0xa85c1382d092160030ac1804a0222405b118558881043ef021e0aa0e80786c2402e06211081068288282441207a071010283480456c00) (.sum 23 22 0x5a02e03c04a0148901811184022202843e9608781b80e82921b02bc3209005c0790880921004841c0a083408105024209025c0e1408140b901087201100400)))) (.sum 20 19 0x3004a024480c44616444044400443ef043c1603a124380c43613c321202e184220841a07c0e0e40a0a4041a4022c400))))) (.step 23 (.step 29 (.sum 26 21 0x6644805311180c044003610fafd043c1bc00e818c436275b0c828e0300a980b83c042603c10801b041a006104817ec0e04910303d240a03c102065440426d10088d0400) (.sum 23 20 0x148900f11183722201444002887d2c10f02b01d05a43804886c1270c82101804202e0c084c0610801420d025c0e0bc8141290104d2010dc400)) (.step 29 (.sum 24 20 0x1e44806844603c44003c43ee1043c20403a00c43806c4362e0c320c602e12042604842007841a070c0e04c40c11a40a0484081e04042d0402294400) (.sum 23 19 0x291201e22306e4440288800510fa5821e05603a0b48700910d824e1904202e0c084c0610801420d025c0e0bc8141290104d2010dc400))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
 (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)≤d₁)
 (pay2:-2*((e+u)%8)≤d₂)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  8*((n+e)/8-((n+e)/8)%2)-2*e≤d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r)
 (wi:w≤r+i) (wc:w≤2*r+i) (away:2*g+3*c≤r+i ∨ a+2*g≤w+r) :
 0≤(12)*k+(11)*r+(-7)*e+(-13)*w+(-7)*g+(16)*i+(16)*b+(-16)*v+(4)*D+(3)*χ+(120)*d₁+(16)*z+(4)*d₂+(-24)*(2*c)+(-14)*c+(9)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0≤uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by clear * - ge;omega
 have sg:2*r-w+2*i-4*v≤uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 ≤ b := by clear * - bn;omega
 have f1 : 0 ≤ v := by clear * - vn;omega
 have f2 : 0 ≤ (1)+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 ≤ (1)+(-e) := by clear * - eu;omega
 have f4 : 0 ≤ a := by clear * - an;omega
 have f5 : 0 ≤ z := by clear * - zn;omega
 have f6 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f7 : 0 ≤ (-g)+(32)*(g/32) := by clear * - gd;omega
 have f8 : 0 ≤ k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f9 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f10 : 0 ≤ (1)+D := by clear * - lo;omega
 have f11 : 0 ≤ e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f12 : 0 ≤ (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f13 : 0 ≤ (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f14 : 0 ≤ xx := by clear * - xn;omega
 have f15 : 0 ≤ y0 := by clear * - yn;omega
 have f16 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f17 : 0 ≤ χ+(-2)*(χ/2) := by clear * - xe;omega
 have f18 : 0 ≤ (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f19 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f20 : 0 ≤ xx+(-2)*(xx/2) := by clear * - xn;omega
 have f21 : 0 ≤ (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f22 : (0 ≤ (-xx) ∨ (0 ≤ (-g)+xx ∨ (0 ≤ (-xx)+(2)*(xx/2) ∨ 0 ≤ (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f23 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f24 : (0 ≤ r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 ∨ 0 ≤ (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f25 : 0 ≤ (-32)+g := by clear * - ge gd;omega
 have f26 : 0 ≤ (-z) := by clear * - zz;omega
 have f27 : 0 ≤ e+(-i) := by clear * - ge no;omega
 have f28 : 0 ≤ r+(-w)+i := by clear * - wi;omega
 have f29 : (0 ≤ r+(-2)*g+i+(-3)*c ∨ 0 ≤ r+w+(-2)*g+(-a)) := by clear * - away;omega
 have f30 : 0 ≤ (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f31 : 0 ≤ (2)*e+(2)*u+(-16)*((e+u)/8)+d₂ := by clear * - pay2;omega
 have f32 : 0 ≤ (2)+d₂ := by clear * - pay2 tw;omega
 have f33 : 0 ≤ (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f34 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f35 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f36 : 0 ≤ (-1)+(-12)*k+(-11)*r+(7)*e+(13)*w+(7)*g+(-16)*i+(-16)*b+(16)*v+(-4)*D+(-120)*d₁+(-16)*z+(-9)*a+(-3)*χ+(-36)*xx+(9)*y0+(-4)*d₂+(62)*c := by clear * - bad mix;omega
 have f37 : (0 ≤ (-1)+(-(χ/2)) ∨ 0 ≤ (χ/2)) := by clear * - ii;omega
 have f38 : (0 ≤ (-3)+(-χ) ∨ 0 ≤ (2)+χ) := by clear * - ii;omega
 have f39 : (0 ≤ (-2)+(-(χ/2)) ∨ 0 ≤ (1)+(χ/2)) := by clear * - ii;omega
 have f40 : (0 ≤ (12)+(-k) ∨ 0 ≤ (-13)+k) := by clear * - ii;omega
 have f41 : (0 ≤ (-(xx/2)) ∨ 0 ≤ (-1)+(xx/2)) := by clear * - ii;omega
 have f42 : (0 ≤ (-((e+u)/8)) ∨ 0 ≤ (-1)+((e+u)/8)) := by clear * - ii;omega
 have f43 : (0 ≤ (38)+(-r) ∨ 0 ≤ (-39)+r) := by clear * - ii;omega
 have f44 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := by clear * - ii;omega
 have f45 : (0 ≤ (11)+(-k) ∨ 0 ≤ (-12)+k) := by clear * - ii;omega
 have f46 : (0 ≤ (-c) ∨ 0 ≤ (-1)+c) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf b) (.leaf v)) (.branch 3 (.leaf i) (.branch 4 (.leaf e) (.leaf a)))) (.branch 8 (.branch 6 (.leaf z) (.branch 7 (.leaf k) (.leaf w))) (.branch 9 (.leaf g) (.branch 10 (.leaf (g/32)) (.leaf r))))) (.branch 16 (.branch 13 (.branch 12 (.leaf u) (.leaf D)) (.branch 14 (.leaf ((e+u)/8)) (.branch 15 (.leaf xx) (.leaf y0)))) (.branch 19 (.branch 17 (.leaf χ) (.branch 18 (.leaf (χ/2)) (.leaf (xx/2)))) (.branch 20 (.leaf c) (.branch 21 (.leaf d₁) (.leaf d₂)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,⟨f24,f25⟩⟩,⟨f26,⟨f27,f28⟩⟩⟩,⟨⟨f29,⟨f30,f31⟩⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩,⟨⟨⟨f35,⟨f36,f37⟩⟩,⟨f38,⟨f39,f40⟩⟩⟩,⟨⟨f41,⟨f42,f43⟩⟩,⟨f44,⟨f45,f46⟩⟩⟩⟩⟩⟩
end FC75B
namespace FC75L
open ugQ
private def tbl : Lean.RArray Formula := (.branch 64 (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3)))))) (.branch 7 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.add (.var 6) (.neg (.var 3))) (.mulL (-2) (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 6)) (.var 3)) (.mulL (2) (.var 7)))))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))) (.leaf (.le (.num 0) (.add (.var 10) (.mulL (-32) (.var 11))))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.mulL (32) (.var 11))))) (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-32) (.var 12)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.neg (.var 5)) (.mulL (32) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 11))) (.var 12)) (.mulL (2) (.var 13))))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 8) (.neg (.var 6))) (.var 9)) (.var 5)) (.neg (.var 14))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.var 6)) (.neg (.var 9))) (.neg (.var 5))) (.var 14))))) (.branch 19 (.leaf (.le (.num 0) (.add (.num 1) (.var 15)))) (.leaf (.le (.num 0) (.add (.add (.var 3) (.var 14)) (.mulL (-8) (.var 16))))))) (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 14))) (.mulL (8) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.var 15)) (.neg (.var 14))) (.mulL (8) (.var 16)))))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.var 17) (.mulL (-2) (.var 12))) (.mulL (-2) (.var 13))))) (.leaf (.le (.num 0) (.var 18)))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.var 19))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 19)))))) (.branch 27 (.leaf (.le (.num 0) (.add (.var 20) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.neg (.var 20)) (.mulL (2) (.var 21))))))) (.branch 30 (.branch 29 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 20)) (.var 18)))) (.leaf (.le (.num 0) (.add (.var 18) (.mulL (-2) (.var 22)))))) (.branch 31 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 18))) (.mulL (2) (.var 22))))) (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.alt (.le (.num 0) (.add (.neg (.var 10)) (.var 18))) (.alt (.le (.num 0) (.add (.neg (.var 18)) (.mulL (2) (.var 22)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 20))) (.neg (.var 18))))))))))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 6)) (.neg (.var 3))) (.neg (.var 9))) (.mulL (2) (.var 10))) (.neg (.var 15))) (.var 5)) (.var 4)) (.neg (.var 14))) (.mulL (4) (.var 18))) (.neg (.var 19)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 6)) (.neg (.var 3))) (.neg (.var 9))) (.var 10)) (.var 5)) (.var 4)) (.neg (.var 20))) (.mulL (4) (.var 18))) (.neg (.var 19)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 6) (.var 3)) (.var 9)) (.neg (.var 10))) (.neg (.var 5))) (.neg (.var 4))) (.var 20)) (.mulL (-4) (.var 18))) (.var 19))) (.le (.num 0) (.add (.add (.add (.var 10) (.neg (.var 15))) (.neg (.var 14))) (.var 20)))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 6) (.var 3)) (.var 9)) (.mulL (-2) (.var 10))) (.var 15)) (.neg (.var 5))) (.neg (.var 4))) (.var 14)) (.mulL (-4) (.var 18))) (.var 19))) (.le (.num 0) (.add (.add (.add (.neg (.var 10)) (.var 15)) (.var 14)) (.neg (.var 20)))))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 10)))))) (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.neg (.var 5)))) (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 0)))))) (.branch 39 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2))))) (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 6)) (.neg (.var 9))) (.mulL (2) (.var 10))) (.var 4))))))) (.branch 44 (.branch 42 (.branch 41 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.var 9)) (.mulL (-2) (.var 10))) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (4) (.var 6))) (.mulL (-2) (.var 3))) (.mulL (-5) (.var 9))) (.mulL (4) (.var 10))) (.mulL (5) (.var 0)))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.var 6) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 9))) (.var 0)) (.mulL (-4) (.var 2)))))) (.leaf (.alt (.le (.num 0) (.add (.var 6) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 2))) (.both (.le (.num 0) (.add (.neg (.num 1)) (.var 4))) (.le (.num 0) (.add (.num 1) (.neg (.var 4)))))))))) (.branch 46 (.branch 45 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 17)) (.neg (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.mulL (2) (.var 14))) (.mulL (-16) (.var 16))) (.var 23))))) (.branch 47 (.leaf (.le (.num 0) (.add (.num 2) (.var 23)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.var 15)) (.var 14)) (.mulL (-8) (.var 16))))))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 24)) (.var 25)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL (2) (.var 24))) (.neg (.var 25)))))) (.branch 51 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 24))) (.mulL (-5) (.var 25))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 24))) (.mulL (-4) (.var 25))))))) (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.neg (.var 25))) (.le (.num 0) (.neg (.var 2))))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-4) (.var 25)))))) (.branch 55 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (-3) (.var 25))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-12) (.var 8))) (.mulL (-11) (.var 6))) (.mulL (7) (.var 3))) (.mulL (13) (.var 9))) (.mulL (7) (.var 10))) (.mulL (-16) (.var 0))) (.mulL (-16) (.var 1))) (.mulL (16) (.var 2))) (.mulL (-4) (.var 15))) (.mulL (-120) (.var 17))) (.mulL (-16) (.var 5))) (.mulL (-9) (.var 4))) (.mulL (-3) (.var 20))) (.mulL (-36) (.var 18))) (.mulL (9) (.var 19))) (.mulL (-4) (.var 23))) (.mulL (62) (.var 25)))))))) (.branch 60 (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 21)))) (.le (.num 0) (.var 21)))) (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.add (.neg (.num 1)) (.var 22)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.add (.neg (.num 1)) (.var 16))))))) (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 21)))) (.le (.num 0) (.add (.num 1) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 23)))) (.le (.num 0) (.add (.num 1) (.var 23)))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.add (.num 38) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 39)) (.var 6))))))))))) (.branch 96 (.branch 80 (.branch 72 (.branch 68 (.branch 66 (.branch 65 (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 25))) (.le (.num 0) (.add (.neg (.num 1)) (.var 25)))))) (.branch 67 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 21)))) (.le (.num 0) (.add (.num 3) (.var 21))))))) (.branch 70 (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.num 13) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 14)) (.var 7)))))) (.branch 71 (.leaf (.alt (.le (.num 0) (.add (.num 20) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 21)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 16)))))))) (.branch 76 (.branch 74 (.branch 73 (.leaf (.alt (.le (.num 0) (.add (.num 12) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 13)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 25) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 26)) (.var 8)))))) (.branch 75 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.add (.neg (.num 1)) (.var 17))))))) (.branch 78 (.branch 77 (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 7)))))) (.branch 79 (.leaf (.alt (.le (.num 0) (.neg (.var 24))) (.le (.num 0) (.add (.neg (.num 1)) (.var 24))))) (.leaf (.alt (.le (.num 0) (.add (.num 55) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 56)) (.var 9))))))))) (.branch 88 (.branch 84 (.branch 82 (.branch 81 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 5)) (.neg (.var 21)))) (.le (.num 0) (.add (.num 4) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 22)))))) (.branch 83 (.leaf (.alt (.le (.num 0) (.add (.num 30) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 31)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 16))))))) (.branch 86 (.branch 85 (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 16)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 35) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 36)) (.var 8)))))) (.branch 87 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13)))))))) (.branch 92 (.branch 90 (.branch 89 (.leaf (.alt (.le (.num 0) (.add (.num 18) (.neg (.var 18)))) (.le (.num 0) (.add (.neg (.num 19)) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 22)))))) (.branch 91 (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 16)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.num 134) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 135)) (.var 14))))))) (.branch 94 (.branch 93 (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.num 35) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 36)) (.var 7)))))) (.branch 95 (.leaf (.alt (.le (.num 0) (.add (.num 33) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 34)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 68) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 69)) (.var 8)))))))))) (.branch 112 (.branch 104 (.branch 100 (.branch 98 (.branch 97 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 22)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 21) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 22)))))) (.branch 99 (.leaf (.alt (.le (.num 0) (.add (.num 17) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 18)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 11)) (.neg (.var 21)))) (.le (.num 0) (.add (.num 10) (.var 21))))))) (.branch 102 (.branch 101 (.leaf (.alt (.le (.num 0) (.add (.num 26) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 27)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 10)) (.neg (.var 21)))) (.le (.num 0) (.add (.num 9) (.var 21)))))) (.branch 103 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 29) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 30)) (.var 6)))))))) (.branch 108 (.branch 106 (.branch 105 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 15)))) (.le (.num 0) (.var 15)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 20)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 19) (.var 20)))))) (.branch 107 (.leaf (.alt (.le (.num 0) (.add (.num 40) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 41)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 25) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 26)) (.var 6))))))) (.branch 110 (.branch 109 (.leaf (.alt (.le (.num 0) (.add (.num 19) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 20)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))) (.branch 111 (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 7))))))))) (.branch 120 (.branch 116 (.branch 114 (.branch 113 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 39) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 40)) (.var 14)))))) (.branch 115 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 24)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 24))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 25)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 25))))))) (.branch 118 (.branch 117 (.leaf (.alt (.le (.num 0) (.add (.num 29) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 30)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 14) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 15)) (.var 7)))))) (.branch 119 (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 16)))))))) (.branch 124 (.branch 122 (.branch 121 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 24)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 24))))) (.leaf (.alt (.le (.num 0) (.add (.num 34) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 35)) (.var 6)))))) (.branch 123 (.leaf (.alt (.le (.num 0) (.add (.num 25) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 26)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 36) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 37)) (.var 8))))))) (.branch 126 (.branch 125 (.leaf (.alt (.le (.num 0) (.add (.num 35) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 36)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 17) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 18)) (.var 7)))))) (.branch 127 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 24)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 24))))) (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 4))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 32 (.step 56 (.step 57 (.step 58 (.sum 23 22 0x1703a0540700148dc1811b029a3501045e0508b52c11603722808044a05788c1201002421c02a4360248641810a824211025c1814081c0b503070202100402) (.step 34 (.step 59 (.sum 23 22 0x1c003b3d40700148dc0911b04023502845c9608b00091380122502bc460500888210e0f521b0824320e085012108812e0c03c41422081c1f9018af202100402) (.sum 15 9 0x407680e431406240840487830c06130c24)) (.sum 15 10 0x43a507218a0312062308441080b0f061c0c30))) (.step 60 (.sum 23 22 0x2a03c00a46e0c08d814d1a80822f02845a9608b01b91404022502bc460900801210e01521b0124320c085412108812e0c0a040e05a8180b902870202100402) (.sum 23 23 0xf01e04803900a46e0c08d814d1a81422d4b04580dc8a014912815e230480400908740790d00921905042a04084812108812e0c0a040e05a8180b901887202100402))) (.step 61 (.step 62 (.step 34 (.step 63 (.sum 21 21 0x1207e0503d0601c0088dc2a46c0f63506916bc08b03e4501e22509d118480800c4341a2150910881e8304040e0fe06009018d48086a402) (.step 58 (.sum 23 22 0x1d03f03e0740c00e00411b84723608dc6a0808b5e011603b2280aa44a0b80800c10d01a2190d042e1008540710902e21103c41820081c0730309c20218e402) (.step 64 (.sum 21 21 0x750801ac3f0601c0088dc1a46c15635041173c08b009c4e4fe250401101886834432682170410801e83030c142020732f029d48088ac02) (.sum 20 20 0x120800507a1a0740c0700246e0c46c1646a0d45af0458164500444a01c4612040064341a42a1242207c182040e104042c402)))) (.sum 23 20 0xe00f85001c00523706046c0a68d40a11725822c0804500288942b71184102205a04014086812108812e0c08e40e05a8181b1018a6202100402)) (.sum 23 21 0x1207c01c0f40f01c00523706046c0a68d40d916a5822c0804501008940af1182d02001e4340d885405909024211025c1811c81c0b503070202100402)) (.step 58 (.sum 23 21 0x2807a0fc0e80f01c00523706046c0a68d52c11603722808044a05788c1201000f21a01243209085c1c109024211025c1814081c0b503070202100402) (.step 64 (.sum 21 21 0x480800203d0301c0048dc1f46a0222d3c11602c8a025c460321a0490c89085c0842a03e0c0c10504081c0940c032051c101a2080850402) (.step 59 (.step 65 (.sum 22 21 0x14082100200100761001d0240700191b82046c1011a81845ab4116040450003118360400490d03242a0710903842205b0606240e08101080402) (.sum 23 22 0x5a04103c0700148dc1811b04023502845a9608b01b91402922502bc460900800790d00921904842e0a085408109024211025c1814081c0b901887202100402)) (.sum 23 21 0x900760780e00291b81223608046a0508b52c11604022804044a05788c1681000f21a03e42a08884812108812e0c03c41411c81c10101890202100402)))))) (.step 66 (.sum 23 21 0x2400840148dc1811b029a3502845c9608b01a11403622506dc460840801810e00c21902842a04085012108812e0c0a640e05a8180510187a202100402) (.step 67 (.step 33 (.step 68 (.step 69 (.step 70 (.step 71 (.sum 17 18 0x1011c508af0430713838943042621c3d0d8686414280a11030505824440e0e061902848080c02) (.sum 16 17 0x408e288ca0860c4e344a10424438543614320c260c2014140c0e0c0c4c0a44041402)) (.step 74 (.step 75 (.sum 17 11 0x40258a10d045806270210848702c36061903060181c0c0a) (.sum 23 21 0x6540966f01281142315c04300dc6e0868d827d1a81b22e0394500b489404e100cc21c15c4360cc8640d90a81ca1406f4220468284cf0386020213e402)) (.step 75 (.sum 17 11 0x40258a10d045806270210848702c36061903060181c0c0a) (.sum 23 21 0x6540961b0128ab022006e3704346c13e8d40371701462d022c521868a027d1284ec2015643c18c8700910c01b21501b42000182807f0381b20211bc02)))) (.step 58 (.step 75 (.sum 17 11 0x40258a10c0874822c0313810842438161b030c818300c0e) (.sum 21 21 0x12c09604845168220058dc0f46c0de3501d170068b404c520f62806f128330802d43c10a1c00d0c00c854044240260803b0382880837402)) (.step 75 (.sum 17 11 0x40258a10d045806270210848702c36061903060181c0c0a) (.sum 21 21 0x12c09604845168220080e802c6e07a3606f1a80a8b80545a0262907b140378941984016a1e0850e0068600a42a0260803b0382880837402)))) (.step 75 (.sum 17 12 0x804b10220210d045806270210848740c36061903060181c0c0a) (.step 42 (.step 86 (.sum 22 21 0x3900ac4b0258f008800b1b80f46c06f1a80545c0151680485401314802c4e01e1087843a0790c80a42a0730602fc0e0190281bc060bf01037402) (.step 87 (.sum 18 5 0x200ae402b00c48410780c1a) (.sum 22 22 0x9c02b80546e0791b03746a0291700a45a481160090540251482b450091128210400c10e00c4324e10b01442a04f0700941810b038134060ed0106e402))) (.step 72 (.sum 18 21 0x3c096482430088031b8346c171a8145c051686054051401842610e86432090a89412270381c0c3102874068d010b402) (.step 73 (.sum 21 20 0x9604b0902486c12002c6e0aa3605d1a80a8b80545a08a280911282108018438032190290a8188281b4100be0705d018e680849402) (.step 58 (.step 80 (.step 81 (.step 86 (.sum 17 10 0x2015850a0043a0313810842438161b030c818300c0e) (.sum 17 10 0x2015850a206280312010802c3c061c030c0182c0c08)) (.step 86 (.sum 17 11 0x402b0814410a0043a031381084243a061b030c818300c0e) (.step 87 (.sum 18 5 0x200ae402b00c48410780c1a) (.step 105 (.step 89 (.step 90 (.sum 23 21 0x2238d24801682061d00523706046c0a68d40a11725822c005c4e1008940ae1090b21c085c320508540810a024211025c1822781c0b503070202100402) (.step 65 (.sum 21 19 0x3002d24a1647c08201c3a0091b8108bc0845a7822c080150318a022c481542024b0f06187018c300c21001f060c080820402) (.step 78 (.sum 20 22 0x180b2f00ae2409c16082020740146e064660c4640245c0245a024520c4500c44a090400c43c0c4387842c0442a07c1c0ec0e0840416402) (.step 92 (.sum 23 23 0x2d03489005c4b00ae1681380b81d002a3703046c0808d41691800a22e01045008089400c1086021c0304324b08580510a80821402442204b83827303838202080402) (.sum 24 24 0x2400b83480b28d00ae05e07402346e0ae46c19c46a02245c06a45ac0045805a45219c45019c44a13b0401a443c1a443846842c08c42a048420046c1c0604180f3c0e0884042de402))))) (.step 92 (.sum 23 22 0x6c692400b88581642061d00523706046c0a68d40a11725822c005c4e1008940ae1090b21d085c320508540810a024211025c1822781c0b503070202100402) (.step 95 (.sum 27 21 0xdbc0be780017072401d005023706de46c09138d40a0117814022d4b004580f6c0a80c5114092822501a0448084008018010e00c0219078042004b0830002b03182820210de402) (.step 96 (.step 93 (.step 61 (.step 98 (.sum 23 21 0x2400c44471802061d00523706046c0a68d40a11725822c005c4e1008940ae1090b21c085c320508540810a024211025c1822781c0b503070202100402) (.sum 25 22 0x1e001886de0ba02803d1a101d00508dc26c46a07822d4b011603750a80a3c5210622809b11280d08901080400c021c01810c81408481e042004b20c0dbd0488d4808280402)) (.sum 20 20 0x498c0240ba0807a378740246e0c46c1646af04581205402c501644a018424e43813c320842407c181241221c0e584042c402)) (.step 65 (.sum 24 21 0x510ba12608202207401446e07846c092c6a02845c02845a96045806a854062c50092c4a0840400c043803043205042a04b418028c100bc40e24a4041b8402) (.step 78 (.sum 24 22 0x510ba2a309c14788202207401446e0784660d9c6402845c02845a960458023c520a9c500d9c4a0840400c043803043205042a04b418028c100bc40e0a04041b8402) (.sum 20 21 0xd8c01009c0b8740246e0c46c1846a084600445c0445af04580445210c501844a0a8401e43807c320842a07c1815c0e104042c402)))) (.step 61 (.step 65 (.sum 22 18 0x1803002d0be37e2080846e0671b03146a081173c04580de15031450011128480400810901e4180e10380c40831101099c02) (.step 78 (.sum 23 21 0xc00c02d01708242707684102f0740208dc1271985da32009c5c06d8b5e01160166290bb4501768942401002021502d42007883010d03813202149c02) (.step 93 (.sum 21 24 0x9185d6002e300165ec09c0403d5681d0088dc7bc6a7b23006116bc08b025c5225e28101130f78940c0426021d0c10c8208483042007a0c2470483881c40402) (.step 98 (.sum 23 23 0x6003103c05d1770b20148dc1511b02e23502845c9608b007b1402e22501c8401778740eb0e01ee19019c2a02d85003b09018211025c180788202cf038582020f4402) (.sum 26 21 0x4800c4079e30010287401191b815c46c0ce11a804445c035116a0d045802d11482f1c500ce112822f84004690e0046c3204610a8090420041b0601a0c0e04410105bc402))))) (.step 65 (.sum 22 18 0x1803002d0be37e2082007a0211b819c6c0c51abc04580de15031450011128480400810901e4180e10380c40831101099c02) (.step 78 (.sum 23 21 0xc00c02d01708242707684104007a1380e80411b824e330bb46405a8bde01160166290bb45017689424010009a1202d42007883010d03813202149c02) (.step 93 (.sum 21 23 0x28c2e900171800b2a604e0401e9940e80446e0823616f1a94c8c01045ef022c057148578a05bc4a060213010e8608641042007a0c1470487881c50402) (.sum 23 21 0x240ba01e1640a01e81ec3a00a46e0788d81b91aa5822c0124520a98a01b912820420007c3a0bd8700670c814212025c1802482017f038282020dc402))))))))) (.step 65 (.sum 20 19 0xc0d2f00ae0c082020740146e0646c0846a0245c0245a06054084500844a090407842c0442a07c1c0ec0e2040416402) (.sum 20 19 0xc0d2f00ae04082020740146e0646c0c46a0245c0245a024520c4500c44a090407842c0442a07c1c0ec0e0840416402)))))) (.sum 19 18 0xc05078096040e8051b832360b46a048b8091680c2a01c52168a02d12848200c434088541d038720216402)) (.step 106 (.step 65 (.sum 22 20 0x1d835384096028249180904c4208a707401f1b82846c0291a80f45c03d1680844e0c6100484380490c81e42a23104046c0e0a1010a0402) (.step 69 (.sum 18 21 0x3c0964822b0088582080c6e0d1b0b46a05170145a09148545006109843a190c8242a250489c0e21028b4063d010b402) (.step 78 (.sum 23 21 0x600d42a81397702586304504d0740198dc12d1982fa3201945c0328b403914820a2805f44a0a50801e10e00f21903242a0c68201d703832202113402) (.sum 21 20 0x306a0502725812c02c6e07a360791a8148c00545c02a2d015148308a01344a084200610e00c8640a42a0be0702d0183e80837402)))) (.step 80 (.step 81 (.step 86 (.sum 17 3 0x235201580c18) (.sum 17 10 0x2015850a2043a0314018900840161e030e018600c16)) (.step 86 (.sum 17 11 0x402b0814410a006270210848740c36061903060181c0c0a) (.step 87 (.sum 18 5 0x200ae402b00c48410780c1a) (.step 65 (.step 101 (.step 89 (.step 90 (.sum 23 23 0x5a03289005a4b00ae00a8dc0c11b014e3501445c0208a0049128018210c043816886c0c10c92c21601442a02085009108812e0e09cc0e02d8180b90184f202080402) (.sum 20 20 0x600b4b80b2f00ae3e082020740146e0445e0445a10054104500dc48190405c43c1c438104307842c0c42007c1c3040410402)) (.step 92 (.sum 23 23 0x6c3292005c42c0b20148dc0911b04023502845c9608b001713815c2121643a01b86c2170c8142150204280908440970601e20a113c0e003814201018b0202100402) (.step 94 (.sum 24 22 0x36f0bc7800b828e08201446e092c6a05045a9604581d2854062c500344480840400c04380304320504260504240f042004b4181b7c122afc0a092c0669cc04140402) (.step 96 (.step 97 (.step 98 (.sum 23 21 0x2400c44471800291b83023605346a0508b92c116002e2702b84242c8702170c81421502042809084409706089e0702d40c003814201018b0202100402) (.sum 21 19 0x3003124a1847c08201237021178108b4f04581002a063140458902a8404961e0c30e0318601842003e0c00f028c080820402)) (.step 93 (.sum 16 14 0x80c210c030ba08540c4e1042443a14321c12140e0c0c2c0a0c062c04) (.sum 24 21 0x510ba12608201446e07846c092c6a02845c02845a96045806a854062c50070c4a0840400c043803043205042a04b418028c100bc40e02240626c4041b8402))) (.sum 21 20 0x180600b42f09c10416074022370611b0318d40845c0422d781160210a818c500c625090100208540f4180b608071038c480858402))))) (.sum 20 20 0x180caf00ae0c0820146e0646c0846a0245c0245a06054084500644a090400c4347842c0442a07c1c0ec0e024062240416402)) (.step 78 (.sum 21 23 0x6c02b9681386e08202a37079198788c80a45c0522d601160148a43045013225084100608700c4326c2160510a81b8380c4181e6070590187c8086e402) (.step 88 (.sum 20 21 0xc0b0f00ae0809c0146e0646c0c46a044600245c0245a024520c4500a44a090400c4387842c0442a07c1c0ec0e024060a40416402) (.step 89 (.step 31 (.sum 12 2 0x8b083e) (.step 31 (.sum 14 9 0x18d44280c4e210a03e30d8c323038c0a) (.step 31 (.sum 13 3 0x42c916083e) (.step 92 (.step 102 (.sum 17 9 0x100cc1458031381084083e061903060181c0c0a) (.sum 23 23 0x10b03304805c03c0b20b41380041d00163701846c0408d40b51800522e12c4580408a00811280b42001e43c03c8700290a80421401242203082c08f0381c202040402)) (.sum 26 23 0x2400b81c202ca0d00ae00081d002346e02b91b019c46a008917006a45a01691481fc450067112819b0400e110f020443801810c106842c02310a8048420041b070153c0e02210102de402))))) (.step 91 (.sum 23 23 0x18c2db0005920109c0208dc2471b065a35100c600408b808116bc022c004c520168a00c01098021d0c043208085418d0881e20c19340e0ae81432d01908a02191c02) (.step 92 (.sum 15 4 0x817022d843a0c28) (.step 96 (.step 97 (.step 98 (.sum 23 22 0x1200622238c02d01380291b83023608046a1688c00a11725822c005c4e0570848590e042e1902842a04085012108812e0c113c0e003814201018b0202100402) (.sum 26 22 0x12003103cf0c201191b815c46c0ce11a804445c035116a0d045802d11482f1c5008d712822f840079f0f0301c38011b0c811842a0241080106c180683038102c06084b0105bc402)) (.sum 20 22 0x1b0c21009c0246e0c46c1846a084600445c0445af04580445210c500cc4a0a8400dc3a10c3807c320842a07c1815c0e0bc061bc042c402)) (.step 99 (.sum 13 3 0x4319180c36) (.sum 26 23 0x6030c612002e02340b201191b815c46c0ce11a804445c035116a0d045802d11482f1c5008d712822f84004690e8301c34011b0c811842a0241080106c180683038102c06084b0105bc402)))))))))))) (.sum 19 18 0xc05078096028dc191b05a350245c048b4061500e290b4501289424100621a0442a0e81c09018820216402))))))))) (.sum 23 21 0x1b0863d81080291b83023605346a0508b52c1160402280858420b40800370d80961509b4240908440970604720702d40c02e814201018b0202100402)) (.step 107 (.step 68 (.step 31 (.sum 14 8 0x3140c483118840a0f8c3830c0c08) (.step 31 (.sum 13 4 0x844311907cc3c) (.step 31 (.sum 15 10 0x2044108618a031206230840407c30d06180c08) (.sum 15 9 0x508618a031206230840407cb0d06180c08)))) (.step 33 (.step 71 (.sum 23 22 0x1200473c00880148dc1811b029a3502845c9608b00211400622500dc4603c0847810e83c21902842a04085012108812e0c10640e05a8181d1018aa202100402) (.step 56 (.step 108 (.sum 15 13 0x28d8811c3141a250c48288c309861014141818f02a2021402) (.step 58 (.step 75 (.sum 17 12 0x804b1022010e81070822c031381084243a061b030c818300c0e) (.sum 20 18 0xb4096240860307401c6e0746c1246a0345c0345a03452124501244a0d840124340642a024140ac0e0c40421402)) (.step 75 (.step 70 (.step 109 (.step 110 (.step 111 (.step 74 (.sum 15 11 0x837846c409418a051186140c22282430386060c0a) (.sum 17 13 0x1809430460314828a0744a1a240d09868401c140a0625028c8081c02)) (.sum 13 4 0x86f23710e8c10)) (.sum 18 12 0x437008da80258408e022320458031380c48030980c20050600c0a)) (.step 104 (.step 74 (.step 65 (.sum 21 22 0x201b4100d80a068230258e012890088228410641d0038dc0846c0322d5011600489c048422421d0490c8348540e4220520c0ab0381080820402) (.sum 15 14 0x2047288ca10451b06350c50189051186130c201814d01ba021402)) (.sum 17 13 0x10dac04a1823018a414501a240d09868401c1412051d019a8081c02)) (.step 61 (.step 112 (.step 110 (.step 74 (.sum 15 10 0x86e08da11b1025043a0c50288c30a06110c0e) (.sum 17 13 0x30dc106d602506118187a0e2d0514848a034481a1005028a80c5404)) (.sum 19 13 0x10e0041b90025840470108c010f40316a022c0144e0289005080120c0140a)) (.sum 22 21 0x780e0360232400880191b87c46c0311700c45ab411603045017b118120424810e8484320610a816c180510507240e09102950406cc1010f0402)) (.step 113 (.step 65 (.sum 21 22 0x341c4100da0806c0183411812c6008e48044114208038dc0846c0322d5011600489c048422421d0490c81c8440a4181560706d0281080820402) (.sum 15 14 0x2047288ca10451b06350c50189051186130c201814d01ba021402)) (.step 110 (.step 74 (.sum 15 10 0x86e08da11b1025043a0c50288c30a06110c0e) (.sum 17 13 0x10dac04a1823018a414501a240d09868401c1412051d019a8081c02)) (.sum 23 21 0x190e206e1b80183424604b04508c1201100181e800e3701f46ca808b00491380242104843a0248640650801520c003c0e01e81411501854a02037402)))))) (.step 61 (.step 110 (.step 74 (.sum 15 10 0x86e4094111821d06281446185030886070c0c) (.sum 24 22 0x2b8dcb880961e00941e008801407a00546e04dc6a02845ade045801fc52011c5000f0420f043a03c43201442a03c42006f41802340e01b40a050406050402002c00)) (.step 65 (.sum 21 20 0x506e61025804118300880c8410031b8048d80145c00a2d7011600c89c018420c21d0190c8048540e41804e0700d0281480402400) (.step 76 (.sum 16 15 0x5098808ea082087a246c146a0c5a1450144824461420140a6406e4042402) (.step 78 (.step 74 (.sum 16 15 0x38d6509c0898c094c0820c66246424501c4a44461c281c221c0e24040c02) (.sum 23 23 0xe82724604b0900941201100181e800e3701046401a8c403116aa022c00845200489c0121082421d01243200c8540490801520c00ac0e0168140610180c201008400)) (.sum 17 10 0x91ad409c16352918018a42c500a250d118380c1c04))))) (.step 74 (.step 104 (.sum 19 22 0x3468240964812812231804407074018dc0d1b02e350245ac08b0031380a250184230874190c8461504c22068303903822020b402) (.step 65 (.step 110 (.sum 15 10 0x86e4094111821d06281446185030886070c0c) (.sum 21 19 0x28370041a184096010460c0220321040207a006370091b3808b00644e00c210610e80c8640e41804e070150281480402400)) (.step 76 (.sum 14 10 0x2359098e208c6c31a8c505119c06f010c02) (.sum 23 22 0x1186b0918988181292002200f04103007a0730e80311b820236091c6ab408b00071401202124043a1208640c10a828e14081c2205a83059703820202100402)))) (.step 77 (.step 42 (.sum 12 3 0x8d6854c46) (.step 65 (.sum 21 19 0x61025860128300880f8410031b8048bc0245ae022c0201500c89c018420c21d0190c80c8400e41801e070350283080808402) (.step 78 (.sum 16 11 0x509c909ac8822c640c522c5034464c123c0a2c062c04) (.sum 17 11 0x5027121342c6a52300314858a0344626090f028580c2c04)))) (.step 78 (.sum 24 22 0xfa09c06809a8940960500940f008801f074002c6e00a46607346200a45a9c045800245201e44e00784207843a01e43200a42a00a42004e418034410025c0e032402) (.sum 17 10 0x91ad409c16352918018a42c500a250d118380c1c04)))))) (.sum 20 18 0xb40962408601c6e0746c1246a0345c0345a03452124500f44a0d840124340642a024140ac0e034060f40421402)))) (.step 74 (.sum 23 21 0x2400941e00e00291b83023605346a0508b92c11604022808044a10b88c1681003c21a02842a04085012108812e0c08e40e05a81801102070202100402) (.step 42 (.sum 12 3 0x8d6854c46) (.step 65 (.sum 23 21 0x1680942f71046001c008237049c6c0c48d40271701b62d78045810b0a818914019a250900401808681010a816a1003c41808681c0bd01935a02149c02) (.step 43 (.sum 12 3 0x8d6856c46) (.step 43 (.step 75 (.sum 23 20 0x571ad020258f004a07807000a8dc1371a80a22f01445acc08b000a1580fe2904dc500328900b41001e21a03c42006683001d02826e03050402) (.sum 18 18 0xf02582082301c00c6e0d1b0646a05170145a051486450151284840190d0242a0f038140615010b402)) (.sum 14 3 0x208231a8857)))))))) (.sum 20 20 0x180d60246e1846c0d46a0845af0458284501444a1fc4618042120401042a104241842207c182640e1b40c144065440438402))) (.step 68 (.step 31 (.sum 14 8 0x3140c483118840a0f8c3830c0c08) (.step 31 (.sum 13 4 0x844311907cc3c) (.step 31 (.sum 15 10 0x2044108618a031206230840407c30d06180c08) (.sum 15 9 0x508618a031206230840407cb0d06180c08)))) (.step 33 (.step 58 (.step 60 (.step 75 (.sum 17 12 0x804b1022020f00874822c031381084243a061b030c818300c0e) (.sum 20 18 0xb4096240860307401c6e0746c1246a0345c0345a03452124501244a0d840124340642a024140ac0e0c40421402)) (.step 74 (.sum 23 23 0xf0358c004a1ec0880ea0f00b61d00523705446c0b88d40a11725822c01ec500b88940721007b21d03ac3407b8640a10a80421403042204b8302cf038582020f4402) (.step 69 (.step 75 (.step 56 (.sum 17 12 0x804b1022010e81070822c031381084243a061b030c818300c0e) (.sum 23 21 0x4080963c012815c2286803a07807000a8dc1371a80a22f01445acc08b007f14826e2805044c09b8940651201682003c4340788400cd06015e09050402)) (.sum 20 18 0xb4096240780307401c6e0746c1246a0345c0345a03452124501244a0d840124340642a024140ac0e0c40421402)) (.step 75 (.step 56 (.sum 17 12 0x804b1022010e81070822c031381084243a061b030c818300c0e) (.step 114 (.sum 24 22 0x1540e42640960c608a12c07000cc6e04b46605f46403245e03245c84045800e45205f45005f44a070840096434032428042418063410057c0e007408064404113402) (.sum 20 21 0x100e404074300700246e0c46c1846a084600445c0445af045804452184501844a07c4612040184340842a07c180e40e104042c402))) (.sum 20 18 0xb4096240780307401c6e0746c1246a0345c0345a03452124501244a0d840124340642a024140ac0e0c40421402))))) (.step 61 (.step 72 (.sum 13 4 0x46b4241824c0a) (.step 75 (.step 74 (.sum 22 23 0x1d40961802501e0903c022002c6e0551b01746a0291730045801d1380c44a01e1087843a0790c80a42a0090a00c4220610600f4100ef0380b4060dd0103d402) (.step 69 (.step 115 (.sum 24 21 0x7d0e68940960500940680900f008801f074002c6e00a46c00a45a9c045800245201e44e00784207843a01e43200a42a00a42004e418034410025c0e032402) (.sum 16 10 0xa0e6908a2c6a0c522c5034464c123c0a2c062c04)) (.step 114 (.sum 23 23 0x2283924604b0100940801142402200a83a001c6e0108cc0f51880122e00445aa808b00491380242104843a0248640190a80121002a41804082006b03804202020402) (.step 82 (.step 117 (.sum 17 11 0x243aa81c82c6a52300314858a0344626090f028580c2c04) (.sum 13 4 0x87522910e8c10)) (.step 118 (.sum 24 22 0x228ec0400a491809602009412008800346e01046c022c6a00445c00845aa8045802444e00904209043a02443200c42a00442005441803540e01640a010404040402) (.step 84 (.step 119 (.sum 16 16 0x80ee18ec30e450a80c6c1c601c503446142814222c12140e1c0a1c063c040c02) (.sum 24 23 0x1e00ee0028ec0600a8b280961e008801407a00546e04dc6a02845ad8045802045201445000f0420f043a03c43201442a03c42006c41803041202340e04a40a050406050402)) (.step 120 (.sum 21 23 0x903c02415144096180440141d0018dc0346600a32039188028b80145ac022c01513802894018420c21d0190c8048540c41804a08027038088080b402) (.step 119 (.sum 23 23 0x5a03c1200773c00880148dc1811b0402350b44600508b92c11600422800c44a01b88c078108f021d0784320508540810a024211025c1820c81c1d1018aa202100402) (.step 52 (.sum 13 3 0x43c10d0c60) (.step 121 (.sum 21 23 0x2463cbd81e1800eec00440401e8088dc7bc6a7b23008116bc08b025c5225e2800d12818084c043a182190410a8608400f4180e2071e30187180840402) (.step 122 (.sum 25 22 0x9b1e80600f20f00775ca02583c011001407a002a3701371a80a00d002845acc022c004114807889c00f04207821d00f10c802885403c42006620c008d038074814050402) (.step 124 (.sum 15 8 0x91f0a3d06292c502894d118e031c04) (.step 125 (.sum 13 4 0x87d23e1824c0a) (.step 79 (.sum 21 23 0x15c3e8c01dc3a89ec004401e1d0088dc1246c186350091701c8b5e0458006280301098087430432082150310801e8302bc1020207021010a48040a400) (.step 83 (.step 126 (.sum 22 24 0x7c3f0020fa2602981e89ec20258600880051b80fc66011173804580311380e44a00c1083043a0310c80442a03d0a0134220710600141009903810c060fb0101fc02) (.sum 23 23 0x5a03f1200533c00880148dc1811b0402350b44600508b92c11600422800c44a01b88c078108f021d0784320508540810a024211025c1820c81c1d1018aa202100402)) (.sum 26 22 0x48029980c0961a40220011c6e015d1b00ce46a004517003545a810116002d45200111380348420d210e80d243201190a80244200409060128c0e00cd0280ce406044901016f402)))))))))))))))) (.sum 18 18 0xf0258c086031b8346c171a8145c05168145219140544a121006434090a83c0e03030140615010b402))) (.step 72 (.sum 13 4 0x46b4241824c0a) (.step 75 (.step 74 (.sum 22 23 0x1d40961802501e0903c02200a07a00b1b81546c05d1ab0045801d1380c44a01e1087843a0790c80a42a0090a00c4220610600f4100ef0380b4060dd0103d402) (.step 100 (.step 114 (.step 104 (.step 115 (.sum 23 22 0x228730040d091812c040250200480900880320e80071b80423600645aa808b00491380242104843a0248640290a80121002a41804082006b03804202020402) (.sum 15 15 0x1a39987228c8812851986320c50189051186130c201814d01ba021402)) (.sum 22 24 0x7c390040d007a323080961702503f0901802200146e03f1980445ae011600c44e029128030420c10e80c43200f0980bc200710601fc1001f03814c0610b0101fc02)) (.sum 16 15 0xa0e428c84094146c0c6a54600c500c4814460c260c200c0a340674041402)) (.step 127 (.sum 23 22 0x847f4080960401280e0240300440120740028dc0111b00663500445a9008b00411380182103043a0188640110a80221002441803882003d0380a201004400) (.step 104 (.step 114 (.step 115 (.sum 23 22 0x507f07d0e60141a00283230a04b0400901e011007c1d00163700a46c0148b5d011600122901444e00f0841e10e80f21901442a07483008104017e07032402) (.step 69 (.sum 16 11 0xc8e650e4908a2c640c522c5034464c123c0a2c062c04) (.sum 21 23 0x90390041a144096090450c02200e0e800c6e01a330051901c8c40245ac022c01513802894018420c21d0190c8088540c41804a08027038088080b402))) (.step 82 (.step 117 (.sum 17 11 0x243aa81c82c6a52300314858a0344626090f028580c2c04) (.sum 13 4 0x87522910e8c10)) (.step 116 (.sum 21 22 0xa21d1170e40806807e293001100446e206360c31a9178c01045af022c00314018084c043a182190810a81e8304c40e0420520701a8780880c02) (.step 118 (.sum 24 21 0x1e8ec0040e800c0d00380a481809612008800346e01046c022c6a00c45a98045802044e00904209043a02443201842a04c41803940e00640a010404040402) (.step 119 (.sum 22 22 0x7e03b8168ec06c3a05f0d0c00220280740211b84246c12b1a82045af0116001450119128180426010e8604321fd0a83f422079060d740e221010c2402) (.step 85 (.sum 23 22 0xde07702b8aad5012c18022000a3700fc6a0088b5c8116007a29003c5004989000c1081821d00c43205f84c0110901be100394180478140ed01815a02010402) (.step 122 (.step 52 (.sum 13 3 0x43910d0c60) (.step 126 (.sum 23 23 0xf83f00387a0300ee0081a00602aaca04b0f00880058dc0a01a00fa3200a45ad808b0021148032270078420f08740790c80721500642006c8300a703800a05028402) (.sum 15 4 0x81f823d06352460))) (.step 124 (.sum 15 8 0x91f0a3d06292c502894d118e031c04) (.step 125 (.sum 13 4 0x87d23e1824c0a) (.step 79 (.sum 21 23 0xec3e8401dc080d01144f1e025a401100f87401a370411b0458d40c45af022c007138120849043a122190510a8088400f4180ee080d50382080840402) (.step 83 (.sum 23 22 0x170681200a605a13d050258780440080740058dc0851b00723500a45aa808b00411381da250078420f08740790c81c21502442205483014f0382e202049402) (.sum 26 22 0x883401200a6603025869008800471b805746c03391a804645a810116002d45200111380348420d210e80d243201a10a80244200409060128c0e00450280ce406044901016f402)))))))))))) (.step 114 (.step 115 (.sum 23 21 0xa0fe0fa1cc028340050646140960801203c02200503d00b0740058dc0291b3a022c00245202889c01e1083c21d01e43207483008104017e07032402) (.step 69 (.sum 16 11 0xc8e650e4908a2c640c522c5034464c123c0a2c062c04) (.sum 21 22 0x481c8020d0a204b048228601100207a0183a0031b8068cc01464072316011600a89c0144a00c210610e80c8640c41804a08027038088080b402))) (.step 103 (.sum 17 10 0x281c848ce16352918018a42c500a250d118380c1c04) (.step 117 (.sum 13 4 0x8752339824c0a) (.step 118 (.sum 24 23 0x228ec0800ea00c0d091809602009412008800a07a01e07400346e01046c022c6a00245aa8045802444e00904209043a02443200442005441804041003540e010404040402) (.step 116 (.sum 21 21 0x280ec240740a0390101a0c00880403d0091b8608d8144607822c0411403f88c060423021d0610c80f8302640e0a2051c101a2080850402) (.step 119 (.sum 19 22 0x12077048e84812cc0220103d00874018dc0d1b02e35604580189c051280c211843a0c864090a8161404c22068303903822020b402) (.step 52 (.sum 13 3 0x43910d0c60) (.step 123 (.step 122 (.step 121 (.sum 24 22 0x2b8f21e00ee0140d0b880961e008800546e04dc6a00286801445ade045801fc52011c5000f0420f043a03c43201442603c42006f41802340e02f40a04dc06050402) (.sum 25 22 0x9b1e80600f20f00770050342e5012c1e0088002a3701371a80a00d001445acc022c004114807889c00f04207821d00f10c802884c03c42006620c008d03809c814050402)) (.step 124 (.sum 15 8 0x91f0a3d06292c502894d118e031c04) (.sum 23 22 0x1b87c0450f61901dc0183424604b0900880038dc07d1b00322d54045802489c0121082421d01243201a84c0650801520c003c0e05081411501854a02037402))) (.step 124 (.sum 23 20 0x6f1f00f03d80a0685880963c01100501e802a3704dc6a07d0d1f8116009e29011c5001e0843c10e81e21903f4180be81c02d02808e03050402) (.step 125 (.sum 13 4 0x87d23e1824c0a) (.step 83 (.step 126 (.sum 25 24 0x8407e03283e80141a00e00a66c604b0e4022004c0f4001074004e37011d19807a8c920045801aa2700f51280390841c843a03921900710a8038844090418032a0803430381088080df402) (.sum 23 23 0x5a03f1200533c00880500f40291b83023608046a1688c12c11600422800c44a01b88c078108f021d0784320508540810a024211025c1820c81c1d1018aa202100402)) (.sum 26 22 0x1183401200a6603025869008800d01e8011c6e015d1b00ce46a004916a04045800b514800444e00d210834843a03490c80244200409060128c0e01e50280ce406044901016f402)))))))))))))))) (.sum 18 18 0xf0258c086041e80c6e0d1b05c6a05168145219140544a121006434090a83c0e03030140615010b402))))) (.sum 23 20 0x241aca802100823709646c10f8d410116bc022c0c2450180084240100162150d44240d88440f10606e20703ac0c0108143090190d202196402)))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
 (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)≤d₁)
 (pay2:-2*((e+u)%8)≤d₂)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  8*((n+e)/8-((n+e)/8)%2)-2*e≤d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (wm:w=2*g+a-r) (wp:5*w≤4*g+4*r-2*e+5*i+2) (wv:g≤r ∨ w≤2*r+i-4*v) (va:g≤r ∨ (v=1 → a=1)) :
 0≤(12)*k+(11)*r+(-7)*e+(-13)*w+(-7)*g+(16)*i+(16)*b+(-16)*v+(4)*D+(3)*χ+(120)*d₁+(16)*z+(4)*d₂+(-24)*(2*c)+(-14)*c+(9)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0≤uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by clear * - ge;omega
 have sg:2*r-w+2*i-4*v≤uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 ≤ i := by clear * - ii;omega
 have f1 : 0 ≤ b := by clear * - bn;omega
 have f2 : 0 ≤ v := by clear * - vn;omega
 have f3 : 0 ≤ (1)+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 ≤ e := by clear * - en;omega
 have f5 : 0 ≤ (1)+(-e) := by clear * - eu;omega
 have f6 : 0 ≤ a := by clear * - an;omega
 have f7 : 0 ≤ z := by clear * - zn;omega
 have f8 : 0 ≤ r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f9 : 0 ≤ (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f10 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f11 : 0 ≤ g+(-32)*(g/32) := by clear * - gd;omega
 have f12 : 0 ≤ (-g)+(32)*(g/32) := by clear * - gd;omega
 have f13 : 0 ≤ z+(-32)*(z/32) := by clear * - zd;omega
 have f14 : 0 ≤ (-z)+(32)*(z/32) := by clear * - zd;omega
 have f15 : 0 ≤ (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f16 : 0 ≤ k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f17 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f18 : 0 ≤ (1)+D := by clear * - lo;omega
 have f19 : 0 ≤ e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f20 : 0 ≤ (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f21 : 0 ≤ (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f22 : 0 ≤ d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f23 : 0 ≤ xx := by clear * - xn;omega
 have f24 : 0 ≤ y0 := by clear * - yn;omega
 have f25 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f26 : 0 ≤ χ+(-2)*(χ/2) := by clear * - xe;omega
 have f27 : 0 ≤ (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f28 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f29 : 0 ≤ xx+(-2)*(xx/2) := by clear * - xn;omega
 have f30 : 0 ≤ (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f31 : (0 ≤ (-xx) ∨ (0 ≤ (-g)+xx ∨ (0 ≤ (-xx)+(2)*(xx/2) ∨ 0 ≤ (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f32 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f33 : (0 ≤ r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 ∨ 0 ≤ g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f34 : (0 ≤ r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 ∨ 0 ≤ (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f35 : 0 ≤ (-32)+g := by clear * - ge gd;omega
 have f36 : 0 ≤ (-z) := by clear * - zz;omega
 have f37 : 0 ≤ e+(-i) := by clear * - ge no;omega
 have f38 : 0 ≤ e+(-v) := by clear * - ve vn iv ii en;omega
 have f39 : 0 ≤ (-r)+(-w)+(2)*g+a := by clear * - wm;omega
 have f40 : 0 ≤ r+w+(-2)*g+(-a) := by clear * - wm;omega
 have f41 : 0 ≤ (2)+(4)*r+(-2)*e+(-5)*w+(4)*g+(5)*i := by clear * - wp;omega
 have f42 : (0 ≤ r+(-g) ∨ 0 ≤ (2)*r+(-w)+i+(-4)*v) := by clear * - wv;omega
 have f43 : (0 ≤ r+(-g) ∨ (0 ≤ (-v) ∨ (0 ≤ (-1)+a ∧ 0 ≤ (1)+(-a)))) := by clear * - va vn iv ii;omega
 have f44 : 0 ≤ (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f45 : 0 ≤ (2)*e+(2)*u+(-16)*((e+u)/8)+d₂ := by clear * - pay2;omega
 have f46 : 0 ≤ (2)+d₂ := by clear * - pay2 tw;omega
 have f47 : 0 ≤ (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f48 : 0 ≤ (-2)*(c/2)+c := by clear * - cn;omega
 have f49 : 0 ≤ (1)+(2)*(c/2)+(-c) := by clear * - cn;omega
 have f50 : 0 ≤ a+(2)*(c/2)+(-5)*c := by clear * - ca;omega
 have f51 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(2)*(c/2)+(-4)*c := by clear * - cw;omega
 have f52 : (0 ≤ (-c) ∨ 0 ≤ (-v)) := by clear * - cv;omega
 have f53 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f54 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f55 : 0 ≤ (-1)+(-12)*k+(-11)*r+(7)*e+(13)*w+(7)*g+(-16)*i+(-16)*b+(16)*v+(-4)*D+(-120)*d₁+(-16)*z+(-9)*a+(-3)*χ+(-36)*xx+(9)*y0+(-4)*d₂+(62)*c := by clear * - bad mix;omega
 have f56 : (0 ≤ (-1)+(-(χ/2)) ∨ 0 ≤ (χ/2)) := by clear * - ii;omega
 have f57 : (0 ≤ (-(xx/2)) ∨ 0 ≤ (-1)+(xx/2)) := by clear * - ii;omega
 have f58 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := by clear * - ii;omega
 have f59 : (0 ≤ (-((e+u)/8)) ∨ 0 ≤ (-1)+((e+u)/8)) := by clear * - ii;omega
 have f60 : (0 ≤ (-2)+(-(χ/2)) ∨ 0 ≤ (1)+(χ/2)) := by clear * - ii;omega
 have f61 : (0 ≤ (-2)+(-d₂) ∨ 0 ≤ (1)+d₂) := by clear * - ii;omega
 have f62 : (0 ≤ (-u) ∨ 0 ≤ (-1)+u) := by clear * - ii;omega
 have f63 : (0 ≤ (38)+(-r) ∨ 0 ≤ (-39)+r) := by clear * - ii;omega
 have f64 : (0 ≤ (11)+(-k) ∨ 0 ≤ (-12)+k) := by clear * - ii;omega
 have f65 : (0 ≤ (-c) ∨ 0 ≤ (-1)+c) := by clear * - ii;omega
 have f66 : (0 ≤ (3)+(-((e+u)/8)) ∨ 0 ≤ (-4)+((e+u)/8)) := by clear * - ii;omega
 have f67 : (0 ≤ (-4)+(-(χ/2)) ∨ 0 ≤ (3)+(χ/2)) := by clear * - ii;omega
 have f68 : (0 ≤ (3)+(-(xx/2)) ∨ 0 ≤ (-4)+(xx/2)) := by clear * - ii;omega
 have f69 : (0 ≤ (13)+(-((r-e)/2)) ∨ 0 ≤ (-14)+((r-e)/2)) := by clear * - ii;omega
 have f70 : (0 ≤ (20)+(-k) ∨ 0 ≤ (-21)+k) := by clear * - ii;omega
 have f71 : (0 ≤ (4)+(-((e+u)/8)) ∨ 0 ≤ (-5)+((e+u)/8)) := by clear * - ii;omega
 have f72 : (0 ≤ (12)+(-((r-e)/2)) ∨ 0 ≤ (-13)+((r-e)/2)) := by clear * - ii;omega
 have f73 : (0 ≤ (25)+(-k) ∨ 0 ≤ (-26)+k) := by clear * - ii;omega
 have f74 : (0 ≤ (5)+(-((e+u)/8)) ∨ 0 ≤ (-6)+((e+u)/8)) := by clear * - ii;omega
 have f75 : (0 ≤ (-d₁) ∨ 0 ≤ (-1)+d₁) := by clear * - ii;omega
 have f76 : (0 ≤ (21)+(-k) ∨ 0 ≤ (-22)+k) := by clear * - ii;omega
 have f77 : (0 ≤ (11)+(-((r-e)/2)) ∨ 0 ≤ (-12)+((r-e)/2)) := by clear * - ii;omega
 have f78 : (0 ≤ (-(c/2)) ∨ 0 ≤ (-1)+(c/2)) := by clear * - ii;omega
 have f79 : (0 ≤ (55)+(-w) ∨ 0 ≤ (-56)+w) := by clear * - ii;omega
 have f80 : (0 ≤ (-5)+(-(χ/2)) ∨ 0 ≤ (4)+(χ/2)) := by clear * - ii;omega
 have f81 : (0 ≤ (4)+(-(xx/2)) ∨ 0 ≤ (-5)+(xx/2)) := by clear * - ii;omega
 have f82 : (0 ≤ (30)+(-r) ∨ 0 ≤ (-31)+r) := by clear * - ii;omega
 have f83 : (0 ≤ (7)+(-((e+u)/8)) ∨ 0 ≤ (-8)+((e+u)/8)) := by clear * - ii;omega
 have f84 : (0 ≤ (15)+(-((r-e)/2)) ∨ 0 ≤ (-16)+((r-e)/2)) := by clear * - ii;omega
 have f85 : (0 ≤ (35)+(-k) ∨ 0 ≤ (-36)+k) := by clear * - ii;omega
 have f86 : (0 ≤ (1)+(-(g/32)) ∨ 0 ≤ (-2)+(g/32)) := by clear * - ii;omega
 have f87 : (0 ≤ (-(((g-z)/32)/2)) ∨ 0 ≤ (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f88 : (0 ≤ (18)+(-xx) ∨ 0 ≤ (-19)+xx) := by clear * - ii;omega
 have f89 : (0 ≤ (9)+(-(xx/2)) ∨ 0 ≤ (-10)+(xx/2)) := by clear * - ii;omega
 have f90 : (0 ≤ (15)+(-((e+u)/8)) ∨ 0 ≤ (-16)+((e+u)/8)) := by clear * - ii;omega
 have f91 : (0 ≤ (134)+(-u) ∨ 0 ≤ (-135)+u) := by clear * - ii;omega
 have f92 : (0 ≤ (16)+(-((e+u)/8)) ∨ 0 ≤ (-17)+((e+u)/8)) := by clear * - ii;omega
 have f93 : (0 ≤ (35)+(-((r-e)/2)) ∨ 0 ≤ (-36)+((r-e)/2)) := by clear * - ii;omega
 have f94 : (0 ≤ (33)+(-((r-e)/2)) ∨ 0 ≤ (-34)+((r-e)/2)) := by clear * - ii;omega
 have f95 : (0 ≤ (68)+(-k) ∨ 0 ≤ (-69)+k) := by clear * - ii;omega
 have f96 : (0 ≤ (-22)+(-χ) ∨ 0 ≤ (21)+χ) := by clear * - ii;omega
 have f97 : (0 ≤ (10)+(-(xx/2)) ∨ 0 ≤ (-11)+(xx/2)) := by clear * - ii;omega
 have f98 : (0 ≤ (17)+(-((e+u)/8)) ∨ 0 ≤ (-18)+((e+u)/8)) := by clear * - ii;omega
 have f99 : (0 ≤ (-11)+(-(χ/2)) ∨ 0 ≤ (10)+(χ/2)) := by clear * - ii;omega
 have f100 : (0 ≤ (26)+(-k) ∨ 0 ≤ (-27)+k) := by clear * - ii;omega
 have f101 : (0 ≤ (-10)+(-(χ/2)) ∨ 0 ≤ (9)+(χ/2)) := by clear * - ii;omega
 have f102 : (0 ≤ (2)+(-(g/32)) ∨ 0 ≤ (-3)+(g/32)) := by clear * - ii;omega
 have f103 : (0 ≤ (29)+(-r) ∨ 0 ≤ (-30)+r) := by clear * - ii;omega
 have f104 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := by clear * - ii;omega
 have f105 : (0 ≤ (-20)+(-χ) ∨ 0 ≤ (19)+χ) := by clear * - ii;omega
 have f106 : (0 ≤ (40)+(-g) ∨ 0 ≤ (-41)+g) := by clear * - ii;omega
 have f107 : (0 ≤ (25)+(-r) ∨ 0 ≤ (-26)+r) := by clear * - ii;omega
 have f108 : (0 ≤ (19)+(-k) ∨ 0 ≤ (-20)+k) := by clear * - ii;omega
 have f109 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := by clear * - ii;omega
 have f110 : (0 ≤ (22)+(-r) ∨ 0 ≤ (-23)+r) := by clear * - ii;omega
 have f111 : (0 ≤ (10)+(-((r-e)/2)) ∨ 0 ≤ (-11)+((r-e)/2)) := by clear * - ii;omega
 have f112 : (0 ≤ (1)+(-a) ∨ 0 ≤ (-2)+a) := by clear * - ii;omega
 have f113 : (0 ≤ (39)+(-u) ∨ 0 ≤ (-40)+u) := by clear * - ii;omega
 have f114 : (0 ≤ (1)+(-(c/2)) ∨ 0 ≤ (-2)+(c/2)) := by clear * - ii;omega
 have f115 : (0 ≤ (2)+(-c) ∨ 0 ≤ (-3)+c) := by clear * - ii;omega
 have f116 : (0 ≤ (29)+(-k) ∨ 0 ≤ (-30)+k) := by clear * - ii;omega
 have f117 : (0 ≤ (14)+(-((r-e)/2)) ∨ 0 ≤ (-15)+((r-e)/2)) := by clear * - ii;omega
 have f118 : (0 ≤ (16)+(-a) ∨ 0 ≤ (-17)+a) := by clear * - ii;omega
 have f119 : (0 ≤ (6)+(-((e+u)/8)) ∨ 0 ≤ (-7)+((e+u)/8)) := by clear * - ii;omega
 have f120 : (0 ≤ (2)+(-(c/2)) ∨ 0 ≤ (-3)+(c/2)) := by clear * - ii;omega
 have f121 : (0 ≤ (34)+(-r) ∨ 0 ≤ (-35)+r) := by clear * - ii;omega
 have f122 : (0 ≤ (25)+(-a) ∨ 0 ≤ (-26)+a) := by clear * - ii;omega
 have f123 : (0 ≤ (36)+(-k) ∨ 0 ≤ (-37)+k) := by clear * - ii;omega
 have f124 : (0 ≤ (35)+(-r) ∨ 0 ≤ (-36)+r) := by clear * - ii;omega
 have f125 : (0 ≤ (17)+(-((r-e)/2)) ∨ 0 ≤ (-18)+((r-e)/2)) := by clear * - ii;omega
 have f126 : (0 ≤ (3)+(-(c/2)) ∨ 0 ≤ (-4)+(c/2)) := by clear * - ii;omega
 have f127 : (0 ≤ (9)+(-a) ∨ 0 ≤ (-10)+a) := by clear * - ii;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf a) (.leaf z)))) (.branch 9 (.branch 7 (.leaf r) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 11 (.branch 10 (.leaf w) (.leaf g)) (.branch 12 (.leaf (g/32)) (.leaf (z/32)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (((g-z)/32)/2)) (.branch 15 (.leaf u) (.leaf D))) (.branch 17 (.leaf ((e+u)/8)) (.branch 18 (.leaf d₁) (.leaf xx)))) (.branch 22 (.branch 20 (.leaf y0) (.branch 21 (.leaf χ) (.leaf (χ/2)))) (.branch 24 (.branch 23 (.leaf (xx/2)) (.leaf d₂)) (.branch 25 (.leaf (c/2)) (.leaf c)))))) ⟨⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,f31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f32,f33⟩,⟨f34,f35⟩⟩,⟨⟨f36,f37⟩,⟨f38,f39⟩⟩⟩,⟨⟨⟨f40,f41⟩,⟨f42,f43⟩⟩,⟨⟨f44,f45⟩,⟨f46,f47⟩⟩⟩⟩,⟨⟨⟨⟨f48,f49⟩,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,f55⟩⟩⟩,⟨⟨⟨f56,f57⟩,⟨f58,f59⟩⟩,⟨⟨f60,f61⟩,⟨f62,f63⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨f64,f65⟩,⟨f66,f67⟩⟩,⟨⟨f68,f69⟩,⟨f70,f71⟩⟩⟩,⟨⟨⟨f72,f73⟩,⟨f74,f75⟩⟩,⟨⟨f76,f77⟩,⟨f78,f79⟩⟩⟩⟩,⟨⟨⟨⟨f80,f81⟩,⟨f82,f83⟩⟩,⟨⟨f84,f85⟩,⟨f86,f87⟩⟩⟩,⟨⟨⟨f88,f89⟩,⟨f90,f91⟩⟩,⟨⟨f92,f93⟩,⟨f94,f95⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f96,f97⟩,⟨f98,f99⟩⟩,⟨⟨f100,f101⟩,⟨f102,f103⟩⟩⟩,⟨⟨⟨f104,f105⟩,⟨f106,f107⟩⟩,⟨⟨f108,f109⟩,⟨f110,f111⟩⟩⟩⟩,⟨⟨⟨⟨f112,f113⟩,⟨f114,f115⟩⟩,⟨⟨f116,f117⟩,⟨f118,f119⟩⟩⟩,⟨⟨⟨f120,f121⟩,⟨f122,f123⟩⟩,⟨⟨f124,f125⟩,⟨f126,f127⟩⟩⟩⟩⟩⟩⟩
end FC75L
namespace FC75T
open ugQ
private def tbl : Lean.RArray Formula := (.branch 31 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 2))) (.neg (.var 1))))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3)))))) (.branch 6 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.var 6) (.neg (.var 3))) (.mulL (-2) (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 6)) (.var 3)) (.mulL (2) (.var 7)))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 2))) (.neg (.var 0))) (.mulL (-4) (.var 1))))) (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.mulL (32) (.var 11))))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 8) (.neg (.var 6))) (.var 9)) (.var 5)) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.var 6)) (.neg (.var 9))) (.neg (.var 5))) (.var 12))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.var 13)) (.neg (.var 12))) (.mulL (8) (.var 14))))) (.leaf (.le (.num 0) (.var 15))))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 16))))) (.leaf (.le (.num 0) (.add (.var 17) (.mulL (-2) (.var 18)))))) (.branch 18 (.leaf (.le (.num 0) (.add (.neg (.var 17)) (.mulL (2) (.var 18))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 17)) (.var 15)))))) (.branch 21 (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 6)) (.neg (.var 3))) (.neg (.var 9))) (.mulL (2) (.var 10))) (.neg (.var 13))) (.var 5)) (.var 4)) (.neg (.var 12))) (.mulL (4) (.var 15))) (.neg (.var 16)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 6)) (.neg (.var 3))) (.neg (.var 9))) (.var 10)) (.var 5)) (.var 4)) (.neg (.var 17))) (.mulL (4) (.var 15))) (.neg (.var 16)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 6) (.var 3)) (.var 9)) (.mulL (-2) (.var 10))) (.var 13)) (.neg (.var 5))) (.neg (.var 4))) (.var 12)) (.mulL (-4) (.var 15))) (.var 16))) (.le (.num 0) (.add (.add (.add (.neg (.var 10)) (.var 13)) (.var 12)) (.neg (.var 17))))))) (.branch 22 (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 10)))) (.leaf (.le (.num 0) (.neg (.var 5))))))) (.branch 27 (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2))))) (.leaf (.le (.num 0) (.var 12)))) (.branch 26 (.leaf (.le (.num 0) (.neg (.var 12)))) (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 19)))))) (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 13)) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.add (.var 3) (.var 19)) (.mulL (-8) (.var 20)))))) (.branch 30 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 19))) (.mulL (8) (.var 20))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 20))) (.mulL (2) (.var 21)))))))))) (.branch 46 (.branch 38 (.branch 34 (.branch 32 (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-16) (.var 21))) (.var 22)))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.var 6) (.var 9)) (.mulL (-2) (.var 10))) (.neg (.var 4))) (.var 19))) (.le (.num 0) (.add (.add (.add (.add (.var 6) (.mulL (-2) (.var 10))) (.var 2)) (.mulL (2) (.var 19))) (.mulL (-3) (.var 23)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.neg (.var 13)))) (.both (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.var 13)) (.mulL (-8) (.var 24)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 3)) (.neg (.var 13))) (.mulL (8) (.var 24))))))))) (.branch 36 (.branch 35 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 3)) (.var 22)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 25)) (.neg (.var 11)))))) (.branch 37 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.mulL (2) (.var 12))) (.mulL (-16) (.var 14))) (.var 22)))) (.leaf (.le (.num 0) (.add (.num 2) (.var 22))))))) (.branch 42 (.branch 40 (.branch 39 (.leaf (.le (.num 0) (.var 23))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-4) (.var 23)))))) (.branch 41 (.leaf (.le (.num 0) (.add (.add (.var 8) (.var 2)) (.mulL (-2) (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 2))) (.neg (.var 0))) (.mulL (-4) (.var 1))) (.mulL (-3) (.var 23))))))) (.branch 44 (.branch 43 (.leaf (.le (.num 0) (.add (.var 6) (.neg (.var 3))))) (.leaf (.le (.num 0) (.var 13)))) (.branch 45 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-12) (.var 8))) (.mulL (-11) (.var 6))) (.mulL (7) (.var 3))) (.mulL (13) (.var 9))) (.mulL (7) (.var 10))) (.mulL (-16) (.var 2))) (.mulL (-16) (.var 0))) (.mulL (16) (.var 1))) (.mulL (-4) (.var 13))) (.mulL (-120) (.var 25))) (.mulL (-16) (.var 5))) (.mulL (-9) (.var 4))) (.mulL (-3) (.var 17))) (.mulL (-36) (.var 15))) (.mulL (9) (.var 16))) (.mulL (-4) (.var 22))) (.mulL (62) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 18)))) (.le (.num 0) (.var 18)))))))) (.branch 54 (.branch 50 (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 12) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 13)) (.var 8)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.num 8) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 9)) (.var 13))))) (.leaf (.alt (.le (.num 0) (.add (.num 33) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 34)) (.var 6))))))) (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 24)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 24)))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 7)))))))) (.branch 58 (.branch 56 (.branch 55 (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 1)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.num 24) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 25)) (.var 9)))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.num 32) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 33)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.neg (.num 1)) (.var 23))))))) (.branch 60 (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.num 17) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 18)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 6)))))) (.branch 61 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 21)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 32 (.step 19 (.step 33 (.sum 23 21 0xa45818b8ac091148402274b044605088830e1083c420078c360158602010b815e1505282603c84801f0782420c025c1407882425703070201100400) (.step 45 (.sum 23 23 0xa501680522c02445210089c09d12800a244b044604c0800990d82421908042e0578545a1090a521105a41e00483412106012e0a03c4121d081831102070201100400) (.step 46 (.sum 20 23 0x2a05c0c05a024581f44ef0446220400843e4043c0843a1a4360c43019c2a12026064200641807c14244121440c0340a044084c404bc40244400) (.step 47 (.step 48 (.step 49 (.step 50 (.sum 22 23 0x800640681802405a0191605d44eb41118800400610f8c043c0610e8684360f90c080c2a0d80981242002105816c140810482240c08d0280c40808100880400) (.step 51 (.sum 16 15 0xc06618643862184318401c362432342e342a24181412240c1c0a44021400) (.sum 15 4 0x80cc21804211408))) (.step 52 (.sum 22 21 0x540680181782405a019160144521391381244ab41118064441381004e4360310c01cc2a0d8098124200a906016c140a10485440c2410089c400) (.step 53 (.sum 13 4 0x8352189820c08) (.step 54 (.sum 15 5 0x406c10d030e861a0c2e) (.step 55 (.step 56 (.step 57 (.sum 20 22 0x640722a8700806ed006c6006a120680c05a0245808452f0446084441a4381a4361a4300a42e12026064200841607c143040e0640c28400) (.sum 20 21 0x250720106e0c05a02458134521a44e0844af04461a0401a436044300442e09c2a12026064200e41807c141c40c154044140233400)) (.sum 20 24 0x138703f06e4206a5a0680c05a024581f44ef0446034441f0400543e2843c0543a1a4362a4301a42e0a42c12026064201841607c142140e2040420400)) (.step 58 (.sum 14 11 0x207461b94325060c12504140c5021c04f008c00) (.sum 21 23 0x741d0980d81805a0222c0691485589c1044af02230aa100138703443606a180350b84804c0c4200ba0c03d050138240ec0e19a06077010d780463c00))))))) (.sum 20 22 0xc0601205c0c05a024580c4521644ef0446160400843e4043c0843a0e43601c2a12026064201241807c142040c0440804404144022c400)) (.sum 20 21 0x1205e0c05a024580c4521644e0444a02448f04460244416040164360442e01c2a12026064200441a1241807c142040c104022c400))))) (.sum 23 23 0x291601222908044e96088c1401001421f14043c0508740a10d824219055c2a05404c1210901820f07841c0908300970501e2090be40c088810201010b0201100400)) (.step 20 (.sum 20 23 0x2458124520d44ef0446060400843e4043c0843a04436104320dc2a04028064241641e5241c0c41807c143040c0940a1a4081c4044440232400) (.step 59 (.step 45 (.step 60 (.sum 17 9 0x10078043b071301080843c0a1d030b828540c06) (.sum 22 23 0x18007859016806458091150324520d913ad04460081001843e0110d8304320130a814028361090b24220d90781c41805b0507c40c0d90203840428100892400)) (.step 60 (.sum 17 9 0x10078043b071301080843c0a1d030b828540c06) (.sum 20 22 0x800781c05a024580c45410452024501244ef04460843e1243201c2a080280e4201241e4841c0a41807c142a40c12408124043240230400))) (.step 45 (.step 61 (.sum 13 4 0x83d21d9820c08) (.sum 22 25 0x3407a570168064580a11483644eb411180c0400610f8c043c0610e8344321090b81cc2a0600a0d84242b90883641e07106016c140290481a40e1f10306a4081a100892400)) (.step 61 (.sum 13 4 0x83d21d9820c08) (.step 60 (.sum 22 24 0xd001e05405a0191603245206d13ad04460981001843e9810f04c43a0d10c850c2a0600a02a4200d9078d841c07106016c141f10301b40a0390205c40431100892400) (.sum 20 23 0x1807a800781c05a0245810452024501244ef04460843e1243201c2a080280e4201241e4841c0a41807c140c40e2a40c12408124043240230400)))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
 (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)≤d₁)
 (pay2:-2*((e+u)%8)≤d₂)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  8*((n+e)/8-((n+e)/8)%2)-2*e≤d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4≤g) (zz:z=0) (ve:v=1 → e=1) (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) (nv:a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n) :
 0≤(12)*k+(11)*r+(-7)*e+(-13)*w+(-7)*g+(16)*i+(16)*b+(-16)*v+(4)*D+(3)*χ+(120)*d₁+(16)*z+(4)*d₂+(-24)*(2*c)+(-14)*c+(9)*(2*r-middle) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0≤uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by clear * - ge;omega
 have sg:2*r-w+2*i-4*v≤uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 ≤ b := by clear * - bn;omega
 have f1 : 0 ≤ v := by clear * - vn;omega
 have f2 : 0 ≤ (1)+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 ≤ e := by clear * - en;omega
 have f4 : 0 ≤ (1)+(-e) := by clear * - eu;omega
 have f5 : 0 ≤ a := by clear * - an;omega
 have f6 : 0 ≤ z := by clear * - zn;omega
 have f7 : 0 ≤ r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f8 : 0 ≤ (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f9 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f10 : 0 ≤ (-g)+(32)*(g/32) := by clear * - gd;omega
 have f11 : 0 ≤ k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f12 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f13 : 0 ≤ (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f14 : 0 ≤ xx := by clear * - xn;omega
 have f15 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f16 : 0 ≤ χ+(-2)*(χ/2) := by clear * - xe;omega
 have f17 : 0 ≤ (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f18 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f19 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f20 : (0 ≤ r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 ∨ 0 ≤ (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f21 : 0 ≤ (-32)+g := by clear * - ge gd;omega
 have f22 : 0 ≤ (-z) := by clear * - zz;omega
 have f23 : 0 ≤ e+(-i) := by clear * - ge no;omega
 have f24 : 0 ≤ u := by clear * - un;omega
 have f25 : 0 ≤ (-u) := by clear * - un;omega
 have f26 : 0 ≤ (-1)+n := by clear * - np;omega
 have f27 : 0 ≤ (1)+D+(-n) := by clear * - nd1;omega
 have f28 : 0 ≤ e+n+(-8)*((n+e)/8) := by clear * - near1;omega
 have f29 : 0 ≤ (1)+(-e)+(-n)+(8)*((n+e)/8) := by clear * - near1;omega
 have f30 : 0 ≤ (1)+(-((n+e)/8))+(2)*(((n+e)/8)/2) := by clear * - near1;omega
 have f31 : 0 ≤ (2)*e+(-16)*(((n+e)/8)/2)+d₂ := by clear * - near2;omega
 have f32 : (0 ≤ r+w+(-2)*g+(-a)+n ∨ 0 ≤ r+(-2)*g+i+(2)*n+(-3)*c) := by clear * - nv;omega
 have f33 : (0 ≤ (-e)+(-D) ∨ (0 ≤ (2)*e+D+(-8)*((D+2*e)/8) ∧ 0 ≤ (-2)*e+(-D)+(8)*((D+2*e)/8))) := by clear * - nd2;omega
 have f34 : 0 ≤ (2)*e+d₂ := by clear * - near2 np en;omega
 have f35 : 0 ≤ (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f36 : 0 ≤ (2)*e+(2)*u+(-16)*((e+u)/8)+d₂ := by clear * - pay2;omega
 have f37 : 0 ≤ (2)+d₂ := by clear * - pay2 tw;omega
 have f38 : 0 ≤ c := by clear * - cn;omega
 have f39 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f40 : 0 ≤ k+i+(-2)*c := by clear * - ck;omega
 have f41 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f42 : 0 ≤ r+(-e) := by clear * - er en eu rn;omega
 have f43 : 0 ≤ D := by clear * - un lo;omega
 have f44 : 0 ≤ (-1)+(-12)*k+(-11)*r+(7)*e+(13)*w+(7)*g+(-16)*i+(-16)*b+(16)*v+(-4)*D+(-120)*d₁+(-16)*z+(-9)*a+(-3)*χ+(-36)*xx+(9)*y0+(-4)*d₂+(62)*c := by clear * - bad mix;omega
 have f45 : (0 ≤ (-1)+(-(χ/2)) ∨ 0 ≤ (χ/2)) := by clear * - ii;omega
 have f46 : (0 ≤ (9)+(-k) ∨ 0 ≤ (-10)+k) := by clear * - ii;omega
 have f47 : (0 ≤ (12)+(-k) ∨ 0 ≤ (-13)+k) := by clear * - ii;omega
 have f48 : (0 ≤ (8)+(-D) ∨ 0 ≤ (-9)+D) := by clear * - ii;omega
 have f49 : (0 ≤ (33)+(-r) ∨ 0 ≤ (-34)+r) := by clear * - ii;omega
 have f50 : (0 ≤ (22)+(-w) ∨ 0 ≤ (-23)+w) := by clear * - ii;omega
 have f51 : (0 ≤ (1)+(-((D+2*e)/8)) ∨ 0 ≤ (-2)+((D+2*e)/8)) := by clear * - ii;omega
 have f52 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := by clear * - ii;omega
 have f53 : (0 ≤ (16)+(-((r-e)/2)) ∨ 0 ≤ (-17)+((r-e)/2)) := by clear * - ii;omega
 have f54 : (0 ≤ (-((n+e)/8)) ∨ 0 ≤ (-1)+((n+e)/8)) := by clear * - ii;omega
 have f55 : (0 ≤ (24)+(-w) ∨ 0 ≤ (-25)+w) := by clear * - ii;omega
 have f56 : (0 ≤ (32)+(-g) ∨ 0 ≤ (-33)+g) := by clear * - ii;omega
 have f57 : (0 ≤ (-c) ∨ 0 ≤ (-1)+c) := by clear * - ii;omega
 have f58 : (0 ≤ (17)+(-((r-e)/2)) ∨ 0 ≤ (-18)+((r-e)/2)) := by clear * - ii;omega
 have f59 : (0 ≤ (1)+(-r) ∨ 0 ≤ (-2)+r) := by clear * - ii;omega
 have f60 : (0 ≤ (1)+(-(((n+e)/8)/2)) ∨ 0 ≤ (-2)+(((n+e)/8)/2)) := by clear * - ii;omega
 have f61 : (0 ≤ (-((r-e)/2)) ∨ 0 ≤ (-1)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf b) (.branch 2 (.leaf v) (.leaf i))) (.branch 4 (.leaf e) (.branch 5 (.leaf a) (.leaf z)))) (.branch 9 (.branch 7 (.leaf r) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 11 (.branch 10 (.leaf w) (.leaf g)) (.branch 12 (.leaf (g/32)) (.leaf u))))) (.branch 19 (.branch 16 (.branch 14 (.leaf D) (.branch 15 (.leaf ((e+u)/8)) (.leaf xx))) (.branch 17 (.leaf y0) (.branch 18 (.leaf χ) (.leaf (χ/2))))) (.branch 22 (.branch 20 (.leaf n) (.branch 21 (.leaf ((n+e)/8)) (.leaf (((n+e)/8)/2)))) (.branch 24 (.branch 23 (.leaf d₂) (.leaf c)) (.branch 25 (.leaf ((D+2*e)/8)) (.leaf d₁)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨⟨f15,f16⟩,⟨f17,f18⟩⟩,⟨⟨f19,f20⟩,⟨f21,f22⟩⟩⟩,⟨⟨⟨f23,f24⟩,⟨f25,f26⟩⟩,⟨⟨f27,f28⟩,⟨f29,f30⟩⟩⟩⟩⟩,⟨⟨⟨⟨f31,⟨f32,f33⟩⟩,⟨⟨f34,f35⟩,⟨f36,f37⟩⟩⟩,⟨⟨⟨f38,f39⟩,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩⟩,⟨⟨⟨⟨f46,f47⟩,⟨f48,f49⟩⟩,⟨⟨f50,f51⟩,⟨f52,f53⟩⟩⟩,⟨⟨⟨f54,f55⟩,⟨f56,f57⟩⟩,⟨⟨f58,f59⟩,⟨f60,f61⟩⟩⟩⟩⟩⟩
end FC75T
theorem uAu775 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 ≤ 1)
 (nd:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (no:0<g → i≤e) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
 (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)≤d₁)
 (pay2:-2*((e+u)%8)≤d₂)
 (near:u=0 → 0<n → 0<g → (n+e)%8≤1 ∧
  8*((n+e)/8-((n+e)/8)%2)-2*e≤d₂)
 (cuts:ush75 i r e w g a z u D χ middle) :
 0≤(12)*k+(11)*r+(-7)*e+(-13)*w+(-7)*g+(16)*i+(16)*b+(-16)*v+(4)*D+(3)*χ+(120)*d₁+(16)*z+(4)*d₂+(-24)*(2*c)+(-14)*c+(9)*(2*r-middle) := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 · exact FC75A.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts g0 wi zero z3 zl
 have gp:0<g:=by clear * - ge;omega
 have help0:=FC75T.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 · by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
   · by_cases wi:w≤r+i
     · exact FC75B.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w≤4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact FC75L.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve wm wp (.inl gr) (.inl gr)
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv
 · exact help0 kn lg vr un np (by
     by_cases h:2*g+3*c≤r+i
     ·right;clear * - h np;omega
     by_cases hp:a+2*g≤w+r
     ·left;clear * - hp np;omega
     exact (strong gp (by omega) (by omega)).2.2)
 · exact FC75L.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve wm wp (.inr wv) (.inr va)
end ProximityPrize.SubmissionBinaryLower.T60
