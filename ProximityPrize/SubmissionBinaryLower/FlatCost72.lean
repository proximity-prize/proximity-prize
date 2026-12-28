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
namespace FC76A
open ugQ
private def tbl : Lean.RArray Formula := (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.le (.num 0) (.var 4)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 5))) (.branch 8 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 3))) (.mulL (-2) (.var 7))))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 3)) (.mulL (2) (.var 7))))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 8) (.var 0)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.var 4)) (.neg (.var 9))) (.neg (.var 6))) (.var 10)))) (.branch 14 (.leaf (.le (.num 0) (.add (.num 1) (.var 11)))) (.leaf (.le (.num 0) (.add (.add (.var 3) (.var 10)) (.mulL (-8) (.var 12))))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 10))) (.mulL (8) (.var 12))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.var 11)) (.neg (.var 10))) (.mulL (8) (.var 12))))) (.leaf (.le (.num 0) (.var 13)))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 4) (.var 0)) (.mulL (-2) (.var 13))))) (.branch 20 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 14))))) (.leaf (.le (.num 0) (.add (.var 15) (.mulL (-2) (.var 16))))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.neg (.var 15)) (.mulL (2) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.var 13))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 3))) (.neg (.var 9))) (.mulL (2) (.var 17))) (.neg (.var 11))) (.var 6)) (.var 5)) (.neg (.var 10))) (.mulL (4) (.var 13))) (.neg (.var 14)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 3))) (.neg (.var 9))) (.var 17)) (.var 6)) (.var 5)) (.neg (.var 15))) (.mulL (4) (.var 13))) (.neg (.var 14)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 3)) (.var 9)) (.neg (.var 17))) (.neg (.var 6))) (.neg (.var 5))) (.var 15)) (.mulL (-4) (.var 13))) (.var 14))) (.le (.num 0) (.add (.add (.add (.var 17) (.neg (.var 11))) (.neg (.var 10))) (.var 15)))))))))) (.branch 37 (.branch 31 (.branch 28 (.branch 26 (.leaf (.le (.num 0) (.var 17))) (.branch 27 (.leaf (.le (.num 0) (.neg (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 9))) (.var 0)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.var 9)) (.le (.num 0) (.add (.var 8) (.var 9))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 4))) (.le (.num 0) (.neg (.var 9)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 8) (.neg (.var 4))) (.var 9)) (.var 11))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.var 4)) (.neg (.var 9))) (.var 11)))))))) (.branch 34 (.branch 32 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 0))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5)))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.var 0)) (.neg (.var 2)))))) (.leaf (.le (.num 0) (.var 18))))) (.branch 35 (.leaf (.le (.num 0) (.add (.add (.var 8) (.var 9)) (.var 0)))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.var 11)) (.var 10)) (.mulL (-8) (.var 12))))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-3) (.var 19))))))))) (.branch 43 (.branch 40 (.branch 38 (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-4) (.var 19))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.var 8) (.var 0)) (.mulL (-2) (.var 19))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (-3) (.var 19))))))) (.branch 41 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 3))))) (.branch 42 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-7) (.var 8))) (.mulL (-14) (.var 4))) (.mulL (7) (.var 3))) (.mulL (16) (.var 9))) (.mulL (6) (.var 17))) (.mulL (-32) (.var 0))) (.mulL (-22) (.var 1))) (.mulL (32) (.var 2))) (.mulL (-7) (.var 11))) (.mulL (-196) (.var 18))) (.mulL (-13) (.var 6))) (.mulL (-13) (.var 5))) (.mulL (-5) (.var 15))) (.mulL (-52) (.var 13))) (.mulL (13) (.var 14))) (.mulL (18) (.var 19))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 15)))) (.le (.num 0) (.var 15))))))) (.branch 46 (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 16)))) (.le (.num 0) (.var 16)))) (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))))) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 8)))) (.le (.num 0) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 30 (.step 23 (.step 24 (.step 29 (.sum 19 15 0x31481a246244219078400e82a1b12c3405060240b84a0c0940e128140d0185a010b400) (.sum 21 17 0x1c5202a270111201388d264420dc1e0940e86f868078300d8170030801283c1b4180da070710104c8043d400)) (.step 29 (.sum 19 15 0x31481a246244219078400e82a1b12c34050601a0b84a0c0940e128140d0185a010b400) (.sum 21 17 0x1c5202a270111201388d264420dc1e0940e86f8680783009c170030801283c1b4180da070710104c8043d400))) (.step 24 (.step 31 (.step 29 (.step 42 (.step 43 (.sum 21 17 0x13005600a29013129888842c03e0381e0800e81e86415030442162610a84484c2240e0ee060710202c80420400) (.sum 13 3 0x41590a8c28)) (.sum 19 13 0x9054018a40d12312210383c20074150d84e1a0682e128140d0185a010b400)) (.sum 20 16 0x145204c4ac44420703c0e83b1d83a0ec340882e0dc2c04c2604c2204c0e01c06204041640240400)) (.step 31 (.sum 21 16 0x162902512806891ea4423f01f0460f04486c26c340bc170910b01284c0940e13a05019018a080837402) (.step 29 (.step 43 (.sum 22 19 0x1960560111480e44e01f12b104420be0f84803a0d50d81543400c0c0dc42c32d0a8374260710801c41c0dd0380340819900821400) (.sum 19 17 0xa056018a4051401a24624420807c0e0f0801d094360b8680a0b82a140442620844110385a0107400)) (.sum 20 16 0x145204c4ac44420703c0e83b1d83a0ec340882e0dc2c04c2604c2204c0e01c06204041640240400)))) (.step 29 (.sum 19 15 0x31481a246244219078400e82a1b12c34120601a0b84a0c0940e128140d0185a010b400) (.sum 21 17 0x1c5202a270111200a88d264420dc1e0940e86f8681b03009c17015080368301b40e04a030710104c8043d400)))) (.step 43 (.sum 20 18 0x720560145204c4ac44420703c02436064343e42c3942a0d42605424074160d40e08c0c07408044041d40208400) (.step 23 (.step 29 (.step 44 (.step 45 (.step 46 (.step 47 (.sum 22 18 0x88178320560151480445005b1284c444f511084203c0c00e85c43407c0b8194282210881f4180710584140e02f0308a402) (.step 28 (.step 48 (.sum 20 18 0xc0600a056014520445004c4ac44420a03c2003a0c4340302e054280a4262842203418204140d40e05c0c16402) (.sum 20 19 0x480601005e1485c3605a0a0560145204c4ac44422403c2003a4e038404341d02e05428204241d4180d40e1640616402)) (.sum 20 19 0xa05e0e85c2405a0a0560145204c4a0c444c44421e03c2003a30038344341702e0542814424174180d40e1040616402))) (.sum 19 18 0x202e05056018a4051401a2706444c4884180f0201d084340505c0b0a0221310422058301b038720101400)) (.step 49 (.sum 13 4 0x83121690b0c12) (.sum 20 20 0x1c0620a0560145204c4ac44420803a104340502e0542808426204220c41a05418064160e4100d40e03c0c0c4061c4020e400))) (.sum 21 18 0x1a0b00f05600e290111400289c0c44c036230851124c8841103c1601d0c10d02705c07c280361004f0602781c22402)) (.step 32 (.sum 19 18 0x282b00c520689d8910808200703a108680a0b81614044262084419068160c06c0e088181101072010b400) (.sum 22 19 0x1e05600d1481044e0071280a444931108200400a80e83c4340540b80f428049098484220a90681541809d03810c0c14900846400))) (.step 29 (.sum 21 15 0xd8158038a40944805a22499108150781c03a0e61a04e0b836850054160aa050250184c80416400) (.sum 23 19 0x3d815803e2901d44e01889405f11adf22100583c17207420b0d02ac1707b42801884c0c10880be1000c40e04280c1f101061201115400)))))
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
 0≤(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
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
 have f2 : 0 ≤ (1)+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 ≤ e := by clear * - en;omega
 have f4 : 0 ≤ (1)+(-e) := by clear * - eu;omega
 have f5 : 0 ≤ r := by clear * - rn;omega
 have f6 : 0 ≤ a := by clear * - an;omega
 have f7 : 0 ≤ z := by clear * - zn;omega
 have f8 : 0 ≤ r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f9 : 0 ≤ (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f10 : 0 ≤ k+i := by clear * - ki;omega
 have f11 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f12 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f13 : 0 ≤ (1)+D := by clear * - lo;omega
 have f14 : 0 ≤ e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f15 : 0 ≤ (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f16 : 0 ≤ (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f17 : 0 ≤ xx := by clear * - xn;omega
 have f18 : 0 ≤ r+i+(-2)*xx := by clear * - xu;omega
 have f19 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f20 : 0 ≤ χ+(-2)*(χ/2) := by clear * - xe;omega
 have f21 : 0 ≤ (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f22 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f23 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f24 : (0 ≤ r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 ∨ 0 ≤ g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f25 : 0 ≤ g := by clear * - g0;omega
 have f26 : 0 ≤ (-g) := by clear * - g0;omega
 have f27 : 0 ≤ r+(-w)+i := by clear * - wi;omega
 have f28 : (0 ≤ w ∨ 0 ≤ k+w) := by clear * - zero;omega
 have f29 : (0 ≤ (-v) ∨ (0 ≤ (-2)+r ∧ 0 ≤ (-w))) := by clear * - z3 vn iv ii;omega
 have f30 : (0 ≤ k+(-r)+w+D ∨ 0 ≤ (-k)+r+(-w)+D) := by clear * - zl;omega
 have f31 : (0 ≤ (-w) ∨ (0 ≤ (-1)+i ∨ 0 ≤ (-2)+a)) := by clear * - pol g0;omega
 have f32 : (0 ≤ (-e) ∨ 0 ≤ (-i)+(-v)) := by clear * - src g0 eu;omega
 have f33 : 0 ≤ d₁ := by clear * - pay1 g0 gd zd zn;omega
 have f34 : 0 ≤ k+w+i := by clear * - zero ki ii;omega
 have f35 : 0 ≤ (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f36 : 0 ≤ r+(-3)*c := by clear * - cr;omega
 have f37 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f38 : 0 ≤ k+i+(-2)*c := by clear * - ck;omega
 have f39 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f40 : 0 ≤ r+(-e) := by clear * - er en eu rn;omega
 have f41 : 0 ≤ (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 have f42 : (0 ≤ (-1)+(-χ) ∨ 0 ≤ χ) := by clear * - ii;omega
 have f43 : (0 ≤ (-1)+(-(χ/2)) ∨ 0 ≤ (χ/2)) := by clear * - ii;omega
 have f44 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := by clear * - ii;omega
 have f45 : (0 ≤ (-r) ∨ 0 ≤ (-1)+r) := by clear * - ii;omega
 have f46 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := by clear * - ii;omega
 have f47 : (0 ≤ (-y0) ∨ 0 ≤ (-1)+y0) := by clear * - ii;omega
 have f48 : (0 ≤ (-1)+(-k) ∨ 0 ≤ k) := by clear * - ii;omega
 have f49 : (0 ≤ (-((r-e)/2)) ∨ 0 ≤ (-1)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf e) (.leaf r)))) (.branch 7 (.branch 6 (.leaf a) (.leaf z)) (.branch 8 (.leaf ((r-e)/2)) (.branch 9 (.leaf k) (.leaf w))))) (.branch 15 (.branch 12 (.branch 11 (.leaf u) (.leaf D)) (.branch 13 (.leaf ((e+u)/8)) (.branch 14 (.leaf xx) (.leaf y0)))) (.branch 17 (.branch 16 (.leaf χ) (.leaf (χ/2))) (.branch 18 (.leaf g) (.branch 19 (.leaf d₁) (.leaf c)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩,⟨⟨⟨f37,⟨f38,f39⟩⟩,⟨f40,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩⟩⟩
end FC76A
namespace FC76B
open ugQ
private def tbl : Lean.RArray Formula := (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.le (.num 0) (.var 4)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.var 5))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 7))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))) (.leaf (.le (.num 0) (.add (.neg (.var 8)) (.mulL (32) (.var 9))))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 6) (.neg (.var 10))) (.var 7)) (.var 5)) (.neg (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 6)) (.var 10)) (.neg (.var 7))) (.neg (.var 5))) (.var 11))))) (.branch 13 (.leaf (.le (.num 0) (.add (.num 1) (.var 12)))) (.leaf (.le (.num 0) (.var 13))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 14))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.var 13)))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 10)) (.neg (.var 3))) (.neg (.var 7))) (.mulL (2) (.var 8))) (.neg (.var 12))) (.var 5)) (.var 4)) (.neg (.var 11))) (.mulL (4) (.var 13))) (.neg (.var 14)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 10)) (.neg (.var 3))) (.neg (.var 7))) (.var 8)) (.var 5)) (.var 4)) (.neg (.var 15))) (.mulL (4) (.var 13))) (.neg (.var 14)))))))) (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 10) (.var 3)) (.var 7)) (.mulL (-2) (.var 8))) (.var 12)) (.neg (.var 5))) (.neg (.var 4))) (.var 11)) (.mulL (-4) (.var 13))) (.var 14))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.var 12)) (.var 11)) (.neg (.var 15)))))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 8))))) (.branch 20 (.leaf (.le (.num 0) (.neg (.var 5)))) (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2)))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.var 10) (.neg (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.neg (.var 7))) (.var 0))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 10) (.mulL (-2) (.var 8))) (.var 0)) (.mulL (-3) (.var 16)))) (.le (.num 0) (.add (.add (.add (.var 10) (.var 7)) (.mulL (-2) (.var 8))) (.neg (.var 4)))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 17)) (.neg (.var 9))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-4) (.var 16)))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 7))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (-3) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-7) (.var 6))) (.mulL (-14) (.var 10))) (.mulL (7) (.var 3))) (.mulL (16) (.var 7))) (.mulL (6) (.var 8))) (.mulL (-32) (.var 0))) (.mulL (-22) (.var 1))) (.mulL (32) (.var 2))) (.mulL (-7) (.var 12))) (.mulL (-196) (.var 17))) (.mulL (-13) (.var 5))) (.mulL (-13) (.var 4))) (.mulL (-5) (.var 15))) (.mulL (-52) (.var 13))) (.mulL (13) (.var 14))) (.mulL (18) (.var 16))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 17 (.step 23 (.step 16 (.sum 22 19 0x44381810cb104300e00b848c240500801441e0810706c41a0c106014416063048184100d10382040c021028204061c100820400) (.sum 24 18 0x1443835a432f5043019602e03e42c030428272c240bc02012041e04841c08c41807ac1204641004840e04840c1384061fe402112400)) (.step 16 (.sum 24 19 0x14438078436f5043011802e08ac240d402006441e03041c05c41a1604180d441607ac1203841010440e14840c048408040404268402070400) (.sum 22 18 0x110e012434c410c03c42c0e10a80442802109834c240700883c0201410781441c07105018c120090307c406161008c0400))) (.step 16 (.sum 22 18 0x110e012434c410c03c42c0e10a80442802109834c240f0088200201410781441c07105018c120090307c406161008c0400) (.sum 22 18 0x110e012434c410c03c42c0e10a80442802109834c24070088200201410781441c07105018c120090307c406161008c0400)))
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
 0≤(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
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
 have f8 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f9 : 0 ≤ (-g)+(32)*(g/32) := by clear * - gd;omega
 have f10 : 0 ≤ k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f11 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f12 : 0 ≤ (1)+D := by clear * - lo;omega
 have f13 : 0 ≤ xx := by clear * - xn;omega
 have f14 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f15 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f16 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f17 : (0 ≤ r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 ∨ 0 ≤ (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f18 : 0 ≤ (-32)+g := by clear * - ge gd;omega
 have f19 : 0 ≤ (-z) := by clear * - zz;omega
 have f20 : 0 ≤ e+(-v) := by clear * - ve vn iv ii en;omega
 have f21 : 0 ≤ r+(-g) := by clear * - gr;omega
 have f22 : 0 ≤ r+(-w)+i := by clear * - wi;omega
 have f23 : (0 ≤ r+(-2)*g+i+(-3)*c ∨ 0 ≤ r+w+(-2)*g+(-a)) := by clear * - away;omega
 have f24 : 0 ≤ (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f25 : 0 ≤ c := by clear * - cn;omega
 have f26 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f27 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f28 : 0 ≤ (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf e))) (.branch 6 (.branch 5 (.leaf a) (.leaf z)) (.branch 7 (.leaf k) (.branch 8 (.leaf w) (.leaf g))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (g/32)) (.leaf r)) (.branch 12 (.leaf u) (.leaf D))) (.branch 15 (.branch 14 (.leaf xx) (.leaf y0)) (.branch 16 (.leaf χ) (.branch 17 (.leaf c) (.leaf d₁)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩
end FC76B
namespace FC76L
open ugQ
private def tbl : Lean.RArray Formula := (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3)))))) (.branch 7 (.leaf (.le (.num 0) (.var 4))) (.branch 8 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.neg (.var 3))) (.mulL (-2) (.var 7))))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.neg (.var 6)) (.var 3)) (.mulL (2) (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.mulL (32) (.var 11))))) (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-32) (.var 12))))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.add (.neg (.var 5)) (.mulL (32) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 11))) (.var 12)) (.mulL (2) (.var 13)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 8) (.neg (.var 6))) (.var 9)) (.var 5)) (.neg (.var 14))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.var 6)) (.neg (.var 9))) (.neg (.var 5))) (.var 14)))) (.leaf (.le (.num 0) (.add (.num 1) (.var 15))))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 3) (.var 14)) (.mulL (-8) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 14))) (.mulL (8) (.var 16)))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.var 15)) (.neg (.var 14))) (.mulL (8) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.var 17) (.mulL (-2) (.var 12))) (.mulL (-2) (.var 13))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.var 18))) (.leaf (.le (.num 0) (.var 19)))) (.branch 25 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 19))))) (.branch 26 (.leaf (.le (.num 0) (.add (.var 20) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.neg (.var 20)) (.mulL (2) (.var 21))))))))) (.branch 32 (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 20)) (.var 18)))) (.leaf (.le (.num 0) (.add (.var 18) (.mulL (-2) (.var 22)))))) (.branch 30 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 18))) (.mulL (2) (.var 22))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.alt (.le (.num 0) (.add (.neg (.var 10)) (.var 18))) (.alt (.le (.num 0) (.add (.neg (.var 18)) (.mulL (2) (.var 22)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 20))) (.neg (.var 18)))))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 6)) (.neg (.var 3))) (.neg (.var 9))) (.mulL (2) (.var 10))) (.neg (.var 15))) (.var 5)) (.var 4)) (.neg (.var 14))) (.mulL (4) (.var 18))) (.neg (.var 19)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 6)) (.neg (.var 3))) (.neg (.var 9))) (.var 10)) (.var 5)) (.var 4)) (.neg (.var 20))) (.mulL (4) (.var 18))) (.neg (.var 19))))))))) (.branch 34 (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 6) (.var 3)) (.var 9)) (.neg (.var 10))) (.neg (.var 5))) (.neg (.var 4))) (.var 20)) (.mulL (-4) (.var 18))) (.var 19))) (.le (.num 0) (.add (.add (.add (.var 10) (.neg (.var 15))) (.neg (.var 14))) (.var 20))))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 10))))) (.branch 35 (.leaf (.le (.num 0) (.neg (.var 5)))) (.branch 36 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 0))))) (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2))))))))))) (.branch 56 (.branch 46 (.branch 41 (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 6)) (.neg (.var 9))) (.mulL (2) (.var 10))) (.var 4)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.var 9)) (.mulL (-2) (.var 10))) (.neg (.var 4)))))) (.branch 40 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (4) (.var 6))) (.mulL (-2) (.var 3))) (.mulL (-5) (.var 9))) (.mulL (4) (.var 10))) (.mulL (5) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.var 6) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 9))) (.var 0)) (.mulL (-4) (.var 2)))))))) (.branch 43 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.var 6) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 2))) (.both (.le (.num 0) (.add (.neg (.num 1)) (.var 4))) (.le (.num 0) (.add (.num 1) (.neg (.var 4)))))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 17)) (.neg (.var 11)))))) (.branch 44 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.var 15)) (.var 14)) (.mulL (-8) (.var 16))))) (.branch 45 (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-4) (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (-3) (.var 23))))))))) (.branch 51 (.branch 48 (.branch 47 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-7) (.var 8))) (.mulL (-14) (.var 6))) (.mulL (7) (.var 3))) (.mulL (16) (.var 9))) (.mulL (6) (.var 10))) (.mulL (-32) (.var 0))) (.mulL (-22) (.var 1))) (.mulL (32) (.var 2))) (.mulL (-7) (.var 15))) (.mulL (-196) (.var 17))) (.mulL (-13) (.var 5))) (.mulL (-13) (.var 4))) (.mulL (-5) (.var 20))) (.mulL (-52) (.var 18))) (.mulL (13) (.var 19))) (.mulL (18) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 16)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 21)))) (.le (.num 0) (.add (.num 3) (.var 21))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 16)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.num 35) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 36)) (.var 10))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.num 45) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 46)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 8)))))))))) (.branch 65 (.branch 60 (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.add (.neg (.num 1)) (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.num 34) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 35)) (.var 10)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.num 14) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 15)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 11))))))) (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13))))) (.leaf (.alt (.le (.num 0) (.add (.num 31) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 32)) (.var 7)))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 22))))) (.branch 64 (.leaf (.alt (.le (.num 0) (.add (.num 62) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 63)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 127) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 128)) (.var 9))))))))) (.branch 70 (.branch 67 (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 16)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 11)) (.neg (.var 21)))) (.le (.num 0) (.add (.num 10) (.var 21)))))) (.branch 68 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 18)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 18))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.num 42) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 43)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 6)))))))) (.branch 72 (.branch 71 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 20)))) (.le (.num 0) (.var 20))))) (.branch 73 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 21)))) (.le (.num 0) (.var 21)))) (.branch 74 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 42) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 43)) (.var 9))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 31 (.sum 24 19 0x1445c07845af5045411844c08ac420d403e06443603043005c42c1604220d442007ac1603841410440e14840c048408040404268402070400) (.step 47 (.sum 24 20 0x6a005e01445c07845af5045410044c146c420bc03e1204360484300d442608c4220d442007ac1603841411c40e14840c104408040404268402070400) (.step 48 (.step 32 (.step 49 (.step 50 (.step 53 (.step 54 (.step 56 (.sum 17 11 0x401c0a0c10454062502100486c2c34061803058181c0c0a) (.sum 25 17 0x16f807002c436007917010e8b004ec4e0c2226039512023407c1b043603621803490880d282806c40e0b4a0604dd0185fa804233c00)) (.step 57 (.sum 15 8 0xc0e521b10320c4e48945118e031c04) (.step 40 (.sum 12 5 0x86c86a864850c4a) (.step 56 (.sum 17 4 0x439401c208a80c16) (.sum 26 17 0x2df007003b01a803c45c0349168070c58084814015844c08d00f836043603610c01a442203610381bfc0c024102041040417e90082f8400))))) (.step 56 (.sum 17 4 0x8038021aa08a80c16) (.sum 25 18 0x37200e058806201222e01f91680878b006a44e11822606e11200188881e003e16221d0a510d801885c0fc4220f0606034101872c8041c4400))) (.step 56 (.sum 17 11 0x401c0a0c10454062502100486c2c34061803058181c0c0a) (.sum 25 18 0x37200e01e08642c403100911700fc8b4043c5803522708c113037089000c4440f001f0b110e852886c00c42e07e211034101872c8041c4400))) (.step 56 (.sum 17 12 0x80381018820c1045406250210048700c34061803058181c0c0a) (.step 40 (.sum 24 17 0xf5007001445c04645a025c581e0850005c4e022c4a03b448051c420bc03e12043604843008c42204840e12d4061fe4022bfc00) (.step 58 (.sum 23 18 0x3b03a7a80700148b80b51601bc28011c4e0e08981780f84821b02443008c84408d0501da0902440e0ce8180a90107fa01048400) (.step 59 (.sum 26 19 0x31e00760f041d0f50070005117004645a0097160005c4e008b12816844802f00f812043601210c008c422063d0581e0c1001210380b3c0807f9008192c00) (.step 60 (.sum 18 5 0x20078401d80c44410700c18) (.step 61 (.step 62 (.step 63 (.sum 24 19 0x3b07ef5007800a45c02d45804e85004d44c05e03e0904360244307a842a04642207ac1a040c1409ec0e04440c0184080fc40411cc02030400) (.sum 22 21 0xe07e1201f01e07ac401e00245c025160148500071381644c0680f82443a0910d98842a03908818c1a03d04818c0e035030124040b100824400)) (.sum 24 21 0x90007c24a07a01045c03845a01e458038456c40454051850034c4e04044c05004048043812043003842806241612541212040e14240c17c40a026404198402)) (.step 62 (.step 64 (.sum 22 21 0x120801201f04607ac401e00245c0251601344c0911201a03e0910e8244366210a80e4220630680741408d04018c0e0290300b4080cd0082b400) (.step 65 (.sum 26 20 0xbba0208660880014117016845808c115bd4045405cd130213c460bc00f848043604810c080d42617750801ea416101b0506fd40e04ad030259c081869010ae6c02) (.sum 21 23 0x1c0209bc0f80207ae803c009170128b00e4565022a074140308980ec441481f1bd0e86686c0f42e742150390781d8340541600a080d10105880423400))) (.step 66 (.sum 24 19 0x10708400c45c02a45a016c5893045406a05002ac4c05683e116436083c34045c30054422049c16045c0e059c0c002c080d0404132402098400) (.sum 24 20 0x12508422c07c00c45c03645893045406a05002ac4c05683e116438092c32045c30054422049c1602a414045c0e03a40c002c080d0404132402098400)))))))))) (.sum 24 20 0x4d0605d405e01445c07845af5045414844c18e84010403e026c340bac2421ac220d442007ac160384140d440e14840c042c0a040404268402070400)) (.step 67 (.sum 14 9 0x20864180c4c3110c4220f8c3230b8c08) (.step 32 (.step 40 (.sum 24 17 0x2d006001445c04645a025c58f504541e0850005c4e025c4c08344811444210403e16843208c42207ac160e54061fe402277c00) (.step 55 (.step 68 (.step 69 (.step 70 (.sum 16 13 0x808c288a1c4c14463442142614200c14140e1c0c0c062c040c02) (.sum 15 4 0x811822206120c0a)) (.step 49 (.step 30 (.sum 12 2 0x88683c) (.step 30 (.sum 13 4 0x8313109078c3a) (.step 30 (.sum 13 3 0x221a0c483c) (.sum 13 4 0x4434181078c32)))) (.step 70 (.step 71 (.step 56 (.step 51 (.step 41 (.sum 22 22 0xe01b8a00621a0180a005e0111701845ac411508005205112838c420800f8504380d10c8144300510901c42205107818c160210501040a1e100820400) (.step 41 (.step 52 (.sum 24 21 0x6a0068b4006201445c07845af5045402044a026c420640405a043816843001c4280b84260704220d442007ac1603841423c40e14840c040404268402070400) (.sum 22 20 0x3801a0b00669001880445c0491601c456c411508005210113094c42050101204381210c01c41e0630582c40e1d90306840a16100880400)) (.sum 22 19 0x2406e16019a400620111701845ac411506c0520911305cc42050101204381210c01c422063058084141210383040a1e100820400))) (.step 50 (.step 72 (.step 73 (.sum 13 4 0x8492229824c0a) (.sum 18 15 0x10920424300700219808641018b0454051280840090e00c34030c01c16030400c0e)) (.sum 13 3 0x424111cc32)) (.sum 22 20 0x4802302006e120192400620111701845ac4115010446053108140404810e0484300710a00842609108018c160610506c40e10101088402))) (.sum 22 21 0x7408c03a2224c0700381b9780620381800345c0371600544c020100bc43801d0c82f43003b0a006c220750802041413103826c0c08101062402)) (.sum 23 17 0x9008e14911417c1b80422e0244580608ad88115019e2606803e06084c02108818a0b04bc1401f8180b90107de0101dc00)) (.sum 15 4 0x811822206120c0a)))) (.step 56 (.step 49 (.step 30 (.sum 12 2 0x88683c) (.step 30 (.sum 13 4 0x8313109078c3a) (.step 30 (.sum 13 3 0x221a0c483c) (.sum 13 4 0x4434181078c32)))) (.step 73 (.step 70 (.sum 17 11 0xc24a01182088042803130188c144212130704818182404) (.sum 15 11 0x424a046086e10a031106120c1e182450286032c04)) (.sum 22 21 0x2e092026221ee0700701b8480620031700345a9411500944a04511800c4400a100244380250c003c2202707812c160210501741007101016402))) (.sum 21 17 0x30086c403804c1b8600c00245c0622d03a1401a8980e03e0c2190310c01c84404c1406207065030788083cc02))) (.step 74 (.step 49 (.step 30 (.sum 12 2 0x88683c) (.step 30 (.sum 13 4 0x8313109078c3a) (.step 30 (.sum 13 3 0x221a0c483c) (.sum 13 4 0x4434181078c32)))) (.step 70 (.step 41 (.sum 22 20 0x16251a00620a01800445c03916807c58c41150648520b31280c4423410e0144320d10c01c4220630583440e071028484061990089e400) (.step 41 (.sum 23 21 0x370945c81182521ba4003100845c0488b188115065c29014c4a0698900a01012021c0904300708500930982e6100314161d981c15f03058201100400) (.sum 25 21 0x108945c804602ec1ba4000c402045c06022d62011503dc0a405244a069224028010120087024043007021402490982e48400c4416005e0a0ec903871780419dc00))) (.step 41 (.sum 22 21 0x3a094380230e00621601800445c0491601c456c41150760520291284ac420600f8704380b10c81c43007107818c160f10288040616100900400) (.step 41 (.sum 22 20 0x2c0250e008c9001880445c0491601c456c411508005210113094c42050101204381210c01c41e0630582c40e1d90306840a16100880400) (.sum 22 20 0x140250e008c9001880445c049163104540d814820050053108140404810e0484300710901c42207107818c160b10384c40a16100860400))))) (.step 49 (.step 30 (.sum 12 2 0x88683c) (.step 30 (.sum 13 4 0x8313109078c3a) (.step 30 (.sum 13 3 0x221a0c483c) (.sum 13 4 0x4434181078c32)))) (.step 56 (.step 50 (.step 70 (.sum 18 12 0x4250408c801c0086e021920454031280c26030801416030380c08) (.sum 24 21 0x3409403808cb5c07002286409006200145c004c58c2045402005003044a00504004843801243000742400742200741e06141600b40e01340a060404016402)) (.step 70 (.sum 26 21 0xd70941d70231f6a07003d01b8558062002717001d45a00551626b045402591280bc44800be1002ac43802ad0c0042c2802a50980ebc2004d7058196c0e03b90080d9400) (.step 69 (.sum 15 8 0x9114a1906272c4c288cd108e031c04) (.step 41 (.sum 24 20 0x8200620c806001445c04645a025c58f504541e0852005c4e0dec4a01044241043806443210443008c42207ac1610440e08140a1684061fe4022fac00) (.step 41 (.step 73 (.sum 13 4 0x8492229824c0a) (.sum 25 22 0x16612411808ca760380b4018800a8b8016c5800be2b63011501400a400ec4e021e2500641002d087005a430005e12002f08804683c0c641602ce0800dd0380dc804057c00)) (.step 73 (.sum 13 4 0x8492229824c0a) (.sum 23 21 0x60940681240e0232ee0380900620028b801316003a2b6a04540190a60201400d2250050400908700490c003a0f03541603482002d0380b201018400))))))) (.sum 24 17 0x8b00701b006000c45c02a45a016c5808045406a05007044c09c03e0d8432054422004416059c0c0484080d0404132402098400)))))) (.sum 24 19 0x4a005e01445c07845a094456f5045414844c026c4216804010403e1604220d442007ac160384140d440e14840c0b040a040404268402070400))))))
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
 0≤(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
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
 have f11 : 0 ≤ (-g)+(32)*(g/32) := by clear * - gd;omega
 have f12 : 0 ≤ z+(-32)*(z/32) := by clear * - zd;omega
 have f13 : 0 ≤ (-z)+(32)*(z/32) := by clear * - zd;omega
 have f14 : 0 ≤ (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f15 : 0 ≤ k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f16 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f17 : 0 ≤ (1)+D := by clear * - lo;omega
 have f18 : 0 ≤ e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f19 : 0 ≤ (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f20 : 0 ≤ (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f21 : 0 ≤ d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f22 : 0 ≤ xx := by clear * - xn;omega
 have f23 : 0 ≤ y0 := by clear * - yn;omega
 have f24 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f25 : 0 ≤ χ+(-2)*(χ/2) := by clear * - xe;omega
 have f26 : 0 ≤ (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f27 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f28 : 0 ≤ xx+(-2)*(xx/2) := by clear * - xn;omega
 have f29 : 0 ≤ (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f30 : (0 ≤ (-xx) ∨ (0 ≤ (-g)+xx ∨ (0 ≤ (-xx)+(2)*(xx/2) ∨ 0 ≤ (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f31 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f32 : (0 ≤ r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 ∨ 0 ≤ g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f33 : 0 ≤ (-32)+g := by clear * - ge gd;omega
 have f34 : 0 ≤ (-z) := by clear * - zz;omega
 have f35 : 0 ≤ e+(-i) := by clear * - ge no;omega
 have f36 : 0 ≤ e+(-v) := by clear * - ve vn iv ii en;omega
 have f37 : 0 ≤ (-r)+(-w)+(2)*g+a := by clear * - wm;omega
 have f38 : 0 ≤ r+w+(-2)*g+(-a) := by clear * - wm;omega
 have f39 : 0 ≤ (2)+(4)*r+(-2)*e+(-5)*w+(4)*g+(5)*i := by clear * - wp;omega
 have f40 : (0 ≤ r+(-g) ∨ 0 ≤ (2)*r+(-w)+i+(-4)*v) := by clear * - wv;omega
 have f41 : (0 ≤ r+(-g) ∨ (0 ≤ (-v) ∨ (0 ≤ (-1)+a ∧ 0 ≤ (1)+(-a)))) := by clear * - va vn iv ii;omega
 have f42 : 0 ≤ (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f43 : 0 ≤ (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f44 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f45 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f46 : 0 ≤ (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 have f47 : (0 ≤ (3)+(-((e+u)/8)) ∨ 0 ≤ (-4)+((e+u)/8)) := by clear * - ii;omega
 have f48 : (0 ≤ (-4)+(-(χ/2)) ∨ 0 ≤ (3)+(χ/2)) := by clear * - ii;omega
 have f49 : (0 ≤ (3)+(-(xx/2)) ∨ 0 ≤ (-4)+(xx/2)) := by clear * - ii;omega
 have f50 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := by clear * - ii;omega
 have f51 : (0 ≤ (41)+(-w) ∨ 0 ≤ (-42)+w) := by clear * - ii;omega
 have f52 : (0 ≤ (4)+(-((e+u)/8)) ∨ 0 ≤ (-5)+((e+u)/8)) := by clear * - ii;omega
 have f53 : (0 ≤ (35)+(-g) ∨ 0 ≤ (-36)+g) := by clear * - ii;omega
 have f54 : (0 ≤ (45)+(-w) ∨ 0 ≤ (-46)+w) := by clear * - ii;omega
 have f55 : (0 ≤ (21)+(-k) ∨ 0 ≤ (-22)+k) := by clear * - ii;omega
 have f56 : (0 ≤ (-d₁) ∨ 0 ≤ (-1)+d₁) := by clear * - ii;omega
 have f57 : (0 ≤ (34)+(-g) ∨ 0 ≤ (-35)+g) := by clear * - ii;omega
 have f58 : (0 ≤ (14)+(-((r-e)/2)) ∨ 0 ≤ (-15)+((r-e)/2)) := by clear * - ii;omega
 have f59 : (0 ≤ (1)+(-(g/32)) ∨ 0 ≤ (-2)+(g/32)) := by clear * - ii;omega
 have f60 : (0 ≤ (-(((g-z)/32)/2)) ∨ 0 ≤ (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f61 : (0 ≤ (31)+(-((r-e)/2)) ∨ 0 ≤ (-32)+((r-e)/2)) := by clear * - ii;omega
 have f62 : (0 ≤ (9)+(-(xx/2)) ∨ 0 ≤ (-10)+(xx/2)) := by clear * - ii;omega
 have f63 : (0 ≤ (62)+(-k) ∨ 0 ≤ (-63)+k) := by clear * - ii;omega
 have f64 : (0 ≤ (127)+(-w) ∨ 0 ≤ (-128)+w) := by clear * - ii;omega
 have f65 : (0 ≤ (15)+(-((e+u)/8)) ∨ 0 ≤ (-16)+((e+u)/8)) := by clear * - ii;omega
 have f66 : (0 ≤ (-11)+(-(χ/2)) ∨ 0 ≤ (10)+(χ/2)) := by clear * - ii;omega
 have f67 : (0 ≤ (6)+(-xx) ∨ 0 ≤ (-7)+xx) := by clear * - ii;omega
 have f68 : (0 ≤ (42)+(-u) ∨ 0 ≤ (-43)+u) := by clear * - ii;omega
 have f69 : (0 ≤ (21)+(-r) ∨ 0 ≤ (-22)+r) := by clear * - ii;omega
 have f70 : (0 ≤ (5)+(-((e+u)/8)) ∨ 0 ≤ (-6)+((e+u)/8)) := by clear * - ii;omega
 have f71 : (0 ≤ (-1)+(-χ) ∨ 0 ≤ χ) := by clear * - ii;omega
 have f72 : (0 ≤ (-1)+(-(χ/2)) ∨ 0 ≤ (χ/2)) := by clear * - ii;omega
 have f73 : (0 ≤ (10)+(-((r-e)/2)) ∨ 0 ≤ (-11)+((r-e)/2)) := by clear * - ii;omega
 have f74 : (0 ≤ (42)+(-w) ∨ 0 ≤ (-43)+w) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf a) (.leaf z)))) (.branch 9 (.branch 7 (.leaf r) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 10 (.leaf w) (.branch 11 (.leaf g) (.leaf (g/32)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (z/32)) (.branch 14 (.leaf (((g-z)/32)/2)) (.leaf u))) (.branch 16 (.leaf D) (.branch 17 (.leaf ((e+u)/8)) (.leaf d₁)))) (.branch 21 (.branch 19 (.leaf xx) (.branch 20 (.leaf y0) (.leaf χ))) (.branch 22 (.leaf (χ/2)) (.branch 23 (.leaf (xx/2)) (.leaf c)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,f33⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩,⟨⟨⟨f46,f47⟩,⟨f48,⟨f49,f50⟩⟩⟩,⟨⟨f51,f52⟩,⟨f53,⟨f54,f55⟩⟩⟩⟩⟩,⟨⟨⟨⟨f56,f57⟩,⟨f58,f59⟩⟩,⟨⟨f60,f61⟩,⟨f62,⟨f63,f64⟩⟩⟩⟩,⟨⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩,⟨⟨f70,f71⟩,⟨f72,⟨f73,f74⟩⟩⟩⟩⟩⟩⟩
end FC76L
namespace FC76T
open ugQ
private def tbl : Lean.RArray Formula := (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.le (.num 0) (.var 4)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 5))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 7))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))) (.leaf (.le (.num 0) (.add (.neg (.var 8)) (.mulL (32) (.var 9))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 6)) (.var 10)) (.neg (.var 7))) (.neg (.var 5))) (.var 11)))) (.leaf (.le (.num 0) (.var 12)))) (.branch 12 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 14)) (.var 12)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 10)) (.neg (.var 3))) (.neg (.var 7))) (.mulL (2) (.var 8))) (.neg (.var 15))) (.var 5)) (.var 4)) (.neg (.var 11))) (.mulL (4) (.var 12))) (.neg (.var 13)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 10)) (.neg (.var 3))) (.neg (.var 7))) (.var 8)) (.var 5)) (.var 4)) (.neg (.var 14))) (.mulL (4) (.var 12))) (.neg (.var 13)))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 10) (.var 3)) (.var 7)) (.mulL (-2) (.var 8))) (.var 15)) (.neg (.var 5))) (.neg (.var 4))) (.var 11)) (.mulL (-4) (.var 12))) (.var 13))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.var 15)) (.var 11)) (.neg (.var 14)))))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 8)))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2))))) (.leaf (.le (.num 0) (.var 11)))) (.branch 19 (.leaf (.le (.num 0) (.neg (.var 11)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.neg (.var 16)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.var 10) (.neg (.var 8))) (.var 0)) (.var 15)))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.var 10) (.var 7)) (.mulL (-2) (.var 8))) (.neg (.var 4))) (.var 16))) (.le (.num 0) (.add (.add (.add (.add (.var 10) (.mulL (-2) (.var 8))) (.var 0)) (.mulL (2) (.var 16))) (.mulL (-3) (.var 17)))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 18)) (.neg (.var 9))))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-4) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 7))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL (-3) (.var 17)))))) (.branch 26 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-7) (.var 6))) (.mulL (-14) (.var 10))) (.mulL (7) (.var 3))) (.mulL (16) (.var 7))) (.mulL (6) (.var 8))) (.mulL (-32) (.var 0))) (.mulL (-22) (.var 1))) (.mulL (32) (.var 2))) (.mulL (-7) (.var 15))) (.mulL (-196) (.var 18))) (.mulL (-13) (.var 5))) (.mulL (-13) (.var 4))) (.mulL (-5) (.var 14))) (.mulL (-52) (.var 12))) (.mulL (13) (.var 13))) (.mulL (18) (.var 17))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 14 (.step 21 (.step 13 (.sum 24 20 0x14434048432078430f5042c12f02a12f42601742208ac1e0eb01a0644180194160d441207ac1003840e0ed40c14840a05f406040404268402070400) (.sum 24 20 0x14434078430f5042c08c02a08c4260d44240d2c1e04801a0ac4180bc4162444140d441207ac1003840e19040c14840a044408040404268402070400)) (.sum 25 20 0xe21a01810c2ae085804802a04821305010901f783c03401c04620c0681058be882810c412055e0802210385588181a040a07c20400810106a0804080400)) (.sum 24 19 0xc43403642e93042c044428074424010420055c1e01001c04c41809c416224414064412049c1005c40e10040c06640a064408164402028400))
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
 0≤(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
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
 have f0 : 0 ≤ i := by clear * - ii;omega
 have f1 : 0 ≤ b := by clear * - bn;omega
 have f2 : 0 ≤ v := by clear * - vn;omega
 have f3 : 0 ≤ e := by clear * - en;omega
 have f4 : 0 ≤ (1)+(-e) := by clear * - eu;omega
 have f5 : 0 ≤ a := by clear * - an;omega
 have f6 : 0 ≤ z := by clear * - zn;omega
 have f7 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f8 : 0 ≤ (-g)+(32)*(g/32) := by clear * - gd;omega
 have f9 : 0 ≤ (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f10 : 0 ≤ xx := by clear * - xn;omega
 have f11 : 0 ≤ (1)+(-y0) := by clear * - yu;omega
 have f12 : 0 ≤ (1)+χ+xx := by clear * - xl;omega
 have f13 : (0 ≤ (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) ∨ 0 ≤ (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f14 : (0 ≤ r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 ∨ 0 ≤ (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f15 : 0 ≤ (-32)+g := by clear * - ge gd;omega
 have f16 : 0 ≤ e+(-v) := by clear * - ve vn iv ii en;omega
 have f17 : 0 ≤ u := by clear * - un;omega
 have f18 : 0 ≤ (-u) := by clear * - un;omega
 have f19 : 0 ≤ (1)+D+(-n) := by clear * - nd1;omega
 have f20 : 0 ≤ r+(-g)+i+D := by clear * - lg;omega
 have f21 : (0 ≤ r+w+(-2)*g+(-a)+n ∨ 0 ≤ r+(-2)*g+i+(2)*n+(-3)*c) := by clear * - nv;omega
 have f22 : 0 ≤ (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f23 : 0 ≤ a+(-4)*c := by clear * - ca;omega
 have f24 : 0 ≤ (2)*k+(-w)+(3)*i+(-b)+(-4)*v+(-3)*c := by clear * - cw;omega
 have f25 : 0 ≤ D := by clear * - un lo;omega
 have f26 : 0 ≤ (-1)+(-7)*k+(-14)*r+(7)*e+(16)*w+(6)*g+(-32)*i+(-22)*b+(32)*v+(-7)*D+(-196)*d₁+(-13)*z+(-13)*a+(-5)*χ+(-52)*xx+(13)*y0+(18)*c := by clear * - bad mix;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf e))) (.branch 6 (.branch 5 (.leaf a) (.leaf z)) (.branch 7 (.leaf k) (.branch 8 (.leaf w) (.leaf g))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (g/32)) (.leaf r)) (.branch 12 (.leaf u) (.branch 13 (.leaf xx) (.leaf y0)))) (.branch 16 (.branch 15 (.leaf χ) (.leaf D)) (.branch 17 (.leaf n) (.branch 18 (.leaf c) (.leaf d₁)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩
end FC76T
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
 0≤(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*z+(-4)*(2*c)+(-10)*c+(13)*(2*r-middle) := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 · exact FC76A.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts g0 wi zero z3 zl
 have gp:0<g:=by clear * - ge;omega
 have help0:=FC76T.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 · by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
   · by_cases wi:w≤r+i
     · exact FC76B.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w≤4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact FC76L.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve wm wp (.inl gr) (.inl gr)
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv
 · exact help0 kn lg vr un np (by
     by_cases h:2*g+3*c≤r+i
     ·right;clear * - h np;omega
     by_cases hp:a+2*g≤w+r
     ·left;clear * - hp np;omega
     exact (strong gp (by omega) (by omega)).2.2)
 · exact FC76L.row ft tw nd no pol src ca cn ck cw cr cv mid strong pay1 pay2 near cuts ge zz ve wm wp (.inr wv) (.inr va)
end ProximityPrize.SubmissionBinaryLower.T60
