import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D y : ℤ}
theorem lightCost72 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (zr:(e+u)%2=0 ∨ (e+u-1)%8=0)
 (yl: -((e+u)%8) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D+e-4 ≤ y ∧ (g-e ≤ y ∨ 2*D-g+3*e ≤ y))
 (no:0<g → i≤e)
 (mid:Middle69 i v k r e w g a) :
 0 ≤ 24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have small:=mid.small
 have yl1:-4≤y:=by clear * - tw zr yl;omega
 have dl:-1≤D:=by clear * - lo;omega
 have bad' : 24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y < 0 → False:=by
  intro hx
  have bad : 24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y≤-1:=by clear * - hx;omega
  rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,cs⟩
  ·have p5 : r-e=2*((r-e)/2) := by clear * - er;omega
   have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p16 : 0≤w ∨ -w≤k := by clear * - zero;omega
   have p17 : v=0 ∨ (2≤r ∧ w≤0) := by clear * - vn iv ii z3;omega
   have p19 : v=0 ∨ k=1-2*w ∨ 2+r-2*w≤2*k := by clear * - vn iv ii g0 three;omega
   have p20 : r≤0 ∨ 2≤r ∨ w≤0 ∨ 2≤w := by by_contra! h;exact small g0 (by omega) (by omega)
   have p22 : (k-r+w+e-8*((k-r+w+e)/8))≤4 := by clear * - tw zr yl ord zd en eu lo;omega
   have p23 : -(k-r+w+e-8*((k-r+w+e)/8))≤y := by clear * - tw zr yl ord zd en eu lo;omega
   have p24 : ((k-r+w+e-8*((k-r+w+e)/8))=0 ∧ -e≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=1 ∧ e-1≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=4 ∧ -e≤D) := by clear * - tw zr yl ord zd en eu lo;omega
   rcases p24 with ⟨u0p0,u0p1⟩|⟨u0p0,u0p1⟩|⟨u0p0,u0p1⟩
   ·rcases zl with u1p0|u1p0
    ·rcases p17 with u2p0|⟨u2p0,u2p1⟩
     ·have u3p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0]
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·rcases p20 with u5p0|u5p0|u5p0|u5p0
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u3p0,u6p0]
         ·linarith only[ii,p5,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u3p0,u6p0]
         ·linarith only[ii,p5,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
       ·linarith only[eu,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
     ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
    ·rcases p16 with u2p0|u2p0
     ·have u3p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0]
      ·rcases p17 with u4p0|⟨u4p0,u4p1⟩
       ·have u5p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·rcases p20 with u6p0|u6p0|u6p0|u6p0
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,p5,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0,u7p0]
         ·linarith only[ii,eu,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,eu,p5,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u7p0]
         ·linarith only[ii,vn,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u3p0,u6p0]
        ·linarith only[eu,rn,ki,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0,u5p0]
       ·linarith only[ii,eu,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
     ·have u3p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0]
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·rcases p20 with u5p0|u5p0|u5p0|u5p0
        ·rcases p17 with u6p0|⟨u6p0,u6p1⟩
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,p5,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u5p0,u7p0]
         ·linarith only[eu,u3p0,u5p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
        ·rcases p17 with u6p0|⟨u6p0,u6p1⟩
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,eu,p5,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u7p0]
         ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,vn,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
       ·linarith only[eu,rn,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
   ·rcases p17 with u1p0|⟨u1p0,u1p1⟩
    ·have u2p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·have u3p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·rcases p16 with u4p0|u4p0
       ·linarith only[ii,en,ki,dl,bad,g0,p23,u0p0,u1p0,u3p0,u4p0]
       ·linarith only[ii,en,ki,dl,bad,g0,p23,u0p0,u1p0,u3p0,u4p0]
      ·rcases p20 with u4p0|u4p0|u4p0|u4p0
       ·have u5p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,rn,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u0p0,u5p0,u6p0]
         ·linarith only[ii,p5,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u4p0,u5p0,u6p0]
       ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u0p1,u3p0,u4p0]
       ·have u5p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,rn,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u0p0,u5p0,u6p0]
         ·linarith only[ii,en,p5,bad,g0,p23,u0p0,u0p1,u1p0,u3p0,u4p0,u5p0,u6p0]
       ·linarith only[ii,vn,p8,bad,g0,wi,p23,u0p0,u0p1,u3p0,u4p0]
     ·linarith only[rn,ki,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
    ·rcases p16 with u2p0|u2p0
     ·linarith only[ii,ki,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
     ·linarith only[ii,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
   ·rcases p17 with u1p0|⟨u1p0,u1p1⟩
    ·have u2p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·rcases p16 with u3p0|u3p0
      ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u2p0,u3p0]
      ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u2p0,u3p0]
     ·have u3p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[eu,p5,rn,p22,u0p0,u3p0]
      ·linarith only[ii,eu,p5,bad,g0,wi,p23,u0p0,u0p1,u1p0,u2p0,u3p0]
    ·rcases p19 with u2p0|u2p0|u2p0
     ·have u3p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·rcases p16 with u5p0|u5p0
        ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
        ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
       ·linarith only[ii,eu,dl,yl1,bad,g0,p22,u0p0,u1p0,u1p1,u2p0,u4p0]
      ·linarith only[eu,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
     ·have u3p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u4p0,u5p0]
        ·have u6p : ((r-e)/2)≤0 ∨ 1≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,p22,u0p0,u1p0,u2p0,u5p0,u6p0]
         ·linarith only[ii,eu,p5,dl,yl1,bad,g0,p22,u0p0,u1p1,u2p0,u4p0,u5p0,u6p0]
       ·have u5p : ((r-e)/2)≤1 ∨ 2≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,p5,p8,p22,u0p0,u2p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,rn,dl,bad,g0,p23,u0p0,u1p0,u2p0,u4p0,u6p0]
        ·linarith only[ii,iv,p5,p8,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
      ·linarith only[iv,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
     ·have u3p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[ii,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u4p0]
       ·have u5p : ((r-e)/2)≤1 ∨ 2≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,p5,p22,u0p0,u1p0,u2p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,dl,yl1,bad,g0,p22,u0p0,u1p0,u1p1,u4p0,u6p0]
        ·linarith only[ii,iv,en,p5,yl1,bad,g0,p22,u0p0,u0p1,u1p1,u2p0,u4p0,u5p0]
      ·linarith only[iv,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
  have gp:32≤g:=by clear * - gd ge;omega
  specialize no (by omega)
  rcases cs with ⟨gr,g1,g2,g3,g4⟩|⟨kr,gd1,vr,hu,hn,alt⟩|⟨wr,wl,ww,va⟩
  ·have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p16 : v=0 ∨ e=1 := by clear * - ve vn iv ii;omega
   have p18 : 2*g≤w+r ∨ 2*g-i≤r := by clear * - g1;omega
   rcases p16 with u0p0|u0p0
   ·rcases p18 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,dl,yl1,bad,gp,gr,u1p0]
    ·linarith only[ii,eu,ki,p8,dl,yl1,bad,gp,u0p0,u1p0]
   ·rcases p18 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,dl,yl1,bad,gp,gr,u0p0,u1p0]
    ·linarith only[ii,iv,eu,ki,p8,dl,yl1,bad,gp,u0p0,u1p0]
  ·obtain ⟨nd,ne,ng⟩:=ny hu hn (by omega)
   have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p16 : v=0 ∨ e=1 := by clear * - ve vn iv ii;omega
   have p19 : v=0 ∨ 2≤r := by clear * - vr vn iv ii;omega
   have p21 : a+2*g-w-r≤n ∨ 2*g-r-i≤2*n := by clear * - alt;omega
   have p23 : n-2*(n/2)≤1 := by clear * - hn;omega
   have p24 : 2*(n/2)≤D := by clear * - nd;omega
   have p27 : -e≤y := by clear * - yl hu en eu;omega
   rcases p16 with u0p0|u0p0
   ·rcases p21 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,an,bad,gp,kr,p23,p24,ne,p27,u1p0]
    ·rcases ng with u2p0|u2p0
     ·linarith only[ii,eu,rn,p8,bad,gp,kr,gd1,u2p0]
     ·linarith only[ii,en,p8,bad,gp,kr,gd1,p23,p24,u1p0,u2p0]
   ·rcases p21 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,an,bad,gp,kr,p23,p24,ne,p27,u0p0,u1p0]
    ·rcases p19 with u2p0|u2p0
     ·rcases ng with u3p0|u3p0
      ·linarith only[ii,eu,rn,ki,p8,bad,gp,gd1,u0p0,u2p0,u3p0]
      ·linarith only[ii,en,p8,bad,gp,kr,gd1,p23,p24,u0p0,u1p0,u3p0]
     ·rcases ng with u3p0|u3p0
      ·linarith only[ii,eu,rn,p8,bad,gp,kr,gd1,u0p0,u2p0,u3p0]
      ·linarith only[ii,p8,bad,no,gp,kr,gd1,p23,p24,u0p0,u1p0,u3p0]
  ·have p5 : r-e=2*((r-e)/2) := by clear * - er;omega
   have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p10 : g=32*(g/32) := by clear * - gd;omega
   have p16 : v=0 ∨ e=1 := by clear * - ve vn iv ii;omega
   have p20 : v=0 ∨ a=1 := by clear * - va vn iv ii;omega
   have p22 : (k-r+w+e-8*((k-r+w+e)/8))≤4 := by clear * - tw zr yl ord zd en eu lo;omega
   have p23 : -(k-r+w+e-8*((k-r+w+e)/8))≤y := by clear * - tw zr yl ord zd en eu lo;omega
   have p24 : ((k-r+w+e-8*((k-r+w+e)/8))=0 ∧ -e≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=1 ∧ e-1≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=4 ∧ -e≤D) := by clear * - tw zr yl ord zd en eu lo;omega
   have u0p : ((r-e)/2)≤11 ∨ 12≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
   rcases u0p with u0p0|u0p0
   ·have u1p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
    rcases u1p with u1p0|u1p0
    ·rcases p24 with ⟨u2p0,u2p1⟩|⟨u2p0,u2p1⟩|⟨u2p0,u2p1⟩
     ·linarith only[ii,vn,eu,p8,an,bad,gp,wr,wl,p23,u2p0,u2p1]
     ·linarith only[ii,vn,p8,an,dl,bad,gp,wr,wl,p23,u2p0,u2p1]
     ·rcases p16 with u3p0|u3p0
      ·have u4p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[vn,eu,p5,an,gp,wr,wl,p22,u1p0,u2p0,u4p0]
       ·have u5p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,p8,an,gp,wr,p22,u0p0,u1p0,u2p0,u4p0,u5p0]
        ·have u6p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,p5,p10,yl1,bad,gp,ww,p22,u0p0,u2p0,u2p1,u3p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[vn,p5,an,p10,wr,wl,p22,u0p0,u1p0,u2p0,u4p0,u6p0,u7p0]
         ·have u7p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u2p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[eu,p5,an,p10,wr,ww,p22,u0p0,u1p0,u2p0,u4p0,u6p0,u7p0]
      ·rcases p20 with u4p0|u4p0
       ·have u5p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,an,gp,wr,wl,p22,u1p0,u2p0,u3p0,u5p0]
        ·have u6p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[vn,eu,p5,p8,an,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u7p0]
          ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u2p0,u3p0,u5p0,u6p0,u7p0]
         ·linarith only[eu,p5,an,p10,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u6p0]
       ·have u5p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,gp,wr,ww,p22,u1p0,u2p0,u3p0,u4p0,u6p0]
         ·have u7p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·have u8p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
           rcases u8p with u8p0|u8p0
           ·linarith only[vn,eu,p5,p8,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u4p0,u6p0,u8p0]
           ·linarith only[ii,eu,p5,p10,dl,yl1,bad,gp,wr,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0,u7p0,u8p0]
          ·linarith only[eu,p5,p10,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u4p0,u6p0,u7p0]
        ·have u6p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,eu,p5,p8,dl,yl1,bad,gp,wr,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,p5,dl,yl1,bad,wr,wl,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0]
    ·have u2p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·linarith only[vn,eu,p5,p8,an,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0]
     ·have u3p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[vn,iv,eu,p5,p8,an,dl,bad,gp,wr,wl,p23,u1p0,u2p0,u3p0]
      ·have u4p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[p5,p8,p10,dl,yl1,bad,no,gp,wl,ww,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
       ·linarith only[vn,iv,eu,p5,an,p10,wr,wl,u0p0,u1p0,u3p0,u4p0]
   ·rcases p24 with ⟨u1p0,u1p1⟩|⟨u1p0,u1p1⟩|⟨u1p0,u1p1⟩
    ·linarith only[ii,vn,eu,p5,p8,an,bad,gp,wr,wl,p23,u0p0,u1p0,u1p1]
    ·linarith only[ii,vn,p5,p8,an,dl,bad,gp,wr,wl,p23,u0p0,u1p0,u1p1]
    ·rcases p16 with u2p0|u2p0
     ·have u3p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[ii,vn,p5,p8,an,p10,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u3p0,u4p0]
       ·have u5p : ((k-r+w+e)/8)≤3 ∨ 4≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,vn,eu,p5,p8,an,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u4p0,u5p0]
        ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u0p0,u1p0,u3p0,u4p0,u5p0]
      ·have u4p : ((r-e)/2)≤20 ∨ 21≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[vn,eu,p5,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u3p0,u4p0]
       ·have u5p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((r-e)/2)≤21 ∨ 22≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p : ((k-r+w+e)/8)≤10 ∨ 11≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[vn,eu,p5,p8,an,p10,wr,p22,u1p0,u3p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[ii,vn,eu,p5,an,yl1,bad,wr,wl,p22,u1p0,u1p1,u4p0,u6p0,u7p0]
         ·have u7p : (g/32)≤2 ∨ 3≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,vn,eu,p5,p8,an,p10,yl1,bad,wr,p22,u1p0,u1p1,u3p0,u6p0,u7p0]
          ·linarith only[ii,vn,eu,p8,an,p10,yl1,bad,wr,wl,p22,u1p0,u1p1,u7p0]
        ·linarith only[vn,eu,p5,p8,an,yl1,bad,wr,wl,p22,u1p0,u1p1,u4p0,u5p0]
     ·rcases p20 with u3p0|u3p0
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((k-r+w+e)/8)≤3 ∨ 4≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,vn,eu,p5,p8,an,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u2p0,u6p0]
         ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u0p0,u1p0,u2p0,u5p0,u6p0]
        ·have u6p : ((r-e)/2)≤20 ∨ 21≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,an,p10,wr,ww,p22,u1p0,u2p0,u4p0,u5p0,u6p0]
         ·have u7p : (g/32)≤2 ∨ 3≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·have u8p : ((k-r+w+e)/8)≤10 ∨ 11≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
           rcases u8p with u8p0|u8p0
           ·have u9p : ((r-e)/2)≤21 ∨ 22≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
            rcases u9p with u9p0|u9p0
            ·linarith only[vn,eu,p5,p8,an,p10,wr,p22,u1p0,u2p0,u4p0,u5p0,u6p0,u8p0,u9p0]
            ·linarith only[ii,vn,eu,p5,p8,an,p10,yl1,bad,wr,p22,u1p0,u1p1,u2p0,u5p0,u7p0,u9p0]
           ·linarith only[ii,eu,p5,p10,dl,yl1,bad,ww,p22,u1p0,u2p0,u3p0,u5p0,u6p0,u7p0,u8p0]
          ·linarith only[ii,vn,eu,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u7p0]
       ·have u5p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,p8,an,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u4p0,u5p0]
        ·linarith only[vn,eu,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u4p0,u5p0]
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,vn,eu,p5,p8,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u6p0]
         ·linarith only[ii,vn,eu,p8,p10,dl,yl1,bad,wr,ww,p22,u1p0,u2p0,u3p0,u6p0]
        ·have u6p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,eu,p5,p8,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,p8,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u3p0,u5p0,u6p0]
       ·linarith only[vn,eu,p5,p8,dl,yl1,bad,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u4p0]
 exact le_of_not_gt bad'
end ProximityPrize.SubmissionBinaryLower.T60
