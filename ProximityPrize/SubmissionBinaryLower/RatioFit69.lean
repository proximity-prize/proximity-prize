import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
set_option maxHeartbeats 24000000 in
private theorem chargeRange72 {i b v k r e w g a z u n D y:ℤ}
 (site:RatioSite72 i b v k r e w g a z u n D y) : 0≤(2650)*k+(2525)*r+(-2525)*e+(-1575)*w+(-1325)*g+(11923)*i+(-7698)*b+(-10350)*v+(1325)*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs,_,_,_,_,tw,yl,ny,no,_⟩:=site
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 by_contra! neg
 have bad:0≤ -1-((2650)*k+(2525)*r+(-2525)*e+(-1575)*w+(-1325)*g+(11923)*i+(-7698)*b+(-10350)*v+(1325)*y):=by clear * - neg;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h31 : 0 ≤ r+i-w := by clear * - wi;omega
  have h32 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h35 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  have h3 : 0≤v := by exact vn
  have h8 : 0≤k+i := by clear * - ki;omega
  rcases h33 with h33|h33
  ·rcases h35 with h35|h35
   ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with split2|split2
    ·rcases lt_or_ge (((r-e)/2)) (1) with split3|split3
     ·rcases h32 with h32|h32
      ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split5|split5
       ·linarith only[h4,h9,h12,h20,h29,h30,h32,h3,bad,split3,split5]
       ·linarith only[h20,h27,split2,split5]
      ·linarith only[h12,h27,h32,split2,split3]
     ·linarith only[h0,h1,h9,h12,h27,h29,h30,h33,bad,split2,split3]
    ·rcases lt_or_ge (e) (1) with split3|split3
     ·linarith only[h1,h11,h28,h30,h31,h33,bad,split2,split3]
     ·rcases lt_or_ge (w) (1) with split4|split4
      ·linarith only[h0,h1,h11,h28,h30,h33,bad,split2,split4]
      ·rcases lt_or_ge (i) (1) with split5|split5
       ·rcases lt_or_ge (((r-e)/2)) (1) with split6|split6
        ·rcases lt_or_ge (k) (1) with split7|split7
         ·linarith only[h2,h9,h3,split4,split5,split7]
         ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with split8|split8
          ·linarith only[h12,h27,split4,split6,split7,split8]
          ·linarith only[h1,h6,h11,h28,h30,h31,h33,bad,split8]
        ·linarith only[h0,h1,h6,h9,h12,h29,h30,h31,h33,bad,split6]
       ·rcases lt_or_ge (w) (2) with split6|split6
        ·linarith only[h1,h11,h28,h30,h33,bad,split2,split5,split6]
        ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with split7|split7
         ·linarith only[h1,h4,h9,h27,h29,h30,h3,bad,split6,split7]
         ·linarith only[h1,h6,h11,h28,h30,h31,h33,bad,split7]
   ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with split2|split2
    ·rcases lt_or_ge (((r-e)/2)) (1) with split3|split3
     ·rcases h32 with h32|h32
      ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split5|split5
       ·linarith only[h4,h9,h12,h20,h29,h30,h32,h3,bad,split3,split5]
       ·linarith only[h20,h27,split2,split5]
      ·linarith only[h12,h27,h32,split2,split3]
     ·linarith only[h0,h1,h9,h12,h27,h29,h30,h33,bad,split2,split3]
    ·rcases lt_or_ge (e) (1) with split3|split3
     ·linarith only[h1,h11,h28,h30,h31,h33,bad,split2,split3]
     ·rcases lt_or_ge (w) (1) with split4|split4
      ·linarith only[h0,h1,h11,h28,h30,h33,bad,split2,split4]
      ·rcases lt_or_ge (i) (1) with split5|split5
       ·rcases lt_or_ge (((r-e)/2)) (1) with split6|split6
        ·rcases lt_or_ge (k) (1) with split7|split7
         ·linarith only[h2,h9,h3,split4,split5,split7]
         ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with split8|split8
          ·linarith only[h12,h27,split4,split6,split7,split8]
          ·linarith only[h1,h6,h11,h28,h30,h31,h33,bad,split8]
        ·linarith only[h0,h1,h6,h9,h12,h29,h30,h31,h33,bad,split6]
       ·rcases lt_or_ge (k) (0) with split6|split6
        ·linarith only[h4,h9,h11,h28,h30,h3,bad,split2,split4,split6]
        ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with split7|split7
         ·linarith only[h1,h11,h27,h29,h30,h33,bad,split5,split6,split7]
         ·linarith only[h1,h6,h11,h28,h30,h31,h33,bad,split7]
  ·rcases lt_or_ge (e) (1) with split1|split1
   ·rcases lt_or_ge (w) (0) with split2|split2
    ·rcases lt_or_ge (v) (1) with split3|split3
     ·linarith only[h0,h1,h29,h30,h33,h8,bad,split1,split2,split3]
     ·rcases lt_or_ge (k) (2) with split4|split4
      ·rcases h32 with h32|h32
       ·linarith only[h32,split2]
       ·linarith only[h2,h4,h9,h32,split3,split4]
      ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split5|split5
       ·linarith only[h0,h1,h4,h20,h29,h30,h33,bad,split1,split4,split5]
       ·linarith only[h0,h1,h4,h20,h29,h30,h33,bad,split1,split2,split5]
    ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split3|split3
     ·linarith only[h1,h4,h9,h20,h29,h30,h33,bad,split1,split2,split3]
     ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with split4|split4
      ·linarith only[h20,h27,split3,split4]
      ·linarith only[h0,h1,h4,h28,h30,h33,bad,split1,split4]
   ·rcases lt_or_ge (v) (1) with split2|split2
    ·rcases lt_or_ge (((r-e)/2)) (1) with split3|split3
     ·linarith only[h6,h12,h33,split3]
     ·linarith only[h0,h1,h9,h12,h29,h30,h33,bad,split2,split3]
    ·rcases lt_or_ge (((r-e)/2)) (1) with split3|split3
     ·linarith only[h6,h12,h33,split3]
     ·rcases lt_or_ge (k) (3) with split4|split4
      ·rcases lt_or_ge (((r-e)/2)) (2) with split5|split5
       ·rcases lt_or_ge (((k-r+w)/2)) (0) with split6|split6
        ·rcases lt_or_ge (w) (0) with split7|split7
         ·rcases lt_or_ge (k) (2) with split8|split8
          ·rcases h32 with h32|h32
           ·linarith only[h32,split7]
           ·linarith only[h2,h4,h9,h32,split2,split8]
          ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split9|split9
           ·linarith only[h0,h1,h4,h12,h20,h29,h30,bad,split3,split8,split9]
           ·linarith only[h12,h20,split3,split4,split7,split9]
         ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split8|split8
          ·linarith only[h4,h9,h12,h20,h29,h30,bad,split2,split5,split7,split8]
          ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with split9|split9
           ·linarith only[h20,h27,split8,split9]
           ·linarith only[h1,h4,h6,h9,h12,h18,h28,h30,bad,split3,split6,split7,split9]
        ·linarith only[h12,h18,h33,split1,split3,split4,split6]
       ·linarith only[h0,h1,h4,h9,h12,h29,h30,bad,split4,split5]
      ·linarith only[h0,h1,h4,h12,h29,h30,h33,bad,split3,split4]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h33 : 0 ≤ r-g := by clear * - gr;omega
  have wc1 : 0≤2*r+i-w := by clear * - wc;omega
  linarith only[h0,h1,h4,h6,h9,h29,h30,h33,wc1,bad]
 ·have near:=ny un np (by omega)
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h32 : 0 ≤ y-D+8 := by clear * - near;omega
  have h33 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h34 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h35 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h36 : 0 ≤ e-i := by clear * - no ge;omega
  have h37 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h39 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
  have h41 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h42 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h43 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
  have h44 : 0 ≤ D+1-n := by clear * - near;omega
  have h46 : 0 ≤ r+i-6 ∨ 0 ≤ D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
  have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h52 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h53 : 0 ≤ r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
  have ev : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  rcases h33 with h33|h33
  ·rcases h39 with h39|h39
   ·linarith only[h1,h11,h33,h37,h39,h50,bad]
   ·rcases h43 with h43|h43
    ·linarith only[h0,h1,h4,h6,h9,h32,h34,h42,h43,h44,h52,bad]
    ·rcases lt_or_ge (v) (1) with split3|split3
     ·linarith only[h1,h6,h33,h37,h39,h50,bad,split3]
     ·linarith only[h1,h6,h33,h37,h52,h53,bad,split3]
  ·rcases h35 with h35|h35
   ·rcases h43 with h43|h43
    ·linarith only[h1,h4,h6,h9,h32,h33,h34,h35,h42,h43,h44,bad]
    ·rcases lt_or_ge (i) (1) with split3|split3
     ·rcases lt_or_ge (((r-e)/2)) (1) with split4|split4
      ·linarith only[h1,h9,h12,h33,h35,h37,h41,h50,bad,split3,split4]
      ·rcases lt_or_ge (w) (2) with split5|split5
       ·linarith only[h0,h1,h5,h12,h33,h35,h37,h41,bad,split4,split5]
       ·linarith only[h1,h9,h33,h35,h36,h42,h43,h44,bad,split3,split5]
     ·rcases h46 with h46|h46
      ·linarith only[h1,h4,h9,h33,h35,h36,h37,h43,h44,h46,bad]
      ·linarith only[h1,h33,h35,h36,h37,h41,h46,h50,bad,split3]
   ·rcases h39 with h39|h39
    ·rcases h43 with h43|h43
     ·linarith only[h1,h4,h6,h9,h32,h33,h34,h39,h42,h43,h44,bad]
     ·rcases h46 with h46|h46
      ·linarith only[h1,h4,h9,h33,h35,h37,h39,h43,h44,h46,bad]
      ·linarith only[h1,h4,h33,h35,h37,h39,h41,h46,h50,bad]
    ·rcases h43 with h43|h43
     ·linarith only[h0,h1,h4,h6,h9,h32,h33,h34,h42,h43,h44,bad]
     ·rcases h46 with h46|h46
      ·rcases lt_or_ge (v) (1) with split5|split5
       ·linarith only[h1,h4,h9,h33,h35,h37,h43,h44,h46,bad,split5]
       ·rcases lt_or_ge (((r-e)/2)) (3) with split6|split6
        ·linarith only[h4,h6,h12,h46,split5,split6]
        ·rcases lt_or_ge (w) (4) with split7|split7
         ·linarith only[h0,h1,h4,h12,h33,h37,h43,h44,ev,bad,split6,split7]
         ·linarith only[h0,h1,h4,h9,h33,h42,h43,h44,ev,bad,split7]
      ·rcases lt_or_ge (v) (1) with split5|split5
       ·linarith only[h1,h33,h35,h37,h39,h46,h50,bad,split5]
       ·linarith only[h1,h33,h35,h37,h46,h52,h53,bad,split5]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h31 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h36 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va vn iv ii;omega
  have ev : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have ni : 0≤e-i := by clear * - no ge;omega
  rcases h36 with h36|h36
  ·rcases lt_or_ge (2*((k-r+w+e)/4)-((k-r+w+e)/2)) (0) with split1|split1
   ·linarith only[h20,h27,split1]
   ·rcases lt_or_ge (2*r+i-4*v-w) (2) with split2|split2
    ·rcases lt_or_ge (e) (1) with split3|split3
     ·rcases lt_or_ge (k-r) (0) with split4|split4
      ·linarith only[h9,h10,h29,h30,h33,h36,ni,bad,split2,split3,split4]
      ·rcases lt_or_ge (((k-r+w)/2)-2*((r-e)/2)) (0) with split5|split5
       ·linarith only[h0,h1,h5,h10,h12,h18,h29,h30,h33,h36,bad,split4,split5]
       ·rcases lt_or_ge (k-r+w+e-4*((k-r+w+e)/4)) (1) with split6|split6
        ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split7|split7
         ·linarith only[h0,h1,h9,h10,h28,h30,h33,h34,h36,bad,split3,split7]
         ·rcases lt_or_ge (2*((k-r+w+e)/4)-((k-r+w+e)/2)) (1) with split8|split8
          ·linarith only[split6,split7,split8]
          ·linarith only[h20,h27,split8]
        ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (2) with split7|split7
         ·rcases lt_or_ge (k-r+w-2*((k-r+w)/2)) (1) with split8|split8
          ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (0) with split9|split9
           ·linarith only[h5,h18,h27,split9]
           ·linarith only[split1,split3,split6,split8,split9]
          ·linarith only[h1,h3,h12,h34,ni,split3,split5,split7,split8]
         ·linarith only[h0,h1,h10,h29,h30,h33,h34,h36,bad,split3,split7]
     ·rcases lt_or_ge (i) (1) with split4|split4
      ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with split5|split5
       ·linarith only[h2,h9,h12,h20,h36,split2,split3,split5]
       ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split6|split6
        ·linarith only[h1,h3,h6,h10,h12,h20,h28,h30,h33,h34,bad,split4,split5,split6]
        ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split7|split7
         ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (2) with split8|split8
          ·linarith only[h20,h27,split5,split8]
          ·linarith only[h1,h3,h6,h10,h12,h28,h30,h33,h34,bad,split4,split8]
         ·linarith only[h6,h18,split6,split7]
      ·rcases lt_or_ge (b) (1) with split5|split5
       ·linarith only[h6,h9,h10,h29,h30,h33,h34,h36,bad,split4,split5]
       ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with split6|split6
        ·linarith only[h9,h12,h20,h36,split2,split3,split5,split6]
        ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split7|split7
         ·linarith only[h1,h3,h4,h6,h10,h12,h20,h28,h30,h33,h34,bad,split6,split7]
         ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split8|split8
          ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (2) with split9|split9
           ·linarith only[h20,h27,split6,split9]
           ·linarith only[h1,h3,h4,h6,h10,h12,h28,h30,h33,h34,bad,split9]
          ·linarith only[h6,h18,split7,split8]
    ·rcases lt_or_ge (k-r+w+e-4*((k-r+w+e)/4)) (1) with split3|split3
     ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split4|split4
      ·linarith only[h0,h1,h6,h9,h10,h28,h30,h33,h36,bad,split2,split4]
      ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split5|split5
       ·rcases lt_or_ge (e) (1) with split6|split6
        ·linarith only[h0,h1,h9,h10,h29,h30,h33,h36,bad,split2,split6]
        ·rcases lt_or_ge (2*((k-r+w+e)/4)-((k-r+w+e)/2)) (1) with split7|split7
         ·linarith only[split3,split4,split7]
         ·linarith only[h20,h27,split7]
       ·linarith only[h6,h18,split4,split5]
     ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split4|split4
      ·rcases lt_or_ge (e) (1) with split5|split5
       ·linarith only[h0,h1,h9,h10,h29,h30,h33,h36,bad,split2,split5]
       ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (-2) with split6|split6
        ·linarith only[h0,h1,h6,h9,h10,h12,h27,h29,h30,h33,h36,bad,split6]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (1) with split8|split8
          ·rcases lt_or_ge (((r-e)/2)) (11) with split9|split9
           ·linarith only[h3,h6,h10,h12,h30,h33,split2,split7,split9]
           ·rcases lt_or_ge (D-g) (-32) with split10|split10
            ·rcases lt_or_ge (((r-e)/2)) (12) with split11|split11
             ·rcases lt_or_ge (k-r) (-1) with split12|split12
              ·linarith only[h2,h3,h6,h9,h10,h12,h17,h27,h33,split4,split7,split10,split11,split12]
              ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split13|split13
               ·linarith only[h0,h1,h12,h27,h36,split5,split8,split12,split13]
               ·linarith only[h1,h3,h6,h12,h18,split2,split4,split7,split8,split13]
             ·rcases lt_or_ge ((g/32)) (2) with split12|split12
              ·linarith only[h0,h1,h6,h9,h12,h13,h29,h35,h36,bad,split11,split12]
              ·rcases lt_or_ge (2*r+i-4*v-w) (4) with split13|split13
               ·rcases lt_or_ge (k-r) (-1) with split14|split14
                ·linarith only[h2,h9,split7,split13,split14]
                ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split15|split15
                 ·linarith only[h0,h1,h12,h27,h36,split5,split8,split14,split15]
                 ·linarith only[h1,h3,h6,h12,h18,split2,split4,split7,split8,split15]
               ·linarith only[h0,h1,h6,h9,h10,h13,h29,h33,h36,bad,split12,split13]
            ·rcases lt_or_ge ((g/32)) (2) with split11|split11
             ·rcases lt_or_ge (a) (2) with split12|split12
              ·linarith only[h0,h1,h9,h12,h13,h29,h33,h36,bad,split5,split9,split11,split12]
              ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (-1) with split13|split13
               ·linarith only[h0,h1,h6,h9,h12,h27,h29,h30,h33,h36,bad,split12,split13]
               ·rcases lt_or_ge (a) (3) with split14|split14
                ·linarith only[h0,h1,h12,h13,h33,h36,split1,split3,split5,split8,split9,split11,split13,split14]
                ·rcases lt_or_ge (2*r+i-4*v-w) (3) with split15|split15
                 ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split16|split16
                  ·linarith only[h2,h9,h12,h27,h36,split5,split15,split16]
                  ·linarith only[h1,h3,h6,h12,h18,split2,split4,split7,split8,split16]
                 ·linarith only[h1,h3,h6,h12,h28,h30,h33,bad,split7,split13,split14,split15]
             ·rcases lt_or_ge (2*r+i-4*v-w) (4) with split12|split12
              ·rcases lt_or_ge (k-r) (-1) with split13|split13
               ·linarith only[h2,h9,split7,split12,split13]
               ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split14|split14
                ·linarith only[h0,h1,h12,h27,h36,split5,split8,split13,split14]
                ·linarith only[h1,h3,h6,h12,h18,split2,split4,split7,split8,split14]
              ·linarith only[h0,h1,h6,h9,h10,h13,h29,h33,h36,bad,split11,split12]
          ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split9|split9
           ·linarith only[h0,h1,h6,h10,h12,h20,h29,h30,h33,h36,bad,split8,split9]
           ·linarith only[h1,h3,h6,h10,h12,h29,h30,h33,bad,split2,split3,split7,split9]
         ·rcases lt_or_ge (k-r) (-2) with split8|split8
          ·linarith only[h1,h3,h4,h6,h9,h10,h12,h28,h30,h33,bad,split6,split8]
          ·rcases lt_or_ge (b) (1) with split9|split9
           ·linarith only[h6,h9,h10,h29,h30,h33,h36,bad,split2,split7,split9]
           ·rcases lt_or_ge (2*r+i-4*v-w) (4) with split10|split10
            ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split11|split11
             ·linarith only[h9,h12,h20,h36,split5,split9,split10,split11]
             ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (2) with split12|split12
              ·rcases lt_or_ge (((r-e)/2)) (11) with split13|split13
               ·linarith only[h3,h4,h6,h10,h12,h30,h33,split2,split13]
               ·rcases lt_or_ge ((g/32)) (2) with split14|split14
                ·linarith only[h1,h3,h6,h12,h13,h29,bad,split2,split3,split11,split13,split14]
                ·linarith only[h1,h3,h4,h6,h10,h12,h13,h29,h33,bad,split2,split3,split11,split14]
              ·linarith only[h1,h6,h10,h29,h30,h33,h36,bad,split2,split7,split12]
            ·linarith only[h1,h6,h10,h29,h30,h33,h36,bad,split7,split8,split10]
      ·linarith only[h6,h18,split1,split3,split4]
  ·rcases lt_or_ge (2*((k-r+w+e)/4)-((k-r+w+e)/2)) (0) with split1|split1
   ·linarith only[h20,h27,split1]
   ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (-2) with split2|split2
    ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (-1) with split3|split3
     ·rcases lt_or_ge (k-r+w+e-4*((k-r+w+e)/4)) (1) with split4|split4
      ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split5|split5
       ·rcases h31 with h31|h31
        ·linarith only[h0,h1,h6,h9,h12,h29,h30,h31,h33,h36,bad,split3,split4]
        ·rcases lt_or_ge (2*((k-r+w+e)/4)-((k-r+w+e)/2)) (1) with split7|split7
         ·linarith only[h18,h31,split4,split5,split7]
         ·linarith only[h20,h27,split7]
       ·linarith only[h0,h1,h4,h6,h9,h12,h18,h28,h30,h33,h36,bad,split3,split4,split5]
      ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split5|split5
       ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (-2) with split6|split6
        ·linarith only[h0,h1,h4,h6,h9,h12,h20,h29,h30,h33,h36,bad,split6]
        ·rcases h31 with h31|h31
         ·linarith only[h0,h1,h6,h9,h12,h20,h29,h30,h31,h33,h36,bad,split3]
         ·rcases lt_or_ge (v) (1) with split8|split8
          ·linarith only[h0,h1,h6,h9,h12,h20,h29,h30,h33,h36,bad,split3,split8]
          ·rcases lt_or_ge (k-r) (-1) with split9|split9
           ·rcases lt_or_ge (((r-e)/2)) (12) with split10|split10
            ·linarith only[h4,h6,h9,h12,h20,h29,h30,h33,h36,bad,split3,split8,split10]
            ·rcases lt_or_ge ((g/32)) (2) with split11|split11
             ·linarith only[h12,h13,h33,h36,split4,split6,split9,split10,split11]
             ·rcases lt_or_ge (((r-e)/2)) (23) with split12|split12
              ·linarith only[h2,h4,h6,h9,h12,h13,h20,h33,h36,split3,split8,split11,split12]
              ·rcases lt_or_ge ((g/32)) (3) with split13|split13
               ·linarith only[h12,h13,h33,h36,split4,split6,split9,split12,split13]
               ·linarith only[h0,h1,h4,h6,h9,h13,h29,h33,h36,bad,split9,split13]
           ·linarith only[h0,h1,h4,h12,h20,h29,h30,h33,h36,ev,bad,split3,split9]
       ·linarith only[h6,h18,split1,split4,split5]
     ·linarith only[h20,h27,split2,split3]
    ·rcases h31 with h31|h31
     ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (-1) with split4|split4
      ·linarith only[h0,h1,h6,h9,h12,h27,h29,h30,h31,h33,h36,bad,split4]
      ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split5|split5
       ·linarith only[split1,split4,split5]
       ·rcases lt_or_ge (e) (1) with split6|split6
        ·rcases lt_or_ge (((k-r+w)/2)-2*((r-e)/2)) (0) with split7|split7
         ·linarith only[h18,h20,split5,split6,split7]
         ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split8|split8
          ·linarith only[h0,h1,h9,h28,h30,h31,h33,h34,h36,bad,split6,split8]
          ·rcases lt_or_ge (k-r+w-2*((k-r+w)/2)) (1) with split9|split9
           ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (0) with split10|split10
            ·linarith only[h5,h18,h27,split10]
            ·linarith only[split6,split8,split9,split10]
           ·linarith only[h1,h3,h12,h29,h30,h33,h34,h36,ni,bad,split6,split7,split9]
        ·rcases lt_or_ge (k-r) (0) with split7|split7
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split9|split9
           ·linarith only[h1,h6,h9,h28,h30,h31,h33,h36,bad,split7,split8,split9]
           ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split10|split10
            ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split11|split11
             ·linarith only[h20,h27,split5,split11]
             ·linarith only[h2,h3,h6,h9,h12,split7,split8,split9,split11]
            ·linarith only[h6,h18,split9,split10]
          ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with split9|split9
           ·rcases lt_or_ge (k-r) (-1) with split10|split10
            ·linarith only[h3,h4,h6,h9,h12,h20,h29,h30,h33,h36,bad,split5,split10]
            ·linarith only[h1,h12,h20,h29,h30,h31,h33,h36,bad,split6,split8,split9,split10]
           ·linarith only[h3,h4,h6,h9,h12,h20,h29,h30,h33,h36,bad,split7,split9]
         ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with split8|split8
          ·linarith only[h0,h1,h12,h20,h29,h30,h31,h33,h36,bad,split6,split7,split8]
          ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split9|split9
           ·linarith only[h1,h6,h12,h20,h28,h30,h33,h34,h35,h36,bad,split7,split8,split9]
           ·rcases lt_or_ge (b) (1) with split10|split10
            ·linarith only[h0,h6,h12,h20,h29,h30,h31,h33,h35,h36,bad,split8,split10]
            ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split11|split11
             ·rcases lt_or_ge (k-r+w+e-4*((k-r+w+e)/4)) (1) with split12|split12
              ·rcases lt_or_ge (2*((k-r+w+e)/4)-((k-r+w+e)/2)) (1) with split13|split13
               ·linarith only[split9,split12,split13]
               ·linarith only[h20,h27,split13]
              ·linarith only[h1,h3,h4,h6,h12,h29,h30,h33,h34,h36,bad,split8,split12]
             ·linarith only[h6,h18,split9,split11]
     ·rcases lt_or_ge (v) (1) with split4|split4
      ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split5|split5
       ·rcases lt_or_ge (2*r+i-4*v-w) (4) with split6|split6
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split8|split8
          ·linarith only[h2,h9,h12,h20,h31,split4,split6,split8]
          ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split9|split9
           ·linarith only[h20,h27,split8,split9]
           ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (2) with split10|split10
            ·rcases lt_or_ge (k-r) (0) with split11|split11
             ·linarith only[h2,h3,h6,h9,h12,h18,split5,split7,split9,split11]
             ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (1) with split12|split12
              ·linarith only[h0,h1,h12,h27,h31,split4,split10,split11,split12]
              ·linarith only[h1,h6,h12,h18,h33,h35,h36,split4,split5,split7,split10,split12]
            ·rcases lt_or_ge (k-r) (1) with split11|split11
             ·linarith only[h1,h6,h29,h30,h33,h36,bad,split4,split7,split10,split11]
             ·linarith only[h0,h1,h6,h29,h30,h33,h35,h36,bad,split4,split11]
         ·rcases lt_or_ge (b) (1) with split8|split8
          ·linarith only[h6,h9,h29,h30,h33,h34,h36,bad,split4,split7,split8]
          ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split9|split9
           ·linarith only[h9,h12,h20,h31,split4,split6,split8,split9]
           ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split10|split10
            ·linarith only[h20,h27,split9,split10]
            ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (1) with split11|split11
             ·rcases lt_or_ge (k-r) (-1) with split12|split12
              ·linarith only[h3,h4,h6,h9,h12,h18,h28,h30,h33,h36,bad,split5,split10,split12]
              ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (1) with split13|split13
               ·linarith only[h1,h12,h27,h31,split4,split7,split11,split12,split13]
               ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with split14|split14
                ·linarith only[split1,split13,split14]
                ·linarith only[h1,h3,h4,h6,h12,h20,h34,split11,split14]
             ·rcases lt_or_ge (2*r+i-4*v-w) (2) with split12|split12
              ·rcases lt_or_ge (k-r) (0) with split13|split13
               ·linarith only[h3,h4,h6,h29,h30,h33,h36,bad,split11,split12,split13]
               ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with split14|split14
                ·linarith only[h12,h20,h31,split4,split7,split12,split13,split14]
                ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (2) with split15|split15
                 ·linarith only[h20,h27,split14,split15]
                 ·linarith only[h1,h3,h4,h6,h12,h28,h30,h33,h34,h36,bad,split15]
              ·linarith only[h1,h6,h29,h30,h33,h36,bad,split4,split7,split11,split12]
        ·linarith only[h0,h1,h6,h9,h29,h30,h33,h36,bad,split4,split6]
       ·rcases lt_or_ge (k-r) (0) with split6|split6
        ·linarith only[h1,h4,h6,h9,h18,h28,h30,h33,h36,bad,split4,split5,split6]
        ·linarith only[h0,h1,h6,h18,h28,h30,h33,h35,h36,bad,split4,split5,split6]
      ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (1) with split5|split5
       ·rcases lt_or_ge (((r-e)/2)) (12) with split6|split6
        ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split7|split7
         ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split8|split8
          ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split9|split9
           ·linarith only[h2,h4,h6,h9,h12,h20,h30,h33,h36,split4,split6,split9]
           ·linarith only[h20,h27,split7,split9]
          ·linarith only[h2,h4,h6,h9,h12,h18,h30,h33,h36,split4,split6,split7,split8]
         ·linarith only[h1,h4,h6,h12,h27,h34,split4,split5,split7]
        ·rcases lt_or_ge ((g/32)) (2) with split7|split7
         ·linarith only[h0,h1,h4,h12,h13,h27,h33,h36,ev,split2,split5,split6,split7]
         ·rcases lt_or_ge (k-r+w+e-4*((k-r+w+e)/4)) (1) with split8|split8
          ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split9|split9
           ·rcases lt_or_ge (2*r+i-4*v-w) (2) with split10|split10
            ·rcases lt_or_ge (k-r) (0) with split11|split11
             ·linarith only[h4,h6,h9,h13,h28,h33,h36,bad,split4,split7,split9,split10,split11]
             ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split12|split12
              ·linarith only[h0,h1,h4,h12,ev,split5,split9,split11,split12]
              ·linarith only[h1,h4,h6,h12,h27,h34,split4,split5,split12]
            ·linarith only[h0,h1,h4,h6,h9,h13,h28,h33,h36,bad,split7,split9,split10]
           ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split10|split10
            ·rcases lt_or_ge (2*((k-r+w+e)/4)-((k-r+w+e)/2)) (1) with split11|split11
             ·linarith only[split8,split9,split11]
             ·linarith only[h20,h27,split11]
            ·linarith only[h6,h18,split9,split10]
          ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split9|split9
           ·rcases lt_or_ge (k-r) (0) with split10|split10
            ·linarith only[h2,h4,h6,h9,h12,h18,split2,split4,split9,split10]
            ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split11|split11
             ·linarith only[h0,h1,h4,h12,h20,ev,split5,split10,split11]
             ·linarith only[h1,h4,h6,h12,h34,split4,split5,split8,split11]
           ·linarith only[h6,h18,split1,split8,split9]
       ·rcases lt_or_ge (k-r) (0) with split6|split6
        ·linarith only[h1,h4,h6,h12,h28,h30,h33,h36,bad,split2,split4,split5,split6]
        ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split7|split7
         ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split8|split8
          ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (3) with split9|split9
           ·rcases lt_or_ge (((r-e)/2)) (12) with split10|split10
            ·linarith only[h12,h20,h30,h33,h36,split6,split7,split10]
            ·rcases lt_or_ge ((g/32)) (2) with split11|split11
             ·linarith only[h0,h1,h12,h13,h18,h31,h33,h36,ev,split2,split8,split9,split10,split11]
             ·linarith only[h0,h1,h4,h12,h13,h20,h29,h33,h36,ev,bad,split6,split7,split11]
           ·linarith only[h0,h1,h4,h6,h12,h20,h29,h30,h33,h36,bad,split7,split9]
          ·linarith only[h0,h1,h4,h6,h12,h18,h28,h30,h33,h36,bad,split1,split6,split7,split8]
         ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split8|split8
          ·linarith only[h1,h4,h6,h12,h20,h28,h30,h33,h34,h36,bad,split4,split7,split8]
          ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split9|split9
           ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split10|split10
            ·linarith only[h20,h27,split7,split10]
            ·linarith only[h1,h4,h6,h12,h28,h30,h33,h34,h36,bad,split4,split10]
           ·linarith only[h6,h18,split8,split9]

private theorem chargeRange72sum {x:ℕ→ℚ} {z:ℚ} (cap:RatioCap72 x z) :
 0≤(2650)*(x 10/2)+(2525)*(uDegree x)+(-2525)*(yDegree x)+(-1575)*(qDegree x-x 14)+(-1325)*(qDegree x)+(11923)*(x 4+x 5)+(-7698)*(x 5)+(-10350)*(x 6):=by
 have bound:=cap 2650 2525 (-2525) (-1575) (-1325) 11923 (-7698) (-10350) 0 1325 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by
  intro i b v k r e w g a z u n D y site
  simpa only[zero_mul,add_zero] using chargeRange72 site)
 norm_num at bound ⊢
 exact bound

set_option maxHeartbeats 24000000 in
private theorem chargeVar72 {i b v k r e w g a z u n D y:ℤ}
 (site:RatioSite72 i b v k r e w g a z u n D y) : 0≤(404488)*k+(282104)*r+(-212354)*e+(-159720)*w+(-237119)*g+(1937392)*i+(-1373184)*b+(-1373184)*v+(69750)*D+(167369)*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs,_,_,_,_,tw,yl,ny,no,_⟩:=site
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 by_contra! neg
 have bad:0≤ -1-((404488)*k+(282104)*r+(-212354)*e+(-159720)*w+(-237119)*g+(1937392)*i+(-1373184)*b+(-1373184)*v+(69750)*D+(167369)*y):=by clear * - neg;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h31 : 0 ≤ r+i-w := by clear * - wi;omega
  have h32 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h35 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  have h3 : 0≤v := by exact vn
  have h8 : 0≤k+i := by clear * - ki;omega
  rcases h33 with h33|h33
  ·rcases h35 with h35|h35
   ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with split2|split2
    ·rcases h32 with h32|h32
     ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split4|split4
      ·linarith only[h1,h4,h5,h9,h20,h29,h30,h32,h35,h3,bad,split4]
      ·linarith only[h20,h27,split2,split4]
     ·linarith only[h0,h1,h5,h9,h27,h29,h30,h32,h33,h35,bad,split2]
    ·rcases lt_or_ge (e) (1) with split3|split3
     ·linarith only[h1,h11,h28,h30,h31,h33,h35,bad,split2,split3]
     ·rcases lt_or_ge (w) (1) with split4|split4
      ·linarith only[h0,h1,h11,h28,h30,h33,h35,bad,split2,split3,split4]
      ·rcases lt_or_ge (k) (1) with split5|split5
       ·rcases lt_or_ge (i) (1) with split6|split6
        ·linarith only[h2,h9,h3,split4,split5,split6]
        ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with split7|split7
         ·rcases lt_or_ge (w) (2) with split8|split8
          ·linarith only[h1,h11,h28,h30,h33,h35,bad,split2,split3,split6,split8]
          ·linarith only[h1,h4,h9,h27,h29,h30,h35,h3,bad,split3,split7,split8]
         ·linarith only[h1,h4,h6,h9,h11,h19,h28,h30,h31,bad,split5,split7]
       ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with split6|split6
        ·linarith only[h0,h1,h27,h29,h30,h33,h35,bad,split3,split4,split5,split6]
        ·linarith only[h0,h1,h6,h11,h19,h28,h30,h31,h33,bad,split5,split6]
   ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with split2|split2
    ·rcases h32 with h32|h32
     ·rcases lt_or_ge (b) (1) with split4|split4
      ·rcases lt_or_ge (((r-e)/2)) (1) with split5|split5
       ·linarith only[h9,h12,h27,h29,h30,h32,h35,h8,bad,split2,split4,split5]
       ·linarith only[h0,h1,h5,h9,h12,h19,h29,h30,h32,h33,bad,split5]
      ·rcases lt_or_ge (((r-e)/2)) (1) with split5|split5
       ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split6|split6
        ·linarith only[h4,h5,h9,h12,h19,h20,h29,h30,h32,h3,bad,split5,split6]
        ·linarith only[h20,h27,split2,split6]
       ·linarith only[h1,h5,h9,h12,h19,h29,h30,h32,h33,bad,split4,split5]
     ·rcases lt_or_ge (((r-e)/2)) (1) with split4|split4
      ·linarith only[h12,h27,h32,split2,split4]
      ·linarith only[h0,h1,h5,h9,h12,h19,h29,h30,h32,h33,bad,split4]
    ·rcases lt_or_ge (e) (1) with split3|split3
     ·linarith only[h0,h1,h9,h11,h28,h30,h31,h33,h35,bad,split2,split3]
     ·rcases lt_or_ge (w) (1) with split4|split4
      ·linarith only[h0,h1,h9,h11,h28,h30,h33,h35,bad,split2,split4]
      ·rcases lt_or_ge (k) (1) with split5|split5
       ·rcases lt_or_ge (i) (1) with split6|split6
        ·linarith only[h2,h9,h3,split4,split5,split6]
        ·rcases lt_or_ge (k) (0) with split7|split7
         ·linarith only[h4,h9,h11,h28,h30,h35,h3,bad,split2,split4,split7]
         ·linarith only[h1,h9,h11,h29,h30,h33,h35,bad,split6,split7]
       ·linarith only[h0,h1,h6,h11,h29,h30,h31,h33,h35,bad,split5]
  ·rcases lt_or_ge (e) (1) with split1|split1
   ·rcases lt_or_ge (w) (0) with split2|split2
    ·rcases lt_or_ge (v) (1) with split3|split3
     ·linarith only[h0,h1,h19,h29,h30,h33,h8,bad,split1,split2,split3]
     ·rcases lt_or_ge (k) (3) with split4|split4
      ·rcases lt_or_ge (((r-e)/2)) (2) with split5|split5
       ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split6|split6
        ·rcases h32 with h32|h32
         ·linarith only[h32,split2]
         ·linarith only[h12,h20,h32,split5,split6]
        ·linarith only[h20,h33,split1,split2,split4,split6]
       ·rcases h32 with h32|h32
        ·linarith only[h32,split2]
        ·linarith only[h0,h1,h4,h5,h9,h12,h19,h29,h30,h32,bad,split5]
      ·linarith only[h0,h1,h4,h19,h29,h30,h33,bad,split1,split2,split4]
    ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split3|split3
     ·linarith only[h1,h4,h5,h9,h19,h20,h29,h30,h33,bad,split2,split3]
     ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with split4|split4
      ·linarith only[h20,h27,split3,split4]
      ·rcases h35 with h35|h35
       ·linarith only[h0,h1,h4,h28,h30,h33,h35,bad,split1,split4]
       ·linarith only[h0,h1,h4,h9,h28,h30,h33,h35,bad,split1,split4]
   ·rcases lt_or_ge (v) (1) with split2|split2
    ·rcases lt_or_ge (((r-e)/2)) (1) with split3|split3
     ·linarith only[h6,h12,h33,split3]
     ·linarith only[h0,h1,h9,h12,h19,h29,h30,h8,bad,split1,split2,split3]
    ·rcases lt_or_ge (((r-e)/2)) (1) with split3|split3
     ·linarith only[h6,h12,h33,split3]
     ·rcases lt_or_ge (k) (3) with split4|split4
      ·rcases lt_or_ge (((r-e)/2)) (2) with split5|split5
       ·rcases lt_or_ge (((k-r+w)/2)) (0) with split6|split6
        ·rcases lt_or_ge (w) (0) with split7|split7
         ·rcases lt_or_ge (k) (2) with split8|split8
          ·rcases h32 with h32|h32
           ·linarith only[h32,split7]
           ·linarith only[h2,h4,h9,h32,split2,split8]
          ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split9|split9
           ·linarith only[h0,h1,h4,h12,h19,h20,h29,h30,bad,split1,split3,split8,split9]
           ·linarith only[h12,h20,split3,split4,split7,split9]
         ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with split8|split8
          ·linarith only[h4,h9,h12,h19,h20,h29,h30,bad,split1,split2,split5,split7,split8]
          ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with split9|split9
           ·linarith only[h20,h27,split8,split9]
           ·linarith only[h1,h4,h6,h9,h12,h18,h19,h28,h30,bad,split3,split6,split7,split9]
        ·linarith only[h12,h18,h33,split1,split3,split4,split6]
       ·linarith only[h0,h1,h4,h9,h12,h19,h29,h30,h8,bad,split1,split5]
      ·linarith only[h0,h1,h4,h12,h19,h29,h30,h33,bad,split1,split3,split4]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h33 : 0 ≤ r-g := by clear * - gr;omega
  linarith only[h0,h1,h4,h6,h8,h9,h19,h29,h30,h33,bad]
 ·have near:=ny un np (by omega)
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h32 : 0 ≤ y-D+8 := by clear * - near;omega
  have h33 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h34 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h35 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h36 : 0 ≤ e-i := by clear * - no ge;omega
  have h37 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h39 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
  have h41 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h42 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h43 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
  have h44 : 0 ≤ D+1-n := by clear * - near;omega
  have h46 : 0 ≤ r+i-6 ∨ 0 ≤ D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
  have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h51 : 0 ≤ 3*k-r+3*i-4*v-b := by clear * - kn so;omega
  have h52 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h53 : 0 ≤ r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
  have ev : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  rcases h33 with h33|h33
  ·rcases h39 with h39|h39
   ·linarith only[h1,h11,h33,h36,h37,h39,h41,h50,bad]
   ·rcases h43 with h43|h43
    ·linarith only[h0,h1,h4,h6,h9,h32,h33,h34,h42,h43,h44,bad]
    ·rcases lt_or_ge (v) (1) with split3|split3
     ·linarith only[h1,h6,h9,h33,h37,h39,h43,h44,h50,bad,split3]
     ·rcases h46 with h46|h46
      ·linarith only[h0,h1,h4,h6,h9,h33,h43,h44,h46,h51,bad]
      ·linarith only[h1,h6,h33,h37,h46,h52,h53,bad,split3]
  ·rcases h43 with h43|h43
   ·linarith only[h0,h1,h4,h6,h9,h29,h32,h34,h42,h43,h44,bad]
   ·rcases lt_or_ge (b) (1) with split2|split2
    ·rcases lt_or_ge (i) (1) with split3|split3
     ·rcases lt_or_ge (w) (2) with split4|split4
      ·rcases h35 with h35|h35
       ·rcases lt_or_ge (((r-e)/2)) (1) with split6|split6
        ·linarith only[h1,h5,h9,h12,h33,h35,h41,h51,bad,split2,split6]
        ·linarith only[h0,h5,h12,h33,h35,h37,h41,bad,split2,split4,split6]
       ·rcases lt_or_ge (v) (1) with split6|split6
        ·linarith only[h0,h33,h35,h37,h41,h50,bad,split2,split4,split6]
        ·rcases h46 with h46|h46
         ·linarith only[h0,h4,h33,h37,h43,h44,h46,ev,bad,split2,split4]
         ·linarith only[h0,h33,h35,h37,h46,h52,h53,bad,split2,split6]
      ·rcases h46 with h46|h46
       ·rcases h35 with h35|h35
        ·linarith only[h0,h5,h9,h33,h35,h43,h44,h46,h51,bad,split2]
        ·rcases lt_or_ge (v) (1) with split7|split7
         ·linarith only[h0,h9,h33,h35,h43,h44,h46,h51,bad,split2,split7]
         ·rcases lt_or_ge (((r-e)/2)) (3) with split8|split8
          ·linarith only[h6,h12,h46,split3,split8]
          ·rcases lt_or_ge (w) (4) with split9|split9
           ·linarith only[h0,h1,h4,h12,h33,h37,h43,h44,ev,bad,split8,split9]
           ·rcases lt_or_ge (((r-e)/2)) (4) with split10|split10
            ·linarith only[h6,h12,h42,split3,split7,split9,split10]
            ·linarith only[h0,h1,h4,h9,h12,h33,h43,h44,h51,ev,bad,split10]
       ·linarith only[h0,h5,h9,h33,h42,h46,bad,split2,split4]
     ·linarith only[h4,h9,h33,h36,h41,h43,h44,h52,bad,split2,split3]
    ·rcases h46 with h46|h46
     ·linarith only[h1,h4,h9,h33,h36,h43,h44,h46,h51,bad,split2]
     ·linarith only[h1,h4,h33,h36,h37,h41,h46,h50,bad,split2]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h31 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h36 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va vn iv ii;omega
  have ev : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have ni : 0≤e-i := by clear * - no ge;omega
  rcases h36 with h36|h36
  ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with split1|split1
   ·rcases lt_or_ge (((k-r+w)/2)-2*((r-e)/2)) (0) with split2|split2
    ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split3|split3
     ·linarith only[h0,h1,h6,h9,h10,h12,h18,h19,h28,h30,h33,h36,bad,split2,split3]
     ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split4|split4
      ·rcases lt_or_ge (2*r+i-4*v-w) (2) with split5|split5
       ·rcases lt_or_ge (i) (1) with split6|split6
        ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split7|split7
         ·linarith only[h2,h5,h9,h12,h20,h36,split5,split7]
         ·linarith only[h20,h27,split2,split4,split7]
        ·linarith only[h9,h10,h12,h17,h27,h29,h30,h33,h36,ni,bad,split2,split4,split5,split6]
       ·rcases lt_or_ge (e) (1) with split6|split6
        ·linarith only[h0,h1,h9,h10,h19,h29,h30,h33,h36,bad,split5,split6]
        ·rcases lt_or_ge (2*r+i-4*v-w) (4) with split7|split7
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split9|split9
           ·linarith only[h2,h9,h12,h20,h36,split6,split7,split9]
           ·linarith only[h20,h27,split2,split4,split9]
          ·linarith only[h1,h9,h10,h12,h17,h27,h29,h30,h33,h36,bad,split2,split4,split6,split8]
         ·linarith only[h0,h1,h6,h9,h10,h17,h27,h29,h30,h33,h36,bad,split4,split7]
      ·linarith only[h6,h18,split3,split4]
    ·rcases lt_or_ge (e) (1) with split3|split3
     ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (0) with split4|split4
      ·linarith only[h5,h18,h27,split4]
      ·linarith only[h1,h3,h10,h12,h17,h28,h30,h33,h34,ni,bad,split2,split3,split4]
     ·rcases lt_or_ge (k-r+w+e-2*((k-r+w+e)/2)) (1) with split4|split4
      ·linarith only[h0,h1,h9,h10,h12,h17,h20,h28,h30,h33,h36,bad,split1,split2,split3,split4]
      ·rcases lt_or_ge (i) (1) with split5|split5
       ·rcases lt_or_ge (k-r) (0) with split6|split6
        ·linarith only[h2,h3,h6,h9,h12,h18,split2,split5,split6]
        ·linarith only[h0,h1,h10,h12,h17,h20,h29,h30,h33,h36,bad,split1,split2,split3,split6]
       ·rcases lt_or_ge (b) (1) with split6|split6
        ·linarith only[h6,h9,h10,h12,h19,h20,h29,h30,h33,h36,bad,split1,split5,split6]
        ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (1) with split7|split7
         ·rcases lt_or_ge (k-r) (-1) with split8|split8
          ·linarith only[h3,h4,h6,h9,h10,h12,h17,h18,h29,h30,h33,bad,split2,split8]
          ·linarith only[h1,h12,h20,h36,split1,split3,split5,split7,split8]
         ·linarith only[h1,h10,h12,h17,h20,h29,h30,h33,h36,bad,split1,split2,split3,split5,split7]
   ·rcases lt_or_ge (a) (1) with split2|split2
    ·rcases lt_or_ge (i) (1) with split3|split3
     ·linarith only[h1,h3,h6,h10,h12,h19,h20,h29,h30,h33,h34,bad,split1,split3]
     ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split4|split4
      ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (2) with split5|split5
       ·linarith only[h20,h27,split1,split5]
       ·linarith only[h1,h3,h4,h6,h10,h12,h17,h28,h30,h33,h34,bad,split4,split5]
      ·linarith only[h1,h3,h4,h6,h10,h12,h18,h19,h20,h28,h30,h33,h34,bad,split1,split4]
    ·linarith only[h1,h3,h4,h6,h12,h19,h20,h29,h30,h33,h34,bad,split1,split2]
  ·rcases lt_or_ge (((k-r+w+e)/2)-((k-r+w)/2)) (1) with split1|split1
   ·rcases h31 with h31|h31
    ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split3|split3
     ·linarith only[h0,h1,h9,h12,h17,h19,h27,h29,h30,h31,h33,h36,bad,split1,split3]
     ·rcases lt_or_ge (i) (1) with split4|split4
      ·rcases lt_or_ge (e) (1) with split5|split5
       ·linarith only[h1,h3,h12,h17,h28,h30,h33,h34,h36,bad,split1,split3,split4,split5]
       ·rcases lt_or_ge (k-r) (0) with split6|split6
        ·linarith only[h3,h6,h9,h12,h17,h18,h28,h30,h33,h36,bad,split1,split3,split4,split6]
        ·linarith only[h0,h1,h17,h27,h29,h30,h31,h33,h35,h36,bad,split1,split5,split6]
      ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (1) with split5|split5
       ·linarith only[h1,h9,h12,h17,h27,h29,h30,h31,h33,h36,ni,bad,split1,split4,split5]
       ·rcases lt_or_ge (b) (1) with split6|split6
        ·linarith only[h6,h9,h17,h27,h29,h30,h31,h33,h34,h36,bad,split1,split4,split6]
        ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with split7|split7
         ·linarith only[h18,h20,ni,split1,split4,split5,split7]
         ·linarith only[h1,h3,h4,h6,h12,h17,h20,h27,h29,h30,h33,h34,h36,bad,split1,split7]
    ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (-2) with split3|split3
     ·linarith only[h0,h1,h4,h9,h12,h17,h20,h27,h29,h30,h33,h36,ev,bad,split1,split3]
     ·rcases lt_or_ge (v) (1) with split4|split4
      ·rcases lt_or_ge (2*((k-r+w+e)/4)-((k-r+w+e)/2)) (1) with split5|split5
       ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split6|split6
        ·linarith only[h0,h1,h9,h12,h17,h20,h27,h29,h30,h31,h33,h36,bad,split1,split4,split6]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge (k-r) (0) with split8|split8
          ·linarith only[h3,h6,h9,h12,h17,h18,h28,h30,h33,h36,bad,split1,split5,split6,split7,split8]
          ·linarith only[h0,h1,h17,h27,h29,h30,h31,h33,h35,h36,bad,split1,split4,split8]
         ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (1) with split8|split8
          ·linarith only[h1,h9,h12,h17,h27,h29,h30,h31,h33,h36,bad,split1,split4,split7,split8]
          ·rcases lt_or_ge (b) (1) with split9|split9
           ·linarith only[h6,h9,h17,h27,h29,h30,h33,h34,h36,bad,split1,split4,split7,split9]
           ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with split10|split10
            ·linarith only[h18,h20,h31,split1,split8,split10]
            ·linarith only[h1,h3,h4,h6,h12,h17,h28,h30,h33,h34,h36,bad,split1,split5,split10]
       ·linarith only[h20,h27,split5]
      ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (-4) with split5|split5
       ·linarith only[h20,h27,split3,split5]
       ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (1) with split6|split6
        ·rcases lt_or_ge (((r-e)/2)) (12) with split7|split7
         ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split8|split8
          ·linarith only[h2,h4,h6,h9,h12,h20,h30,h33,h36,split4,split7,split8]
          ·linarith only[h1,h4,h6,h12,h20,h34,split4,split6,split8]
         ·rcases lt_or_ge ((g/32)) (2) with split8|split8
          ·linarith only[h0,h1,h12,h13,h18,h31,h33,h36,ev,split1,split5,split6,split7,split8]
          ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (-1) with split9|split9
           ·linarith only[h0,h1,h4,h9,h12,h13,h17,h20,h27,h29,h33,h36,ev,bad,split1,split8,split9]
           ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (-2) with split10|split10
            ·linarith only[h20,h27,split9,split10]
            ·rcases lt_or_ge (k-r) (0) with split11|split11
             ·linarith only[h4,h6,h9,h12,h13,h17,h18,h28,h33,h36,bad,split1,split4,split8,split10,split11]
             ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split12|split12
              ·linarith only[h0,h1,h4,h12,h20,ev,split6,split11,split12]
              ·linarith only[h1,h4,h6,h12,h20,h34,split4,split6,split12]
        ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (-1) with split7|split7
         ·linarith only[h0,h1,h4,h12,h17,h20,h27,h29,h30,h33,h36,ev,bad,split1,split6,split7]
         ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (-2) with split8|split8
          ·linarith only[h20,h27,split7,split8]
          ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (2) with split9|split9
           ·rcases lt_or_ge (k-r) (0) with split10|split10
            ·linarith only[h4,h6,h12,h17,h18,h28,h30,h33,h36,bad,split1,split4,split6,split8,split10]
            ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (-1) with split11|split11
             ·linarith only[h0,h1,h4,h12,h27,ev,split9,split10,split11]
             ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split12|split12
              ·linarith only[h18,h20,h31,split1,split11,split12]
              ·linarith only[h1,h4,h6,h12,h20,h34,split4,split9,split12]
           ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with split10|split10
            ·linarith only[h0,h1,h4,h12,h17,h20,h27,h29,h30,h33,h36,ev,bad,split1,split9,split10]
            ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split11|split11
             ·linarith only[h20,h27,split10,split11]
             ·linarith only[h1,h4,h6,h12,h17,h28,h30,h33,h34,h36,bad,split1,split4,split11]
   ·rcases lt_or_ge (2*((k-r+w+e)/4)-((k-r+w+e)/2)) (0) with split2|split2
    ·linarith only[h20,h27,split2]
    ·rcases lt_or_ge (k-r) (0) with split3|split3
     ·linarith only[h0,h1,h4,h6,h9,h18,h19,h28,h30,h33,h36,bad,split1,split3]
     ·rcases lt_or_ge (v) (1) with split4|split4
      ·linarith only[h0,h1,h6,h18,h19,h28,h30,h33,h35,h36,bad,split1,split3,split4]
      ·rcases lt_or_ge (2*k-w-4*v+3*i-b) (1) with split5|split5
       ·rcases lt_or_ge (((k-r+w+e)/2)-2*((r-e)/2)) (0) with split6|split6
        ·linarith only[h0,h1,h4,h12,h18,ev,split1,split3,split5,split6]
        ·linarith only[h1,h4,h6,h12,h27,h34,split4,split5,split6]
       ·linarith only[h0,h1,h4,h6,h18,h19,h28,h30,h33,h34,h36,bad,split1,split5]

private theorem chargeVar72sum {x:ℕ→ℚ} {z:ℚ} (cap:RatioCap72 x z) :
 0≤(404488)*(x 10/2)+(282104)*(uDegree x)+(-212354)*(yDegree x)+(-159720)*(qDegree x-x 14)+(-237119)*(qDegree x)+(1937392)*(x 4+x 5)+(-1373184)*(x 5)+(-1373184)*(x 6):=by
 have bound:=cap 404488 282104 (-212354) (-159720) (-237119) 1937392 (-1373184) (-1373184) 69750 167369 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by
  intro i b v k r e w g a z u n D y site
  simpa only[zero_mul,add_zero] using chargeVar72 site)
 norm_num at bound ⊢
 exact bound

theorem RatioFit69 {x:ℕ→ℚ} {z cash:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:RatioBill69 x z 0 0 0 cash) : FitsBare69 x z := by
 obtain ⟨ba,bbt,bc,bd,be,sp,cap,_⟩:=pay
 have ct:=chargeRange72sum cap
 have cv:=chargeVar72sum cap
 unfold qDegree uDegree yDegree at ba bbt bc bd be sp ct cv
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,be,bd]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,bbt,bc,be,bd]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,be,bd]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,be,bd]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,bbt,bc,be,bd]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,be,bd]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,be,bd]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,be,bd]
 ·rcases div with cc|⟨c,p,bb⟩
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.cross15,ba,bbt,be,bd]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[n0,n1,p9,p11,p12,p13,p14,p16,gate.short41b,gate.cross15,c,p,bb,ba,bc,be,bd]
 ·rcases div with cc|⟨c,p,bb⟩
  ·linarith only[n1,n3,p9,p10,p11,p13,p15,p16,p17,gate.short41b,cc,ct]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[n0,n1,p9,p11,p12,p13,p14,p16,gate.short41b,c,p,bb,ba,bc,be,bd]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,sp,cv,le_max_right (0:ℚ) (max (x 6) (x 23)),le_max_right (x 6) (x 23)]
 ·left;rcases div with cc|⟨c,p,bb⟩
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.cross15,ba,bbt,be,bd]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[n0,n1,p9,p11,p12,p13,p14,p16,gate.short41b,gate.cross15,c,p,bb,ba,bc,be,bd]
end ProximityPrize.SubmissionBinaryLower.T60
