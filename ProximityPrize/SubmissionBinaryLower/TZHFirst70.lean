import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem frzhfirst70 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:7≤j)
 (tw:(e+u)%4≤1) (hb:128≤H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (hdv:128∣H) (gt3:g≤2*H ∨ 3*H≤g) (gt4:g≤3*H ∨ 4*H≤g) (cd:g≤H ∨ 3*H≤g ∨ g≤c) (cn:0≤c) (cg:g-H≤c)
 (yl:-((e+u)%2)≤y) (rise:g=H → 5*H+8≤4*(e+u) → 6*H≤4*(y+e+u)) :
 0≤194*k+241*r-95*e-114*w-146*g+1115*i-627*b-666*v+146*D+12*c+48*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ (u-z)-k+r-w ∧ 0≤ -((u-z)-k+r-w):=by clear * - ord;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ D+k-r+w ∨ 0≤ D-k+r-w:=by clear * - zl;omega
  have h22: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ D:=by clear * - lo ord zd4;omega
  have h23: 0≤ -v ∨ 0≤ k-1+2*w ∧ 0≤ 1-2*w-k ∨ 0≤ 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h27: 0≤ e+(u-z)-4*((e+(u-z))/4) ∧ 0≤ 1-e-(u-z)+4*((e+(u-z))/4):=by clear * - tw zd4;omega
  have h28: 0≤ ((e+(u-z))/2)-2*((e+(u-z))/4) ∧ 0≤ -(((e+(u-z))/2)-2*((e+(u-z))/4)):=by clear * - tw zd4;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h31: 0≤ y+e+(u-z)-2*((e+(u-z))/2):=by clear * - yl zd4;omega
  by_contra! bad64
  have bad: 0≤ -1-(194*k+241*r-95*e-114*w-146*g+1115*i-627*b-666*v+146*D+12*c+48*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases h19 with h19|h19
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h22 with h22|h22|h22
     ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h22,h27,h28,h29,h31,h7,hh2]
     ·linarith only[bad,h0,h1,h11,h16,h19,h21,h22,h27,h28,h29,h31,h7,h8,hh2]
     ·rcases lt_or_ge ((e+(u-z))/2) (0) with hh4|hh4
      ·linarith only[bad,h0,h1,h12,h16,h19,h21,h27,h28,h29,h31,h5,h7,h8,hh4]
      ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h22,h29,h31,h7,h9,hh2,hh4]
   ·linarith only[bad,h0,h1,h16,h19,h21,h27,h28,h29,h31,h4,h6,h9]
  ·rcases h18 with h18|h18
   ·rcases lt_or_ge ((e+(u-z))/2) (0) with hh2|hh2
    ·linarith only[bad,h0,h1,h12,h16,h18,h21,h27,h28,h29,h31,h8,h9,hh2]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·linarith only[h11,h6,h7,hh3]
     ·rcases h19 with h19|h19
      ·linarith only[bad,h0,h1,h11,h12,h16,h18,h19,h21,h29,h31,h9,hh2,hh3]
      ·linarith only[bad,h0,h1,h12,h16,h18,h19,h21,h27,h28,h29,h31,h6,h9,hh2]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh3|hh3
     ·linarith only[bad,h0,h1,h12,h15,h16,h18,h27,h28,h29,h31,h4,h5,h9,hh3]
     ·rcases h19 with h19|h19
      ·linarith only[bad,h0,h1,h11,h12,h16,h18,h19,h21,h28,h29,h31,h9,hh2,hh3]
      ·rcases h23 with h23|h23|h23
       ·linarith only[bad,h0,h1,h12,h15,h16,h19,h23,h28,h29,h31,h6,h9,hh3]
       ·linarith only[bad,h0,h1,h12,h16,h19,h21,h23,h28,h29,h31,h4,h6,h9,hh3]
       ·linarith only[bad,h0,h1,h16,h19,h21,h23,h27,h28,h29,h31,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-128:=by clear * - ge gd0;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h24: 0≤ 2*r+i-w:=by clear * - wc;omega
  have h27: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h28: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h31: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(194*k+241*r-95*e-114*w-146*g+1115*i-627*b-666*v+146*D+12*c+48*y):=by clear * - bad64;omega
  linarith only[bad,h0,h1,h15,h16,h20,h24,h27,h28,h29,h31,h4,h6,h9]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h21: 0≤ u ∧ 0≤ -(u):=by clear * - un;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h25: 0≤ r+i-g+D:=by clear * - lg;omega
  have h29: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h30: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h31: 0≤ c:=by clear * - cn;omega
  have h33: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(194*k+241*r-95*e-114*w-146*g+1115*i-627*b-666*v+146*D+12*c+48*y):=by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·linarith only[h11,h6,h7,hh0]
  ·rcases lt_or_ge r (5) with hh1|hh1
   ·rcases lt_or_ge ((e+u)/2) (0) with hh2|hh2
    ·linarith only[h21,h29,h30,h5,hh2]
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·rcases lt_or_ge r (1) with hh4|hh4
      ·linarith only[bad,h0,h1,h11,h19,h20,h21,h25,h31,h33,h9,hh0,hh2,hh4]
      ·rcases lt_or_ge k (3) with hh5|hh5
       ·rcases lt_or_ge k (1) with hh6|hh6
        ·linarith only[bad,h20,h25,h29,h3,h30,h31,h33,h6,h9,hh3,hh4,hh6]
        ·rcases h23 with h23|h23
         ·linarith only[bad,h0,h1,h20,h23,h25,h29,h30,h31,h33,h6,h9,hh6]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·linarith only[h11,h23,h6,hh8]
          ·rcases lt_or_ge v (1) with hh9|hh9
           ·linarith only[bad,h0,h1,h11,h20,h25,h29,h30,h31,h33,h6,h9,hh8,hh9]
           ·linarith only[h11,h19,h2,h20,h9,hh3,hh5,hh8,hh9]
       ·linarith only[bad,h0,h1,h20,h25,h29,h30,h31,h33,h4,h6,hh1,hh5]
     ·linarith only[bad,h1,h11,h20,h25,h29,h30,h31,h33,h4,h6,h9,hh0,hh3]
   ·linarith only[bad,h0,h1,h20,h25,h29,h30,h31,h33,h4,h6,h9,hh1]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ u-z-k+r-w ∧ 0≤ -(u-z-k+r-w):=by clear * - ord;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-128:=by clear * - ge gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h27: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h28: 0≤ c:=by clear * - cn;omega
  have h29: 0≤ c+H-g:=by clear * - cg;omega
  have h30: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  have h32: 0≤ H-g ∨ 0≤ g-3*H ∨ 0≤ c-g:=by clear * - cd;omega
  have h33: 0≤ H-g ∨ 0≤ g-2*H:=by clear * - upper;omega
  have h35: 0≤ g-H:=by clear * - lower ge;omega
  have h36: 0≤ -v ∨ 0≤ v-1:=by clear * - vn;omega
  have h37: 0≤ -i ∨ 0≤ i-1:=by clear * - ii;omega
  have h38: 0≤ -e ∨ 0≤ e-1:=by clear * - en;omega
  have h39: 0≤ D+2*e+u-4*((e+u)/4):=by clear * - tw lo en;omega
  have h40: 0≤ D+2-2*e-u+4*((e+u)/4):=by clear * - tw lo en eu;omega
  have h41: 0≤ 4*((e+u)/4)-e-u ∨ 0≤ e+u-4*((e+u)/4)-1:=by clear * - tw;omega
  have h43: 0≤ 2*(u/2)-u ∨ 0≤ u-2*(u/2)-1:=by clear * - lo;omega
  have h44: 0≤ a-2 ∨ 0≤ -a ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - an;omega
  have h45: 0≤ r-k ∨ 0≤ k-r-1:=by clear * - er;omega
  have h46: 0≤ 3*r-2*g-1 ∨ 0≤ 2*g-3*r:=by clear * - er;omega
  have h47: 0≤ 3*k-2*g-1 ∨ 0≤ 2*g-3*k:=by clear * - er;omega
  have h48: 0≤ 3*r-2*g+2*i:=by clear * - wm wp an en ii;omega
  have h50: 0≤ g-4*H ∨ 0≤ 3*H-g:=by clear * - gt4;omega
  have h51: 0≤ 2*H-g ∨ 0≤ g-4*H ∨ 0≤ e+u-4*H-4 ∨ 0≤ 4*H-e-u ∨ 0≤ e+u-4*H-1 ∧ 0≤ 4*H-e-u+1:=by clear * - tw gt3 gt4;omega
  have h52: 0≤ D+2*e+u-4*H ∨ 0≤ 4*H-e-u-1:=by clear * - lo en;omega
  have h53: 0≤ 128-H ∨ 0≤ H-256:=by clear * - hdv;omega
  have h54: 0≤ 256-H ∨ 0≤ H-384:=by clear * - hdv;omega
  have h55: 0≤ 384-H ∨ 0≤ H-512:=by clear * - hdv;omega
  have h56: 0≤ 512-H ∨ 0≤ H-640:=by clear * - hdv;omega
  have h57: 0≤ H-g-1 ∨ 0≤ g-H-1 ∨ 0≤ 5*H+4-4*(e+u) ∨ 0≤ 4*(y+e+u)-6*H:=by clear * - rise hdv;omega
  have h59: 0≤ H-128:=by clear * - hb;omega
  by_contra! bad64
  have bad: 0≤ -1-(194*k+241*r-95*e-114*w-146*g+1115*i-627*b-666*v+146*D+12*c+48*y):=by clear * - bad64;omega
  rcases h57 with h57|h57|h57|h57
  ·linarith only[h35,h57]
  ·rcases h33 with h33|h33
   ·linarith only[h33,h57]
   ·rcases h32 with h32|h32|h32
    ·linarith only[h32,h33,h59]
    ·rcases h37 with h37|h37
     ·rcases h52 with h52|h52
      ·rcases h50 with h50|h50
       ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h29,h30,h40,h48,h50,h59,h6,h9]
       ·rcases lt_or_ge (3*((r-e)/2)-g) (-1) with hh6|hh6
        ·linarith only[h11,h37,h48,h6,hh6]
        ·rcases h38 with h38|h38
         ·rcases h44 with h44|h44|h44
          ·linarith only[bad,h0,h1,h12,h18,h19,h20,h22,h26,h27,h29,h30,h38,h44,h50,h52,h9]
          ·rcases h46 with h46|h46
           ·linarith only[bad,h0,h1,h12,h18,h19,h20,h26,h27,h29,h30,h38,h44,h46,h50,h52,h9]
           ·rcases lt_or_ge (3*((e+u)/4)-g) (0) with hh10|hh10
            ·linarith only[bad,h10,h12,h18,h20,h26,h27,h29,h3,h30,h37,h46,h5,h50,h52,h9,hh10]
            ·linarith only[bad,h0,h1,h12,h18,h20,h21,h27,h29,h30,h38,h39,h44,h48,h52,hh10]
          ·rcases h45 with h45|h45
           ·rcases h51 with h51|h51|h51|h51|h51
            ·linarith only[h32,h51,h59]
            ·linarith only[h50,h51,h59]
            ·linarith only[h12,h18,h20,h22,h37,h38,h44,h45,h50,h51]
            ·linarith only[bad,h0,h1,h12,h18,h19,h20,h26,h27,h29,h30,h32,h38,h44,h51,h52,h9]
            ·linarith only[h12,h18,h20,h22,h37,h38,h44,h45,h50,h51]
           ·linarith only[bad,h0,h1,h15,h20,h21,h22,h27,h29,h30,h32,h38,h40,h44,h45]
         ·rcases h44 with h44|h44|h44
          ·rcases h23 with h23|h23
           ·linarith only[bad,h0,h1,h15,h20,h22,h23,h27,h29,h30,h32,h38,h40,h44,h9]
           ·linarith only[h23,h44]
          ·rcases h41 with h41|h41
           ·rcases lt_or_ge (2*((r-e)/2)-2*H) (0) with hh10|hh10
            ·linarith only[h32,hh10,hh6]
            ·rcases h23 with h23|h23
             ·linarith only[bad,h0,h1,h11,h12,h18,h20,h23,h27,h29,h30,h38,h41,h44,h50,h52,h9,hh10]
             ·linarith only[h23,h44]
           ·rcases lt_or_ge (2*((r-e)/2)-2*H) (0) with hh10|hh10
            ·linarith only[h32,hh10,hh6]
            ·rcases h23 with h23|h23
             ·linarith only[bad,h0,h1,h11,h20,h23,h27,h29,h30,h38,h40,h41,h44,h50,h9,hh10]
             ·linarith only[h23,h44]
          ·rcases h47 with h47|h47
           ·rcases h51 with h51|h51|h51|h51|h51
            ·linarith only[h32,h51,h59]
            ·linarith only[h50,h51,h59]
            ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h22,h27,h29,h30,h40,h44,h50,h51,h6]
            ·rcases h36 with h36|h36
             ·linarith only[bad,h0,h1,h12,h15,h18,h20,h27,h29,h30,h32,h36,h38,h40,h44,h47,h51]
             ·rcases lt_or_ge (2*((r-e)/2)-2*H) (1) with hh12|hh12
              ·linarith only[h11,h20,h21,h32,h36,h37,h44,h6,hh12]
              ·linarith only[bad,h0,h1,h11,h12,h18,h19,h20,h27,h29,h30,h4,h40,h44,h50,h52,h9,hh12]
            ·rcases lt_or_ge (2*((r-e)/2)-2*H) (0) with hh11|hh11
             ·linarith only[h32,hh11,hh6]
             ·rcases h36 with h36|h36
              ·linarith only[bad,h0,h1,h11,h12,h15,h18,h20,h27,h29,h30,h36,h38,h40,h44,h50,h51,hh11]
              ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h27,h29,h30,h36,h40,h44,h50,h51,h6]
           ·linarith only[bad,h1,h15,h20,h27,h29,h3,h30,h32,h37,h40,h44,h47,h6,h9]
      ·rcases lt_or_ge (3*r-2*g) (2) with hh5|hh5
       ·linarith only[h10,h12,h18,h2,h20,h3,h32,h37,h5,h52,h9,hh5]
       ·rcases lt_or_ge (3*k-2*g) (-1) with hh6|hh6
        ·linarith only[bad,h1,h10,h20,h27,h29,h3,h30,h32,h37,h39,h40,h6,h9,hh6]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge (20*k-13*g) (122) with hh8|hh8
          ·linarith only[h32,h59,hh6,hh8]
          ·rcases h44 with h44|h44|h44
           ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h23,h27,h29,h30,h32,h40,h44,h52,h9]
           ·rcases h50 with h50|h50
            ·linarith only[bad,h0,h1,h10,h12,h15,h18,h19,h20,h23,h27,h29,h30,h40,h50,h52,h59,hh8]
            ·rcases lt_or_ge (3*r-2*g) (3) with hh25|hh25
             ·rcases lt_or_ge (2*((r-e)/2)-2*H) (1) with hh31|hh31
              ·rcases h38 with h38|h38
               ·linarith only[h11,h32,h38,hh31,hh5]
               ·linarith only[h10,h12,h18,h20,h32,h38,h52,hh25,hh6]
              ·linarith only[h11,h5,h50,hh25,hh31]
             ·linarith only[bad,h0,h1,h20,h23,h27,h29,h30,h32,h39,h40,h44,h6,hh25,hh6]
           ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h23,h27,h29,h30,h32,h40,h44,h52,h9]
         ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h23,h27,h29,h30,h32,h4,h40,h52,h9]
     ·rcases h38 with h38|h38
      ·linarith only[bad,h1,h10,h20,h21,h27,h29,h3,h30,h32,h37,h38,h39,h40,h9]
      ·rcases h51 with h51|h51|h51|h51|h51
       ·linarith only[h32,h51,h59]
       ·linarith only[bad,h1,h10,h15,h20,h21,h27,h29,h30,h37,h40,h48,h51,h59,h6,h9]
       ·rcases h50 with h50|h50
        ·linarith only[bad,h1,h10,h20,h21,h27,h29,h30,h37,h39,h40,h48,h50,h59,h6,h9]
        ·linarith only[bad,h1,h12,h18,h21,h22,h27,h29,h30,h37,h39,h4,h40,h50,h51,h6]
       ·linarith only[bad,h1,h10,h12,h15,h18,h20,h27,h29,h30,h32,h37,h38,h4,h40,h51,h9]
       ·rcases h50 with h50|h50
        ·linarith only[bad,h1,h10,h12,h15,h18,h19,h20,h27,h29,h30,h37,h4,h40,h50,h51,h59,h9]
        ·rcases h44 with h44|h44|h44
         ·linarith only[bad,h1,h12,h18,h20,h27,h29,h30,h32,h37,h38,h39,h4,h40,h44,h51,h9]
         ·linarith only[bad,h1,h12,h15,h18,h20,h21,h27,h29,h3,h30,h37,h40,h44,h50,h51,h6]
         ·linarith only[bad,h1,h12,h15,h18,h20,h27,h29,h30,h32,h37,h38,h4,h40,h44,h51,h9]
    ·linarith only[bad,h0,h1,h10,h20,h21,h26,h27,h30,h32,h33,h39,h40,h48,h59,h9]
  ·rcases h23 with h23|h23
   ·rcases h37 with h37|h37
    ·rcases lt_or_ge ((e+u)/4) (40) with hh3|hh3
     ·linarith only[bad,h0,h1,h10,h12,h15,h16,h18,h19,h20,h26,h27,h28,h30,h40,h9,hh3]
     ·rcases h44 with h44|h44|h44
      ·linarith only[bad,h0,h1,h12,h15,h16,h18,h19,h20,h23,h27,h28,h30,h35,h40,h44,h57,h9]
      ·rcases lt_or_ge (3*((e+u)/4)-g) (-7) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (45) with hh6|hh6
        ·linarith only[h10,h11,h12,h16,h18,h2,h20,h3,h35,h37,h57,h6,h9,hh6]
        ·rcases h38 with h38|h38
         ·rcases h53 with h53|h53
          ·rcases h32 with h32|h32|h32
           ·linarith only[bad,h0,h1,h11,h12,h18,h19,h20,h23,h27,h29,h30,h32,h39,h44,h53,hh3,hh6]
           ·linarith only[bad,h0,h1,h10,h12,h15,h18,h19,h20,h23,h27,h29,h30,h32,h40,h57,h59,h9]
           ·linarith only[bad,h0,h1,h10,h11,h12,h15,h18,h19,h20,h27,h30,h32,h35,h40,h57,h9,hh5,hh6]
          ·rcases lt_or_ge (20*k-13*g) (-1) with hh10|hh10
           ·linarith only[bad,h1,h10,h20,h27,h28,h3,h30,h35,h37,h38,h39,h40,h53,h9,hh10]
           ·rcases lt_or_ge k (167) with hh11|hh11
            ·linarith only[h35,h53,hh10,hh11]
            ·rcases h54 with h54|h54
             ·rcases h32 with h32|h32|h32
              ·linarith only[bad,h0,h1,h10,h12,h15,h18,h19,h20,h23,h27,h29,h30,h32,h40,h54,h57,hh11]
              ·linarith only[bad,h0,h1,h10,h12,h15,h18,h19,h20,h23,h27,h29,h30,h32,h40,h53,h57,hh10]
              ·linarith only[bad,h0,h1,h10,h12,h18,h19,h20,h23,h27,h30,h32,h35,h39,h40,h53,h57,h9]
             ·rcases lt_or_ge k (250) with hh13|hh13
              ·linarith only[h35,h54,hh10,hh13]
              ·rcases h55 with h55|h55
               ·linarith only[bad,h0,h1,h10,h12,h15,h18,h19,h20,h23,h27,h29,h30,h40,h55,h57,h9,hh13]
               ·linarith only[bad,h0,h1,h10,h12,h18,h19,h20,h23,h27,h28,h30,h35,h39,h40,h55,h57,h9]
         ·rcases h53 with h53|h53
          ·linarith only[bad,h0,h1,h10,h11,h12,h15,h18,h20,h23,h27,h29,h30,h38,h40,h53,h57,h9,hh6]
          ·rcases lt_or_ge (3*((e+u)/4)-g) (-15) with hh9|hh9
           ·rcases h54 with h54|h54
            ·linarith only[bad,h0,h1,h10,h12,h18,h20,h23,h27,h28,h29,h30,h38,h40,h54,h57,h9,hh9]
            ·rcases lt_or_ge (3*((e+u)/4)-g) (-23) with hh11|hh11
             ·rcases h55 with h55|h55
              ·linarith only[bad,h0,h1,h10,h12,h18,h20,h23,h27,h28,h29,h30,h38,h40,h55,h57,h9,hh11]
              ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h23,h27,h28,h30,h35,h38,h40,h55,h57,h9]
             ·linarith only[h26,h35,h54,h57,hh11]
           ·linarith only[h26,h35,h53,h57,hh9]
       ·linarith only[h16,h26,h35,h57,hh5]
      ·rcases h38 with h38|h38
       ·rcases lt_or_ge (3*r-2*g) (14) with hh7|hh7
        ·linarith only[h12,h16,h18,h2,h20,h3,h35,h37,h44,h5,h57,h9,hh7]
        ·rcases h53 with h53|h53
         ·rcases h32 with h32|h32|h32
          ·linarith only[bad,h0,h1,h12,h18,h20,h23,h27,h29,h30,h32,h38,h39,h44,h53,hh3,hh7]
          ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h23,h27,h29,h30,h32,h40,h44,h57,h59,h9]
          ·linarith only[bad,h0,h1,h12,h15,h16,h18,h23,h27,h30,h32,h35,h38,h40,h57,h9,hh7]
         ·rcases lt_or_ge (3*((r-e)/2)-g) (14) with hh9|hh9
          ·linarith only[h11,h12,h18,h2,h20,h3,h35,h37,h38,h44,h53,h57,h9,hh9]
          ·linarith only[bad,h0,h1,h11,h12,h18,h19,h20,h23,h27,h28,h30,h35,h39,h40,h44,h57,h9,hh9]
       ·rcases lt_or_ge (3*((e+u)/4)-g) (-7) with hh6|hh6
        ·rcases h53 with h53|h53
         ·linarith only[bad,h0,h1,h12,h18,h20,h23,h27,h28,h29,h30,h38,h40,h44,h53,h57,h9,hh6]
         ·linarith only[bad,h0,h1,h12,h18,h20,h23,h27,h28,h30,h35,h38,h39,h40,h44,h53,h57,h9]
        ·linarith only[h16,h26,h35,h57,hh6]
    ·rcases lt_or_ge k (83) with hh3|hh3
     ·linarith only[bad,h1,h10,h15,h16,h20,h27,h28,h3,h30,h4,h40,h6,h9,hh3]
     ·rcases h53 with h53|h53
      ·linarith only[bad,h1,h10,h12,h18,h19,h20,h23,h27,h29,h30,h37,h39,h40,h53,h57,h9,hh3]
      ·linarith only[bad,h1,h10,h12,h15,h18,h19,h20,h23,h27,h28,h30,h35,h37,h40,h53,h57,h9]
   ·rcases lt_or_ge ((e+u)/2) (80) with hh2|hh2
    ·linarith only[bad,h0,h1,h12,h16,h18,h19,h20,h23,h26,h27,h28,h30,h39,h40,h9,hh2]
    ·rcases lt_or_ge k (84) with hh3|hh3
     ·linarith only[bad,h1,h12,h16,h18,h20,h23,h27,h28,h3,h30,h35,h39,h40,h57,h9,hh2,hh3]
     ·rcases h36 with h36|h36
      ·rcases h53 with h53|h53
       ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h23,h27,h29,h30,h36,h40,h53,h57,h9,hh3]
       ·rcases lt_or_ge (3*((r-e)/2)-g) (14) with hh6|hh6
        ·linarith only[bad,h0,h1,h11,h12,h18,h20,h23,h27,h28,h3,h30,h35,h39,h40,h53,h57,h9,hh6]
        ·linarith only[bad,h0,h1,h11,h12,h18,h19,h20,h23,h27,h28,h30,h35,h36,h39,h40,h57,h9,hh6]
      ·rcases lt_or_ge (3*((e+u)/4)-g) (-7) with hh5|hh5
       ·rcases h53 with h53|h53
        ·linarith only[bad,h0,h1,h12,h18,h19,h20,h23,h27,h28,h29,h30,h36,h40,h53,h57,h9,hh5]
        ·rcases lt_or_ge (3*((e+u)/4)-g) (-15) with hh7|hh7
         ·rcases h54 with h54|h54
          ·linarith only[bad,h0,h1,h12,h18,h19,h20,h23,h27,h28,h29,h30,h36,h40,h54,h57,h9,hh7]
          ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h23,h27,h28,h30,h35,h4,h40,h54,h57,h9]
         ·linarith only[h26,h35,h53,h57,hh7]
       ·linarith only[h16,h26,h35,h57,hh5]
  ·rcases h33 with h33|h33
   ·rcases lt_or_ge (3*((e+u)/4)-g) (-1) with hh5|hh5
    ·linarith only[bad,h0,h1,h10,h12,h18,h19,h20,h26,h29,h33,h40,h5,h57,h9,hh5]
    ·rcases h38 with h38|h38
     ·rcases h44 with h44|h44|h44
      ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h22,h29,h33,h38,h44,h57,h9]
      ·rcases h46 with h46|h46
       ·linarith only[bad,h0,h1,h12,h18,h19,h20,h29,h33,h38,h39,h44,h46,h57,hh5]
       ·rcases h37 with h37|h37
        ·rcases lt_or_ge (3*((e+u)/4)-g) (0) with hh12|hh12
         ·linarith only[h10,h12,h18,h2,h20,h26,h3,h37,h46,h5,h9,hh12]
         ·linarith only[bad,h0,h1,h12,h18,h20,h21,h29,h33,h38,h39,h44,h48,h57,hh12]
        ·linarith only[bad,h1,h10,h12,h15,h18,h20,h21,h29,h3,h33,h37,h38,h57,h9]
      ·rcases h47 with h47|h47
       ·rcases lt_or_ge (3*((r-e)/2)-g) (1) with hh10|hh10
        ·linarith only[bad,h1,h11,h12,h15,h18,h20,h21,h29,h3,h33,h38,h44,h47,h57,hh10]
        ·linarith only[bad,h0,h1,h11,h12,h15,h18,h19,h20,h29,h33,h38,h44,h47,h57,hh10]
       ·rcases h37 with h37|h37
        ·linarith only[bad,h1,h12,h15,h18,h20,h29,h3,h33,h37,h38,h44,h47,h57,h9]
        ·linarith only[bad,h1,h12,h15,h18,h20,h21,h29,h3,h33,h37,h38,h44,h57,h9]
     ·rcases h37 with h37|h37
      ·rcases lt_or_ge (3*k-2*g) (-1) with hh8|hh8
       ·linarith only[bad,h1,h10,h12,h15,h18,h20,h29,h3,h33,h37,h57,h6,h9,hh8]
       ·rcases h44 with h44|h44|h44
        ·rcases lt_or_ge (3*r-2*g) (4) with hh10|hh10
         ·linarith only[h20,h22,h37,h38,h44,hh10]
         ·rcases h23 with h23|h23
          ·linarith only[bad,h0,h1,h12,h15,h18,h22,h23,h29,h33,h57,h6,h9,hh10]
          ·linarith only[h23,h44]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge (3*r-2*g) (3) with hh12|hh12
          ·rcases lt_or_ge (3*((r-e)/2)-g) (0) with hh13|hh13
           ·rcases lt_or_ge (3*((r-e)/2)-g) (-1) with hh15|hh15
            ·linarith only[h11,h37,h48,h6,hh15]
            ·rcases lt_or_ge (3*((e+u)/4)-g) (1) with hh21|hh21
             ·rcases h41 with h41|h41
              ·linarith only[h10,h11,h12,h18,h2,h20,h3,h37,h41,h6,h9,hh13,hh21]
              ·rcases lt_or_ge (r-k) (1) with hh23|hh23
               ·linarith only[bad,h0,h1,h11,h12,h18,h20,h23,h29,h33,h38,h40,h41,h44,h57,hh15,hh23]
               ·linarith only[h11,h6,hh13,hh23,hh8]
             ·linarith only[bad,h0,h1,h11,h12,h18,h20,h23,h29,h33,h38,h39,h44,h57,hh15,hh21]
           ·linarith only[h11,h38,hh12,hh13]
          ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h29,h33,h44,h57,h6,h9,hh12]
         ·linarith only[h23,h44]
        ·rcases h47 with h47|h47
         ·rcases lt_or_ge (3*r-2*g) (6) with hh11|hh11
          ·rcases h36 with h36|h36
           ·rcases lt_or_ge (3*((r-e)/2)-g) (0) with hh13|hh13
            ·linarith only[h11,h20,h22,h37,h44,h6,hh13]
            ·linarith only[bad,h0,h1,h11,h12,h15,h18,h20,h29,h33,h36,h38,h44,h47,h57,hh13]
           ·rcases h41 with h41|h41
            ·rcases h45 with h45|h45
             ·rcases lt_or_ge (3*((e+u)/4)-g) (1) with hh15|hh15
              ·linarith only[h12,h18,h2,h20,h36,h37,h38,h41,h44,h9,hh11,hh15]
              ·linarith only[h12,h18,h20,h21,h26,h36,h37,h44,h45,h6,hh15]
             ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h29,h33,h36,h44,h45,h57,h6]
            ·linarith only[bad,h0,h1,h12,h18,h20,h21,h29,h33,h36,h38,h40,h41,h44,h57,h9]
          ·linarith only[bad,h0,h1,h12,h15,h18,h20,h29,h33,h4,h44,h57,h6,h9,hh11]
         ·linarith only[bad,h1,h12,h15,h18,h20,h29,h3,h33,h37,h44,h47,h57,h6,h9]
      ·rcases lt_or_ge (r-k) (1) with hh10|hh10
       ·linarith only[bad,h1,h10,h12,h15,h18,h20,h21,h29,h3,h33,h37,h57,h6,hh10]
       ·linarith only[bad,h1,h10,h12,h15,h18,h20,h29,h3,h33,h37,h57,h6,h9,hh10]
   ·rcases h32 with h32|h32|h32
    ·linarith only[h32,h33,h59]
    ·rcases h52 with h52|h52
     ·rcases lt_or_ge ((r-e)/2) (128) with hh5|hh5
      ·linarith only[h10,h11,h20,h21,h3,h32,h4,h59,h6,hh5]
      ·rcases h37 with h37|h37
       ·rcases h46 with h46|h46
        ·rcases h50 with h50|h50
         ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h29,h30,h40,h46,h50,h59,h6,h9]
         ·rcases h38 with h38|h38
          ·rcases h47 with h47|h47
           ·rcases h44 with h44|h44|h44
            ·linarith only[bad,h0,h1,h12,h18,h19,h20,h22,h26,h27,h29,h30,h38,h44,h50,h52,h9]
            ·linarith only[bad,h0,h1,h12,h18,h19,h20,h26,h27,h29,h30,h38,h44,h46,h47,h50,h52]
            ·rcases h51 with h51|h51|h51|h51|h51
             ·linarith only[h32,h51,h59]
             ·linarith only[h50,h51,h59]
             ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h22,h27,h29,h30,h38,h40,h44,h50,h51]
             ·linarith only[bad,h0,h1,h12,h18,h19,h20,h26,h27,h29,h30,h32,h38,h44,h51,h52,h9]
             ·rcases h45 with h45|h45
              ·linarith only[h12,h18,h20,h22,h37,h38,h44,h45,h50,h51]
              ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h27,h29,h30,h32,h38,h40,h44,h45,h51]
           ·linarith only[bad,h1,h12,h18,h26,h27,h29,h3,h30,h37,h38,h46,h47,h50,h52,h9]
          ·rcases h53 with h53|h53
           ·rcases h47 with h47|h47
            ·rcases h23 with h23|h23
             ·rcases h44 with h44|h44|h44
              ·linarith only[bad,h0,h1,h15,h20,h22,h23,h27,h29,h30,h32,h38,h40,h44,h9]
              ·linarith only[bad,h0,h1,h11,h12,h18,h20,h23,h27,h29,h30,h38,h40,h44,h47,h50,h52,h53,hh5]
              ·linarith only[bad,h0,h1,h11,h15,h20,h23,h27,h29,h30,h38,h40,h44,h47,h50,h53,hh5]
             ·rcases h36 with h36|h36
              ·linarith only[bad,h0,h1,h11,h15,h20,h23,h27,h29,h30,h36,h38,h40,h47,h50,h53,hh5]
              ·rcases h41 with h41|h41
               ·rcases lt_or_ge r (258) with hh16|hh16
                ·linarith only[h20,h21,h23,h32,h36,h37,h59,hh16]
                ·linarith only[bad,h0,h1,h12,h18,h20,h23,h27,h29,h30,h4,h41,h50,h52,h53,h6,h9,hh16]
               ·rcases h51 with h51|h51|h51|h51|h51
                ·linarith only[h32,h51,h59]
                ·linarith only[h50,h51,h59]
                ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h27,h29,h30,h36,h40,h41,h50,h51,h6]
                ·linarith only[bad,h0,h1,h12,h18,h19,h20,h23,h27,h29,h30,h32,h38,h40,h41,h51,h9]
                ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h27,h29,h30,h36,h40,h41,h50,h51,h6]
            ·linarith only[bad,h0,h1,h11,h12,h15,h18,h27,h29,h30,h38,h40,h47,h50,h52,h53,h9,hh5]
           ·rcases h41 with h41|h41
            ·rcases lt_or_ge r (513) with hh12|hh12
             ·linarith only[h32,h46,h53,hh12]
             ·rcases h54 with h54|h54
              ·rcases h47 with h47|h47
               ·rcases h51 with h51|h51|h51|h51|h51
                ·linarith only[h32,h51,h53]
                ·linarith only[h50,h51,h53]
                ·linarith only[bad,h0,h1,h12,h15,h18,h21,h22,h27,h29,h30,h40,h50,h51,h6,h9]
                ·rcases h23 with h23|h23
                 ·linarith only[bad,h0,h1,h12,h15,h18,h23,h27,h29,h30,h32,h38,h40,h47,h51,h54,hh12]
                 ·rcases h36 with h36|h36
                  ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h27,h29,h30,h32,h36,h38,h41,h47,h51]
                  ·rcases lt_or_ge r (514) with hh18|hh18
                   ·linarith only[h20,h21,h23,h32,h36,h37,h53,hh18]
                   ·linarith only[bad,h0,h1,h12,h18,h20,h23,h27,h29,h30,h4,h41,h50,h52,h54,h6,h9,hh18]
                ·rcases h44 with h44|h44|h44
                 ·rcases h23 with h23|h23
                  ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h27,h29,h30,h32,h38,h40,h44,h51,h9]
                  ·linarith only[h23,h44]
                 ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h27,h29,h30,h40,h44,h50,h51,h54,h6,hh12]
                 ·rcases h36 with h36|h36
                  ·linarith only[bad,h0,h1,h12,h15,h18,h20,h27,h29,h30,h36,h40,h44,h50,h51,h54,h6,hh12]
                  ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h27,h29,h30,h36,h40,h44,h50,h51,h6]
               ·linarith only[bad,h0,h1,h12,h15,h18,h27,h29,h30,h40,h47,h50,h52,h54,h6,h9,hh12]
              ·rcases lt_or_ge r (769) with hh14|hh14
               ·linarith only[h32,h46,h54,hh14]
               ·rcases h55 with h55|h55
                ·rcases h47 with h47|h47
                 ·rcases h51 with h51|h51|h51|h51|h51
                  ·linarith only[h32,h51,h54]
                  ·linarith only[h50,h51,h54]
                  ·linarith only[bad,h0,h1,h12,h15,h18,h21,h22,h27,h29,h30,h40,h50,h51,h6,h9]
                  ·rcases h23 with h23|h23
                   ·linarith only[bad,h0,h1,h12,h15,h18,h23,h27,h29,h30,h32,h38,h40,h47,h51,h55,hh14]
                   ·rcases h36 with h36|h36
                    ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h27,h29,h30,h32,h36,h38,h41,h47,h51]
                    ·rcases lt_or_ge r (770) with hh20|hh20
                     ·linarith only[h20,h21,h23,h32,h36,h37,h54,hh20]
                     ·linarith only[bad,h0,h1,h12,h18,h20,h23,h27,h29,h30,h4,h41,h50,h52,h55,h6,h9,hh20]
                  ·rcases h44 with h44|h44|h44
                   ·rcases h23 with h23|h23
                    ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h27,h29,h30,h32,h38,h41,h44,h51,h9]
                    ·linarith only[h23,h44]
                   ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h27,h29,h30,h40,h44,h50,h51,h55,h6,hh14]
                   ·rcases h36 with h36|h36
                    ·linarith only[bad,h0,h1,h12,h15,h18,h20,h27,h29,h30,h36,h40,h44,h50,h51,h55,h6,hh14]
                    ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h27,h29,h30,h36,h40,h44,h50,h51,h6]
                 ·linarith only[bad,h0,h1,h12,h15,h18,h27,h29,h30,h40,h47,h50,h52,h55,h6,h9,hh14]
                ·rcases lt_or_ge r (1025) with hh16|hh16
                 ·linarith only[h32,h46,h55,hh16]
                 ·rcases h56 with h56|h56
                  ·rcases h47 with h47|h47
                   ·rcases h51 with h51|h51|h51|h51|h51
                    ·linarith only[h32,h51,h55]
                    ·linarith only[h50,h51,h55]
                    ·linarith only[bad,h0,h1,h12,h15,h18,h21,h22,h27,h29,h30,h40,h50,h51,h6,h9]
                    ·rcases h23 with h23|h23
                     ·linarith only[bad,h0,h1,h12,h15,h18,h23,h27,h29,h30,h32,h38,h41,h47,h51,h56,hh16]
                     ·rcases h36 with h36|h36
                      ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h27,h29,h30,h32,h36,h38,h41,h47,h51]
                      ·rcases lt_or_ge r (1026) with hh22|hh22
                       ·linarith only[h20,h21,h23,h32,h36,h37,h55,hh22]
                       ·linarith only[bad,h0,h1,h12,h18,h20,h23,h27,h29,h30,h4,h41,h50,h52,h56,h6,h9,hh22]
                    ·rcases h44 with h44|h44|h44
                     ·rcases h23 with h23|h23
                      ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h27,h29,h30,h32,h38,h41,h44,h51,h9]
                      ·linarith only[h23,h44]
                     ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h27,h29,h30,h40,h44,h50,h51,h56,h6,hh16]
                     ·rcases h36 with h36|h36
                      ·linarith only[bad,h0,h1,h12,h15,h18,h20,h27,h29,h30,h36,h40,h44,h50,h51,h56,h6,hh16]
                      ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h27,h29,h30,h36,h40,h44,h50,h51,h6]
                   ·linarith only[bad,h0,h1,h12,h15,h18,h27,h29,h30,h40,h47,h50,h52,h56,h6,h9,hh16]
                  ·rcases lt_or_ge (2*((r-e)/2)-2*H) (0) with hh19|hh19
                   ·linarith only[h11,h32,h46,h6,hh19]
                   ·rcases h47 with h47|h47
                    ·rcases h51 with h51|h51|h51|h51|h51
                     ·linarith only[h32,h51,h56]
                     ·linarith only[h50,h51,h56]
                     ·linarith only[bad,h0,h1,h12,h15,h18,h21,h22,h27,h29,h30,h40,h50,h51,h6,h9]
                     ·rcases h23 with h23|h23
                      ·linarith only[bad,h0,h1,h11,h12,h15,h18,h23,h27,h29,h30,h32,h38,h41,h47,h51,hh19]
                      ·rcases h36 with h36|h36
                       ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h27,h29,h30,h32,h36,h38,h41,h47,h51]
                       ·rcases lt_or_ge (2*((r-e)/2)-2*H) (1) with hh24|hh24
                        ·linarith only[h11,h20,h21,h23,h32,h36,h37,h6,hh24]
                        ·linarith only[bad,h0,h1,h11,h12,h18,h19,h20,h23,h27,h29,h30,h4,h41,h50,h52,h9,hh24]
                     ·rcases h44 with h44|h44|h44
                      ·rcases h23 with h23|h23
                       ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h27,h29,h30,h32,h38,h41,h44,h51,h9]
                       ·linarith only[h23,h44]
                      ·linarith only[bad,h0,h1,h11,h12,h15,h18,h20,h21,h27,h29,h30,h38,h40,h44,h50,h51,hh19]
                      ·rcases h36 with h36|h36
                       ·linarith only[bad,h0,h1,h11,h12,h15,h18,h20,h27,h29,h30,h36,h38,h41,h44,h50,h51,hh19]
                       ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h27,h29,h30,h36,h40,h44,h50,h51,h6]
                    ·linarith only[bad,h0,h1,h11,h12,h15,h18,h27,h29,h30,h38,h41,h47,h50,h52,h9,hh19]
            ·rcases lt_or_ge r (513) with hh12|hh12
             ·linarith only[h32,h46,h53,hh12]
             ·rcases h54 with h54|h54
              ·rcases h23 with h23|h23
               ·linarith only[bad,h0,h1,h22,h23,h27,h29,h30,h38,h40,h41,h50,h54,h9,hh12]
               ·rcases h36 with h36|h36
                ·linarith only[bad,h0,h1,h20,h23,h27,h29,h30,h36,h38,h40,h41,h50,h54,h9,hh12]
                ·rcases h51 with h51|h51|h51|h51|h51
                 ·linarith only[h32,h51,h53]
                 ·linarith only[h50,h51,h53]
                 ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h27,h29,h30,h36,h40,h41,h50,h51,h6]
                 ·linarith only[bad,h0,h1,h12,h18,h19,h20,h23,h27,h29,h30,h32,h38,h40,h41,h51,h9]
                 ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h27,h29,h30,h36,h40,h41,h50,h51,h6]
              ·rcases lt_or_ge r (769) with hh14|hh14
               ·linarith only[h32,h46,h54,hh14]
               ·rcases h55 with h55|h55
                ·rcases h23 with h23|h23
                 ·linarith only[bad,h0,h1,h22,h23,h27,h29,h30,h38,h40,h41,h50,h55,h9,hh14]
                 ·rcases h36 with h36|h36
                  ·linarith only[bad,h0,h1,h20,h23,h27,h29,h30,h36,h38,h40,h41,h50,h55,h9,hh14]
                  ·rcases h51 with h51|h51|h51|h51|h51
                   ·linarith only[h32,h51,h54]
                   ·linarith only[h50,h51,h54]
                   ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h27,h29,h30,h36,h40,h41,h50,h51,h6]
                   ·linarith only[bad,h0,h1,h12,h18,h19,h20,h23,h27,h29,h30,h32,h38,h40,h41,h51,h9]
                   ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h27,h29,h30,h36,h40,h41,h50,h51,h6]
                ·rcases lt_or_ge r (1025) with hh16|hh16
                 ·linarith only[h32,h46,h55,hh16]
                 ·rcases h56 with h56|h56
                  ·rcases h23 with h23|h23
                   ·linarith only[bad,h0,h1,h22,h23,h27,h29,h30,h38,h40,h41,h50,h56,h9,hh16]
                   ·rcases h36 with h36|h36
                    ·linarith only[bad,h0,h1,h20,h23,h27,h29,h30,h36,h38,h40,h41,h50,h56,h9,hh16]
                    ·rcases h51 with h51|h51|h51|h51|h51
                     ·linarith only[h32,h51,h55]
                     ·linarith only[h50,h51,h55]
                     ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h27,h29,h30,h36,h40,h41,h50,h51,h6]
                     ·linarith only[bad,h0,h1,h12,h18,h19,h20,h23,h27,h29,h30,h32,h38,h40,h41,h51,h9]
                     ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h27,h29,h30,h36,h40,h41,h50,h51,h6]
                  ·rcases lt_or_ge (2*((r-e)/2)-2*H) (0) with hh19|hh19
                   ·linarith only[h11,h32,h46,h6,hh19]
                   ·rcases h23 with h23|h23
                    ·linarith only[bad,h0,h1,h11,h22,h23,h27,h29,h30,h38,h40,h41,h50,h9,hh19]
                    ·rcases h36 with h36|h36
                     ·linarith only[bad,h0,h1,h11,h20,h23,h27,h29,h30,h36,h38,h40,h41,h50,h9,hh19]
                     ·rcases h51 with h51|h51|h51|h51|h51
                      ·linarith only[h32,h51,h56]
                      ·linarith only[h50,h51,h56]
                      ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h27,h29,h30,h36,h40,h41,h50,h51,h6]
                      ·linarith only[bad,h0,h1,h12,h18,h19,h20,h23,h27,h29,h30,h32,h38,h40,h41,h51,h9]
                      ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h27,h29,h30,h36,h40,h41,h50,h51,h6]
        ·rcases lt_or_ge (3*(u/2)-2*g) (-1) with hh8|hh8
         ·linarith only[h10,h12,h14,h18,h2,h20,h3,h37,h46,h9,hh8]
         ·rcases h43 with h43|h43
          ·rcases lt_or_ge (3*((e+u)/4)-g) (0) with hh10|hh10
           ·linarith only[h10,h12,h18,h2,h20,h26,h3,h37,h46,h5,h9,hh10]
           ·rcases h38 with h38|h38
            ·linarith only[bad,h0,h1,h10,h12,h13,h18,h20,h21,h27,h29,h30,h32,h38,h43,h48,h9,hh10]
            ·rcases lt_or_ge (3*((r-e)/2)-g) (-1) with hh14|hh14
             ·linarith only[h11,h37,h48,h6,hh14]
             ·linarith only[h11,h38,h46,hh14]
          ·rcases h45 with h45|h45
           ·linarith only[h12,h18,h21,h3,h37,h43,h45,h46,hh8]
           ·rcases h50 with h50|h50
            ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h29,h30,h40,h45,h48,h50,h59,h6]
            ·rcases h51 with h51|h51|h51|h51|h51
             ·linarith only[h32,h51,h59]
             ·linarith only[h50,h51,h59]
             ·linarith only[bad,h0,h1,h12,h15,h18,h21,h22,h27,h29,h30,h40,h46,h50,h51,h6]
             ·linarith only[bad,h0,h1,h10,h12,h18,h19,h20,h26,h27,h29,h30,h32,h45,h46,h51,h52]
             ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h21,h27,h29,h30,h32,h40,h45,h48,h51]
       ·rcases h50 with h50|h50
        ·linarith only[bad,h1,h10,h15,h20,h21,h27,h29,h30,h37,h40,h48,h50,h59,h6,h9]
        ·rcases h38 with h38|h38
         ·linarith only[bad,h1,h12,h18,h21,h26,h27,h29,h3,h30,h37,h38,h40,h50,h52,h9]
         ·rcases h53 with h53|h53
          ·linarith only[bad,h1,h11,h15,h21,h27,h29,h30,h37,h38,h4,h40,h50,h53,h9,hh5]
          ·rcases h51 with h51|h51|h51|h51|h51
           ·linarith only[h32,h51,h53]
           ·linarith only[h50,h51,h53]
           ·linarith only[bad,h1,h12,h15,h18,h21,h22,h27,h29,h30,h37,h4,h40,h50,h51,h6]
           ·linarith only[bad,h1,h10,h12,h15,h18,h20,h27,h29,h30,h32,h37,h38,h4,h40,h51,h9]
           ·rcases h44 with h44|h44|h44
            ·linarith only[bad,h1,h12,h15,h18,h20,h27,h29,h30,h32,h37,h38,h4,h40,h44,h51,h9]
            ·linarith only[bad,h1,h12,h15,h18,h20,h21,h27,h29,h3,h30,h37,h40,h44,h50,h51,h6]
            ·linarith only[bad,h1,h12,h15,h18,h20,h27,h29,h30,h32,h37,h38,h4,h40,h44,h51,h9]
     ·rcases lt_or_ge (r-k) (1) with hh5|hh5
      ·linarith only[bad,h0,h1,h10,h12,h15,h18,h19,h20,h27,h29,h30,h32,h4,h40,h52,hh5]
      ·rcases lt_or_ge ((e+u)/2) (255) with hh6|hh6
       ·linarith only[bad,h0,h1,h10,h12,h18,h19,h20,h26,h27,h29,h30,h32,h40,h5,h59,h9,hh6]
       ·rcases h38 with h38|h38
        ·rcases h37 with h37|h37
         ·rcases h53 with h53|h53
          ·rcases h50 with h50|h50
           ·linarith only[bad,h0,h1,h10,h12,h15,h18,h19,h20,h27,h29,h30,h38,h40,h50,h52,h9,hh6]
           ·linarith only[bad,h0,h1,h12,h15,h18,h27,h29,h3,h30,h38,h39,h50,h53,h9,hh5,hh6]
          ·rcases lt_or_ge (2*((r-e)/2)-2*H) (1) with hh10|hh10
           ·linarith only[h10,h11,h2,h20,h3,h32,h37,h38,h9,hh10,hh5]
           ·rcases h50 with h50|h50
            ·linarith only[bad,h0,h1,h10,h12,h15,h18,h19,h20,h27,h29,h30,h38,h40,h50,h52,h53,h9]
            ·linarith only[bad,h0,h1,h11,h15,h19,h27,h29,h30,h38,h40,h50,h9,hh10,hh5]
         ·linarith only[bad,h1,h10,h15,h20,h27,h29,h3,h30,h32,h37,h38,h40,h9,hh5]
        ·rcases lt_or_ge (3*((e+u)/4)-g) (0) with hh10|hh10
         ·rcases h41 with h41|h41
          ·rcases h23 with h23|h23
           ·linarith only[bad,h0,h1,h10,h12,h18,h20,h23,h27,h29,h30,h32,h38,h40,h41,h9,hh10]
           ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h27,h29,h30,h32,h38,h40,h9,hh10,hh5]
          ·linarith only[bad,h0,h1,h10,h12,h18,h20,h27,h29,h30,h32,h38,h40,h41,h52,h9,hh5]
         ·linarith only[h26,h32,h52,hh10]
    ·linarith only[bad,h0,h1,h10,h20,h21,h27,h30,h32,h33,h39,h40,h48,h59,h6,h9]
end ProximityPrize.SubmissionBinaryLower.T60
