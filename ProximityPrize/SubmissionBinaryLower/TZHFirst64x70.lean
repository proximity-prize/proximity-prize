import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem frzhfirst64x70 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:6≤j)
 (tw:(e+u)%4≤1) (hb:64=H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (hdv:64∣H) (gt3:g≤2*H ∨ 3*H≤g) (gt4:g≤3*H ∨ 4*H≤g) (cd:g≤H ∨ 3*H≤g ∨ g≤c) (cn:0≤c) (cg:g-H≤c)
 (yl:-((e+u)%2)≤y) (rise:g=H → 5*H+8≤4*(e+u) → 6*H≤4*(y+e+u)) :
 0≤15*k+20*r-8*e-9*w-12*g+90*i-45*b-42*v+12*D+1*c+3*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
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
  have h27: 0≤ e+(u-z)-4*((e+(u-z))/4) ∧ 0≤ 1-e-(u-z)+4*((e+(u-z))/4):=by clear * - tw zd4;omega
  have h28: 0≤ ((e+(u-z))/2)-2*((e+(u-z))/4) ∧ 0≤ -(((e+(u-z))/2)-2*((e+(u-z))/4)):=by clear * - tw zd4;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h31: 0≤ y+e+(u-z)-2*((e+(u-z))/2):=by clear * - yl zd4;omega
  by_contra! bad64
  have bad: 0≤ -1-(15*k+20*r-8*e-9*w-12*g+90*i-45*b-42*v+12*D+1*c+3*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases h19 with h19|h19
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases lt_or_ge ((e+(u-z))/2) (0) with hh3|hh3
     ·linarith only[bad,h0,h1,h12,h16,h19,h21,h27,h28,h29,h31,h5,h7,h8,hh3]
     ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h29,h31,hh2,hh3]
   ·linarith only[bad,h0,h1,h16,h19,h21,h27,h28,h29,h31,h4,h6,h9]
  ·rcases h18 with h18|h18
   ·rcases lt_or_ge ((e+(u-z))/2) (0) with hh2|hh2
    ·linarith only[bad,h0,h1,h12,h16,h18,h21,h27,h28,h29,h31,h8,h9,hh2]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·linarith only[h11,h6,h7,hh3]
     ·linarith only[bad,h0,h1,h11,h12,h16,h18,h21,h29,h31,h8,h9,hh2,hh3]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh3|hh3
     ·linarith only[bad,h0,h1,h12,h15,h16,h18,h27,h28,h29,h31,h4,h5,h9,hh3]
     ·rcases h19 with h19|h19
      ·linarith only[bad,h0,h1,h11,h12,h16,h18,h19,h21,h28,h29,h31,h9,hh2,hh3]
      ·linarith only[bad,h0,h1,h12,h15,h16,h19,h21,h28,h29,h31,h4,h6,h9,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-64:=by clear * - ge gd0;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h24: 0≤ 2*r+i-w:=by clear * - wc;omega
  have h27: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h28: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h31: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(15*k+20*r-8*e-9*w-12*g+90*i-45*b-42*v+12*D+1*c+3*y):=by clear * - bad64;omega
  linarith only[bad,h0,h1,h15,h16,h20,h24,h27,h28,h29,h31,h4,h6,h9]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h3: 0≤ v:=by clear * - vn;omega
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
  have bad: 0≤ -1-(15*k+20*r-8*e-9*w-12*g+90*i-45*b-42*v+12*D+1*c+3*y):=by clear * - bad64;omega
  rcases lt_or_ge w (1) with hh0|hh0
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases lt_or_ge k (3) with hh2|hh2
    ·rcases h23 with h23|h23
     ·rcases lt_or_ge ((e+u)/2) (0) with hh5|hh5
      ·linarith only[h21,h29,h30,h5,hh5]
      ·linarith only[bad,h0,h1,h11,h20,h21,h23,h25,h31,h33,h9,hh0,hh1,hh5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[h11,h23,h6,hh5]
      ·linarith only[bad,h0,h1,h11,h19,h20,h25,h29,h30,h31,h33,hh0,hh2,hh5]
    ·linarith only[bad,h0,h1,h19,h20,h25,h29,h30,h31,h33,h6,hh0,hh2]
  ·linarith only[bad,h0,h1,h20,h25,h29,h3,h30,h31,h33,h6,h9,hh0]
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
  have h16: 0≤ g-64:=by clear * - ge gd0;omega
  have h17: 0≤ g-64*(g/64) ∧ 0≤ -(g-64*(g/64)):=by clear * - gd0;omega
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
  have h53: 0≤ H-g-1 ∨ 0≤ g-H-1 ∨ 0≤ 5*H+4-4*(e+u) ∨ 0≤ 4*(y+e+u)-6*H:=by clear * - rise hdv;omega
  have h55: 0≤ H-64:=by clear * - hb;omega
  have h56: 0≤ 64-H:=by clear * - hb;omega
  by_contra! bad64
  have bad: 0≤ -1-(15*k+20*r-8*e-9*w-12*g+90*i-45*b-42*v+12*D+1*c+3*y):=by clear * - bad64;omega
  rcases h53 with h53|h53|h53|h53
  ·linarith only[h35,h53]
  ·rcases h33 with h33|h33
   ·linarith only[h33,h53]
   ·rcases h32 with h32|h32|h32
    ·linarith only[h32,h33,h55]
    ·rcases h45 with h45|h45
     ·rcases h52 with h52|h52
      ·rcases h38 with h38|h38
       ·rcases h46 with h46|h46
        ·rcases h51 with h51|h51|h51|h51|h51
         ·linarith only[h32,h51,h55]
         ·linarith only[bad,h0,h1,h15,h19,h21,h27,h29,h30,h38,h40,h46,h51,h55,h9]
         ·rcases h50 with h50|h50
          ·linarith only[bad,h0,h1,h15,h19,h21,h27,h29,h30,h38,h40,h46,h50,h55,h9]
          ·linarith only[bad,h0,h1,h12,h15,h18,h19,h22,h27,h29,h30,h38,h40,h45,h50,h51]
         ·linarith only[bad,h0,h1,h12,h18,h19,h26,h27,h29,h30,h32,h38,h46,h51,h52,h9]
         ·rcases h50 with h50|h50
          ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h26,h27,h29,h3,h30,h5,h50,h51,h55,h9]
          ·linarith only[bad,h0,h1,h12,h15,h18,h19,h22,h27,h29,h30,h38,h40,h45,h50,h51]
        ·rcases lt_or_ge D (1) with hh8|hh8
         ·rcases lt_or_ge (((e+u)/4)-H) (0) with hh9|hh9
          ·linarith only[h26,h38,h52,hh8,hh9]
          ·rcases h50 with h50|h50
           ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h29,h30,h38,h40,h48,h50,h55,h9]
           ·linarith only[bad,h0,h1,h12,h18,h21,h27,h29,h3,h30,h38,h46,h50,h52,hh9]
         ·linarith only[bad,h0,h1,h10,h20,h21,h26,h27,h29,h30,h32,h38,h48,h9,hh8]
       ·rcases h37 with h37|h37
        ·rcases lt_or_ge (((r-e)/2)-H) (0) with hh7|hh7
         ·linarith only[h11,h32,h37,h48,h6,hh7]
         ·rcases h50 with h50|h50
          ·linarith only[bad,h0,h1,h10,h15,h20,h21,h26,h27,h29,h30,h40,h48,h50,h55,h9]
          ·rcases h36 with h36|h36
           ·rcases h44 with h44|h44|h44
            ·linarith only[bad,h0,h1,h15,h20,h22,h27,h29,h30,h32,h36,h40,h44,h6,h9]
            ·linarith only[bad,h0,h1,h11,h12,h18,h20,h27,h29,h30,h36,h38,h40,h44,h50,h52,h9,hh7]
            ·linarith only[bad,h0,h1,h11,h15,h20,h27,h29,h30,h36,h38,h40,h44,h50,h9,hh7]
           ·linarith only[bad,h0,h1,h12,h15,h18,h21,h27,h29,h30,h36,h40,h50,h52,h6,h9]
        ·linarith only[bad,h1,h10,h15,h20,h21,h27,h29,h3,h30,h32,h37,h40,h6,h9]
      ·rcases lt_or_ge (((e+u)/4)-H) (0) with hh5|hh5
       ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h27,h29,h3,h30,h32,h40,h5,h9,hh5]
       ·linarith only[h26,h52,hh5]
     ·rcases h38 with h38|h38
      ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h29,h30,h32,h38,h40,h45,h48]
      ·rcases h51 with h51|h51|h51|h51|h51
       ·linarith only[h32,h51,h55]
       ·linarith only[bad,h0,h1,h10,h20,h21,h27,h29,h30,h39,h40,h45,h48,h51,h55,h6]
       ·rcases h50 with h50|h50
        ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h29,h30,h40,h45,h48,h50,h55,h6]
        ·linarith only[bad,h0,h1,h12,h15,h18,h21,h22,h27,h29,h30,h40,h48,h50,h51,h6]
       ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h21,h27,h29,h30,h32,h38,h40,h45,h51]
       ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h21,h27,h29,h30,h32,h38,h40,h45,h51]
    ·linarith only[bad,h0,h1,h10,h20,h21,h27,h30,h32,h33,h39,h40,h48,h55,h6,h9]
  ·rcases h37 with h37|h37
   ·rcases lt_or_ge (((e+u)/4)-H) (-43) with hh2|hh2
    ·rcases lt_or_ge (r-2*H) (-83) with hh3|hh3
     ·linarith only[h10,h12,h18,h2,h20,h3,h35,h37,h5,h53,h56,h9,hh3]
     ·rcases lt_or_ge (k-2*H) (-86) with hh4|hh4
      ·linarith only[bad,h1,h10,h15,h20,h27,h28,h3,h30,h35,h37,h40,h56,h6,h9,hh4]
      ·rcases h23 with h23|h23
       ·rcases h41 with h41|h41
        ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h23,h27,h29,h30,h39,h41,hh2,hh4]
        ·rcases h33 with h33|h33
         ·rcases h44 with h44|h44|h44
          ·linarith only[bad,h0,h1,h12,h15,h16,h18,h20,h26,h27,h28,h3,h30,h35,h44,h5,h53,h9]
          ·linarith only[bad,h0,h1,h15,h20,h23,h27,h29,h30,h33,h40,h41,h44,h55,hh3,hh4]
          ·rcases lt_or_ge (((r-e)/2)-H) (-41) with hh9|hh9
           ·linarith only[h11,h12,h18,h20,h35,h44,h53,h56,h6,hh4,hh9]
           ·linarith only[bad,h0,h1,h11,h15,h19,h20,h27,h29,h30,h33,h40,h44,h55,h9,hh4,hh9]
         ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h27,h29,h3,h30,h33,h40,h5,h53,h55,h9]
       ·rcases lt_or_ge (((r-e)/2)-H) (-41) with hh7|hh7
        ·linarith only[h11,h12,h18,h20,h23,h35,h53,h56,h6,hh4,hh7]
        ·linarith only[bad,h0,h1,h11,h12,h15,h18,h19,h20,h23,h26,h27,h29,h30,h5,h53,h55,h9,hh7]
    ·linarith only[h26,h53,h55,hh2]
   ·linarith only[bad,h1,h10,h12,h15,h16,h18,h20,h26,h27,h28,h3,h30,h35,h37,h5,h53,h9]
  ·rcases lt_or_ge (r-2*H) (-85) with hh1|hh1
   ·linarith only[h10,h20,h21,h3,h35,h4,h56,hh1]
   ·rcases lt_or_ge (((e+u)/4)-H) (-43) with hh2|hh2
    ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h26,h28,h3,h35,h5,h53,h56,h9,hh2]
    ·rcases h41 with h41|h41
     ·rcases lt_or_ge (k-2*H) (-85) with hh4|hh4
      ·rcases h37 with h37|h37
       ·linarith only[h10,h12,h18,h2,h20,h26,h3,h35,h37,h56,h6,h9,hh2,hh4]
       ·rcases h32 with h32|h32|h32
        ·linarith only[bad,h1,h12,h15,h18,h29,h3,h32,h37,h53,h55,h6,h9,hh1,hh4]
        ·linarith only[bad,h1,h10,h15,h20,h27,h29,h3,h30,h32,h4,h40,h6,h9,hh4]
        ·linarith only[bad,h1,h12,h15,h18,h22,h32,h37,h48,h53,h56,h6,h9,hh1,hh4]
      ·rcases h38 with h38|h38
       ·rcases h32 with h32|h32|h32
        ·rcases h44 with h44|h44|h44
         ·linarith only[bad,h0,h1,h12,h18,h19,h20,h22,h29,h32,h38,h39,h41,h44,h53,h56,h9]
         ·linarith only[bad,h0,h1,h12,h18,h19,h20,h29,h32,h38,h39,h41,h44,h53,h55,hh1,hh4]
         ·rcases lt_or_ge (((r-e)/2)-H) (-42) with hh8|hh8
          ·linarith only[h11,h38,hh1,hh8]
          ·linarith only[bad,h0,h1,h11,h12,h18,h19,h20,h29,h32,h38,h39,h41,h44,h53,h55,h9,hh8]
        ·linarith only[bad,h0,h1,h10,h20,h21,h27,h29,h30,h32,h38,h39,h41,h48,h9]
        ·linarith only[bad,h0,h1,h10,h12,h18,h20,h21,h27,h30,h32,h38,h39,h41,h48,h53,h55,h9]
       ·rcases lt_or_ge (((e+u)/4)-H) (-42) with hh6|hh6
        ·rcases h23 with h23|h23
         ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h23,h29,h38,h41,h53,h56,hh4,hh6]
         ·linarith only[bad,h0,h1,h12,h18,h20,h23,h28,h35,h38,h40,h41,h53,h56,h9,hh4,hh6]
        ·rcases h33 with h33|h33
         ·rcases h44 with h44|h44|h44
          ·rcases h23 with h23|h23
           ·linarith only[bad,h0,h1,h12,h18,h20,h22,h23,h29,h33,h39,h44,h53,h55,h6,hh6]
           ·linarith only[h23,h44]
          ·rcases h23 with h23|h23
           ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h26,h29,h33,h44,h53,h55,h6,hh1,hh6]
           ·linarith only[h23,h44]
          ·rcases h36 with h36|h36
           ·rcases lt_or_ge (k-2*H) (-83) with hh10|hh10
            ·linarith only[bad,h1,h12,h15,h18,h20,h22,h26,h29,h33,h36,h44,h53,h55,h6,hh10,hh6]
            ·linarith only[bad,h0,h1,h12,h15,h18,h20,h22,h29,h33,h36,h44,h53,h55,h6,hh10]
           ·linarith only[bad,h0,h1,h12,h15,h18,h20,h21,h26,h29,h33,h36,h44,h53,h55,h6,hh6]
         ·rcases h32 with h32|h32|h32
          ·linarith only[h32,h33,h55]
          ·rcases lt_or_ge (((r-e)/2)-H) (0) with hh9|hh9
           ·linarith only[h10,h11,h20,h21,h3,h32,h4,h6,hh9]
           ·rcases h50 with h50|h50
            ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h29,h30,h40,h48,h50,h55,h6,h9]
            ·rcases h23 with h23|h23
             ·rcases h44 with h44|h44|h44
              ·linarith only[bad,h0,h1,h15,h20,h22,h23,h27,h29,h30,h32,h40,h44,h6,h9]
              ·linarith only[bad,h0,h1,h11,h15,h20,h23,h27,h29,h30,h38,h41,h44,h50,h9,hh9]
              ·linarith only[bad,h0,h1,h11,h15,h20,h23,h27,h29,h30,h38,h41,h44,h50,h9,hh9]
             ·rcases h36 with h36|h36
              ·linarith only[bad,h0,h1,h11,h15,h20,h23,h27,h29,h30,h36,h38,h41,h50,h9,hh9]
              ·linarith only[bad,h0,h1,h15,h20,h21,h23,h27,h29,h30,h32,h36,h40,h6,h9]
          ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h30,h32,h33,h40,h48,h55,h6,h9]
     ·rcases h33 with h33|h33
      ·rcases h44 with h44|h44|h44
       ·rcases lt_or_ge (((e+u)/4)-H) (-42) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h15,h18,h20,h26,h28,h3,h35,h44,h5,h53,h56,h9,hh6]
        ·linarith only[bad,h0,h1,h12,h18,h20,h21,h22,h29,h33,h40,h41,h44,h53,h55,h6,hh6]
       ·rcases h38 with h38|h38
        ·rcases lt_or_ge (((r-e)/2)-H) (-42) with hh7|hh7
         ·linarith only[h11,h38,hh1,hh7]
         ·linarith only[bad,h0,h1,h11,h12,h15,h18,h19,h20,h29,h33,h38,h41,h44,h53,h55,hh2,hh7]
        ·rcases lt_or_ge ((u/2)-80*(g/64)) (-38) with hh7|hh7
         ·linarith only[h14,h17,h33,h41,h55,h6,hh2,hh7]
         ·rcases h43 with h43|h43
          ·rcases lt_or_ge (((e+u)/4)-H) (-42) with hh9|hh9
           ·rcases h37 with h37|h37
            ·rcases lt_or_ge (((r-e)/2)-H) (-42) with hh11|hh11
             ·linarith only[h10,h11,h12,h18,h2,h20,h26,h3,h35,h37,h56,h6,h9,hh11,hh9]
             ·linarith only[bad,h0,h1,h11,h12,h13,h17,h18,h19,h20,h29,h33,h38,h44,h53,h55,hh11,hh7]
            ·linarith only[bad,h1,h10,h12,h13,h18,h20,h29,h33,h37,h38,h4,h40,h43,h53,h9,hh1,hh9]
           ·linarith only[bad,h0,h1,h12,h18,h20,h21,h29,h33,h40,h41,h44,h53,h55,h6,hh1,hh9]
          ·rcases h23 with h23|h23
           ·rcases lt_or_ge (((e+u)/4)-40*(g/64)) (-18) with hh10|hh10
            ·linarith only[h26,h38,h43,hh10,hh7]
            ·linarith only[bad,h0,h1,h12,h17,h18,h20,h23,h29,h33,h40,h41,h44,h53,h55,h6,hh1,hh10]
           ·linarith only[h23,h44]
       ·rcases lt_or_ge (((e+u)/4)-H) (-42) with hh6|hh6
        ·rcases h47 with h47|h47
         ·rcases lt_or_ge (r-2*H) (-84) with hh9|hh9
          ·linarith only[h12,h18,h20,h26,h35,h44,h47,h5,h56,hh6,hh9]
          ·linarith only[bad,h0,h1,h12,h18,h19,h20,h29,h33,h40,h41,h44,h53,h55,h9,hh6,hh9]
         ·rcases h37 with h37|h37
          ·linarith only[bad,h1,h12,h18,h20,h29,h3,h33,h37,h40,h41,h44,h47,h53,h55,h9,hh2]
          ·linarith only[bad,h1,h12,h15,h18,h19,h20,h29,h33,h37,h4,h40,h44,h53,h9,hh1,hh6]
        ·linarith only[bad,h0,h1,h12,h18,h20,h21,h22,h29,h33,h40,h41,h44,h53,h55,h6,hh6]
      ·rcases h32 with h32|h32|h32
       ·linarith only[h32,h33,h55]
       ·rcases h52 with h52|h52
        ·rcases h38 with h38|h38
         ·rcases lt_or_ge (((e+u)/4)-H) (0) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h12,h18,h20,h26,h27,h29,h3,h30,h32,h38,h52,h9,hh8]
          ·rcases h50 with h50|h50
           ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h29,h30,h38,h40,h48,h50,h55,h9]
           ·rcases h45 with h45|h45
            ·linarith only[bad,h0,h1,h12,h18,h19,h22,h27,h29,h30,h38,h41,h45,h50,h52,hh8]
            ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h21,h27,h29,h30,h38,h40,h45,h48,h52]
         ·rcases lt_or_ge (((r-e)/2)-H) (0) with hh9|hh9
          ·linarith only[bad,h1,h10,h11,h20,h21,h27,h29,h3,h30,h32,h40,h41,h6,h9,hh9]
          ·rcases h50 with h50|h50
           ·linarith only[bad,h0,h1,h10,h20,h21,h27,h29,h30,h38,h40,h41,h48,h50,h55,h9]
           ·linarith only[bad,h0,h1,h10,h11,h20,h21,h27,h29,h30,h38,h40,h41,h50,h9,hh9]
        ·rcases lt_or_ge (((e+u)/4)-H) (0) with hh7|hh7
         ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h26,h27,h29,h3,h30,h32,h5,h9,hh7]
         ·linarith only[h41,h52,hh7]
       ·linarith only[bad,h0,h1,h10,h15,h20,h21,h27,h30,h32,h33,h40,h41,h48,h55,h9]
end ProximityPrize.SubmissionBinaryLower.T60
