import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem frzhfirst71 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:7≤j)
 (tw:(e+u)%4≤1) (hb:128≤H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (hdv:128∣H) (gt3:g≤2*H ∨ 3*H≤g) (cd:g≤H ∨ 3*H≤g ∨ g≤c) (cn:0≤c) (cg:g-H≤c)
 (yl:-((e+u)%2)≤y) (rise:g=H → H+2≤e+u → 3*H≤2*(y+e+u)) :
 0≤5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y:=by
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
  have h2: 0≤ b:=by clear * - bn;omega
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
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ D+k-r+w ∨ 0≤ D-k+r-w:=by clear * - zl;omega
  have h22: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ D:=by clear * - lo ord zd4;omega
  have h27: 0≤ e+(u-z)-4*((e+(u-z))/4) ∧ 0≤ 1-e-(u-z)+4*((e+(u-z))/4):=by clear * - tw zd4;omega
  have h28: 0≤ ((e+(u-z))/2)-2*((e+(u-z))/4) ∧ 0≤ -(((e+(u-z))/2)-2*((e+(u-z))/4)):=by clear * - tw zd4;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h30: 0≤ y+e+(u-z)-2*((e+(u-z))/2):=by clear * - yl zd4;omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases h19 with h19|h19
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h22 with h22|h22|h22
     ·linarith only[bad,h0,h11,h16,h17,h19,h21,h22,h27,h28,h29,h30,hh2]
     ·linarith only[bad,h0,h11,h16,h19,h21,h22,h27,h28,h29,h30,h8,hh2]
     ·rcases lt_or_ge ((e+(u-z))/2) (0) with hh4|hh4
      ·linarith only[bad,h0,h12,h16,h19,h21,h27,h28,h29,h30,h5,h7,h8,hh4]
      ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h22,h27,h28,h29,h30,h9,hh2,hh4]
   ·linarith only[bad,h0,h16,h19,h2,h21,h27,h28,h29,h30,h4,h6,h9]
  ·rcases h19 with h19|h19
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh3|hh3
     ·linarith only[bad,h0,h12,h15,h16,h19,h27,h28,h29,h30,h5,h7,h8,hh3]
     ·linarith only[bad,h0,h11,h12,h16,h19,h2,h21,h28,h29,h30,h8,h9,hh2,hh3]
   ·linarith only[bad,h0,h15,h16,h19,h2,h21,h27,h28,h29,h30,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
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
  have h36: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y):=by clear * - bad64;omega
  linarith only[bad,h0,h15,h16,h2,h20,h24,h27,h28,h29,h36,h4,h6,h9]
 ·have h0: 0≤ i:=by clear * - ii;omega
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
  have h38: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y):=by clear * - bad64;omega
  rcases lt_or_ge w (2) with hh1|hh1
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[h11,h6,h7,hh2]
   ·rcases lt_or_ge ((e+u)/2) (0) with hh3|hh3
    ·linarith only[h21,h29,h30,h5,hh3]
    ·rcases lt_or_ge e (1) with hh4|hh4
     ·linarith only[bad,h0,h19,h2,h20,h21,h25,h31,h38,h7,h9,hh3,hh4]
     ·rcases lt_or_ge w (1) with hh7|hh7
      ·rcases h23 with h23|h23
       ·linarith only[bad,h0,h11,h20,h21,h23,h25,h31,h38,hh2,hh3,hh4,hh7]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
        ·linarith only[h11,h23,h6,hh9]
        ·linarith only[bad,h0,h11,h19,h20,h25,h29,h30,h31,h38,h4,hh7,hh9]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
       ·rcases lt_or_ge i (1) with hh9|hh9
        ·linarith only[h11,h2,h20,h3,h6,h9,hh7,hh8,hh9]
        ·linarith only[bad,h11,h20,h21,h25,h31,h38,h4,hh1,hh2,hh3,hh4,hh9]
       ·linarith only[bad,h11,h2,h20,h25,h29,h30,h31,h38,h6,h9,hh7,hh8]
  ·linarith only[bad,h2,h20,h25,h29,h3,h30,h31,h38,h4,h6,h9,hh1]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h12: 0≤ u-z-k+r-w ∧ 0≤ -(u-z-k+r-w):=by clear * - ord;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-128:=by clear * - ge gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h26: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h27: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h28: 0≤ c:=by clear * - cn;omega
  have h29: 0≤ H-128:=by clear * - hb;omega
  have h30: 0≤ c+H-g:=by clear * - cg;omega
  have h31: 0≤ g-H:=by clear * - lower ge;omega
  have h32: 0≤ H-g ∨ 0≤ g-2*H:=by clear * - upper;omega
  have h39: 0≤ D+2-2*e-u+4*((e+u)/4):=by clear * - tw lo en eu;omega
  have h44: 0≤ 3*r-2*g+2*i:=by clear * - wm wp an en ii;omega
  have h49: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  have h50: 0≤ 3*k+7*r-4*e-5*w+12*i-12*v+3*D:=by
   clear * - wm wp wv er en eu ii iv vn bn so tw ord zz lo an
   have a0:w=2*r+1 → k=r-1 → 0≤D:=by
    intro hw hk
    have t:u=2*r:=by omega
    rw[t] at lo;omega
   have b0:w=2*r → k=r → 0≤D:=by
    intro hw hk
    have t:u=2*r:=by omega
    rw[t] at lo;omega
   have c0:w=2*r-1 → k=r → e=1 → False:=by
    intro hw hk he
    have t:e+u=2*(r-e)+2:=by omega
    rw[t] at tw
    clear * - tw er
    omega
   have d0:w=2*r → i=0 → e=0:=by
    intro hw hi
    by_contra h
    have g0:3*r=2*g:=by omega
    have t:r=2*(g-r):=by omega
    omega
   by_cases h0:w=2*r+1 <;>by_cases h1:w=2*r <;>by_cases h2:w=2*r-1 <;>by_cases ki:k=r-1 <;>by_cases kj:k=r <;> by_cases he:e=1 <;> omega
  have h51: 0≤ g-2*H ∨ 0≤ H+1-e-u ∨ 0≤ 2*(y+e+u)-3*H:=by clear * - rise upper lower ge lower ge;omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y):=by clear * - bad64;omega
  rcases h51 with h51|h51|h51
  ·linarith only[bad,h0,h10,h15,h19,h2,h20,h27,h29,h30,h39,h44,h49,h50,h51,h9]
  ·linarith only[bad,h0,h10,h12,h15,h16,h18,h2,h20,h26,h27,h28,h3,h31,h49,h5,h51,h9]
  ·rcases h32 with h32|h32
   ·linarith only[bad,h12,h18,h30,h32,h50,h51]
   ·linarith only[bad,h0,h10,h15,h19,h2,h20,h27,h29,h30,h32,h39,h44,h49,h50,h9]
theorem frzhmiddle71 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:7≤j)
 (tw:(e+u)%4≤1) (hb:128≤H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (hdv:128∣H) (gt3:g≤2*H ∨ 3*H≤g) (cd:g≤H ∨ 3*H≤g ∨ g≤c) (cn:0≤c) (cg:g-H≤c)
 (hh:4*E=H)
 (yl:-E-(e+u)%2≤ y) (ny0:u=0 → 0<n → n-E-(n+e)%2≤ y)
 (zy0:g=0 → (0≤e+u-z → -(e+u-z)≤y) ∧ (e+u-z<0 → e+u-z-2≤y))
 (roundG:e+u+y≤g ∨ g+2*E≤e+u+y) (round2:e+u+y≤g+2*E ∨ g+4*E≤e+u+y) :
 0≤24*k+36*r-15*e-13*w-23*g+57*i+20*b-72*v+21*D+1*c+3*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have zy:=zy0 g0
  have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ (u-z)-k+r-w ∧ 0≤ -((u-z)-k+r-w):=by clear * - ord;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ D+k-r+w ∨ 0≤ D-k+r-w:=by clear * - zl;omega
  have h25: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h30: 0≤ e+(u-z)+y ∨ 0≤ -(e+(u-z))-1 ∧ 0≤ y-e-(u-z)+2:=by clear * - zy;omega
  by_contra! bad64
  have bad: 0≤ -1-(24*k+36*r-15*e-13*w-23*g+57*i+20*b-72*v+21*D+1*c+3*y):=by clear * - bad64;omega
  rcases h30 with h30|h30
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases h21 with h21|h21
    ·rcases h19 with h19|h19
     ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h29,h30,h7,hh1]
     ·linarith only[bad,h0,h12,h16,h19,h2,h21,h29,h30,h4,h6]
    ·rcases h18 with h18|h18
     ·rcases h19 with h19|h19
      ·linarith only[bad,h11,h12,h16,h18,h19,h2,h21,h29,h30,h8,h9,hh1]
      ·linarith only[bad,h0,h12,h15,h16,h18,h19,h2,h21,h29,h30,h6,h9]
     ·rcases h19 with h19|h19
      ·linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h21,h29,h30,h9,hh1]
      ·linarith only[bad,h0,h12,h15,h16,h19,h2,h21,h29,h30,h4,h6,h9]
  ·rcases h25 with h25|h25
   ·linarith only[bad,h10,h12,h15,h16,h2,h25,h29,h30,h4,h5,h8,h9]
   ·linarith only[bad,h0,h12,h15,h16,h2,h25,h29,h30,h4,h5,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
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
  have h32: 0≤ g-H:=by clear * - lower ge;omega
  have h36: 0≤ H-4*E ∧ 0≤ -(H-4*E):=by clear * - hh;omega
  have h40: 0≤ y+E+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(24*k+36*r-15*e-13*w-23*g+57*i+20*b-72*v+21*D+1*c+3*y):=by clear * - bad64;omega
  linarith only[bad,h0,h15,h16,h2,h20,h24,h27,h28,h29,h32,h36,h4,h40,h6,h9]
 ·have ny:=ny0 un np
  have h2: 0≤ b:=by clear * - bn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h16: 0≤ g-128:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h24: 0≤ n-a-2*g+w+r ∨ 0≤ 2*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+D:=by clear * - lg;omega
  have h31: 0≤ c:=by clear * - cn;omega
  have h34: 0≤ g-H:=by clear * - lower ge;omega
  have h38: 0≤ H-4*E ∧ 0≤ -(H-4*E):=by clear * - hh;omega
  have h43: 0≤ n+e-2*((e+n)/2) ∧ 0≤ 1-n-e+2*((e+n)/2):=by clear * - ii;omega
  have h44: 0≤ y+E+e-2*((e+n)/2):=by clear * - ny;omega
  by_contra! bad64
  have bad: 0≤ -1-(24*k+36*r-15*e-13*w-23*g+57*i+20*b-72*v+21*D+1*c+3*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·linarith only[bad,h10,h16,h19,h2,h20,h24,h25,h31,h34,h38,h4,h43,h44,h6,h7,h9]
  ·rcases h23 with h23|h23
   ·linarith only[bad,h16,h2,h20,h23,h24,h25,h31,h34,h38,h4,h43,h44,h6,h7,h9]
   ·linarith only[bad,h16,h19,h2,h20,h23,h24,h25,h31,h34,h38,h4,h43,h44,h6,h9]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ u-z-k+r-w ∧ 0≤ -(u-z-k+r-w):=by clear * - ord;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-128:=by clear * - ge gd0;omega
  have h17: 0≤ g-128*(g/128) ∧ 0≤ -(g-128*(g/128)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h26: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h27: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h28: 0≤ c:=by clear * - cn;omega
  have h29: 0≤ H-128:=by clear * - hb;omega
  have h30: 0≤ c+H-g:=by clear * - cg;omega
  have h31: 0≤ g-H:=by clear * - lower ge;omega
  have h32: 0≤ H-g ∨ 0≤ g-2*H:=by clear * - upper;omega
  have h34: 0≤ H-g ∨ 0≤ g-3*H ∨ 0≤ c-g:=by clear * - cd;omega
  have h35: 0≤ -i ∨ 0≤ i-1:=by clear * - ii;omega
  have h37: 0≤ -e ∨ 0≤ e-1:=by clear * - en;omega
  have h38: 0≤ D+2*e+u-4*((e+u)/4):=by clear * - tw lo en;omega
  have h39: 0≤ D+2-2*e-u+4*((e+u)/4):=by clear * - tw lo en eu;omega
  have h44: 0≤ 3*r-2*g+2*i:=by clear * - wm wp an en ii;omega
  have h46: 0≤ H-128*(H/128) ∧ 0≤ -(H-128*(H/128)):=by clear * - hdv;omega
  have h49: 0≤ H-4*E ∧ 0≤ -(H-4*E):=by clear * - hh;omega
  have h51: 0≤ g-e-u-y ∨ 0≤ e+u+y-g-2*E:=by clear * - roundG;omega
  have h52: 0≤ g+2*E-e-u-y ∨ 0≤ e+u+y-g-4*E:=by clear * - round2;omega
  have h53: 0≤ y+E+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(24*k+36*r-15*e-13*w-23*g+57*i+20*b-72*v+21*D+1*c+3*y):=by clear * - bad64;omega
  rcases h51 with h51|h51
  ·rcases lt_or_ge r (89) with hh1|hh1
   ·linarith only[h10,h12,h16,h18,h2,h20,h26,h27,h3,h31,h4,h49,h5,h51,h53,h9,hh1]
   ·rcases lt_or_ge ((r-e)/2) (45) with hh2|hh2
    ·linarith only[bad,h10,h11,h12,h16,h18,h2,h20,h27,h28,h3,h31,h39,h4,h49,h51,h53,h9,hh1,hh2]
    ·rcases lt_or_ge g (129) with hh3|hh3
     ·linarith only[bad,h0,h11,h12,h15,h18,h19,h2,h26,h27,h28,h31,h39,h49,h51,h53,h9,hh2,hh3]
     ·rcases h35 with h35|h35
      ·rcases lt_or_ge (g/128) (2) with hh5|hh5
       ·linarith only[h17,hh3,hh5]
       ·linarith only[bad,h10,h12,h15,h17,h18,h2,h20,h26,h27,h28,h3,h31,h35,h39,h49,h51,h53,h9,hh5]
      ·rcases lt_or_ge w (169) with hh5|hh5
       ·linarith only[bad,h10,h11,h15,h19,h2,h20,h27,h28,h31,h35,h39,h4,h49,h53,h9,hh2,hh5]
       ·rcases lt_or_ge u (162) with hh6|hh6
        ·linarith only[bad,h10,h11,h12,h15,h18,h2,h20,h27,h28,h3,h31,h35,h39,h49,h53,h9,hh2,hh5,hh6]
        ·rcases lt_or_ge ((e+u)/4) (41) with hh8|hh8
         ·linarith only[h26,h5,hh6,hh8]
         ·rcases lt_or_ge g (132) with hh10|hh10
          ·linarith only[h27,h31,h49,h51,h53,hh10,hh8]
          ·rcases lt_or_ge k (85) with hh11|hh11
           ·linarith only[bad,h10,h15,h2,h20,h27,h28,h3,h31,h39,h4,h49,h53,h6,h9,hh10,hh11]
           ·rcases lt_or_ge r (92) with hh12|hh12
            ·linarith only[h10,h12,h18,h20,h26,h27,h31,h49,h5,h51,h53,hh10,hh11,hh12]
            ·rcases lt_or_ge g (133) with hh13|hh13
             ·linarith only[bad,h12,h15,h18,h2,h27,h28,h31,h35,h39,h4,h49,h51,h53,h9,hh11,hh12,hh13]
             ·rcases h32 with h32|h32
              ·rcases lt_or_ge E (34) with hh18|hh18
               ·linarith only[h32,h49,hh13,hh18]
               ·rcases lt_or_ge r (95) with hh19|hh19
                ·linarith only[h10,h12,h18,h2,h20,h26,h27,h3,h31,h4,h49,h5,h51,h53,h9,hh18,hh19]
                ·rcases lt_or_ge ((e+u)/2) (85) with hh20|hh20
                 ·linarith only[bad,h10,h12,h15,h18,h19,h2,h20,h27,h28,h31,h35,h39,h4,h49,h53,h9,hh19,hh20]
                 ·rcases lt_or_ge ((e+u)/4) (43) with hh21|hh21
                  ·linarith only[h27,hh20,hh21]
                  ·rcases lt_or_ge g (138) with hh22|hh22
                   ·linarith only[h27,h31,h49,h51,h53,hh21,hh22]
                   ·rcases lt_or_ge E (35) with hh23|hh23
                    ·linarith only[h32,h49,hh22,hh23]
                    ·rcases lt_or_ge k (90) with hh24|hh24
                     ·linarith only[bad,h10,h15,h2,h20,h27,h28,h3,h31,h39,h4,h49,h53,h6,h9,hh23,hh24]
                     ·rcases lt_or_ge ((e+u)/4) (44) with hh25|hh25
                      ·linarith only[bad,h10,h12,h18,h19,h2,h20,h26,h27,h28,h31,h35,h39,h4,h49,h53,h9,hh24,hh25]
                      ·rcases lt_or_ge E (36) with hh26|hh26
                       ·linarith only[h27,h32,h49,h51,h53,hh25,hh26]
                       ·rcases lt_or_ge (H/128) (2) with hh28|hh28
                        ·linarith only[h46,h49,hh26,hh28]
                        ·rcases lt_or_ge r (179) with hh29|hh29
                         ·linarith only[h10,h12,h18,h2,h20,h26,h27,h3,h31,h4,h46,h49,h5,h51,h53,h9,hh28,hh29]
                         ·rcases lt_or_ge u (323) with hh30|hh30
                          ·linarith only[bad,h10,h12,h15,h18,h2,h20,h27,h28,h31,h35,h39,h4,h49,h51,h53,h9,hh29,hh30]
                          ·rcases lt_or_ge ((e+u)/4) (81) with hh31|hh31
                           ·linarith only[h26,h5,hh30,hh31]
                           ·rcases lt_or_ge ((r-e)/2) (91) with hh32|hh32
                            ·linarith only[bad,h10,h11,h12,h18,h2,h20,h26,h27,h28,h3,h31,h39,h4,h49,h51,h53,h9,hh31,hh32]
                            ·linarith only[bad,h10,h11,h12,h15,h18,h2,h20,h26,h27,h28,h3,h31,h39,h4,h49,h51,h53,h9,hh32]
              ·linarith only[bad,h10,h12,h15,h18,h2,h20,h26,h27,h29,h3,h30,h32,h39,h4,h49,h51,h53,h9]
  ·rcases lt_or_ge ((e+u)/4) (43) with hh1|hh1
   ·linarith only[bad,h10,h12,h15,h16,h18,h2,h20,h21,h29,h3,h30,h39,h49,h5,h51,h9,hh1]
   ·rcases h52 with h52|h52
    ·rcases lt_or_ge ((r-e)/2) (43) with hh3|hh3
     ·linarith only[bad,h10,h11,h12,h15,h16,h18,h2,h20,h21,h26,h28,h29,h3,h49,h51,h6,hh1,hh3]
     ·rcases h34 with h34|h34|h34
      ·rcases h37 with h37|h37
       ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h21,h30,h34,h37,h38,h44,h49,h51,h9,hh1]
       ·rcases lt_or_ge E (33) with hh6|hh6
        ·linarith only[bad,h0,h11,h12,h15,h18,h2,h21,h30,h34,h37,h38,h49,h51,h9,hh1,hh3,hh6]
        ·rcases lt_or_ge ((r-e)/2) (44) with hh7|hh7
         ·linarith only[h10,h11,h20,h21,h3,h31,h4,h49,h6,hh6,hh7]
         ·rcases lt_or_ge E (34) with hh8|hh8
          ·linarith only[bad,h0,h10,h11,h12,h15,h18,h2,h20,h21,h30,h34,h37,h49,h51,h9,hh7,hh8]
          ·rcases lt_or_ge u (181) with hh9|hh9
           ·linarith only[bad,h10,h12,h15,h18,h2,h20,h28,h3,h31,h4,h49,h51,h6,h9,hh8,hh9]
           ·rcases lt_or_ge ((e+u)/4) (46) with hh10|hh10
            ·linarith only[h26,h37,hh10,hh9]
            ·rcases lt_or_ge g (137) with hh12|hh12
             ·linarith only[bad,h0,h12,h15,h18,h2,h21,h22,h26,h30,h34,h44,h49,h51,h6,hh10,hh12]
             ·rcases lt_or_ge y (22) with hh13|hh13
              ·linarith only[bad,h0,h12,h15,h18,h2,h21,h22,h30,h34,h44,h49,h51,h6,hh12,hh13]
              ·rcases lt_or_ge g (138) with hh14|hh14
               ·linarith only[h26,h31,h49,h52,hh10,hh13,hh14]
               ·rcases lt_or_ge E (35) with hh15|hh15
                ·linarith only[h34,h49,hh14,hh15]
                ·rcases lt_or_ge (g/128) (2) with hh16|hh16
                 ·linarith only[h17,h31,h49,hh15,hh16]
                 ·linarith only[bad,h0,h10,h12,h15,h17,h18,h2,h20,h21,h30,h34,h44,h49,h51,h6,h9,hh16]
      ·linarith only[bad,h10,h12,h15,h18,h2,h20,h27,h29,h3,h30,h34,h39,h4,h49,h5,h52,h53,h9]
      ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h21,h27,h29,h34,h39,h44,h49,h51,h53,h6,h9]
    ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h21,h27,h29,h30,h39,h44,h49,h52,h53,h6,h9]
end ProximityPrize.SubmissionBinaryLower.T60
