import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem fruhstd70 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:4≤j)
 (hl : -2≤y) (tw : -((e+u)%4)≤y) (near:u=0 → 4*((e+n)/4)≤e+y) :
 0≤54*k+36*r-17*e-4*w-50*g+108*i+8*b-109*v+19*D+35*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ (u-z)-k+r-w ∧ 0≤ -((u-z)-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+(u-z)-2*((u-z)/2):=by clear * - lo zd4;omega
  have h14: 0≤ (u-z)-2*((u-z)/2) ∧ 0≤ 1-(u-z)+2*((u-z)/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ D+k-r+w ∨ 0≤ D-k+r-w:=by clear * - zl;omega
  have h23: 0≤ -v ∨ 0≤ k-1+2*w ∧ 0≤ 1-2*w-k ∨ 0≤ 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h24: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h25: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h27: 0≤ 2+y:=by clear * - hl;omega
  have h28: 0≤ e+(u-z)-4*((e+(u-z))/4) ∧ 0≤ 3-e-(u-z)+4*((e+(u-z))/4):=by clear * - ii;omega
  have h29: 0≤ y+e+(u-z)-4*((e+(u-z))/4):=by clear * - tw zd4;omega
  have h30: 0≤ k-r+w+e-1 ∨ 0≤ -1-k+r-w-e ∨ 0≤ y+0:=by clear * - tw zd4 ord;omega
  have h31: 0≤ k-r+w+e-2 ∨ 0≤ -1-k+r-w-e ∨ 0≤ y+1:=by clear * - tw zd4 ord;omega
  by_contra! bad64
  have bad: 0≤ -1-(54*k+36*r-17*e-4*w-50*g+108*i+8*b-109*v+19*D+35*y):=by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·linarith only[h11,h6,h7,hh0]
  ·rcases h18 with h18|h18
   ·rcases lt_or_ge k (2) with hh2|hh2
    ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh3|hh3
     ·rcases lt_or_ge k (1) with hh4|hh4
      ·rcases h25 with h25|h25
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·linarith only[h10,h11,h12,h16,h25,h28,h3,h4,h8,hh3,hh6]
        ·rcases lt_or_ge ((u-z)/2) (-1) with hh7|hh7
         ·linarith only[bad,h0,h10,h11,h12,h14,h15,h16,h2,h25,h27,h9,hh4,hh6,hh7]
         ·linarith only[bad,h0,h10,h11,h12,h13,h16,h2,h25,h27,h5,h9,hh4,hh6,hh7]
       ·linarith only[bad,h12,h15,h16,h2,h25,h27,h28,h3,h5,h9,hh3,hh4]
      ·rcases lt_or_ge v (1) with hh5|hh5
       ·linarith only[bad,h0,h12,h15,h16,h18,h2,h27,h28,h5,hh3,hh4,hh5]
       ·linarith only[h18,h2,h4,h9,hh2,hh5]
     ·rcases h24 with h24|h24|h24|h24
      ·rcases h19 with h19|h19
       ·rcases h21 with h21|h21
        ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h24,h29,hh0,hh3]
        ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h24,h29,h9,hh0,hh3]
       ·linarith only[h19,h24]
      ·linarith only[bad,h0,h12,h15,h16,h2,h24,h27,h29,h6,h9,hh2,hh3]
      ·rcases lt_or_ge ((u-z)/2) (0) with hh5|hh5
       ·linarith only[bad,h0,h11,h12,h14,h15,h16,h18,h2,h29,h6,h9,hh0,hh3,hh5]
       ·rcases h19 with h19|h19
        ·linarith only[bad,h0,h11,h12,h13,h16,h17,h19,h2,h24,h29,hh0,hh3,hh5]
        ·linarith only[h12,h14,h19,h24,hh2,hh5]
      ·linarith only[bad,h12,h15,h16,h17,h2,h24,h27,h29,h4,h6,h9,hh3]
    ·rcases h19 with h19|h19
     ·linarith only[bad,h0,h11,h15,h16,h17,h19,h2,h27,h7,hh0,hh2]
     ·rcases h31 with h31|h31|h31
      ·linarith only[bad,h0,h15,h16,h19,h2,h27,h31,h4,h6]
      ·linarith only[bad,h0,h15,h16,h18,h2,h27,h31,h5,h9,hh2]
      ·linarith only[bad,h0,h15,h16,h18,h19,h2,h31,h4,h6,h9]
   ·rcases h21 with h21|h21
    ·rcases lt_or_ge k (2) with hh3|hh3
     ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[h11,h12,h18,h28,hh4,hh5]
       ·linarith only[bad,h0,h11,h16,h18,h2,h21,h27,h5,h9,hh3,hh5]
      ·rcases h19 with h19|h19
       ·rcases h24 with h24|h24|h24|h24
        ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h24,h29,hh0,hh4]
        ·linarith only[bad,h0,h16,h19,h2,h21,h24,h27,h6,h9,hh3]
        ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h24,h29,hh0,hh4]
        ·linarith only[bad,h15,h16,h17,h19,h2,h21,h24,h27,h6,h9]
       ·linarith only[bad,h0,h12,h16,h19,h2,h21,h29,h6,h9,hh3,hh4]
     ·rcases h19 with h19|h19
      ·linarith only[bad,h0,h11,h15,h16,h17,h19,h2,h27,h7,hh0,hh3]
      ·rcases h31 with h31|h31|h31
       ·linarith only[bad,h0,h16,h19,h2,h21,h27,h31,h4,h6]
       ·linarith only[bad,h0,h16,h19,h2,h21,h27,h31,h4,h5,hh3]
       ·linarith only[bad,h0,h16,h19,h2,h21,h31,h4,h6,h9]
    ·rcases lt_or_ge ((u-z)/2) (0) with hh3|hh3
     ·rcases h19 with h19|h19
      ·rcases h30 with h30|h30|h30
       ·linarith only[h12,h14,h30,h6,hh3]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·linarith only[h11,h18,h30,hh6]
        ·rcases lt_or_ge k (1) with hh7|hh7
         ·rcases lt_or_ge ((u-z)/2) (-1) with hh8|hh8
          ·linarith only[bad,h0,h11,h12,h14,h15,h16,h18,h2,h27,h9,hh6,hh7,hh8]
          ·linarith only[bad,h0,h11,h12,h13,h16,h18,h2,h27,h5,h9,hh6,hh7,hh8]
         ·linarith only[bad,h0,h11,h15,h16,h19,h2,h21,h27,h5,hh6,hh7]
       ·linarith only[bad,h0,h11,h16,h18,h19,h2,h21,h30,h9,hh0]
      ·rcases h30 with h30|h30|h30
       ·linarith only[h12,h14,h30,h6,hh3]
       ·rcases lt_or_ge v (1) with hh7|hh7
        ·rcases lt_or_ge k (1) with hh8|hh8
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·linarith only[h11,h18,h30,hh9]
          ·rcases lt_or_ge ((u-z)/2) (-1) with hh10|hh10
           ·linarith only[bad,h0,h11,h12,h14,h15,h16,h18,h2,h27,h9,hh10,hh8,hh9]
           ·linarith only[bad,h0,h11,h12,h13,h16,h18,h19,h2,h27,h9,hh10,hh8,hh9]
         ·linarith only[bad,h0,h15,h16,h18,h19,h2,h27,h30,hh7,hh8]
        ·rcases h23 with h23|h23|h23
         ·linarith only[h23,hh7]
         ·rcases lt_or_ge w (0) with hh9|hh9
          ·linarith only[bad,h0,h16,h2,h21,h23,h27,h30,h4,hh9]
          ·linarith only[h2,h23,h4,h9,hh7,hh9]
         ·linarith only[bad,h0,h16,h2,h21,h23,h27,h30,h4,h5,h9]
       ·linarith only[bad,h0,h15,h16,h18,h19,h2,h30,h4,h6,h9]
     ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh4|hh4
      ·linarith only[h14,h28,h5,hh3,hh4]
      ·rcases h19 with h19|h19
       ·rcases h24 with h24|h24|h24|h24
        ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h24,h29,h9,hh0,hh4]
        ·linarith only[bad,h0,h12,h16,h19,h2,h21,h24,h27,h29,h6,h9,hh4]
        ·linarith only[bad,h0,h11,h12,h16,h19,h2,h21,h24,h29,h9,hh0,hh4]
        ·linarith only[bad,h11,h12,h16,h17,h2,h21,h24,h27,h29,h6,h9,hh0,hh4]
       ·linarith only[bad,h0,h12,h16,h19,h2,h21,h29,h4,h6,h9,hh4]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-16:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h27: 0≤ 2+y:=by clear * - hl;omega
  by_contra! bad64
  have bad: 0≤ -1-(54*k+36*r-17*e-4*w-50*g+108*i+8*b-109*v+19*D+35*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·linarith only[bad,h0,h15,h16,h19,h2,h20,h21,h27,h6,h9]
  ·linarith only[bad,h0,h15,h16,h19,h2,h21,h27,h6,h8,h9]
 ·have ny:=near un
  have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0≤ g-16:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h24: 0≤ n-a-2*g+w+r ∨ 0≤ 2*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+D:=by clear * - lg;omega
  have h26: 0≤ D:=by clear * - lo un;omega
  have h29: 0≤ 2+y:=by clear * - hl;omega
  have h32: 0≤ e+n-4*((e+n)/4) ∧ 0≤ 3-e-n+4*((e+n)/4):=by clear * - ii;omega
  have h33: 0≤ e+y-4*((e+n)/4):=by clear * - ny;omega
  have h34: 0≤ g-1-n-e ∨ 0≤ y+e-g+0:=by clear * - ny gd0;omega
  have h35: 0≤ g-5-n-e ∨ 0≤ y+e-g+4:=by clear * - ny gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(54*k+36*r-17*e-4*w-50*g+108*i+8*b-109*v+19*D+35*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·linarith only[bad,h0,h10,h16,h2,h20,h24,h26,h29,h3,h32,h33,h6,h9]
  ·rcases lt_or_ge w (3) with hh3|hh3
   ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
    ·linarith only[h11,h6,h7,hh4]
    ·rcases h34 with h34|h34
     ·rcases lt_or_ge k (1) with hh6|hh6
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·linarith only[h11,h24,h3,h34,h4,h5,hh7]
       ·rcases h35 with h35|h35
        ·linarith only[bad,h16,h19,h2,h20,h24,h25,h32,h33,h35,h5,hh3,hh6]
        ·linarith only[bad,h11,h16,h2,h20,h25,h3,h35,h9,hh3,hh6,hh7]
      ·rcases lt_or_ge r (3) with hh7|hh7
       ·linarith only[bad,h0,h16,h19,h2,h20,h24,h25,h32,h33,h34,hh6,hh7]
       ·rcases h35 with h35|h35
        ·linarith only[bad,h0,h16,h19,h2,h20,h24,h25,h32,h33,h35,h4,hh3]
        ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
         ·linarith only[bad,h11,h16,h2,h20,h24,h25,h32,h33,h34,h4,hh6,hh7,hh9]
         ·linarith only[bad,h0,h11,h16,h2,h20,h25,h35,h4,h6,h9,hh9]
     ·linarith only[bad,h0,h11,h16,h2,h20,h25,h34,h4,h6,h9,hh4]
   ·linarith only[bad,h16,h2,h20,h24,h25,h3,h32,h33,h4,h6,h9,hh3]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ u-z-k+r-w ∧ 0≤ -(u-z-k+r-w):=by clear * - ord zd4;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-16:=by clear * - ge gd0;omega
  have h17: 0≤ g-16*(g/16) ∧ 0≤ -(g-16*(g/16)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ 2+y:=by clear * - hl;omega
  have h27: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 3-e-u+4*((e+u)/4):=by clear * - ii;omega
  have h28: 0≤ y+e+u-4*((e+u)/4):=by clear * - tw;omega
  by_contra! bad64
  have bad: 0≤ -1-(54*k+36*r-17*e-4*w-50*g+108*i+8*b-109*v+19*D+35*y):=by clear * - bad64;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[h10,h16,h20,h21,h3,h4,hh0]
  ·rcases lt_or_ge ((r-e)/2) (6) with hh1|hh1
   ·rcases lt_or_ge ((e+u)/4) (5) with hh2|hh2
    ·linarith only[h10,h11,h12,h16,h18,h2,h20,h27,h3,h4,h6,h9,hh1,hh2]
    ·rcases h23 with h23|h23
     ·rcases lt_or_ge (g/16) (2) with hh4|hh4
      ·rcases lt_or_ge w (22) with hh5|hh5
       ·rcases lt_or_ge u (21) with hh6|hh6
        ·linarith only[bad,h0,h10,h12,h15,h16,h18,h2,h20,h28,h3,h6,h9,hh2,hh6]
        ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h23,h26,h6,hh0,hh5,hh6]
       ·linarith only[bad,h15,h17,h2,h22,h23,h26,h6,h9,hh0,hh4,hh5]
      ·linarith only[h10,h11,h17,h20,h22,h3,h4,h6,hh1,hh4]
     ·linarith only[bad,h11,h15,h16,h2,h20,h21,h22,h23,h26,h6,h9,hh1]
   ·rcases lt_or_ge k (10) with hh2|hh2
    ·linarith only[bad,h10,h11,h15,h16,h2,h20,h26,h3,h6,h9,hh1,hh2]
    ·rcases lt_or_ge (g/16) (2) with hh4|hh4
     ·rcases h23 with h23|h23
      ·linarith only[bad,h0,h10,h11,h15,h17,h2,h20,h23,h26,h9,hh1,hh2,hh4]
      ·linarith only[bad,h0,h11,h15,h17,h2,h20,h21,h23,h26,h6,h9,hh1,hh4]
     ·linarith only[bad,h0,h10,h15,h17,h2,h20,h21,h22,h26,h6,h9,hh4]
end ProximityPrize.SubmissionBinaryLower.T60
