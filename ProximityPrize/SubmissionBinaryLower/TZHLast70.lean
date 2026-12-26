import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem frzhlast70 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:6≤j)
 (tw:(e+u)%4≤1) (hb:64≤H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (ep:1≤E) (es:8*E=H ∨ 16*E≤H)
 (yl:-E-(e+u)%2≤ y) (ny0:u=0 → 0<n → n-E-(n+e)%2≤ y)
 (zy0:g=0 → (0≤e+u-z → -(e+u-z)≤y) ∧ (e+u-z<0 → e+u-z-2≤y))
 (roundG:e+u+y≤g ∨ g+2*E≤e+u+y) (round2:e+u+y≤g+2*E ∨ g+4*E≤e+u+y) :
 0≤8*k+7*r-3*e-2*w-7*g+32*i-13*b-18*v+4*D+4*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have zy:=zy0 g0
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h3: 0≤ v:=by clear * - vn;omega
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
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ D+k-r+w ∨ 0≤ D-k+r-w:=by clear * - zl;omega
  have h24: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h25: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h27: 0≤ e+(u-z)-4*((e+(u-z))/4) ∧ 0≤ 1-e-(u-z)+4*((e+(u-z))/4):=by clear * - tw zd4;omega
  have h30: 0≤ e+(u-z)+y ∨ 0≤ -(e+(u-z))-1 ∧ 0≤ y-e-(u-z)+2:=by clear * - zy;omega
  by_contra! bad64
  have bad: 0≤ -1-(8*k+7*r-3*e-2*w-7*g+32*i-13*b-18*v+4*D+4*y):=by clear * - bad64;omega
  rcases h30 with h30|h30
  ·rcases h19 with h19|h19
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases lt_or_ge k (2) with hh3|hh3
     ·rcases h21 with h21|h21
      ·rcases h24 with h24|h24|h24|h24
       ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h24,h30,hh2]
       ·linarith only[bad,h0,h1,h12,h15,h16,h17,h24,h30,h6,h9,hh3]
       ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h24,h30,hh2]
       ·linarith only[bad,h1,h12,h15,h16,h17,h19,h24,h30,h6,h9,hh3]
      ·linarith only[bad,h0,h1,h11,h12,h16,h19,h21,h30,h8,h9,hh2]
     ·linarith only[bad,h0,h1,h11,h12,h15,h16,h17,h19,h30,h6,hh2,hh3]
   ·linarith only[bad,h0,h1,h12,h15,h16,h19,h30,h4,h6,h9]
  ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh1|hh1
   ·rcases h25 with h25|h25
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·linarith only[bad,h1,h10,h11,h12,h15,h16,h25,h27,h3,h30,h5,h9,hh1,hh3]
     ·linarith only[bad,h0,h1,h10,h11,h12,h15,h16,h25,h30,h4,h5,h9,hh3]
    ·linarith only[bad,h0,h1,h12,h15,h16,h25,h27,h30,h4,h5,h9,hh1]
   ·linarith only[h27,h30,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-64:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h27: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h28: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h29: 0≤ y+E+e+u-2*((e+u)/2):=by clear * - yl;omega
  have h31: 0≤ H-8*E:=by clear * - es ep;omega
  have h34: 0≤ g-H:=by clear * - lower ge;omega
  by_contra! bad64
  have bad: 0≤ -1-(8*k+7*r-3*e-2*w-7*g+32*i-13*b-18*v+4*D+4*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·linarith only[bad,h0,h1,h15,h16,h19,h20,h21,h27,h28,h29,h31,h34,h6,h9]
  ·linarith only[bad,h0,h1,h15,h16,h19,h21,h27,h28,h29,h31,h34,h6,h8,h9]
 ·have ny:=ny0 un np
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h16: 0≤ g-64:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h24: 0≤ n-a-2*g+w+r ∨ 0≤ 2*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+D:=by clear * - lg;omega
  have h26: 0≤ D:=by clear * - lo un;omega
  have h32: 0≤ n+e-2*((e+n)/2) ∧ 0≤ 1-n-e+2*((e+n)/2):=by clear * - ii;omega
  have h33: 0≤ y+E+e-2*((e+n)/2):=by clear * - ny;omega
  have h35: 0≤ H-8*E:=by clear * - es ep;omega
  have h38: 0≤ g-H:=by clear * - lower ge;omega
  by_contra! bad64
  have bad: 0≤ -1-(8*k+7*r-3*e-2*w-7*g+32*i-13*b-18*v+4*D+4*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·linarith only[bad,h0,h1,h10,h16,h20,h24,h25,h26,h3,h32,h33,h35,h38,h6,h9]
  ·linarith only[bad,h0,h1,h16,h19,h20,h24,h25,h32,h33,h35,h38,h6,h7,h9]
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
  have h28: 0≤ y+E+e+u-2*((e+u)/2):=by clear * - yl;omega
  have h30: 0≤ H-8*E:=by clear * - es ep;omega
  have h31: 0≤ H-16*E ∨ 0≤ 8*E-H:=by clear * - es ep;omega
  have h32: 0≤ g-e-u-y ∨ 0≤ e+u+y-g-2*E:=by clear * - roundG;omega
  have h33: 0≤ g-H:=by clear * - lower ge;omega
  have h34: 0≤ -v ∨ 0≤ v-1:=by clear * - vn;omega
  have h35: 0≤ -i ∨ 0≤ i-1:=by clear * - ii;omega
  have h36: 0≤ -e ∨ 0≤ e-1:=by clear * - en;omega
  have h37: 0≤ D+2*e+u-4*((e+u)/4):=by clear * - tw lo en;omega
  have h38: 0≤ D+2-2*e-u+4*((e+u)/4):=by clear * - tw lo en eu;omega
  have h39: 0≤ 4*((e+u)/4)-e-u ∨ 0≤ e+u-4*((e+u)/4)-1:=by clear * - tw;omega
  have h42: 0≤ a-2 ∨ 0≤ -a ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - an;omega
  have h43: 0≤ r-k ∨ 0≤ k-r-1:=by clear * - er;omega
  have h44: 0≤ 3*r-2*g-1 ∨ 0≤ 2*g-3*r:=by clear * - er;omega
  have h45: 0≤ 3*k-2*g-1 ∨ 0≤ 2*g-3*k:=by clear * - er;omega
  have h46: 0≤ g+2*E-e-u-y ∨ 0≤ e+u+y-g-4*E:=by clear * - round2;omega
  have h47: 0≤ H-g ∨ 0≤ g-2*H:=by clear * - upper;omega
  have h48: 0≤ H-64:=by clear * - hb;omega
  by_contra! bad64
  have bad: 0≤ -1-(8*k+7*r-3*e-2*w-7*g+32*i-13*b-18*v+4*D+4*y):=by clear * - bad64;omega
  rcases h32 with h32|h32
  ·linarith only[bad,h0,h1,h10,h12,h16,h18,h20,h26,h27,h28,h3,h30,h32,h33,h37,h38,h9]
  ·rcases lt_or_ge r (43) with hh2|hh2
   ·linarith only[h10,h16,h20,h21,h3,h4,hh2]
   ·rcases h31 with h31|h31
    ·rcases h46 with h46|h46
     ·linarith only[bad,h0,h1,h10,h12,h15,h16,h18,h20,h26,h27,h28,h3,h31,h33,h38,h46,h9]
     ·rcases h44 with h44|h44
      ·rcases h23 with h23|h23
       ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h23,h27,h28,h31,h33,h38,h44,h46,h9,hh2]
       ·linarith only[bad,h0,h1,h16,h19,h20,h21,h23,h27,h28,h31,h33,h38,h44,h9]
      ·rcases lt_or_ge (r-43*(g/64)) (0) with hh7|hh7
       ·linarith only[bad,h0,h1,h10,h15,h17,h20,h21,h26,h27,h28,h3,h31,h33,h38,h9,hh7]
       ·linarith only[h17,h44,hh2,hh7]
    ·rcases h47 with h47|h47
     ·rcases h44 with h44|h44
      ·rcases h36 with h36|h36
       ·rcases h42 with h42|h42|h42
        ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h22,h31,h32,h36,h42,h47,h9]
        ·linarith only[bad,h0,h1,h12,h15,h18,h19,h20,h31,h32,h36,h42,h44,h47,h9]
        ·rcases lt_or_ge (3*((r-e)/2)-g) (1) with hh9|hh9
         ·linarith only[h11,h36,h44,hh9]
         ·linarith only[bad,h0,h1,h11,h12,h15,h18,h19,h20,h31,h32,h36,h42,h47,h9,hh9]
       ·rcases h35 with h35|h35
        ·rcases h23 with h23|h23
         ·rcases h39 with h39|h39
          ·rcases h43 with h43|h43
           ·rcases lt_or_ge (2*k-w) (2) with hh15|hh15
            ·rcases h42 with h42|h42|h42
             ·rcases lt_or_ge (3*r-2*g) (4) with hh17|hh17
              ·linarith only[h20,h22,h35,h36,h42,hh17]
              ·linarith only[bad,h0,h1,h12,h15,h18,h22,h23,h31,h32,h47,h6,h9,hh17]
             ·rcases h45 with h45|h45
              ·rcases lt_or_ge (3*((e+u)/4)-g) (1) with hh18|hh18
               ·linarith only[h12,h18,h20,h36,h39,h42,h45,hh15,hh18]
               ·linarith only[h12,h18,h20,h26,h42,h43,h44,h6,hh18]
              ·rcases lt_or_ge (r-k) (1) with hh18|hh18
               ·linarith only[h44,h45,hh18]
               ·rcases lt_or_ge (3*((r-e)/2)-g) (0) with hh19|hh19
                ·linarith only[h10,h11,h2,h20,h3,h35,h6,h9,hh18,hh19]
                ·linarith only[bad,h0,h1,h11,h12,h15,h18,h20,h23,h31,h32,h36,h42,h47,h9,hh19]
             ·rcases lt_or_ge (3*((r-e)/2)-g) (0) with hh17|hh17
              ·linarith only[h11,h20,h22,h35,h42,h6,hh17]
              ·linarith only[bad,h0,h1,h11,h12,h15,h18,h20,h23,h31,h32,h36,h42,h47,h9,hh17]
            ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h23,h31,h32,h43,h47,h6,hh15]
           ·rcases h42 with h42|h42|h42
            ·linarith only[bad,h0,h1,h12,h15,h18,h20,h22,h23,h31,h32,h42,h43,h47,h6]
            ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h31,h32,h42,h43,h44,h47,h6]
            ·rcases lt_or_ge (3*r-2*g) (2) with hh15|hh15
             ·linarith only[h20,h22,h35,h36,h42,hh15]
             ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h31,h32,h42,h43,h47,h6,hh15]
          ·rcases h42 with h42|h42|h42
           ·linarith only[bad,h0,h1,h12,h18,h20,h22,h23,h31,h32,h36,h38,h39,h42,h47,h9]
           ·rcases h45 with h45|h45
            ·linarith only[bad,h0,h1,h12,h18,h20,h23,h31,h32,h38,h39,h42,h44,h45,h47,h6]
            ·rcases lt_or_ge (r-k) (1) with hh15|hh15
             ·linarith only[h44,h45,hh15]
             ·linarith only[bad,h0,h1,h10,h12,h18,h20,h3,h31,h32,h38,h39,h47,h6,h9,hh15]
           ·rcases h45 with h45|h45
            ·rcases lt_or_ge (3*r-2*g) (2) with hh15|hh15
             ·linarith only[h20,h22,h35,h36,h42,hh15]
             ·linarith only[bad,h0,h1,h12,h18,h20,h23,h31,h32,h38,h39,h42,h45,h47,h6,hh15]
            ·linarith only[bad,h12,h18,h2,h20,h3,h31,h32,h35,h38,h39,h42,h45,h47,h6,h9]
         ·rcases lt_or_ge (3*((r-e)/2)-g) (0) with hh11|hh11
          ·linarith only[h11,h20,h22,h23,h35,h6,hh11]
          ·rcases h34 with h34|h34
           ·linarith only[bad,h0,h1,h11,h12,h15,h18,h20,h23,h31,h32,h34,h36,h47,h9,hh11]
           ·linarith only[bad,h0,h1,h12,h18,h20,h21,h23,h26,h31,h32,h34,h38,h47,h6,h9]
        ·linarith only[bad,h1,h12,h15,h18,h22,h31,h32,h35,h4,h44,h47,h6,h9]
      ·rcases h35 with h35|h35
       ·rcases lt_or_ge (3*((e+u)/4)-g) (0) with hh11|hh11
        ·linarith only[h10,h12,h18,h2,h20,h26,h3,h35,h44,h5,h9,hh11]
        ·rcases h36 with h36|h36
         ·linarith only[bad,h0,h1,h12,h18,h21,h3,h31,h32,h36,h37,h44,h47,hh11]
         ·rcases lt_or_ge (3*((r-e)/2)-g) (-1) with hh13|hh13
          ·linarith only[h10,h11,h20,h22,h35,h6,hh13]
          ·linarith only[h11,h36,h44,hh13]
       ·rcases lt_or_ge (3*k-2*g) (-2) with hh8|hh8
        ·linarith only[bad,h10,h12,h15,h18,h20,h21,h3,h31,h32,h4,h47,h6,h9,hh8]
        ·linarith only[bad,h1,h12,h15,h18,h21,h3,h31,h32,h35,h47,h6,h9,hh8]
     ·linarith only[bad,h0,h1,h10,h15,h20,h21,h26,h27,h28,h3,h30,h38,h47,h48,h9]
end ProximityPrize.SubmissionBinaryLower.T60
