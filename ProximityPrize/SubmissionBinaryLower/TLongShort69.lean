import ProximityPrize.SubmissionBinaryLower.TZH4New66

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long69short0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (db:-8≤d) :
  0≤24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 ∧ v≠1 ∨ e=0:=by by_cases h:i=1 ∨ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h17 : 0 ≤ -i ∨ 0 ≤ -e := by omega
 have h18 : 0 ≤ -v ∨ 0 ≤ -e := by omega
 have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h20 : 0 ≤ r+i-w := by omega
 have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h24 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by omega
 have h25 : 0 ≤ w+2*k+3*i-e := by omega
 have h26 : 0 ≤ w+2*k+3*i-3*v := by omega
 have h27 : 0 ≤ r-e := by omega
 have h28 : 0 ≤ r-2*v := by omega
 have h31 : 0 ≤ k+w+i-v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((24)*k+(23)*r+(-14)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d) := by clear * - bad65;omega
 rcases h24 with h24|h24
 ·rcases h22 with h22|h22
  ·linarith only[bad,h0,h19,h2,h20,h22,h24,h27,h28,h9]
  ·linarith only[bad,h0,h19,h2,h22,h24,h28,h6,h9]
 ·rcases h17 with h17|h17
  ·rcases h18 with h18|h18
   ·linarith only[bad,h17,h18,h19,h2,h24,h25,h26,h9]
   ·linarith only[bad,h17,h18,h19,h2,h24,h25,h26,h9]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·linarith only[bad,h17,h19,h2,h24,h25,h26,h9,hh2]
   ·linarith only[bad,h17,h19,h24,h31,h4,h8,hh2]
private theorem long69short1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-8≤d) :
  0≤24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem long69short2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-8≤d) :
  0≤24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h22 : 0 ≤ r+i-g+d := by omega
 have h23 : 0 ≤ d+r+2*i-g-e := by omega
 have h25 : 0 ≤ k+i-3*v := by omega
 have h30 : 0 ≤ r-1 ∨ 0 ≤ -e := by omega
 have h33 : 0 ≤ d-g+r ∨ 0 ≤ -i ∨ 0 ≤ r-3 := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d) := by clear * - bad65;omega
 rcases lt_or_ge r (6) with hh0|hh0
 ·rcases lt_or_ge w (3) with hh1|hh1
  ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
   ·rcases lt_or_ge k (3) with hh3|hh3
    ·rcases lt_or_ge v (1) with hh4|hh4
     ·rcases h33 with h33|h33|h33
      ·rcases h30 with h30|h30
       ·linarith only[bad,h2,h20,h23,h30,h33,h6,h9,hh4]
       ·linarith only[bad,h2,h23,h25,h30,h33,h9,hh4]
      ·linarith only[bad,h2,h22,h23,h25,h33,h9,hh4]
      ·linarith only[bad,h2,h20,h22,h23,h33,h9,hh1,hh4]
     ·linarith only[h25,h4,hh3,hh4]
    ·linarith only[bad,h11,h20,h22,h23,h25,h4,hh2,hh3]
   ·linarith only[h11,h5,hh0,hh2]
  ·linarith only[bad,h2,h22,h23,h4,h6,h9,hh1]
 ·linarith only[bad,h0,h2,h20,h22,h23,h4,h9,hh0]
private theorem long69short3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-8≤d) :
  0≤24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ d+8 := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by omega
 have h28 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ -e := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right; clear * - ze;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 have h33 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
 ·rcases h31 with h31|h31
  ·rcases h19 with h19|h19
   ·rcases h26 with h26|h26|h26|h26|h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·rcases lt_or_ge e (1) with hh4|hh4
     ·linarith only[bad,h0,h10,h16,h18,h19,h2,h20,h26,h9,hh4]
     ·rcases lt_or_ge ((r-e)/2) (12) with hh5|hh5
      ·linarith only[h10,h11,h18,h2,h20,h26,h3,h4,h6,h9,hh5]
      ·rcases h33 with h33|h33
       ·rcases lt_or_ge ((r-e)/2) (24) with hh7|hh7
        ·linarith only[h10,h11,h2,h20,h26,h3,h33,h4,h6,h9,hh7]
        ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h25,h9,hh4,hh7]
       ·linarith only[bad,h0,h10,h11,h16,h19,h2,h20,h33,h9,hh4,hh5]
    ·rcases h33 with h33|h33
     ·rcases lt_or_ge r (44) with hh6|hh6
      ·rcases lt_or_ge k (46) with hh7|hh7
       ·rcases lt_or_ge w (86) with hh8|hh8
        ·linarith only[h10,h20,h26,h33,hh7,hh8]
        ·rcases lt_or_ge ((r-e)/2) (22) with hh9|hh9
         ·rcases lt_or_ge i (1) with hh10|hh10
          ·linarith only[h11,h20,h22,h26,h3,h31,hh10,hh7,hh8,hh9]
          ·rcases lt_or_ge k (45) with hh11|hh11
           ·linarith only[bad,h16,h21,h22,h26,h3,h33,h4,hh11]
           ·linarith only[bad,h10,h17,h19,h21,h25,h31,h6,hh10,hh11]
         ·linarith only[h11,h5,hh6,hh9]
       ·linarith only[bad,h0,h16,h20,h26,h3,h31,h6,hh6,hh7]
      ·linarith only[bad,h0,h17,h19,h22,h25,h26,h6,hh6]
     ·linarith only[bad,h0,h16,h19,h20,h22,h26,h31,h33,h6]
   ·rcases h23 with h23|h23
    ·rcases h26 with h26|h26|h26|h26|h26
     ·linarith only[h18,h25,h26]
     ·linarith only[h25,h26]
     ·linarith only[h16,h26]
     ·rcases lt_or_ge ((r-e)/2) (12) with hh5|hh5
      ·linarith only[h10,h11,h18,h2,h20,h26,h3,h4,h6,h9,hh5]
      ·rcases h33 with h33|h33
       ·rcases lt_or_ge ((r-e)/2) (24) with hh7|hh7
        ·linarith only[h10,h11,h2,h20,h26,h3,h33,h4,h6,h9,hh7]
        ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h23,h25,h9,hh7]
       ·linarith only[bad,h0,h10,h11,h16,h19,h2,h20,h23,h33,h9,hh5]
     ·rcases h33 with h33|h33
      ·rcases lt_or_ge r (44) with hh7|hh7
       ·rcases lt_or_ge k (46) with hh8|hh8
        ·rcases lt_or_ge r (43) with hh9|hh9
         ·linarith only[h10,h3,h31,h33,h4,hh9]
         ·rcases lt_or_ge i (1) with hh10|hh10
          ·linarith only[h19,h20,h22,h26,h3,h31,h33,hh10,hh8]
          ·linarith only[bad,h17,h22,h23,h25,h26,h6,hh10,hh9]
        ·linarith only[bad,h0,h16,h20,h26,h3,h31,h6,hh7,hh8]
       ·linarith only[bad,h0,h17,h22,h23,h25,h26,h6,hh7]
      ·linarith only[bad,h0,h16,h20,h22,h23,h26,h31,h33,h6]
    ·rcases h26 with h26|h26|h26|h26|h26
     ·linarith only[h18,h25,h26]
     ·linarith only[h25,h26]
     ·linarith only[h16,h26]
     ·linarith only[bad,h0,h16,h18,h2,h20,h23,h26,h4,h6,h9]
     ·rcases h33 with h33|h33
      ·rcases lt_or_ge r (44) with hh7|hh7
       ·rcases lt_or_ge k (45) with hh8|hh8
        ·linarith only[h19,h20,h22,h23,h26,h3,h33,h4,hh8]
        ·rcases lt_or_ge i (1) with hh9|hh9
         ·linarith only[h23,h3,h31,h33,hh7,hh9]
         ·linarith only[bad,h17,h20,h21,h23,h25,h4,h6,hh8,hh9]
       ·linarith only[bad,h0,h17,h20,h23,h25,h26,h31,h6,hh7]
      ·linarith only[bad,h16,h20,h22,h23,h26,h3,h31,h33,h6]
  ·linarith only[h25,h31]
 ·rcases h28 with h28|h28
  ·linarith only[bad,h0,h10,h18,h2,h20,h25,h28,h6,h9]
  ·linarith only[bad,h0,h10,h18,h2,h20,h21,h25,h28,h3,h9]
theorem frllshort69 (node:g=0 → (i=1 ∨ v=1) → e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (small:l≤3) :
  0≤24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*((2:ℤ)^l*D)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have db:-8≤(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l≤2^3:=pow_le_pow_right₀ (by decide) small
  have w:=mul_le_mul_of_nonneg_left (show -1≤D by omega) (show 0≤(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long69short0 st an dv16 te par dp g0 wi zero z3 zl (node g0) db
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long69short1 st an dv16 te par dp ge ve gr far fd wf wc db
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=long69short2 st an dv16 te par dp ge ve kn vr lg db
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long69short3 st an dv16 te par dp ge ve wm wv va wp bl db
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long71short0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (db:-8≤d) :
  0≤31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 ∧ v≠1 ∨ e=0:=by by_cases h:i=1 ∨ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h17 : 0 ≤ -i ∨ 0 ≤ -e := by omega
 have h18 : 0 ≤ -v ∨ 0 ≤ -e := by omega
 have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h20 : 0 ≤ r+i-w := by omega
 have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h24 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by omega
 have h25 : 0 ≤ w+2*k+3*i-e := by omega
 have h26 : 0 ≤ w+2*k+3*i-3*v := by omega
 have h27 : 0 ≤ r-e := by omega
 have h28 : 0 ≤ r-2*v := by omega
 have h31 : 0 ≤ k+w+i-v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d) := by clear * - bad65;omega
 rcases h24 with h24|h24
 ·rcases h22 with h22|h22
  ·linarith only[bad,h0,h19,h20,h22,h24,h27,h28]
  ·linarith only[bad,h0,h19,h22,h24,h28,h6]
 ·rcases h17 with h17|h17
  ·rcases h18 with h18|h18
   ·linarith only[bad,h17,h18,h19,h2,h24,h25,h26,h9]
   ·linarith only[bad,h17,h18,h19,h2,h24,h25,h26,h9]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·linarith only[bad,h17,h19,h2,h24,h25,h26,h9,hh2]
   ·linarith only[bad,h17,h19,h24,h31,h4,h8,hh2]
private theorem long71short1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-8≤d) :
  0≤31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem long71short2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-8≤d) :
  0≤31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h22 : 0 ≤ r+i-g+d := by omega
 have h23 : 0 ≤ d+r+2*i-g-e := by omega
 have h25 : 0 ≤ k+i-3*v := by omega
 have h33 : 0 ≤ d-g+r ∨ 0 ≤ -i ∨ 0 ≤ r-3 := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d) := by clear * - bad65;omega
 rcases lt_or_ge i (1) with hh0|hh0
 ·linarith only[bad,h2,h22,h23,h25,h8,h9,hh0]
 ·rcases h33 with h33|h33|h33
  ·linarith only[bad,h2,h25,h33,h6,h8,h9,hh0]
  ·linarith only[h33,hh0]
  ·linarith only[bad,h2,h20,h22,h23,h33,h4,h9,hh0]
private theorem long71short3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-8≤d) :
  0≤31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ d+8 := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by omega
 have h27 : 0 ≤ g+24*d ∨ 0 ≤ 16*d+g-1 ∨ 0 ≤ -16*d-g-1 ∨ 0 ≤ 21*g-16*(k-r+w) ∨ 0 ≤ 16*(k-r+w)-23*g := by omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 have h33 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·linarith only[h18,h25,h26]
   ·linarith only[h25,h26]
   ·linarith only[h16,h26]
   ·rcases lt_or_ge e (1) with hh3|hh3
    ·linarith only[bad,h0,h10,h16,h18,h2,h20,h26,h3,h9,hh3]
    ·rcases lt_or_ge ((r-e)/2) (12) with hh4|hh4
     ·linarith only[h10,h11,h18,h2,h20,h26,h3,h4,h6,h9,hh4]
     ·rcases h33 with h33|h33
      ·linarith only[bad,h0,h10,h16,h2,h20,h26,h3,h33,h6,h9]
      ·linarith only[bad,h0,h10,h11,h16,h2,h20,h33,h4,h9,hh3,hh4]
   ·rcases h33 with h33|h33
    ·rcases lt_or_ge r (43) with hh5|hh5
     ·linarith only[h10,h3,h31,h33,h4,hh5]
     ·rcases lt_or_ge i (1) with hh6|hh6
      ·rcases lt_or_ge k (46) with hh7|hh7
       ·linarith only[bad,h16,h20,h22,h26,h3,h31,h33,hh6,hh7]
       ·linarith only[bad,h0,h17,h20,h25,h26,h31,h6,hh7]
      ·linarith only[bad,h17,h21,h22,h25,h26,h4,hh5,hh6]
    ·linarith only[bad,h16,h20,h21,h22,h26,h3,h31,h33,h6]
  ·linarith only[h25,h31]
 ·rcases h27 with h27|h27|h27|h27|h27
  ·linarith only[h18,h25,h27]
  ·linarith only[h25,h27]
  ·linarith only[h25,h27]
  ·linarith only[bad,h0,h10,h18,h2,h20,h25,h27,h3,h6,h9]
  ·linarith only[bad,h0,h10,h18,h20,h21,h22,h25,h27,h6]
theorem frllshort71 (node:g=0 → (i=1 ∨ v=1) → e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (small:l≤3) :
  0≤31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have db:-8≤(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l≤2^3:=pow_le_pow_right₀ (by decide) small
  have w:=mul_le_mul_of_nonneg_left (show -1≤D by omega) (show 0≤(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long71short0 st an dv16 te par dp g0 wi zero z3 zl (node g0) db
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long71short1 st an dv16 te par dp ge ve gr far fd wf wc db
 ·exact long71short2 st an dv16 te par dp ge ve kn vr lg db
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact long71short3 st an dv16 te par dp ge ve wm wv va wp bl db
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long72shortA0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-4≤d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i≤cash) :
  0≤30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 ∧ v≠1 ∨ e=0:=by by_cases h:i=1 ∨ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h17 : 0 ≤ -i ∨ 0 ≤ -e := by clear * - ne ii iv vn;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ -e := by clear * - ne ii iv vn;omega
 have h20 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
 have h21 : 0 ≤ r+i-w := by clear * - wi;omega
 have h23 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - vn ii iv z3;omega
 have h25 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by clear * - zl;omega
 have h26 : 0 ≤ w+2*k+3*i-e := by clear * - ii te er eu zero k0;omega
 have h27 : 0 ≤ w+2*k+3*i-3*v := by clear * - ii vn iv z3 zero k0 so bn;omega
 have h28 : 0 ≤ r-e := by clear * - er eu en rn;omega
 have h29 : 0 ≤ r-2*v := by clear * - iv ii vn z3 rn;omega
 have h32 : 0 ≤ k+w+i-v := by clear * - ii k0 zero z3 so bn vn iv;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25
 ·rcases h23 with h23|h23
  ·linarith only[bad,h0,h20,h21,h23,h25,h28,h29]
  ·linarith only[bad,h0,h20,h23,h25,h29,h6]
 ·rcases h17 with h17|h17
  ·rcases h19 with h19|h19
   ·linarith only[bad,h17,h19,h2,h20,h25,h26,h27,h9]
   ·linarith only[bad,h17,h19,h2,h20,h25,h26,h27,h9]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·linarith only[bad,h17,h2,h20,h25,h26,h27,h9,hh2]
   ·linarith only[bad,h17,h20,h25,h32,h4,h8,hh2]
private theorem long72shortA1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-4≤d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i≤cash) :
  0≤30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem long72shortA2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-4≤d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i≤cash) :
  0≤30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-3 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·linarith only[bad,h2,h23,h24,h34,h7,h8,h9]
 ·rcases h19 with h19|h19
  ·linarith only[bad,h19,h2,h22,h23,h34,h36,h4,h9]
  ·linarith only[bad,h19,h2,h22,h23,h34,h36,h4,h9]
private theorem long72shortA3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-4≤d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i≤cash) :
  0≤30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h14 : 0 ≤ d-4*(d/4) ∧ 0 ≤ -(d-4*(d/4)) := by clear * - pd;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+4 := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·linarith only[h18,h25,h26]
   ·linarith only[h25,h26]
   ·linarith only[h16,h26]
   ·rcases lt_or_ge e (1) with hh3|hh3
    ·linarith only[bad,h0,h10,h16,h2,h20,h26,h3,h9,hh3]
    ·rcases lt_or_ge ((r-e)/2) (12) with hh4|hh4
     ·linarith only[h10,h11,h18,h2,h20,h26,h3,h4,h6,h9,hh4]
     ·rcases h23 with h23|h23
      ·linarith only[bad,h0,h10,h11,h17,h2,h20,h23,h25,h9,hh3,hh4]
      ·linarith only[bad,h0,h16,h2,h20,h23,h26,h3,h6,h9]
   ·rcases lt_or_ge k (22) with hh3|hh3
    ·linarith only[bad,h16,h18,h21,h22,h26,h3,h4,hh3]
    ·rcases lt_or_ge ((r-e)/2) (11) with hh4|hh4
     ·linarith only[bad,h11,h16,h18,h20,h26,h3,h31,h6,hh3,hh4]
     ·rcases h23 with h23|h23
      ·linarith only[bad,h0,h11,h17,h20,h22,h23,h25,h26,h31,hh4]
      ·linarith only[bad,h0,h11,h17,h20,h23,h25,h26,h3,h31,hh4]
  ·linarith only[h25,h31]
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge (d/4) (0) with hh2|hh2
   ·linarith only[bad,h0,h10,h14,h2,h20,h25,h3,h31,h6,h9,hh2]
   ·linarith only[h14,h18,h25,hh2]
  ·linarith only[h25,h31]
theorem frllshortA72 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=2) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i≤cash) :
  0≤30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:32∣g:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:32∣z:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:4∣k-r+w:=by
  have hu:4∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-4≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long72shortA0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long72shortA1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt pos floor
 ·exact long72shortA2 st an dv16 te par dp ge ve kn vr lg db gp pd pt pos floor
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact long72shortA3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long72shortB0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-8≤d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i≤cash) :
  0≤76*k+81*r-37*e-13*w-81*g+129*i-191*v+81*d+2*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 ∧ v≠1 ∨ e=0:=by by_cases h:i=1 ∨ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 ≤ k-r+w-8*((k-r+w)/8) ∧ 0 ≤ -(k-r+w-8*((k-r+w)/8)) := by clear * - pt;omega
 have h16 : 0 ≤ d+8 := by clear * - db;omega
 have h17 : 0 ≤ -i ∨ 0 ≤ -e := by clear * - ne ii iv vn;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ -e := by clear * - ne ii iv vn;omega
 have h20 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
 have h21 : 0 ≤ r+i-w := by clear * - wi;omega
 have h23 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - vn ii iv z3;omega
 have h25 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by clear * - zl;omega
 have h26 : 0 ≤ w+2*k+3*i-e := by clear * - ii te er eu zero k0;omega
 have h27 : 0 ≤ w+2*k+3*i-3*v := by clear * - ii vn iv z3 zero k0 so bn;omega
 have h28 : 0 ≤ r-e := by clear * - er eu en rn;omega
 have h29 : 0 ≤ r-2*v := by clear * - iv ii vn z3 rn;omega
 have h31 : 0 ≤ k+w+i := by clear * - ii k0 zero;omega
 have h34 : 0 ≤ cash := by clear * - pos floor;omega
 have h35 : 0 ≤ cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((76)*k+(81)*r+(-37)*e+(-13)*w+(-81)*g+(129)*i+(-191)*v+(81)*d+(2)*cash) := by clear * - bad65;omega
 rcases h25 with h25|h25
 ·rcases h23 with h23|h23
  ·rcases lt_or_ge k (8) with hh2|hh2
   ·rcases lt_or_ge i (1) with hh3|hh3
    ·rcases lt_or_ge ((k-r+w)/8) (1) with hh4|hh4
     ·linarith only[bad,h0,h15,h20,h21,h23,h25,h28,h29,h34,hh4]
     ·linarith only[h15,h21,hh2,hh3,hh4]
    ·linarith only[bad,h16,h20,h21,h23,h25,h28,h29,h34,hh3]
   ·linarith only[bad,h16,h20,h21,h23,h25,h28,h29,h35,hh2]
  ·linarith only[bad,h0,h20,h23,h25,h29,h34,h35,h6]
 ·rcases h17 with h17|h17
  ·rcases h19 with h19|h19
   ·linarith only[bad,h17,h19,h2,h20,h25,h26,h27,h34,h9]
   ·linarith only[bad,h17,h19,h2,h20,h25,h26,h27,h34,h9]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·linarith only[bad,h17,h2,h20,h25,h26,h27,h34,h9,hh2]
   ·rcases lt_or_ge ((k-r+w)/8) (0) with hh4|hh4
    ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
     ·linarith only[h11,h15,h17,h3,h31,h4,hh4,hh5]
     ·linarith only[bad,h11,h16,h2,h20,h34,h4,h5,h8,h9,hh2,hh5]
    ·linarith only[bad,h15,h17,h2,h20,h25,h29,h34,h8,h9,hh2,hh4]
private theorem long72shortB1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-8≤d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i≤cash) :
  0≤76*k+81*r-37*e-13*w-81*g+129*i-191*v+81*d+2*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-64 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 have h25 : 0 ≤ cash := by clear * - pos floor;omega
 have h26 : 0 ≤ cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((76)*k+(81)*r+(-37)*e+(-13)*w+(-81)*g+(129)*i+(-191)*v+(81)*d+(2)*cash) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h4,h6,h9]
 ·linarith only[bad,h16,h18,h2,h21,h25,h26,h4,h6,h8,h9]
private theorem long72shortB2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-8≤d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i≤cash) :
  0≤76*k+81*r-37*e-13*w-81*g+129*i-191*v+81*d+2*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h30 : 0 ≤ r-1 ∨ 0 ≤ -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-7 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h37 : 0 ≤ cash := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((76)*k+(81)*r+(-37)*e+(-13)*w+(-81)*g+(129)*i+(-191)*v+(81)*d+(2)*cash) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·rcases h30 with h30|h30
  ·linarith only[bad,h2,h23,h25,h30,h34,h36,h37,h6,h9]
  ·linarith only[bad,h2,h23,h25,h30,h34,h37,h7,h8,h9]
 ·linarith only[bad,h2,h22,h23,h34,h36,h37,h4,h6,h9]
private theorem long72shortB3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-8≤d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i≤cash) :
  0≤76*k+81*r-37*e-13*w-81*g+129*i-191*v+81*d+2*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+8 := by omega
 have h18 : 0 ≤ g-64 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 have h34 : 0 ≤ cash := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((76)*k+(81)*r+(-37)*e+(-13)*w+(-81)*g+(129)*i+(-191)*v+(81)*d+(2)*cash) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h10,h18,h2,h20,h21,h22,h25,h34,h4,h6,h9]
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·linarith only[h18,h25,h26]
   ·linarith only[h25,h26]
   ·linarith only[h16,h26]
   ·linarith only[bad,h10,h16,h18,h2,h20,h26,h3,h34,h4,h6,h9]
   ·rcases lt_or_ge r (43) with hh4|hh4
    ·linarith only[h10,h18,h20,h21,h3,h4,hh4]
    ·rcases lt_or_ge k (46) with hh5|hh5
     ·rcases lt_or_ge i (1) with hh6|hh6
      ·linarith only[bad,h16,h18,h20,h22,h26,h3,h31,h34,hh5,hh6]
      ·rcases lt_or_ge ((r-e)/2) (22) with hh7|hh7
       ·rcases lt_or_ge k (45) with hh8|hh8
        ·linarith only[bad,h11,h16,h18,h22,h26,h34,h4,hh4,hh7,hh8]
        ·linarith only[bad,h17,h22,h25,h34,h4,h6,hh4,hh6,hh8]
       ·linarith only[bad,h11,h17,h22,h25,h26,h34,h4,h5,hh6,hh7]
     ·linarith only[bad,h10,h17,h20,h25,h26,h3,h31,h34,h6,hh5]
  ·linarith only[h25,h31]
 ·linarith only[bad,h10,h18,h2,h20,h21,h25,h3,h34,h4,h6,h9]
theorem frllshortB72 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=3) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i≤cash) :
  0≤76*k+81*r-37*e-13*w-81*g+129*i-191*v+81*((2:ℤ)^l*D)+2*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:64∣z:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:8∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:8∣k-r+w:=by
  have hu:8∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-8≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long72shortB0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long72shortB1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt pos floor
 ·exact long72shortB2 st an dv16 te par dp ge ve kn vr lg db gp pd pt pos floor
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact long72shortB3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
end ProximityPrize.SubmissionBinaryLower.T60
