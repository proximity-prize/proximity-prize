import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem claimone0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-13*v+5*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h17 : 0 ≤ d+2 := by omega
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
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-13)*v+(5)*d) := by clear * - bad65;omega
 rcases h24 with h24|h24
 ·rcases h22 with h22|h22
  ·linarith only[bad,h0,h19,h20,h22,h24,h27,h28]
  ·linarith only[bad,h0,h19,h22,h24,h28,h6]
 ·rcases h22 with h22|h22
  ·linarith only[bad,h19,h22,h24,h25,h31,h8]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
   ·linarith only[h11,h22,h6,hh3]
   ·omega
private theorem claimone1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-13*v+5*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h17 : 0 ≤ d+2 := by omega
 have h19 : 0 ≤ g-16 := by omega
 have h21 : 0 ≤ r-g := by omega
 have h22 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-13)*v+(5)*d) := by clear * - bad65;omega
 rcases h22 with h22|h22
 ·linarith only[bad,h0,h17,h19,h2,h21,h22,h4,h6,h9]
 ·linarith only[bad,h0,h17,h19,h2,h22,h4,h6,h8,h9]
private theorem claimone2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-13*v+5*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h21 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h23 : 0 ≤ r+i-g+d := by omega
 have h24 : 0 ≤ d+r+2*i-g-e := by omega
 have h26 : 0 ≤ k+i-3*v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-13)*v+(5)*d) := by clear * - bad65;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[h11,h6,h7,hh0]
 ·linarith only[bad,h11,h2,h21,h23,h24,h26,h4,h9,hh0]
private theorem claimone3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-13*v+5*d:=by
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
 have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ -(g-16*(g/16)) := by omega
 have h14 : 0 ≤ k-r+w-2*((k-r+w)/2) ∧ 0 ≤ -(k-r+w-2*((k-r+w)/2)) := by omega
 have h17 : 0 ≤ d+2 := by omega
 have h18 : 0 ≤ d ∨ 0 ≤ k-r+w-4*((k-r+w)/4)-2 ∧ 0 ≤ 2-k+r-w+4*((k-r+w)/4) := by omega
 have h19 : 0 ≤ g-16 := by omega
 have h21 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h22 : 0 ≤ 2*r+i-4*v-w := by omega
 have h23 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ -e := by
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
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-13)*v+(5)*d) := by clear * - bad65;omega
 rcases h18 with h18|h18
 ·linarith only[bad,h0,h10,h18,h19,h2,h21,h22,h23,h6,h9]
 ·rcases lt_or_ge r (11) with hh1|hh1
  ·linarith only[h10,h19,h21,h22,h3,h4,hh1]
  ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
   ·rcases lt_or_ge ((k-r+w)/4) (5) with hh3|hh3
    ·linarith only[bad,h10,h11,h17,h18,h19,h2,h21,h3,h6,h9,hh2,hh3]
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge (g/16) (2) with hh5|hh5
      ·linarith only[bad,h10,h11,h13,h17,h18,h21,h25,h3,h6,hh2,hh3,hh5]
      ·linarith only[h10,h11,h13,h21,h23,h3,h4,h6,hh2,hh5]
     ·linarith only[h11,h25,hh1,hh2]
   ·rcases lt_or_ge k (11) with hh3|hh3
    ·linarith only[bad,h0,h10,h11,h17,h2,h21,h3,h6,h9,hh2,hh3]
    ·rcases lt_or_ge ((k-r+w)/2) (11) with hh4|hh4
     ·rcases h24 with h24|h24
      ·rcases lt_or_ge ((k-r+w)/4) (5) with hh6|hh6
       ·linarith only[bad,h0,h10,h17,h18,h2,h21,h24,h6,h9,hh3,hh6]
       ·linarith only[h14,h18,hh4,hh6]
      ·omega
     ·rcases lt_or_ge (g/16) (2) with hh5|hh5
      ·linarith only[bad,h0,h11,h13,h14,h17,h2,h22,h5,h9,hh2,hh4,hh5]
      ·rcases lt_or_ge r (22) with hh6|hh6
       ·linarith only[bad,h10,h13,h17,h2,h21,h22,h3,h6,h9,hh5,hh6]
       ·rcases lt_or_ge ((r-e)/2) (11) with hh7|hh7
        ·linarith only[h11,h6,hh6,hh7]
        ·rcases h25 with h25|h25
         ·linarith only[bad,h0,h10,h11,h17,h2,h21,h25,h3,h6,h9,hh7]
         ·linarith only[bad,h0,h10,h17,h2,h21,h22,h25,h3,h9,hh6]
theorem frllone65 (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:l=1) :
  0≤7*k+8*r-4*e-2*w-7*g+20*i-1*b-19*v+7*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 subst l
 norm_num at ord cs ⊢
 clear hj hl lj gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩

 ·have h0: 0≤ i := by omega
  have h1: 0≤ i-b := by omega
  have h2: 0≤ b := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h7: 0≤ r := by omega
  have h8: 0≤ k+i := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h17: 0≤ D+1 := by omega
  have h18: 0≤ g ∧ 0≤ -(g) := by omega
  have h19: 0≤ r+i-w := by omega
  have h20: 0≤ w ∨ 0≤ w+k := by omega
  have h21: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w := by omega
  have h22: 0≤ -v ∨ 0≤ w ∨ 0≤ k+w-1 := by omega
  have h23: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w := by omega
  have h24: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ D := by omega
  have h25: 0≤ k-r+w-2 ∨ 0≤ -2-k+r-w ∨ 0≤ D := by omega
  by_contra! bad64
  have bad: 0≤ -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)) := by omega
  rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[h11,h6,h7,hh1]
  ·rcases h23 with h23|h23
   ·rcases h21 with h21|h21
    ·linarith only[bad,h0,h1,h11,h18,h19,h21,h23,h7,hh1]
    ·linarith only[bad,h0,h1,h18,h21,h23,h4,h6]
   ·rcases lt_or_ge i (1) with hh3|hh3
    ·rcases h20 with h20|h20
     ·rcases lt_or_ge e (1) with hh6|hh6
      ·linarith only[bad,h0,h18,h19,h2,h20,h23,h8,h9,hh6]
      ·rcases h24 with h24|h24|h24
       ·linarith only[bad,h0,h11,h18,h2,h20,h23,h24,h9,hh1,hh6]
       ·rcases lt_or_ge r (3) with hh8|hh8
        ·rcases h25 with h25|h25|h25
         ·linarith only[h24,h25]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
          ·linarith only[h11,h20,h25,h6,h8,hh10,hh3]
          ·linarith only[h11,hh10,hh6,hh8]
         ·linarith only[bad,h0,h11,h18,h2,h20,h24,h25,h8,h9,hh1]
        ·linarith only[bad,h0,h17,h18,h2,h20,h23,h6,h9,hh8]
       ·linarith only[bad,h0,h11,h18,h2,h20,h23,h24,h9,hh1,hh6]
     ·rcases h25 with h25|h25|h25
      ·linarith only[bad,h0,h11,h18,h2,h23,h25,h4,h7,h9,hh1]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·linarith only[h11,h20,h25,h6,hh7]
       ·rcases h22 with h22|h22|h22
        ·linarith only[bad,h0,h11,h17,h18,h2,h20,h22,h23,h9,hh7]
        ·linarith only[bad,h0,h11,h17,h18,h2,h20,h22,h23,h9,hh7]
        ·linarith only[bad,h0,h18,h2,h22,h23,h25,h4,h6,h9]
      ·rcases h21 with h21|h21
       ·linarith only[bad,h0,h11,h18,h2,h20,h21,h23,h25,h9,hh1]
       ·linarith only[bad,h0,h18,h2,h20,h21,h25,h4,h6,h9]
    ·linarith only[bad,h1,h11,h17,h18,h23,h4,h7,h8,hh1,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i := by omega
  have h2: 0≤ b := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h8: 0≤ k+i := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h19: 0≤ D+1 := by omega
  have h20: 0≤ g-16 := by omega
  have h23: 0≤ r-g := by omega
  have h24: 0≤ w+r-2*g ∨ 0≤ r+i-2*g := by omega
  by_contra! bad64
  have bad: 0≤ -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)) := by omega
  rcases h24 with h24|h24
  ·linarith only[bad,h0,h19,h2,h20,h23,h24,h4,h6,h9]
  ·linarith only[bad,h0,h19,h2,h20,h24,h4,h6,h8,h9]
 ·have h0: 0≤ i := by omega
  have h2: 0≤ b := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h7: 0≤ r := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h22: 0≤ -v ∨ 0≤ e-1 := by omega
  have h26: 0≤ -v ∨ 0≤ r-2 := by omega
  have h28: 0≤ r+i-g+2*D := by omega
  have h30: 0≤ i-e ∨ 0≤ r+i-g+2*D-1 := by omega
  have h31: 0≤ 3*k-r+3*i-b-4*v := by omega
  by_contra! bad64
  have bad: 0≤ -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)) := by omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·linarith only[h12,h6,h7,hh0]
  ·rcases h30 with h30|h30
   ·rcases h22 with h22|h22
    ·linarith only[bad,h2,h22,h28,h30,h31,h7,h9]
    ·linarith only[bad,h12,h2,h22,h28,h30,h31,h4,h9,hh0]
   ·rcases h26 with h26|h26
    ·linarith only[bad,h0,h12,h2,h26,h30,h31,h6,h9,hh0]
    ·linarith only[bad,h0,h2,h26,h30,h31,h4,h6,h9]
 ·have h0: 0≤ i := by omega
  have h1: 0≤ i-b := by omega
  have h2: 0≤ b := by omega
  have h3: 0≤ v := by omega
  have h4: 0≤ 1-i-v := by omega
  have h5: 0≤ e := by omega
  have h6: 0≤ 1-e := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h10: 0≤ a := by omega
  have h11: 0≤ z := by omega
  have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h13: 0≤ g-16*(g/16) ∧ 0≤ -(g-16*(g/16)) := by omega
  have h14: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
  have h16: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w) := by omega
  have h17: 0≤ D+u-2*(u/2) := by omega
  have h18: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
  have h19: 0≤ D+1 := by omega
  have h20: 0≤ g-16 := by omega
  have h21: 0≤ z ∧ 0≤ -(z) := by omega
  have h22: 0≤ -v ∨ 0≤ e-1 := by omega
  have h23: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
  have h24: 0≤ 2*r+i-4*v-w := by omega
  have h25: 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h26: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by omega
  by_contra! bad64
  have bad: 0≤ -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)) := by omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[h10,h20,h23,h24,h3,h4,hh0]
  ·rcases lt_or_ge ((r-e)/2) (6) with hh1|hh1
   ·rcases lt_or_ge (u/2) (5) with hh2|hh2
    ·linarith only[bad,h10,h11,h12,h16,h18,h19,h2,h20,h23,h3,h6,h9,hh1,hh2]
    ·rcases lt_or_ge (g/16) (2) with hh3|hh3
     ·rcases lt_or_ge (a/2) (1) with hh4|hh4
      ·rcases lt_or_ge k (12) with hh5|hh5
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h12,h13,h16,h17,h21,h25,hh0,hh1,hh2,hh3,hh5,hh6,hh7]
         ·linarith only[bad,h13,h14,h16,h17,h19,h21,h23,h4,h6,h9,hh0,hh2,hh3,hh4,hh7]
        ·linarith only[bad,h0,h10,h2,h23,h24,h25,h6,h9,hh0,hh6]
       ·rcases h26 with h26|h26
        ·rcases lt_or_ge w (22) with hh7|hh7
         ·linarith only[bad,h0,h1,h10,h19,h23,h26,h6,hh0,hh5,hh7]
         ·linarith only[bad,h1,h12,h13,h19,h25,h26,h6,hh1,hh3,hh5,hh7]
        ·linarith only[bad,h1,h12,h19,h20,h23,h24,h25,h26,h6,hh1,hh5]
      ·linarith only[bad,h12,h14,h16,h17,h19,h20,h21,h23,h24,h25,h6,h9,hh1,hh2,hh4]
     ·linarith only[h10,h12,h13,h23,h25,h3,h4,h6,hh1,hh3]
   ·rcases lt_or_ge k (11) with hh2|hh2
    ·linarith only[bad,h0,h10,h12,h19,h2,h23,h3,h5,h9,hh1,hh2]
    ·rcases lt_or_ge w (22) with hh3|hh3
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h1,h10,h12,h19,h22,h23,h5,hh1,hh2,hh3]
      ·rcases h26 with h26|h26
       ·linarith only[bad,h0,h1,h10,h12,h19,h22,h23,h26,hh1,hh2,hh3]
       ·rcases lt_or_ge (u/2) (5) with hh6|hh6
        ·linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h20,h23,h26,h6,h9,hh1,hh6]
        ·linarith only[bad,h0,h1,h12,h16,h17,h21,h22,h23,h26,h4,hh1,hh3,hh6]
     ·rcases lt_or_ge (g/16) (2) with hh4|hh4
      ·linarith only[bad,h0,h12,h13,h19,h2,h24,h5,h9,hh1,hh3,hh4]
      ·rcases lt_or_ge k (21) with hh5|hh5
       ·linarith only[bad,h10,h13,h19,h2,h23,h24,h3,h6,h9,hh4,hh5]
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·rcases lt_or_ge r (22) with hh7|hh7
         ·linarith only[h10,h13,h23,h24,h3,hh4,hh6,hh7]
         ·rcases lt_or_ge ((r-e)/2) (11) with hh8|hh8
          ·linarith only[h12,h6,hh7,hh8]
          ·rcases lt_or_ge k (22) with hh9|hh9
           ·linarith only[bad,h0,h10,h12,h19,h2,h23,h3,h9,hh7,hh8,hh9]
           ·rcases lt_or_ge (u/2) (11) with hh10|hh10
            ·rcases h26 with h26|h26
             ·linarith only[bad,h0,h10,h11,h16,h18,h19,h23,h26,h6,h9,hh10,hh9]
             ·linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h23,h24,h26,h6,h9,hh10,hh8]
            ·rcases lt_or_ge w (46) with hh12|hh12
             ·linarith only[bad,h0,h1,h10,h12,h16,h17,h21,h23,h24,h6,hh10,hh12,hh8]
             ·rcases lt_or_ge g (35) with hh13|hh13
              ·linarith only[bad,h0,h19,h2,h24,h25,h6,h9,hh12,hh13]
              ·rcases lt_or_ge (g/16) (3) with hh14|hh14
               ·linarith only[h13,hh13,hh14]
               ·rcases lt_or_ge ((r-e)/2) (16) with hh15|hh15
                ·linarith only[h10,h12,h13,h23,h25,h6,hh14,hh15,hh6]
                ·rcases lt_or_ge w (66) with hh16|hh16
                 ·linarith only[bad,h0,h10,h12,h19,h2,h23,h24,h6,h9,hh15,hh16]
                 ·rcases lt_or_ge (g/16) (4) with hh17|hh17
                  ·linarith only[bad,h0,h13,h19,h2,h24,h25,h6,h9,hh16,hh17]
                  ·linarith only[bad,h0,h10,h13,h19,h2,h23,h24,h25,h6,h9,hh17]
        ·linarith only[bad,h10,h19,h2,h23,h24,h3,h6,h9,hh5,hh6]
private theorem claimmany0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i+1*b-39*v+16*d+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h14 : 0 ≤ d-4*(d/4) ∧ 0 ≤ -(d-4*(d/4)) := by omega
 have h16 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h17 : 0 ≤ r+i-w := by omega
 have h19 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h21 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by omega
 have h23 : 0 ≤ w+2*k+3*i-3*v := by omega
 have h24 : 0 ≤ r-e := by omega
 have h25 : 0 ≤ r-2*v := by omega
 have h26 : 0 ≤ d+r+2*i-e ∨ 0 ≤ d+k+i := by omega
 have h28 : 0 ≤ k+w+i-v := by omega
 have h29 : 0 ≤ a*0+2*(a/2) := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-8)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d+(1)*(2*(a/2))) := by clear * - bad65;omega
 rcases lt_or_ge d (0) with hh0|hh0
 ·rcases lt_or_ge (d/4) (0) with hh1|hh1
  ·rcases h21 with h21|h21
   ·rcases h19 with h19|h19
    ·linarith only[bad,h0,h16,h17,h19,h2,h21,h24,h25,h29]
    ·linarith only[bad,h0,h16,h19,h2,h21,h25,h29,h6]
   ·rcases h26 with h26|h26
    ·rcases lt_or_ge i (1) with hh4|hh4
     ·linarith only[bad,h16,h2,h21,h23,h26,h29,h8,h9,hh4]
     ·linarith only[bad,h16,h2,h21,h26,h28,h29,h4,h8,hh4]
    ·linarith only[bad,h14,h16,h2,h21,h23,h26,h28,h29,h4,h6,hh1]
  ·linarith only[h14,hh0,hh1]
 ·linarith only[bad,h0,h16,h17,h2,h23,h24,h25,h29,h9,hh0]
private theorem claimmany1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i+1*b-39*v+16*d+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h12 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ g-32 := by omega
 have h19 : 0 ≤ r-g := by omega
 have h20 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-8)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d+(1)*(2*(a/2))) := by clear * - bad65;omega
 rcases h20 with h20|h20
 ·linarith only[bad,h0,h10,h12,h16,h17,h19,h2,h20,h4,h6,h9]
 ·linarith only[bad,h0,h10,h12,h16,h17,h2,h20,h4,h6,h8,h9]
private theorem claimmany2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i+1*b-39*v+16*d+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h19 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h20 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
 have h21 : 0 ≤ r+i-g+d := by omega
 have h22 : 0 ≤ d+r+2*i-g-e := by omega
 have h24 : 0 ≤ k+i-3*v := by omega
 have h25 : 0 ≤ 2*(a/2) := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-8)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d+(1)*(2*(a/2))) := by clear * - bad65;omega
 rcases h20 with h20|h20
 ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[h11,h6,h7,hh1]
  ·linarith only[bad,h11,h19,h2,h20,h21,h22,h24,h25,h9,hh1]
 ·linarith only[bad,h19,h2,h20,h21,h22,h24,h25,h4,h9]
private theorem claimmany3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i+1*b-39*v+16*d+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ g-32 := by omega
 have h19 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h20 : 0 ≤ 2*r+i-4*v-w := by omega
 have h21 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by omega
 have h29 : 0 ≤ 2*(a/2) := by omega
 have h30 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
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
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-8)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d+(1)*(2*(a/2))) := by clear * - bad65;omega
 rcases h30 with h30|h30
 ·rcases h25 with h25|h25|h25|h25|h25
  ·linarith only[bad,h0,h10,h17,h19,h2,h25,h29,h3,h30,h6,h9]
  ·rcases h24 with h24|h24|h24
   ·linarith only[bad,h0,h10,h17,h19,h2,h24,h29,h3,h30,h6,h9]
   ·linarith only[h24,h25]
   ·linarith only[bad,h0,h10,h17,h19,h2,h24,h29,h3,h30,h6,h9]
  ·linarith only[h16,h25]
  ·linarith only[bad,h0,h10,h16,h17,h19,h2,h25,h29,h3,h6,h9]
  ·linarith only[bad,h0,h16,h19,h2,h21,h25,h29,h3,h30,h6]
 ·rcases h24 with h24|h24|h24
  ·linarith only[bad,h0,h10,h17,h19,h2,h20,h21,h24,h29,h6,h9]
  ·linarith only[h24,h30]
  ·linarith only[h24,h30]
theorem frllmany65 (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i+1*b-39*v+16*((2:ℤ)^l*D)+1*(a-a%2):=by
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
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact claimmany0 st an dv16 te par dp g0 wi zero z3 zl
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact claimmany1 st an dv16 te par dp ge ve gr far fd wf wc
 ·exact claimmany2 st an dv16 te par dp ge ve kn vr lg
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
 exact claimmany3 st an dv16 te par dp ge ve wm wv va wp bl
end ProximityPrize.SubmissionBinaryLower.T60
