import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzhnilnew66 (ft:Frame j 0 i b v k r e w g a z u n D)
  (hj:7 ≤ j) (tw:(e+u)%4=0) :
  0 ≤ 1*k+4*r-2*e-1*w-2*g+6*i-6*v+2*D:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have g16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul] at ord cs
 clear gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h15 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h19 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ -((k-r+w)+e-4*((k-r+w+e)/4)) := by clear * - tw ord z4;omega
  have h20 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h21 : 0 ≤ r+i-w := by omega
  have h22 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h25 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(1*k+4*r-2*e-1*w-2*g+6*i-6*v+2*D) := by clear * - bad64;omega
  rcases h23 with h23|h23
  ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh2|hh2
   ·rcases h25 with h25|h25
    ·linarith only[bad,h0,h11,h15,h19,h20,h21,h23,h25,h7,hh2]
    ·rcases h22 with h22|h22
     ·linarith only[bad,h0,h11,h15,h2,h20,h22,h25,h9]
     ·linarith only[bad,h0,h11,h15,h2,h20,h22,h23,h25,h9]
   ·linarith only[bad,h0,h11,h15,h18,h19,h20,h21,h23,hh2]
  ·linarith only[bad,h0,h18,h2,h20,h23,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ g-16 := by omega
  have h22 : 0 ≤ r-g := by omega
  have h26 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(1*k+4*r-2*e-1*w-2*g+6*i-6*v+2*D) := by clear * - bad64;omega
  linarith only[bad,h0,h18,h2,h20,h22,h26,h4,h6,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h15 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h19 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ -((k-r+w)+e-4*((k-r+w+e)/4)) := by clear * - tw ord z4;omega
  have h21 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h22 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h26 : 0 ≤ r+i-g+D := by change g-D ≤ r+i at lg;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(1*k+4*r-2*e-1*w-2*g+6*i-6*v+2*D) := by clear * - bad64;omega
  rcases lt_or_ge ((k-r+w+e)/4) (1) with hh2|hh2
  ·rcases h21 with h21|h21
   ·linarith only[bad,h0,h11,h15,h19,h2,h21,h26,h9,hh2]
   ·linarith only[h15,h19,h21,h22,hh2]
  ·linarith only[h15,h19,h22,h6,hh2]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h16 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord z4;omega
  have h17 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h19 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ -((k-r+w)+e-4*((k-r+w+e)/4)) := by clear * - tw ord z4;omega
  have h22 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h23 : 0 ≤ 2*r+i-4*v-w := by omega
  have h24 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(1*k+4*r-2*e-1*w-2*g+6*i-6*v+2*D) := by clear * - bad64;omega
  rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh2|hh2
  ·rcases lt_or_ge (k-r) (2) with hh4|hh4
   ·rcases lt_or_ge (3*r-2*g-e) (0) with hh5|hh5
    ·rcases lt_or_ge (3*((r-e)/2)-g) (-1) with hh7|hh7
     ·rcases lt_or_ge (((k-r+w)/2)-r) (0) with hh8|hh8
      ·linarith only[bad,h10,h12,h15,h17,h18,h2,h22,h3,h6,h9,hh7,hh8]
      ·linarith only[bad,h10,h12,h15,h16,h18,h22,h23,h3,h6,hh7,hh8]
     ·linarith only[h12,h17,h19,hh2,hh5,hh7]
    ·rcases lt_or_ge (2*((k-r+w+e)/4)-r) (1) with hh6|hh6
     ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with hh7|hh7
      ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh9|hh9
       ·linarith only[bad,h0,h10,h15,h18,h19,h2,h22,h4,h6,h9,hh9]
       ·rcases h25 with h25|h25
        ·linarith only[bad,h0,h12,h15,h17,h18,h19,h2,h25,h9,hh2,hh7,hh9]
        ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (1) with hh11|hh11
         ·linarith only[bad,h0,h15,h18,h19,h2,h22,h25,h4,h6,h9,hh11]
         ·linarith only[bad,h0,h12,h15,h18,h19,h22,h23,h25,h6,hh11,hh7]
      ·linarith only[h12,h6,hh6,hh7]
     ·linarith only[bad,h15,h18,h19,h23,h24,h6,hh4,hh5,hh6]
   ·rcases h25 with h25|h25
    ·rcases lt_or_ge (3*((r-e)/2)-g) (-1) with hh6|hh6
     ·linarith only[bad,h10,h12,h18,h22,h23,h3,h6,hh4,hh6]
     ·linarith only[bad,h0,h12,h17,h18,h19,h24,h25,hh2,hh4,hh6]
    ·linarith only[bad,h0,h18,h22,h23,h24,h25,h6,hh4]
  ·linarith only[bad,h0,h10,h16,h19,h2,h22,h23,h3,h9,hh2]
end ProximityPrize.SubmissionBinaryLower.T60
