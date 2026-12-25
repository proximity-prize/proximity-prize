import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzhfirstnew66 (ft:Frame j 0 i b v k r e w g a z u n D)
  (hj:7 ≤ j)
  (tw:(e+u)%4 ≤ 1) (hb:128 ≤ h) (lower:g ≤ 0∨h ≤ g) (upper:g ≤ h∨2*h ≤ g)
  (hh:4*d=h) (cn:0 ≤ c) (cg:g-h ≤ c)
  (yl:-((e+u)%2) ≤ y) (pay:g=h → g+d+2 ≤ e+u → g+2*d ≤ y+e+u) :
  0 ≤ 13*k+19*r-8*e-8*w-11*g+35*i+6*b-39*v+11*D+1*c+2*y:=by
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
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h15 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h19 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord z4;omega
  have h22 : 0 ≤ c := by omega
  have h24 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h25 : 0 ≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  have h26 : 0 ≤ y+1 := by omega
  have h27 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h28 : 0 ≤ r+i-w := by omega
  have h30 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h32 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(13*k+19*r-8*e-8*w-11*g+35*i+6*b-39*v+11*D+1*c+2*y) := by clear * - bad64;omega
  rcases h30 with h30|h30
  ·rcases lt_or_ge k (1) with hh2|hh2
   ·rcases lt_or_ge w (-1) with hh3|hh3
    ·linarith only[bad,h0,h11,h18,h2,h22,h26,h27,h30,h7,h8,hh3]
    ·rcases lt_or_ge (k-r+w) (-1) with hh4|hh4
     ·linarith only[bad,h0,h11,h15,h18,h2,h22,h26,h27,h30,h8,hh3,hh4]
     ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh5|hh5
      ·linarith only[h19,h5,hh4,hh5]
      ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh6|hh6
       ·linarith only[h19,h24,hh5,hh6]
       ·rcases h32 with h32|h32
        ·linarith only[bad,h11,h15,h2,h22,h25,h27,h28,h30,h32,h7,h9,hh2,hh6]
        ·linarith only[bad,h0,h11,h15,h2,h22,h24,h25,h27,h30,h32,h9,hh6]
   ·linarith only[bad,h0,h11,h18,h2,h22,h26,h27,h28,h30,h7,hh2]
  ·linarith only[bad,h0,h18,h2,h22,h26,h27,h30,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h22 : 0 ≤ c := by omega
  have h26 : 0 ≤ g-128 := by omega
  have h29 : 0 ≤ y+1 := by omega
  have h33 : 0 ≤ r-g := by omega
  have h37 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(13*k+19*r-8*e-8*w-11*g+35*i+6*b-39*v+11*D+1*c+2*y) := by clear * - bad64;omega
  linarith only[bad,h0,h18,h2,h22,h26,h29,h33,h37,h4,h6,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h22 : 0 ≤ c := by omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h28 : 0 ≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  have h29 : 0 ≤ y+1 := by omega
  have h33 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h35 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h37 : 0 ≤ r+i-g+D := by change g-D ≤ r+i at lg;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(13*k+19*r-8*e-8*w-11*g+35*i+6*b-39*v+11*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge ((k-r+w+e)/2) (0) with hh2|hh2
  ·linarith only[h15,h27,h33,h5,hh2]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
   ·rcases lt_or_ge i (1) with hh5|hh5
    ·rcases lt_or_ge w (1) with hh6|hh6
     ·rcases h35 with h35|h35
      ·linarith only[bad,h0,h11,h15,h2,h22,h28,h35,h37,h9,hh2,hh6]
      ·linarith only[h12,h35,h6,hh4]
     ·linarith only[h12,h2,h3,h33,h6,h9,hh4,hh5,hh6]
    ·linarith only[bad,h11,h2,h22,h29,h33,h37,h4,h6,h9,hh5]
   ·linarith only[bad,h0,h12,h2,h22,h29,h33,h37,h4,h6,h9,hh4]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h16 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord z4;omega
  have h17 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h19 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord z4;omega
  have h20 : 0 ≤ h-128 := by omega
  have h21 : 0 ≤ 4*d-h ∧ 0 ≤ -(4*d-h) := by omega
  have h22 : 0 ≤ c := by omega
  have h23 : 0 ≤ c+h-g := by omega
  have h25 : 0 ≤ g-h := by omega
  have h26 : 0 ≤ g-128 := by omega
  have h29 : 0 ≤ y+1 := by omega
  have h30 : 0 ≤ g-2*h ∨ 0 ≤ g+d+1-e-(k-r+w) ∨ 0 ≤ y+(k-r+w)+e-g-2*d := by omega
  have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h34 : 0 ≤ 2*r+i-4*v-w := by omega
  have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h36 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(13*k+19*r-8*e-8*w-11*g+35*i+6*b-39*v+11*D+1*c+2*y) := by clear * - bad64;omega
  rcases h30 with h30|h30|h30
  ·linarith only[bad,h0,h10,h18,h2,h20,h23,h29,h30,h33,h34,h35,h6,h9]
  ·linarith only[bad,h0,h10,h15,h18,h2,h21,h22,h25,h26,h29,h3,h30,h33,h5,h9]
  ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh1|hh1
   ·rcases lt_or_ge (((k-r+w)/2)-r) (1) with hh2|hh2
    ·rcases lt_or_ge (3*((k-r+w)/2)-2*g) (-4) with hh3|hh3
     ·linarith only[bad,h0,h10,h15,h17,h18,h2,h21,h23,h3,h30,h33,h6,h9,hh3]
     ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh4|hh4
      ·linarith only[hh1,hh3,hh4]
      ·rcases lt_or_ge (3*k-2*g) (1) with hh5|hh5
       ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with hh7|hh7
        ·linarith only[bad,h0,h12,h15,h17,h18,h19,h2,h21,h23,h30,h9,hh1,hh4,hh5,hh7]
        ·rcases lt_or_ge (3*(k-r+w)-4*g) (2) with hh8|hh8
         ·linarith only[bad,h10,h12,h15,h18,h19,h2,h21,h23,h3,h30,h33,h34,h6,hh7,hh8]
         ·linarith only[bad,h12,h15,h18,h19,h2,h21,h23,h3,h30,h34,h6,hh5,hh7,hh8]
       ·rcases lt_or_ge (3*r-2*g-e) (1) with hh6|hh6
        ·rcases lt_or_ge (3*((r-e)/2)-g) (-1) with hh9|hh9
         ·linarith only[h10,h12,h15,h17,h33,h6,hh2,hh5,hh9]
         ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (1) with hh10|hh10
          ·linarith only[h10,h15,h17,h33,h6,hh1,hh10,hh5,hh6]
          ·rcases lt_or_ge (2*((k-r+w+e)/4)-r) (1) with hh11|hh11
           ·linarith only[h6,hh10,hh11,hh6]
           ·rcases h36 with h36|h36
            ·linarith only[bad,h0,h12,h15,h17,h18,h19,h2,h21,h23,h30,h35,h36,hh1,hh11,hh9]
            ·linarith only[bad,h12,h15,h18,h19,h2,h21,h23,h30,h33,h34,h35,h36,h6,hh11,hh9]
        ·rcases lt_or_ge (3*((r-e)/2)-g) (0) with hh7|hh7
         ·linarith only[h12,h6,hh6,hh7]
         ·rcases lt_or_ge (k+2*r-2*g) (3) with hh8|hh8
          ·linarith only[h12,h17,h19,hh1,hh5,hh7,hh8]
          ·rcases h36 with h36|h36
           ·linarith only[bad,h0,h15,h18,h2,h21,h23,h30,h35,h36,h6,h9,hh8]
           ·rcases lt_or_ge (v) (1) with hh10|hh10
            ·linarith only[bad,h0,h12,h15,h18,h2,h21,h23,h30,h33,h36,h6,hh10,hh7,hh8]
            ·linarith only[bad,h0,h15,h18,h2,h21,h23,h30,h33,h34,h36,h6,h9,hh10]
    ·linarith only[bad,h10,h15,h16,h2,h21,h23,h3,h30,h33,h34,h35,hh2]
   ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-1) with hh2|hh2
    ·linarith only[bad,h0,h10,h15,h18,h19,h2,h21,h23,h3,h30,h33,h5,h9,hh2]
    ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with hh3|hh3
     ·linarith only[bad,h0,h12,h15,h18,h19,h2,h21,h23,h30,h34,h5,h9,hh2,hh3]
     ·rcases lt_or_ge (e+(k-r+w)-4*((k-r+w+e)/4)) (1) with hh4|hh4
      ·linarith only[bad,h0,h10,h15,h16,h2,h21,h23,h3,h30,h33,h34,h5,h9,hh1,hh4]
      ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with hh9|hh9
       ·rcases lt_or_ge ((k-r+w)-4*((k-r+w+e)/4)) (1) with hh10|hh10
        ·rcases h36 with h36|h36
         ·linarith only[bad,h0,h10,h12,h15,h16,h2,h21,h23,h30,h33,h36,h9,hh1,hh10,hh4,hh9]
         ·linarith only[bad,h0,h12,h15,h16,h19,h2,h21,h23,h30,h33,h34,h36,h9,hh1,hh10,hh9]
        ·linarith only[bad,h0,h10,h12,h15,h18,h19,h2,h21,h23,h3,h30,h33,h34,hh10,hh3]
       ·linarith only[bad,h10,h12,h15,h16,h2,h21,h23,h3,h30,h33,h34,h35,h6,hh1,hh9]
end ProximityPrize.SubmissionBinaryLower.T60
