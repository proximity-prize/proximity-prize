import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzhlastnew66 (ft:Frame j 0 i b v k r e w g a z u n D)
  (hj:7 ≤ j)
  (tw:(e+u)%4 ≤ 1) (hb:128 ≤ h) (lower:g ≤ 0∨h ≤ g) (upper:g ≤ h∨2*h ≤ g)
  (hh:8*d=h)
  (yl:-d-(e+u)%2 ≤ y) (ny:u=0 → 0<n → n-d-(n+e)%2 ≤ y)
  (zy:g=0 → (0 ≤ e+u-z → -(e+u-z) ≤ y) ∧ (e+u-z<0 → e+u-z-2 ≤ y)) :
  0 ≤ 16*k+16*r-7*e-4*w-15*g+28*i-39*v+9*D+7*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have g16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul] at ord cs
 clear gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have zy₀:=zy g0
  have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h23 : 0 ≤ -(k-r+w)-e-1 ∨ 0 ≤ y+(k-r+w)+e := by omega
  have h24 : 0 ≤ (k-r+w)+e ∨ 0 ≤ y-(k-r+w)-e+2 := by omega
  have h25 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h26 : 0 ≤ r+i-w := by omega
  have h27 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h28 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h29 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by omega
  have h30 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(16*k+16*r-7*e-4*w-15*g+28*i-39*v+9*D+7*y) := by clear * - bad64;omega
  rcases h30 with h30|h30
  ·rcases h23 with h23|h23
   ·rcases h24 with h24|h24
    ·linarith only[h23,h24]
    ·rcases h28 with h28|h28
     ·rcases h27 with h27|h27
      ·linarith only[bad,h15,h23,h24,h25,h27,h28,h30,h5,h7,h8]
      ·linarith only[bad,h0,h15,h2,h23,h24,h25,h27,h28,h30,h5,h9]
     ·linarith only[bad,h0,h15,h2,h24,h25,h28,h30,h4,h8,h9]
   ·rcases h28 with h28|h28
    ·rcases lt_or_ge r (1) with hh4|hh4
     ·linarith only[bad,h0,h11,h15,h23,h25,h26,h28,h30,hh4]
     ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh5|hh5
      ·linarith only[bad,h0,h11,h15,h19,h2,h23,h25,h28,h30,h9,hh4,hh5]
      ·linarith only[bad,h0,h11,h15,h18,h19,h23,h25,h26,h28,h6,hh5]
    ·linarith only[bad,h0,h15,h23,h25,h28,h30,h4,h6]
  ·rcases h23 with h23|h23
   ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh4|hh4
    ·rcases h27 with h27|h27
     ·rcases h24 with h24|h24
      ·linarith only[h23,h24]
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·linarith only[bad,h15,h18,h19,h2,h24,h25,h27,h5,h8,h9,hh4,hh7]
       ·linarith only[bad,h15,h18,h19,h24,h25,h27,h4,h5,h8,hh4,hh7]
     ·rcases h24 with h24|h24
      ·linarith only[h23,h24]
      ·rcases h29 with h29|h29|h29
       ·linarith only[bad,h0,h15,h18,h19,h2,h24,h25,h27,h29,h5,h9,hh4]
       ·linarith only[bad,h15,h18,h19,h2,h24,h25,h27,h29,h4,h5,h9,hh4]
       ·linarith only[bad,h0,h15,h18,h19,h2,h24,h25,h29,h4,h5,h9,hh4]
    ·linarith only[h19,h23,hh4]
   ·rcases h28 with h28|h28
    ·linarith only[bad,h0,h11,h15,h2,h23,h25,h28,h30,h8,h9]
    ·linarith only[bad,h0,h15,h18,h2,h23,h25,h28,h30,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h21 : 0 ≤ 8*d-h ∧ 0 ≤ -(8*d-h) := by omega
  have h23 : 0 ≤ g-h := by omega
  have h24 : 0 ≤ g-128 := by omega
  have h27 : 0 ≤ y+d+1 := by omega
  have h30 : 0 ≤ r-g := by omega
  have h31 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(16*k+16*r-7*e-4*w-15*g+28*i-39*v+9*D+7*y) := by clear * - bad64;omega
  rcases h31 with h31|h31
  ·linarith only[bad,h0,h18,h2,h21,h23,h24,h27,h30,h31,h4,h6,h9]
  ·linarith only[bad,h0,h18,h2,h21,h23,h24,h27,h31,h4,h6,h8,h9]
 ·have ny₀:=ny un np
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h21 : 0 ≤ 8*d-h ∧ 0 ≤ -(8*d-h) := by omega
  have h23 : 0 ≤ g-h := by omega
  have h24 : 0 ≤ g-128 := by omega
  have h28 : 0 ≤ n+e-2*((n+e)/2) ∧ 0 ≤ 1-n-e+2*((n+e)/2) := by omega
  have h29 : 0 ≤ y+d+e-2*((n+e)/2) := by omega
  have h32 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h34 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h35 : 0 ≤ n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by omega
  have h36 : 0 ≤ r+i-g+D := by change g-D ≤ r+i at lg;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(16*k+16*r-7*e-4*w-15*g+28*i-39*v+9*D+7*y) := by clear * - bad64;omega
  rcases h35 with h35|h35
  ·linarith only[bad,h10,h18,h2,h21,h23,h24,h28,h29,h3,h32,h35,h36,h4,h6,h9]
  ·rcases h34 with h34|h34
   ·linarith only[bad,h11,h2,h21,h23,h24,h28,h29,h32,h34,h35,h36,h4,h6,h9]
   ·linarith only[bad,h0,h2,h21,h23,h24,h28,h29,h32,h34,h35,h36,h4,h6,h9]
 ·have h2 : 0 ≤ b := by clear * - bn;omega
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
  have h21 : 0 ≤ 8*d-h ∧ 0 ≤ -(8*d-h) := by omega
  have h23 : 0 ≤ g-h := by omega
  have h24 : 0 ≤ g-128 := by omega
  have h27 : 0 ≤ y+d+1 := by omega
  have h30 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h31 : 0 ≤ 2*r+i-4*v-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(16*k+16*r-7*e-4*w-15*g+28*i-39*v+9*D+7*y) := by clear * - bad64;omega
  rcases lt_or_ge ((k-r+w)-2*r) (-2) with hh0|hh0
  ·linarith only[bad,h10,h15,h18,h2,h21,h23,h24,h27,h30,h31,h6,h9,hh0]
  ·rcases lt_or_ge (((k-r+w)/2)-r) (-1) with hh1|hh1
   ·linarith only[h17,hh0,hh1]
   ·rcases lt_or_ge (((k-r+w+e)/4)+((r-e)/2)-((k-r+w)/2)) (1) with hh2|hh2
    ·rcases lt_or_ge (((k-r+w)/2)-r) (0) with hh3|hh3
     ·linarith only[bad,h10,h12,h15,h16,h19,h2,h21,h23,h24,h27,h30,h31,h6,h9,hh2,hh3]
     ·linarith only[bad,h10,h15,h16,h2,h21,h23,h24,h27,h3,h30,h31,h6,h9,hh3]
    ·linarith only[h12,h17,h19,h5,hh1,hh2]
end ProximityPrize.SubmissionBinaryLower.T60
