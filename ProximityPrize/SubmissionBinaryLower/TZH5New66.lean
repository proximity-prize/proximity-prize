import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzh5new66 (ft:Frame 5 0 i b v k r e w g a z u n D)
  (tw:(e+u)%4 ≤ 1) (hc:c=g-g%64) :
  0 ≤ 45*k+78*r-33*e-28*w-45*g+139*i+5*b-149*v+45*D+1*c:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h15 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ c-64*(g/64) ∧ 0 ≤ -(c-64*(g/64)) := by omega
  have h21 : 0 ≤ g-64*(g/64) ∧ 0 ≤ 63+64*(g/64)-g := by omega
  have h22 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h23 : 0 ≤ r+i-w := by omega
  have h24 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h27 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(45*k+78*r-33*e-28*w-45*g+139*i+5*b-149*v+45*D+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (g/64) (0) with hh2|hh2
  ·linarith only[h21,h22,hh2]
  ·rcases h25 with h25|h25
   ·rcases h27 with h27|h27
    ·linarith only[bad,h0,h11,h15,h2,h20,h22,h23,h25,h27,h7,hh2]
    ·rcases h24 with h24|h24
     ·linarith only[bad,h0,h11,h15,h2,h20,h22,h24,h27,h8,h9,hh2]
     ·linarith only[bad,h0,h11,h15,h2,h20,h22,h24,h25,h27,h9,hh2]
   ·linarith only[bad,h0,h18,h2,h20,h22,h25,h4,h6,h9,hh2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ c-64*(g/64) ∧ 0 ≤ -(c-64*(g/64)) := by omega
  have h21 : 0 ≤ g-64*(g/64) ∧ 0 ≤ 63+64*(g/64)-g := by omega
  have h22 : 0 ≤ g-32 := by omega
  have h24 : 0 ≤ r-g := by omega
  have h28 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(45*k+78*r-33*e-28*w-45*g+139*i+5*b-149*v+45*D+1*c) := by clear * - bad64;omega
  linarith only[bad,h0,h18,h2,h20,h21,h22,h24,h28,h4,h6,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h20 : 0 ≤ c-64*(g/64) ∧ 0 ≤ -(c-64*(g/64)) := by omega
  have h21 : 0 ≤ g-64*(g/64) ∧ 0 ≤ 63+64*(g/64)-g := by omega
  have h22 : 0 ≤ g-32 := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h26 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h28 : 0 ≤ r+i-g+D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(45*k+78*r-33*e-28*w-45*g+139*i+5*b-149*v+45*D+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (g/64) (0) with hh1|hh1
  ·linarith only[h21,h22,hh1]
  ·rcases h23 with h23|h23
   ·rcases lt_or_ge w (1) with hh4|hh4
    ·linarith only[bad,h0,h11,h2,h20,h23,h28,h9,hh1,hh4]
    ·linarith only[bad,h11,h2,h20,h23,h24,h28,h6,h9,hh1,hh4]
   ·rcases lt_or_ge k (1) with hh6|hh6
    ·rcases h26 with h26|h26
     ·linarith only[bad,h11,h2,h20,h23,h24,h26,h28,h9,hh1,hh6]
     ·linarith only[bad,h2,h20,h24,h26,h28,h4,h6,h9,hh1,hh6]
    ·rcases h26 with h26|h26
     ·linarith only[bad,h0,h11,h2,h20,h24,h26,h28,h6,hh1,hh6]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
      ·linarith only[h12,h26,h6,hh8]
      ·linarith only[bad,h0,h12,h2,h20,h24,h28,h4,h6,h9,hh1,hh8]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h16 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h17 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h19 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h20 : 0 ≤ c-64*(g/64) ∧ 0 ≤ -(c-64*(g/64)) := by omega
  have h21 : 0 ≤ g-64*(g/64) ∧ 0 ≤ 63+64*(g/64)-g := by omega
  have h22 : 0 ≤ g-32 := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(45*k+78*r-33*e-28*w-45*g+139*i+5*b-149*v+45*D+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (((k-r+w)/2)-r) (1) with hh1|hh1
  ·rcases lt_or_ge ((g/32)-2*(g/64)) (2) with hh2|hh2
   ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh4|hh4
    ·linarith only[bad,h0,h10,h13,h15,h18,h19,h2,h20,h22,h24,h3,h5,h9,hh2,hh4]
    ·rcases lt_or_ge (((k-r+w)/2)-r) (0) with hh5|hh5
     ·rcases lt_or_ge (2*((k-r+w+e)/4)-r) (0) with hh6|hh6
      ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh7|hh7
       ·rcases lt_or_ge (3*((k-r+w)/2)-2*g) (-3) with hh8|hh8
        ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh9|hh9
         ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with hh10|hh10
          ·linarith only[bad,h0,h10,h12,h13,h15,h17,h18,h19,h2,h20,h24,h4,h9,hh10,hh2,hh4,hh9]
          ·linarith only[bad,h10,h12,h13,h15,h17,h18,h2,h20,h24,h3,h6,h9,hh10,hh2,hh4,hh7,hh9]
         ·linarith only[bad,h0,h10,h13,h15,h17,h18,h19,h2,h20,h24,h3,h9,hh2,hh4,hh8,hh9]
        ·rcases h27 with h27|h27
         ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh10|hh10
          ·linarith only[hh10,hh7,hh8]
          ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (0) with hh11|hh11
           ·linarith only[bad,h0,h12,h13,h15,h16,h18,h19,h2,h20,h27,h5,h9,hh11,hh2,hh4,hh8]
           ·linarith only[bad,h10,h12,h13,h15,h16,h19,h2,h20,h24,h3,h9,hh10,hh11,hh2,hh4,hh6,hh7]
         ·linarith only[bad,h0,h13,h15,h18,h19,h2,h20,h24,h27,h3,h5,h9,hh2,hh4,hh7]
       ·rcases lt_or_ge (a/2) (1) with hh9|hh9
        ·rcases lt_or_ge (g/32) (2) with hh10|hh10
         ·linarith only[bad,h0,h13,h14,h15,h18,h19,h2,h20,h24,h25,h6,hh10,hh2,hh4,hh6,hh9]
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h13,h14,h18,h2,h20,h24,h27,h6,h9,hh10,hh2,hh6,hh7,hh9]
          ·rcases lt_or_ge (k-r) (0) with hh12|hh12
           ·linarith only[bad,h0,h13,h18,h2,h20,h24,h27,h6,h9,hh10,hh12,hh2,hh6,hh7]
           ·rcases lt_or_ge (v) (1) with hh13|hh13
            ·linarith only[bad,h0,h13,h15,h18,h19,h2,h20,h6,hh10,hh12,hh13,hh2,hh6,hh7]
            ·linarith only[bad,h0,h13,h18,h2,h20,h24,h25,h27,h6,h9,hh10,hh13,hh2]
        ·rcases lt_or_ge (3*r-2*g-e) (3) with hh10|hh10
         ·linarith only[bad,h13,h14,h15,h18,h19,h2,h20,h24,h3,h6,h9,hh10,hh2,hh4,hh6,hh9]
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h13,h18,h2,h20,h26,h27,h6,h9,hh10,hh2,hh4,hh6]
          ·linarith only[h14,h27,hh9]
      ·rcases lt_or_ge (((k-r+w+e)/4)-((r-e)/2)) (1) with hh7|hh7
       ·linarith only[h12,h17,h19,hh5,hh6,hh7]
       ·linarith only[h12,h17,h19,h6,hh5,hh7]
     ·rcases lt_or_ge (3*r-2*g-e) (-1) with hh6|hh6
      ·linarith only[bad,h10,h13,h15,h16,h2,h20,h22,h24,h25,h3,h6,hh2,hh5,hh6]
      ·rcases lt_or_ge (g/32) (2) with hh8|hh8
       ·rcases lt_or_ge (2*((k-r+w+e)/4)-r) (1) with hh9|hh9
        ·linarith only[bad,h0,h13,h15,h16,h2,h20,h25,h26,h6,hh2,hh4,hh5,hh8,hh9]
        ·rcases lt_or_ge r (22) with hh10|hh10
         ·linarith only[h17,h19,h22,hh1,hh10,hh6,hh9]
         ·linarith only[bad,h0,h13,h15,h16,h2,h20,h25,h26,h6,hh10,hh2,hh5,hh8]
       ·rcases lt_or_ge (g/64) (1) with hh9|hh9
        ·linarith only[hh2,hh8,hh9]
        ·rcases lt_or_ge (3*((r-e)/2)-g) (-1) with hh10|hh10
         ·linarith only[h12,h6,hh10,hh6]
         ·linarith only[bad,h0,h10,h12,h13,h15,h16,h2,h20,h24,h25,h3,hh10,hh2,hh5,hh9]
   ·linarith only[h13,h21,hh2]
  ·linarith only[bad,h0,h10,h15,h16,h2,h20,h21,h22,h24,h25,h26,h3,hh1]
end ProximityPrize.SubmissionBinaryLower.T60
