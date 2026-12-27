import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf3std64 (ft:Frame 3 0 i b v k r e w g a z u n D) :
  0≤5*k+10*r-5*e-4*w-5*g+19*i-19*v+5*D+4*(g-g%16):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩

 ·have h0: 0≤ i := by omega
  have h2: 0≤ b := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h7: 0≤ r := by omega
  have h8: 0≤ k+i := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h13: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have h18: 0≤ D+1 := by omega
  have h19: 0≤ g ∧ 0≤ -(g) := by omega
  have h20: 0≤ r+i-w := by omega
  have h21: 0≤ w ∨ 0≤ w+k := by omega
  have h22: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w := by omega
  have h24: 0≤ 1*D+k-r+w ∨ 0≤ 1*D-k+r-w := by omega
  by_contra! bad64
  have bad: 0≤ -1-((5)*k+(10)*r+(-5)*e+(-4)*w+(-5)*g+(19)*i+(-19)*v+(5)*(1*D)+(4)*(16*(g/16))) := by omega
  rcases lt_or_ge (g/16) (0) with hh1|hh1
  ·linarith only[h13,h19,hh1]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[h11,h6,h7,hh2]
   ·rcases h24 with h24|h24
    ·rcases h22 with h22|h22
     ·linarith only[bad,h0,h11,h19,h20,h22,h24,h7,hh1,hh2]
     ·linarith only[bad,h0,h19,h22,h24,h4,h6,hh1]
    ·rcases h21 with h21|h21
     ·linarith only[bad,h0,h11,h19,h2,h21,h24,h8,h9,hh1,hh2]
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h11,h19,h2,h21,h22,h24,h9,hh1,hh2]
      ·linarith only[bad,h0,h18,h19,h2,h22,h24,h4,h6,h9,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i := by omega
  have h2: 0≤ b := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h11: 0≤ z := by omega
  have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h14: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
  have h18: 0≤ D+u-2*(u/2) := by omega
  have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
  have h20: 0≤ D+1 := by omega
  have h21: 0≤ g-8 := by omega
  have h22: 0≤ z ∧ 0≤ -(z) := by omega
  have h24: 0≤ r-g := by omega
  have h28: 0≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad: 0≤ -1-((5)*k+(10)*r+(-5)*e+(-4)*w+(-5)*g+(19)*i+(-19)*v+(5)*(1*D)+(4)*(16*(g/16))) := by omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h14,h21,hh0]
  ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
   ·linarith only[h12,h21,h24,h6,hh2]
   ·rcases lt_or_ge (u/2) (10) with hh3|hh3
    ·linarith only[bad,h0,h11,h12,h17,h19,h2,h20,h24,h4,h6,h9,hh0,hh2,hh3]
    ·linarith only[bad,h0,h17,h18,h2,h20,h22,h24,h28,h4,h6,h9,hh0,hh3]
 ·have h0: 0≤ i := by omega
  have h2: 0≤ b := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h7: 0≤ r := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h14: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have h21: 0≤ g-8 := by omega
  have h23: 0≤ -v ∨ 0≤ e-1 := by omega
  have h24: 0≤ k-r+w ∧ 0≤ -(k-r+w) := by omega
  have h27: 0≤ -v ∨ 0≤ r-2 := by omega
  have h29: 0≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad: 0≤ -1-((5)*k+(10)*r+(-5)*e+(-4)*w+(-5)*g+(19)*i+(-19)*v+(5)*(1*D)+(4)*(16*(g/16))) := by omega
  rcases lt_or_ge (g/16) (0) with hh1|hh1
  ·linarith only[h14,h21,hh1]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[h12,h6,h7,hh2]
   ·rcases lt_or_ge w (1) with hh3|hh3
    ·rcases h23 with h23|h23
     ·linarith only[bad,h0,h12,h2,h23,h29,h9,hh1,hh2,hh3]
     ·rcases h27 with h27|h27
      ·linarith only[bad,h0,h12,h23,h24,h27,h29,hh1,hh2,hh3]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[h12,h27,h6,hh6]
       ·linarith only[bad,h0,h12,h23,h24,h29,h4,hh1,hh3,hh6]
    ·linarith only[bad,h12,h2,h24,h29,h4,h6,h9,hh1,hh2,hh3]
 ·have h0: 0≤ i := by omega
  have h2: 0≤ b := by omega
  have h3: 0≤ v := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h10: 0≤ a := by omega
  have h11: 0≤ z := by omega
  have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h13: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)) := by omega
  have h14: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
  have h18: 0≤ D+u-2*(u/2) := by omega
  have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
  have h20: 0≤ D+1 := by omega
  have h21: 0≤ g-8 := by omega
  have h22: 0≤ z ∧ 0≤ -(z) := by omega
  have h23: 0≤ -v ∨ 0≤ e-1 := by omega
  have h24: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
  have h25: 0≤ 2*r+i-4*v-w := by omega
  have h26: 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by omega
  by_contra! bad64
  have bad: 0≤ -1-((5)*k+(10)*r+(-5)*e+(-4)*w+(-5)*g+(19)*i+(-19)*v+(5)*(1*D)+(4)*(16*(g/16))) := by omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h14,h21,hh0]
  ·rcases lt_or_ge (u/2) (6) with hh1|hh1
   ·rcases lt_or_ge i (1) with hh2|hh2
    ·rcases lt_or_ge r (6) with hh3|hh3
     ·linarith only[h10,h21,h24,h25,h3,hh2,hh3]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases lt_or_ge w (12) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·linarith only[h12,h6,hh3,hh6]
        ·rcases lt_or_ge k (6) with hh7|hh7
         ·linarith only[bad,h10,h12,h2,h20,h24,h3,h9,hh0,hh2,hh3,hh6,hh7]
         ·rcases h23 with h23|h23
          ·linarith only[bad,h0,h12,h13,h20,h23,hh0,hh3,hh4,hh5,hh6,hh7]
          ·rcases h27 with h27|h27
           ·linarith only[bad,h0,h12,h13,h20,h23,h27,hh0,hh4,hh5,hh6,hh7]
           ·rcases lt_or_ge (u/2) (5) with hh10|hh10
            ·linarith only[bad,h0,h11,h12,h17,h19,h2,h20,h21,h24,h27,h6,h9,hh0,hh10,hh6]
            ·linarith only[bad,h0,h12,h13,h17,h18,h22,h23,h24,h25,h27,hh0,hh10,hh4,hh6]
       ·linarith only[bad,h11,h13,h17,h19,h2,h20,h3,h6,h9,hh0,hh1,hh2,hh4,hh5]
      ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h6,h9,hh1,hh4]
    ·rcases lt_or_ge k (5) with hh3|hh3
     ·rcases lt_or_ge (u/2) (5) with hh4|hh4
      ·linarith only[bad,h10,h11,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh2,hh4]
      ·linarith only[bad,h10,h17,h18,h2,h22,h24,h25,h3,h4,h6,h9,hh0,hh3,hh4]
     ·linarith only[bad,h10,h11,h17,h19,h20,h24,h25,h4,h6,hh0,hh1,hh2,hh3]
   ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
    ·linarith only[bad,h10,h12,h17,h18,h21,h22,h24,h25,h3,h6,hh0,hh1,hh2]
    ·rcases lt_or_ge g (9) with hh3|hh3
     ·linarith only[bad,h0,h12,h17,h18,h22,h25,h26,h6,hh0,hh1,hh2,hh3]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·linarith only[h13,hh3,hh4]
      ·rcases lt_or_ge (g/16) (1) with hh6|hh6
       ·linarith only[h13,h14,hh4,hh6]
       ·linarith only[bad,h0,h10,h14,h2,h20,h24,h25,h26,h6,h9,hh6]
end ProximityPrize.SubmissionBinaryLower.T60
