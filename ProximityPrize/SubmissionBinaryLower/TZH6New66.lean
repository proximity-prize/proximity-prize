import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzh6new66 (ft:Frame 6 0 i b v k r e w g a z u n D)
  (tw:(e+u)%4 ≤ 1) (hc:c=g-g%128) :
  0 ≤ 17*k+30*r-13*e-11*w-17*g+66*i-5*b-56*v+17*D+1*(a-a%2)+1*c:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ c-128*(g/128) ∧ 0 ≤ -(c-128*(g/128)) := by omega
  have h21 : 0 ≤ g-128*(g/128) ∧ 0 ≤ 127+128*(g/128)-g := by omega
  have h22 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h23 : 0 ≤ r+i-w := by omega
  have h24 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h27 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(17*k+30*r-13*e-11*w-17*g+66*i-5*b-56*v+17*D+1*(2*(a/2))+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/128) (0) with hh1|hh1
   ·linarith only[h21,h22,hh1]
   ·rcases h25 with h25|h25
    ·rcases h27 with h27|h27
     ·linarith only[bad,h0,h1,h11,h15,h20,h22,h23,h25,h27,h7,hh0,hh1]
     ·rcases h24 with h24|h24
      ·linarith only[bad,h0,h11,h15,h2,h20,h22,h24,h27,h8,h9,hh0,hh1]
      ·linarith only[bad,h0,h11,h15,h2,h20,h22,h24,h25,h27,h9,hh0,hh1]
    ·linarith only[bad,h0,h18,h2,h20,h22,h25,h4,h6,h9,hh0,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ c-128*(g/128) ∧ 0 ≤ -(c-128*(g/128)) := by omega
  have h21 : 0 ≤ g-128*(g/128) ∧ 0 ≤ 127+128*(g/128)-g := by omega
  have h22 : 0 ≤ g-64 := by omega
  have h24 : 0 ≤ r-g := by omega
  have h28 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(17*k+30*r-13*e-11*w-17*g+66*i-5*b-56*v+17*D+1*(2*(a/2))+1*c) := by clear * - bad64;omega
  linarith only[bad,h0,h10,h14,h18,h2,h20,h21,h22,h24,h28,h4,h6,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h20 : 0 ≤ c-128*(g/128) ∧ 0 ≤ -(c-128*(g/128)) := by omega
  have h21 : 0 ≤ g-128*(g/128) ∧ 0 ≤ 127+128*(g/128)-g := by omega
  have h22 : 0 ≤ g-64 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h26 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h28 : 0 ≤ r+i-g+D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(17*k+30*r-13*e-11*w-17*g+66*i-5*b-56*v+17*D+1*(2*(a/2))+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/128) (0) with hh1|hh1
   ·linarith only[h21,h22,hh1]
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·linarith only[bad,h0,h11,h2,h20,h24,h28,h7,h9,hh0,hh1,hh3]
    ·rcases h26 with h26|h26
     ·linarith only[bad,h0,h1,h11,h20,h24,h26,h28,h6,hh0,hh1,hh3]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[h12,h26,h6,hh6]
      ·linarith only[bad,h0,h12,h2,h20,h24,h28,h4,h6,h9,hh0,hh1,hh6]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-64*(g/64) ∧ 0 ≤ -(g-64*(g/64)) := by clear * - gd;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h16 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h17 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h19 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h20 : 0 ≤ c-128*(g/128) ∧ 0 ≤ -(c-128*(g/128)) := by omega
  have h21 : 0 ≤ g-128*(g/128) ∧ 0 ≤ 127+128*(g/128)-g := by omega
  have h22 : 0 ≤ g-64 := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-(17*k+30*r-13*e-11*w-17*g+66*i-5*b-56*v+17*D+1*(2*(a/2))+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/128) (0) with hh1|hh1
   ·linarith only[h21,h22,hh1]
   ·rcases lt_or_ge r (43) with hh2|hh2
    ·linarith only[h10,h22,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (22) with hh3|hh3
     ·rcases lt_or_ge (k-r+w) (87) with hh4|hh4
      ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[h10,h12,h15,h19,h2,h22,h24,h3,h6,h9,hh3,hh5,hh6]
        ·rcases lt_or_ge ((k-r+w)/2) (42) with hh7|hh7
         ·linarith only[bad,h10,h15,h17,h18,h2,h20,h24,h4,h6,h9,hh0,hh1,hh2,hh6,hh7]
         ·linarith only[bad,h10,h12,h15,h16,h19,h2,h20,h24,h4,h9,hh0,hh1,hh2,hh3,hh5,hh6,hh7]
       ·linarith only[h19,h6,hh4,hh5]
      ·rcases lt_or_ge (g/64) (2) with hh5|hh5
       ·rcases lt_or_ge w (86) with hh6|hh6
        ·rcases h27 with h27|h27
         ·linarith only[bad,h0,h1,h10,h15,h18,h20,h24,h27,h6,hh0,hh1,hh2,hh4,hh6]
         ·linarith only[h12,h22,h24,h27,h6,hh3,hh6]
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h12,h13,h26,h6,hh3,hh5,hh6,hh7]
         ·linarith only[bad,h1,h13,h14,h15,h18,h20,h24,h26,h4,h6,hh1,hh2,hh4,hh5,hh7]
       ·linarith only[h10,h12,h13,h24,h26,h3,h4,h6,hh3,hh5]
     ·rcases lt_or_ge g (65) with hh6|hh6
      ·rcases h23 with h23|h23
       ·linarith only[bad,h0,h12,h14,h18,h2,h20,h23,h24,h26,h5,h9,hh1,hh3,hh6]
       ·rcases h27 with h27|h27
        ·linarith only[bad,h0,h12,h14,h18,h2,h20,h23,h24,h26,h27,h9,hh1,hh3,hh6]
        ·linarith only[bad,h0,h12,h14,h18,h2,h20,h23,h24,h27,h4,h9,hh1,hh3,hh6]
      ·rcases lt_or_ge (g/64) (2) with hh8|hh8
       ·linarith only[h13,hh6,hh8]
       ·rcases lt_or_ge (g/128) (1) with hh10|hh10
        ·linarith only[h13,h21,hh10,hh8]
        ·linarith only[bad,h0,h10,h18,h2,h20,h21,h24,h25,h26,h6,h9,hh0,hh10]
end ProximityPrize.SubmissionBinaryLower.T60
