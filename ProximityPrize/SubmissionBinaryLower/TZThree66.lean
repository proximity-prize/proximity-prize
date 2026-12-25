import ProximityPrize.SubmissionBinaryLower.TThird60
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frz3strong66 (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D)) :
  0 ≤ 79*k+28*r-9*e-27*w-39*g+214*i-71*b-106*v+26*(2*D)+1*(a-a%2)+20*(g-g%16):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h21 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h24 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((79)*k+(28)*r+(-9)*e+(-27)*w+(-39)*g+(214)*i+(-71)*b+(-106)*v+(26)*(2*D)+(1)*(2*(a/2))+(20)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h24 with h24|h24
     ·linarith only[bad,h0,h1,h11,h19,h20,h24,h7,h9,hh0,hh1,hh2]
     ·rcases h21 with h21|h21
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h19,h21,h24,h7,h8,h9,hh0,hh1,hh5]
       ·rcases lt_or_ge r (3) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
          ·linarith only[bad,h1,h11,h15,h19,h21,h24,h6,h8,h9,hh0,hh1,hh7,hh8]
          ·linarith only[bad,h0,h1,h11,h15,h19,h24,h3,h9,hh0,hh1,hh2,hh5,hh8]
         ·linarith only[h11,hh5,hh6,hh7]
        ·linarith only[bad,h0,h1,h18,h19,h3,h6,h8,h9,hh0,hh1,hh6]
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h19,h21,h24,h7,h8,h9,hh0,hh1,hh5]
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·linarith only[h11,h21,h24,h6,hh6,hh7]
         ·linarith only[bad,h0,h1,h11,h18,h19,h3,h8,h9,hh0,hh1,hh5,hh7]
        ·linarith only[bad,h0,h1,h11,h19,h3,h8,h9,hh0,hh1,hh2,hh5,hh6]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((79)*k+(28)*r+(-9)*e+(-27)*w+(-39)*g+(214)*i+(-71)*b+(-106)*v+(26)*(2*D)+(1)*(2*(a/2))+(20)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h25 with h25|h25
    ·rcases lt_or_ge ((r-e)/2) (4) with hh3|hh3
     ·linarith only[h12,h21,h24,h6,hh3]
     ·rcases lt_or_ge k (5) with hh4|hh4
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge k (4) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (5) with hh7|hh7
         ·linarith only[h12,h2,h21,h25,h3,h6,h9,hh5,hh6,hh7]
         ·rcases lt_or_ge k (3) with hh8|hh8
          ·linarith only[bad,h0,h1,h20,h21,h25,h3,h6,h9,hh0,hh1,hh8]
          ·rcases lt_or_ge u (0) with hh9|hh9
           ·rcases lt_or_ge r (11) with hh10|hh10
            ·linarith only[h11,h17,h21,h25,hh10,hh8,hh9]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[bad,h0,h1,h13,h20,h3,h6,h9,hh0,hh1,hh10,hh11,hh8]
             ·linarith only[bad,h0,h1,h13,h14,h20,h25,h3,h6,h9,hh0,hh11,hh6]
           ·linarith only[h12,h17,h2,h22,h3,h5,h9,hh5,hh6,hh7,hh9]
        ·rcases lt_or_ge (u/2) (1) with hh7|hh7
         ·rcases lt_or_ge v (1) with hh8|hh8
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h25,h6,hh0,hh1,hh6,hh7,hh8,hh9]
           ·linarith only[bad,h0,h1,h13,h14,h20,h25,h3,h6,h9,hh0,hh4,hh9]
          ·linarith only[bad,h0,h1,h20,h21,h25,h6,h9,hh0,hh1,hh4,hh8]
         ·linarith only[bad,h0,h1,h12,h17,h18,h21,h22,h24,h3,h9,hh0,hh1,hh3,hh4,hh7]
       ·linarith only[bad,h1,h12,h20,h24,h25,h3,h6,h9,hh0,hh1,hh3,hh5]
      ·rcases h27 with h27|h27
       ·rcases lt_or_ge v (1) with hh7|hh7
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·linarith only[bad,h0,h1,h12,h13,h20,h27,h6,hh0,hh1,hh3,hh4,hh7,hh8]
         ·rcases lt_or_ge (g/16) (1) with hh9|hh9
          ·linarith only[h13,h14,hh8,hh9]
          ·linarith only[bad,h0,h1,h13,h20,h25,h27,h3,h6,h9,hh0,hh8,hh9]
        ·linarith only[bad,h0,h1,h12,h20,h25,h27,h6,h9,hh0,hh1,hh3,hh7]
       ·rcases lt_or_ge w (10) with hh7|hh7
        ·rcases lt_or_ge e (1) with hh8|hh8
         ·rcases h23 with h23|h23
          ·linarith only[bad,h0,h1,h20,h23,h24,h25,hh0,hh1,hh4,hh7,hh8]
          ·linarith only[h23,hh8]
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[bad,h0,h1,h12,h13,h15,h20,h27,h9,hh0,hh1,hh3,hh4,hh8,hh9]
          ·linarith only[bad,h0,h1,h13,h14,h20,h25,h6,h9,hh0,hh4,hh7,hh9]
        ·rcases lt_or_ge (a/2) (1) with hh8|hh8
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[h13,h15,h24,h27,hh7,hh8,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·linarith only[h13,h14,hh10,hh9]
           ·linarith only[bad,h0,h1,h13,h20,h24,h25,h3,h6,h9,hh0,hh10,hh9]
         ·rcases lt_or_ge u (4) with hh9|hh9
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·linarith only[bad,h0,h1,h11,h12,h13,h17,h20,h9,hh1,hh10,hh3,hh4,hh7,hh8,hh9]
           ·linarith only[bad,h0,h1,h11,h13,h14,h15,h17,h20,h27,h3,h6,h9,hh10,hh8,hh9]
          ·rcases lt_or_ge (u/2) (2) with hh10|hh10
           ·linarith only[h19,hh10,hh9]
           ·rcases lt_or_ge a (4) with hh11|hh11
            ·rcases lt_or_ge (g/8) (2) with hh12|hh12
             ·linarith only[bad,h0,h1,h12,h13,h15,h17,h18,h22,h24,h27,h9,hh1,hh10,hh11,hh12,hh3]
             ·linarith only[bad,h0,h1,h13,h14,h15,h20,h24,h27,h3,h6,h9,hh12,hh8]
            ·linarith only[bad,h0,h1,h12,h15,h20,h24,h27,h3,h6,h9,hh1,hh11,hh3]
    ·linarith only[bad,h0,h1,h20,h21,h25,h3,h6,h8,h9,hh0,hh1]
 ·have hn : g=8 → 4≤2*D ∧ (4≤n → 12≤2*D) := hf un np zz
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h21 : 0 ≤ g-9 ∨ 0 ≤ 2*D-4 := by omega
  have h22 : 0 ≤ g-9 ∨ 0 ≤ 3-n ∨ 0 ≤ 2*D-12 := by omega
  have h23 : 0 ≤ g-8 := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h26 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h30 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h31 : 0 ≤ r+i-g+2*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((79)*k+(28)*r+(-9)*e+(-27)*w+(-39)*g+(214)*i+(-71)*b+(-106)*v+(26)*(2*D)+(1)*(2*(a/2))+(20)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh2|hh2
   ·linarith only[h14,h23,hh2]
   ·rcases h30 with h30|h30
    ·rcases lt_or_ge n (6) with hh4|hh4
     ·rcases h21 with h21|h21
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·linarith only[h13,h21,hh6]
       ·rcases lt_or_ge (g/16) (1) with hh7|hh7
        ·linarith only[h13,h14,hh6,hh7]
        ·linarith only[bad,h0,h1,h10,h14,h26,h3,h30,h31,h6,h9,hh0,hh4,hh7]
      ·rcases h22 with h22|h22|h22
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·linarith only[h13,h22,hh7]
        ·rcases lt_or_ge (g/16) (1) with hh8|hh8
         ·linarith only[h13,h14,hh7,hh8]
         ·linarith only[bad,h0,h1,h10,h21,h26,h3,h30,h31,h6,h9,hh0,hh4,hh8]
       ·linarith only[bad,h0,h1,h10,h21,h22,h23,h26,h3,h30,h6,h9,hh0,hh2]
       ·linarith only[bad,h0,h1,h10,h22,h23,h26,h3,h30,h6,h9,hh0,hh2,hh4]
     ·rcases h22 with h22|h22|h22
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·linarith only[h13,h22,hh6]
       ·rcases lt_or_ge (g/16) (1) with hh7|hh7
        ·linarith only[h13,h14,hh6,hh7]
        ·rcases lt_or_ge ((r-e)/2) (0) with hh8|hh8
         ·linarith only[h12,h6,h7,hh8]
         ·rcases lt_or_ge (g/8) (4) with hh9|hh9
          ·linarith only[bad,h0,h1,h12,h13,h26,h3,h31,h8,h9,hh0,hh7,hh8,hh9]
          ·rcases lt_or_ge (g/16) (2) with hh10|hh10
           ·linarith only[h13,h14,hh10,hh9]
           ·linarith only[bad,h0,h1,h12,h14,h26,h3,h31,h8,h9,hh0,hh10,hh8]
      ·linarith only[h22,hh4]
      ·rcases lt_or_ge ((r-e)/2) (0) with hh6|hh6
       ·linarith only[h12,h6,h7,hh6]
       ·rcases lt_or_ge g (9) with hh7|hh7
        ·linarith only[bad,h0,h1,h12,h22,h26,h7,h8,h9,hh0,hh2,hh6,hh7]
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·linarith only[h13,hh7,hh8]
         ·rcases lt_or_ge (g/16) (1) with hh9|hh9
          ·linarith only[h13,h14,hh8,hh9]
          ·rcases lt_or_ge (g/8) (4) with hh10|hh10
           ·linarith only[bad,h0,h1,h12,h13,h26,h3,h31,h8,h9,hh0,hh10,hh6,hh9]
           ·rcases lt_or_ge (g/16) (2) with hh11|hh11
            ·linarith only[h13,h14,hh10,hh11]
            ·linarith only[bad,h0,h1,h12,h14,h26,h3,h31,h8,h9,hh0,hh11,hh6]
    ·rcases lt_or_ge r (3) with hh4|hh4
     ·rcases lt_or_ge n (4) with hh6|hh6
      ·linarith only[h23,h3,h30,h4,hh4,hh6]
      ·rcases h22 with h22|h22|h22
       ·rcases lt_or_ge (g/8) (2) with hh8|hh8
        ·linarith only[h13,h22,hh8]
        ·rcases lt_or_ge ((r-e)/2) (0) with hh9|hh9
         ·linarith only[h12,h6,h7,hh9]
         ·rcases lt_or_ge (g/16) (1) with hh10|hh10
          ·linarith only[h13,h14,hh10,hh8]
          ·rcases lt_or_ge (g/8) (4) with hh12|hh12
           ·linarith only[bad,h0,h1,h12,h13,h26,h3,h31,h8,h9,hh0,hh10,hh12,hh9]
           ·rcases lt_or_ge (g/16) (2) with hh13|hh13
            ·linarith only[h13,h14,hh12,hh13]
            ·linarith only[bad,h0,h1,h12,h14,h26,h3,h31,h8,h9,hh0,hh13,hh9]
       ·linarith only[h22,hh6]
       ·rcases lt_or_ge ((r-e)/2) (0) with hh8|hh8
        ·linarith only[h12,h6,h7,hh8]
        ·rcases lt_or_ge g (9) with hh9|hh9
         ·linarith only[bad,h0,h1,h12,h22,h26,h7,h8,h9,hh0,hh2,hh8,hh9]
         ·rcases lt_or_ge (g/8) (2) with hh10|hh10
          ·linarith only[h13,hh10,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh11|hh11
           ·linarith only[h13,h14,hh10,hh11]
           ·rcases lt_or_ge (g/8) (4) with hh13|hh13
            ·linarith only[bad,h0,h1,h12,h13,h26,h3,h31,h8,h9,hh0,hh11,hh13,hh8]
            ·rcases lt_or_ge (g/16) (2) with hh14|hh14
             ·linarith only[h13,h14,hh13,hh14]
             ·linarith only[bad,h0,h1,h12,h14,h26,h3,h31,h8,h9,hh0,hh14,hh8]
     ·rcases lt_or_ge i (1) with hh5|hh5
      ·rcases h21 with h21|h21
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·linarith only[h13,h21,hh7]
        ·rcases lt_or_ge (g/16) (1) with hh8|hh8
         ·linarith only[h13,h14,hh7,hh8]
         ·rcases lt_or_ge (g/8) (4) with hh10|hh10
          ·linarith only[bad,h0,h1,h13,h26,h3,h31,h6,h9,hh0,hh10,hh4,hh8]
          ·rcases lt_or_ge (g/16) (2) with hh11|hh11
           ·linarith only[h13,h14,hh10,hh11]
           ·linarith only[bad,h0,h1,h14,h26,h3,h31,h6,h9,hh0,hh11,hh4]
       ·rcases lt_or_ge ((r-e)/2) (2) with hh7|hh7
        ·rcases lt_or_ge n (4) with hh9|hh9
         ·linarith only[h12,h23,h30,h6,hh5,hh7,hh9]
         ·rcases h22 with h22|h22|h22
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·linarith only[h13,h22,hh11]
           ·rcases lt_or_ge (g/16) (1) with hh12|hh12
            ·linarith only[h13,h14,hh11,hh12]
            ·rcases lt_or_ge (g/8) (4) with hh13|hh13
             ·linarith only[bad,h0,h1,h13,h26,h3,h31,h6,h9,hh0,hh12,hh13,hh4]
             ·rcases lt_or_ge (g/16) (2) with hh14|hh14
              ·linarith only[h13,h14,hh13,hh14]
              ·linarith only[bad,h0,h1,h14,h26,h3,h31,h6,h9,hh0,hh14,hh4]
          ·linarith only[h22,hh9]
          ·rcases lt_or_ge g (11) with hh11|hh11
           ·linarith only[bad,h0,h1,h22,h26,h3,h6,h9,hh0,hh11,hh2,hh4]
           ·rcases lt_or_ge (g/8) (2) with hh12|hh12
            ·linarith only[h13,hh11,hh12]
            ·rcases lt_or_ge (g/16) (1) with hh13|hh13
             ·linarith only[h13,h14,hh12,hh13]
             ·rcases lt_or_ge (g/8) (4) with hh14|hh14
              ·linarith only[bad,h0,h1,h13,h26,h3,h31,h6,h9,hh0,hh13,hh14,hh4]
              ·rcases lt_or_ge (g/16) (2) with hh15|hh15
               ·linarith only[h13,h14,hh14,hh15]
               ·linarith only[bad,h0,h1,h14,h26,h3,h31,h6,h9,hh0,hh15,hh4]
        ·rcases lt_or_ge k (2) with hh8|hh8
         ·linarith only[h12,h2,h26,h3,h5,h9,hh5,hh7,hh8]
         ·rcases h25 with h25|h25
          ·rcases lt_or_ge g (9) with hh10|hh10
           ·linarith only[bad,h0,h1,h12,h21,h25,h26,h6,hh0,hh10,hh2,hh7,hh8]
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·linarith only[h13,hh10,hh11]
            ·rcases lt_or_ge (g/16) (1) with hh12|hh12
             ·linarith only[h13,h14,hh11,hh12]
             ·rcases lt_or_ge D (12) with hh13|hh13
              ·linarith only[bad,h0,h1,h14,h26,h3,h31,h6,h9,hh0,hh12,hh13]
              ·rcases lt_or_ge g (30) with hh14|hh14
               ·linarith only[bad,h0,h1,h25,h26,h31,h6,hh0,hh12,hh13,hh14,hh8]
               ·rcases lt_or_ge (g/8) (4) with hh15|hh15
                ·linarith only[h13,hh14,hh15]
                ·rcases lt_or_ge (g/16) (2) with hh16|hh16
                 ·linarith only[h13,h14,hh15,hh16]
                 ·linarith only[bad,h0,h1,h12,h14,h26,h31,h6,h9,hh0,hh16,hh7,hh8]
          ·rcases lt_or_ge v (1) with hh11|hh11
           ·rcases lt_or_ge g (9) with hh12|hh12
            ·linarith only[bad,h0,h1,h12,h21,h26,h6,hh0,hh11,hh12,hh2,hh7,hh8]
            ·rcases lt_or_ge (g/8) (2) with hh13|hh13
             ·linarith only[h13,hh12,hh13]
             ·rcases lt_or_ge (g/16) (1) with hh14|hh14
              ·linarith only[h13,h14,hh13,hh14]
              ·rcases lt_or_ge D (12) with hh15|hh15
               ·linarith only[bad,h0,h1,h14,h26,h3,h31,h6,h9,hh0,hh14,hh15]
               ·rcases lt_or_ge g (30) with hh16|hh16
                ·linarith only[bad,h0,h1,h26,h31,h6,hh0,hh11,hh14,hh15,hh16,hh8]
                ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                 ·linarith only[h13,hh16,hh17]
                 ·rcases lt_or_ge (g/16) (2) with hh18|hh18
                  ·linarith only[h13,h14,hh17,hh18]
                  ·linarith only[bad,h0,h1,h12,h14,h26,h31,h6,h9,hh0,hh18,hh7,hh8]
           ·rcases lt_or_ge g (9) with hh12|hh12
            ·linarith only[bad,h0,h1,h12,h21,h25,h26,h9,hh0,hh11,hh12,hh2,hh7]
            ·rcases lt_or_ge (g/8) (2) with hh13|hh13
             ·linarith only[h13,hh12,hh13]
             ·rcases lt_or_ge (g/16) (1) with hh14|hh14
              ·linarith only[h13,h14,hh13,hh14]
              ·rcases lt_or_ge (g/8) (4) with hh15|hh15
               ·linarith only[bad,h0,h1,h12,h13,h25,h26,h31,h9,hh0,hh11,hh14,hh15,hh7]
               ·linarith only[bad,h0,h1,h12,h13,h14,h25,h26,h31,h9,hh0,hh11,hh15,hh7]
      ·rcases h21 with h21|h21
       ·rcases lt_or_ge (g/8) (2) with hh8|hh8
        ·linarith only[h13,h21,hh8]
        ·rcases lt_or_ge (g/16) (1) with hh9|hh9
         ·linarith only[h13,h14,hh8,hh9]
         ·rcases lt_or_ge k (1) with hh10|hh10
          ·linarith only[bad,h14,h26,h3,h31,h4,h6,h9,hh0,hh10,hh4,hh9]
          ·linarith only[bad,h1,h14,h26,h31,h4,h6,h9,hh0,hh10,hh5,hh9]
       ·rcases lt_or_ge b (1) with hh8|hh8
        ·rcases lt_or_ge g (9) with hh9|hh9
         ·linarith only[bad,h26,h3,h31,h6,h9,hh0,hh2,hh4,hh5,hh8,hh9]
         ·rcases lt_or_ge (g/8) (2) with hh10|hh10
          ·linarith only[h13,hh10,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh11|hh11
           ·linarith only[h13,h14,hh10,hh11]
           ·linarith only[bad,h14,h26,h3,h31,h6,h9,hh0,hh11,hh4,hh5,hh8]
        ·rcases lt_or_ge k (1) with hh9|hh9
         ·linarith only[h26,h3,h4,h9,hh4,hh8,hh9]
         ·rcases lt_or_ge (g/8) (2) with hh10|hh10
          ·linarith only[bad,h1,h13,h21,h26,h31,h4,h6,hh0,hh10,hh2,hh5,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh11|hh11
           ·linarith only[h13,h14,hh10,hh11]
           ·linarith only[bad,h1,h14,h26,h31,h4,h6,h9,hh0,hh11,hh5,hh9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((79)*k+(28)*r+(-9)*e+(-27)*w+(-39)*g+(214)*i+(-71)*b+(-106)*v+(26)*(2*D)+(1)*(2*(a/2))+(20)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge (u/2) (3) with hh2|hh2
    ·rcases lt_or_ge r (6) with hh3|hh3
     ·linarith only[bad,h10,h11,h17,h19,h20,h21,h24,h25,h3,h6,h9,hh0,hh1,hh2,hh3]
     ·rcases lt_or_ge w (11) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (3) with hh5|hh5
       ·linarith only[h12,h6,hh3,hh5]
       ·rcases lt_or_ge k (6) with hh6|hh6
        ·rcases lt_or_ge u (5) with hh7|hh7
         ·rcases lt_or_ge r (7) with hh8|hh8
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h9,hh0,hh1,hh5,hh8,hh9]
           ·linarith only[bad,h10,h11,h12,h17,h18,h2,h21,h24,h3,h9,hh0,hh1,hh5,hh7,hh8,hh9]
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·rcases lt_or_ge r (8) with hh10|hh10
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·linarith only[h10,h11,h17,h19,h2,h21,h24,h3,h9,hh10,hh11,hh9]
             ·rcases lt_or_ge k (4) with hh12|hh12
              ·linarith only[bad,h10,h20,h21,h24,h3,h6,h9,hh0,hh1,hh10,hh11,hh12]
              ·linarith only[bad,h1,h10,h11,h17,h19,h20,h24,h4,h6,hh0,hh1,hh10,hh11,hh12,hh9]
            ·rcases lt_or_ge ((r-e)/2) (4) with hh11|hh11
             ·linarith only[h12,h6,hh10,hh11]
             ·rcases lt_or_ge k (5) with hh12|hh12
              ·rcases lt_or_ge (u/2) (1) with hh13|hh13
               ·rcases lt_or_ge r (9) with hh14|hh14
                ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h9,hh0,hh1,hh11,hh13,hh14]
                ·rcases lt_or_ge k (4) with hh15|hh15
                 ·rcases lt_or_ge (u/2) (0) with hh16|hh16
                  ·rcases lt_or_ge k (3) with hh17|hh17
                   ·linarith only[bad,h0,h1,h10,h20,h21,h24,h3,h6,h9,hh0,hh1,hh17]
                   ·rcases lt_or_ge r (11) with hh18|hh18
                    ·linarith only[h10,h11,h17,h19,h21,h24,hh16,hh17,hh18]
                    ·rcases lt_or_ge (g/8) (2) with hh19|hh19
                     ·linarith only[bad,h0,h1,h13,h20,h3,h6,h9,hh0,hh1,hh17,hh18,hh19]
                     ·linarith only[bad,h0,h1,h10,h13,h14,h20,h24,h3,h6,h9,hh0,hh15,hh19]
                  ·linarith only[bad,h10,h17,h18,h2,h20,h22,h24,h3,h6,h9,hh0,hh1,hh14,hh15,hh16]
                 ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                  ·rcases lt_or_ge v (1) with hh17|hh17
                   ·linarith only[bad,h0,h1,h10,h11,h13,h17,h19,h20,h24,h6,hh0,hh1,hh13,hh15,hh16,hh17]
                   ·linarith only[bad,h0,h1,h10,h20,h21,h24,h6,h9,hh0,hh1,hh12,hh17]
                  ·linarith only[bad,h0,h1,h10,h13,h14,h20,h24,h3,h6,h9,hh0,hh12,hh16]
               ·linarith only[bad,h10,h12,h17,h18,h2,h20,h22,h24,h3,h9,hh0,hh1,hh10,hh11,hh12,hh13]
              ·rcases lt_or_ge a (3) with hh13|hh13
               ·rcases lt_or_ge (g/8) (2) with hh14|hh14
                ·rcases h23 with h23|h23
                 ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h19,h20,h23,h24,hh1,hh11,hh12,hh13,hh14,hh9]
                 ·linarith only[bad,h0,h1,h12,h13,h15,h20,h23,h24,h9,hh0,hh1,hh11,hh12,hh14]
                ·linarith only[bad,h0,h1,h10,h13,h14,h20,h24,h3,h6,h9,hh0,hh14,hh4]
               ·linarith only[bad,h0,h1,h12,h15,h20,h24,h3,h6,h9,hh1,hh11,hh13,hh4]
           ·rcases lt_or_ge g (9) with hh10|hh10
            ·linarith only[bad,h0,h1,h17,h18,h22,h3,h6,h9,hh0,hh1,hh10,hh7,hh8,hh9]
            ·linarith only[h10,h17,h19,h22,h24,hh10,hh4,hh6,hh9]
         ·linarith only[h17,h22,hh3,hh4,hh6,hh7]
        ·rcases h27 with h27|h27
         ·linarith only[bad,h0,h1,h10,h12,h20,h24,h27,h6,hh0,hh1,hh4,hh5,hh6]
         ·rcases lt_or_ge v (1) with hh9|hh9
          ·linarith only[bad,h0,h1,h12,h15,h20,h24,h27,h6,hh1,hh4,hh5,hh6,hh9]
          ·linarith only[bad,h0,h1,h15,h20,h24,h25,h27,h6,h9,hh1,hh4,hh9]
      ·rcases lt_or_ge k (6) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[h2,h3,h9,hh4,hh5,hh6]
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·linarith only[h12,h6,hh3,hh7]
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·linarith only[bad,h1,h12,h13,h20,h3,h9,hh0,hh1,hh3,hh4,hh6,hh7,hh8]
          ·linarith only[bad,h1,h10,h13,h14,h20,h24,h3,h6,h9,hh0,hh5,hh6,hh8]
       ·rcases h27 with h27|h27
        ·rcases lt_or_ge g (9) with hh8|hh8
         ·linarith only[bad,h0,h1,h11,h15,h17,h19,h20,h24,h27,h6,hh1,hh2,hh4,hh5,hh8]
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[h13,hh8,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·linarith only[h13,h14,hh10,hh9]
           ·linarith only[bad,h0,h1,h10,h11,h13,h17,h19,h20,h24,h3,h6,h9,hh0,hh10,hh2,hh9]
        ·rcases lt_or_ge g (9) with hh8|hh8
         ·linarith only[h11,h17,h19,h24,h27,hh2,hh4,hh5,hh8]
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[h13,hh8,hh9]
          ·rcases lt_or_ge k (9) with hh10|hh10
           ·linarith only[bad,h0,h1,h13,h14,h15,h20,h24,h27,h3,h6,h9,hh10,hh9]
           ·linarith only[bad,h0,h1,h11,h13,h14,h15,h17,h19,h20,h24,h27,h6,h9,hh10,hh2,hh9]
    ·rcases lt_or_ge g (9) with hh3|hh3
     ·linarith only[bad,h0,h1,h15,h17,h18,h19,h22,h24,h25,h26,h5,h9,hh1,hh2,hh3]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·linarith only[h13,hh3,hh4]
      ·rcases lt_or_ge (g/16) (1) with hh5|hh5
       ·linarith only[h13,h14,hh4,hh5]
       ·linarith only[bad,h0,h1,h10,h14,h20,h24,h26,h3,h6,h9,hh0,hh5]
end ProximityPrize.SubmissionBinaryLower.T60
