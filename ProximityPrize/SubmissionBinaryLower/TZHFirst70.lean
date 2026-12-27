import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false

section
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2guard70 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 6*k+3*r+1*e-2*w-4*g+12*i-1*b-11*v+4*D+1*(a-a%2)+1*(g-g%8)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h21 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((6)*k+(3)*r+(1)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases h21 with h21|h21
    ·rcases h24 with h24|h24
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h19,h20,h21,h22,h24,h5,h9,hh0,hh1]
      ·linarith only[bad,h0,h19,h22,h24,h4,h5,h9,hh0,hh1]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[bad,h11,h19,h2,h21,h24,h4,h8,h9,hh0,hh1,hh4]
      ·linarith only[bad,h0,h11,h18,h19,h2,h21,h5,h8,h9,hh0,hh1,hh4]
    ·rcases h24 with h24|h24
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h19,h20,h22,h24,h5,h7,h9,hh0,hh1]
      ·linarith only[bad,h0,h19,h22,h24,h4,h5,h9,hh0,hh1]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[bad,h0,h11,h19,h2,h21,h24,h4,h9,hh0,hh1,hh4]
      ·linarith only[bad,h0,h11,h18,h19,h2,h21,h4,h5,h9,hh0,hh1,hh4]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h25 with h25|h25
    ·rcases lt_or_ge k (3) with hh3|hh3
     ·rcases lt_or_ge ((r-e)/2) (3) with hh4|hh4
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·rcases lt_or_ge w (4) with hh6|hh6
        ·linarith only[bad,h0,h12,h2,h20,h21,h25,h3,h9,hh0,hh1,hh4,hh6]
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[bad,h11,h12,h17,h19,h2,h20,h25,h3,h9,hh0,hh1,hh4,hh5,hh6,hh7]
         ·rcases lt_or_ge k (1) with hh8|hh8
          ·linarith only[h2,h3,h4,h9,hh6,hh8]
          ·linarith only[bad,h11,h12,h17,h19,h20,h24,h4,h5,h9,hh0,hh1,hh4,hh5,hh7,hh8]
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[bad,h17,h18,h2,h21,h22,h24,h3,h5,h9,hh0,hh1,hh3,hh5,hh6]
        ·linarith only[bad,h12,h17,h18,h2,h20,h22,h24,h4,h5,h9,hh0,hh1,hh4,hh5,hh6]
      ·rcases lt_or_ge (g/4) (2) with hh5|hh5
       ·linarith only[bad,h0,h12,h13,h2,h20,h25,h3,h5,h9,hh0,hh1,hh4,hh5]
       ·linarith only[bad,h13,h14,h2,h20,h25,h3,h4,h5,h9,hh0,hh3,hh5]
     ·rcases h27 with h27|h27
      ·rcases h23 with h23|h23
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h20,h23,h25,h27,hh0,hh1,hh3,hh6]
        ·rcases lt_or_ge g (6) with hh7|hh7
         ·linarith only[bad,h0,h12,h2,h20,h23,h5,h9,hh0,hh1,hh3,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[h13,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·linarith only[bad,h0,h2,h20,h25,h27,h3,h5,h9,hh0,hh9]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h13,h2,h20,h23,h25,h27,h9,hh0,hh1,hh3,hh6]
        ·linarith only[bad,h0,h13,h14,h2,h20,h23,h25,h27,h3,h9,hh0,hh6]
      ·rcases lt_or_ge (a/2) (1) with hh5|hh5
       ·rcases lt_or_ge (u/2) (2) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·rcases h23 with h23|h23
          ·linarith only[bad,h0,h1,h11,h12,h17,h19,h20,h23,h24,hh0,hh1,hh3,hh6,hh7]
          ·linarith only[bad,h0,h12,h2,h20,h23,h24,h25,h9,hh0,hh1,hh3,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h12,h13,h2,h20,h25,h5,h9,hh0,hh1,hh3,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·linarith only[bad,h0,h2,h20,h24,h25,h3,h5,h9,hh0,hh9]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge u (5) with hh8|hh8
          ·linarith only[bad,h0,h14,h17,h18,h2,h22,h23,h24,h5,h9,hh0,hh1,hh6,hh8]
          ·rcases lt_or_ge r (7) with hh9|hh9
           ·linarith only[bad,h0,h1,h15,h17,h20,h22,h23,h24,h27,h5,hh1,hh5,hh8,hh9]
           ·rcases lt_or_ge w (8) with hh10|hh10
            ·linarith only[bad,h0,h1,h14,h17,h20,h22,h23,h24,h5,hh0,hh10,hh8,hh9]
            ·rcases lt_or_ge (g/4) (2) with hh11|hh11
             ·linarith only[h13,h15,h27,hh10,hh11,hh5,hh9]
             ·rcases lt_or_ge (g/8) (1) with hh12|hh12
              ·linarith only[h13,h14,hh11,hh12]
              ·linarith only[bad,h0,h2,h20,h24,h25,h3,h5,h9,hh0,hh12]
         ·linarith only[bad,h0,h14,h17,h18,h2,h20,h22,h23,h24,h25,h9,hh0,hh1,hh6]
       ·linarith only[bad,h0,h15,h2,h20,h24,h27,h3,h5,h9,hh1,hh5]
    ·linarith only[bad,h0,h2,h20,h21,h25,h4,h5,h8,h9,hh0,hh1]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h25 : 0 ≤ u ∧ 0 ≤ -(u) := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (u/2) (0) with hh1|hh1
   ·linarith only[h19,h25,hh1]
   ·rcases lt_or_ge (g/8) (0) with hh2|hh2
    ·linarith only[h14,h21,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
     ·rcases h23 with h23|h23
      ·linarith only[bad,h12,h2,h23,h24,h29,h5,h9,hh0,hh2,hh4]
      ·linarith only[bad,h0,h12,h2,h23,h24,h29,h4,h9,hh0,hh2,hh4]
     ·rcases lt_or_ge k (1) with hh5|hh5
      ·linarith only[h12,h2,h24,h3,h4,h5,h9,hh4,hh5]
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·rcases lt_or_ge k (2) with hh8|hh8
        ·linarith only[h12,h2,h24,h3,h5,h9,hh4,hh7,hh8]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge r (6) with hh10|hh10
          ·linarith only[bad,h0,h1,h23,h24,h29,h5,hh0,hh10,hh2,hh8]
          ·rcases lt_or_ge g (6) with hh11|hh11
           ·linarith only[bad,h0,h17,h18,h2,h22,h23,h25,h5,h9,hh0,hh1,hh10,hh11,hh2]
           ·rcases lt_or_ge (g/4) (2) with hh12|hh12
            ·linarith only[h13,hh11,hh12]
            ·rcases lt_or_ge (g/8) (1) with hh13|hh13
             ·linarith only[h13,h14,hh12,hh13]
             ·linarith only[bad,h0,h14,h18,h2,h23,h24,h25,h29,h5,h9,hh0,hh1,hh13]
         ·linarith only[bad,h0,h14,h17,h18,h2,h22,h23,h24,h29,h4,h9,hh0,hh1,hh2]
       ·rcases lt_or_ge r (6) with hh8|hh8
        ·linarith only[bad,h24,h29,h4,h5,h9,hh0,hh2,hh5,hh7,hh8]
        ·rcases lt_or_ge g (7) with hh9|hh9
         ·linarith only[bad,h18,h2,h24,h25,h4,h5,h9,hh0,hh1,hh2,hh7,hh8,hh9]
         ·rcases lt_or_ge (g/4) (2) with hh10|hh10
          ·linarith only[h13,hh10,hh9]
          ·rcases lt_or_ge (g/8) (1) with hh11|hh11
           ·linarith only[h13,h14,hh10,hh11]
           ·linarith only[bad,h14,h17,h18,h2,h22,h24,h29,h4,h5,h9,hh0,hh1,hh11,hh7]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge (g/4) (2) with hh5|hh5
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·rcases lt_or_ge w (6) with hh7|hh7
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h24,h27,hh0,hh1,hh2,hh3,hh4,hh6,hh7]
          ·linarith only[h12,h21,h24,h27,h6,hh3,hh7]
         ·linarith only[bad,h12,h13,h2,h20,h26,h3,h9,hh0,hh1,hh2,hh3,hh5,hh7]
        ·linarith only[bad,h0,h10,h12,h13,h2,h24,h3,h9,hh0,hh1,hh2,hh3,hh5,hh6]
       ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh5]
     ·rcases lt_or_ge k (3) with hh4|hh4
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·rcases lt_or_ge r (5) with hh6|hh6
        ·rcases lt_or_ge (u/2) (1) with hh7|hh7
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·linarith only[h10,h11,h17,h19,h2,h21,h24,h3,h9,hh6,hh7,hh8]
          ·rcases lt_or_ge k (1) with hh9|hh9
           ·linarith only[h10,h2,h21,h24,h3,h4,h9,hh6,hh9]
           ·linarith only[bad,h10,h11,h17,h19,h20,h24,h4,h5,h9,hh0,hh1,hh6,hh7,hh8,hh9]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·linarith only[bad,h10,h12,h17,h18,h2,h22,h24,h3,h5,h9,hh0,hh1,hh3,hh4,hh7,hh9]
           ·linarith only[bad,h12,h13,h15,h17,h18,h2,h20,h22,h24,h4,h5,h9,hh1,hh3,hh7,hh8,hh9]
          ·linarith only[h10,h13,h2,h24,h3,h4,h9,hh4,hh6,hh8]
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·linarith only[h12,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h10,h12,h13,h2,h20,h24,h3,h5,h9,hh0,hh1,hh7,hh8]
          ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h5,h9,hh0,hh4,hh8]
       ·linarith only[bad,h10,h12,h2,h20,h24,h3,h9,hh0,hh1,hh3,hh4,hh5]
      ·rcases h23 with h23|h23
       ·rcases lt_or_ge w (5) with hh6|hh6
        ·linarith only[bad,h0,h1,h10,h12,h20,h23,h24,h5,hh0,hh1,hh3,hh4,hh6]
        ·rcases lt_or_ge a (1) with hh7|hh7
         ·rcases lt_or_ge g (5) with hh8|hh8
          ·linarith only[h12,h24,h5,hh3,hh6,hh7,hh8]
          ·rcases lt_or_ge (g/4) (2) with hh9|hh9
           ·linarith only[h13,hh8,hh9]
           ·rcases lt_or_ge (g/8) (1) with hh10|hh10
            ·linarith only[h13,h14,hh10,hh9]
            ·rcases lt_or_ge w (11) with hh11|hh11
             ·linarith only[bad,h0,h10,h13,h2,h20,h24,h3,h5,h9,hh0,hh10,hh11,hh9]
             ·rcases lt_or_ge r (6) with hh12|hh12
              ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh10,hh11,hh12]
              ·rcases lt_or_ge g (9) with hh13|hh13
               ·linarith only[h24,hh11,hh12,hh13,hh7]
               ·rcases lt_or_ge (g/4) (3) with hh14|hh14
                ·linarith only[h13,hh13,hh14]
                ·rcases lt_or_ge k (9) with hh15|hh15
                 ·rcases lt_or_ge r (8) with hh16|hh16
                  ·linarith only[h10,h13,h24,h25,h3,h4,hh14,hh16]
                  ·rcases lt_or_ge k (7) with hh17|hh17
                   ·linarith only[bad,h10,h13,h2,h20,h24,h3,h4,h5,h9,hh0,hh10,hh14,hh17]
                   ·rcases lt_or_ge i (1) with hh18|hh18
                    ·rcases lt_or_ge w (15) with hh19|hh19
                     ·linarith only[bad,h0,h10,h13,h2,h20,h24,h3,h5,h9,hh0,hh10,hh14,hh19]
                     ·rcases lt_or_ge k (8) with hh20|hh20
                      ·linarith only[h2,h3,h9,hh18,hh19,hh20]
                      ·rcases lt_or_ge (u/2) (8) with hh21|hh21
                       ·rcases lt_or_ge r (9) with hh22|hh22
                        ·linarith only[h10,h11,h13,h17,h19,h24,hh14,hh20,hh21,hh22]
                        ·rcases lt_or_ge (g/4) (4) with hh23|hh23
                         ·linarith only[bad,h0,h1,h13,h20,h23,h24,h5,hh0,hh10,hh20,hh22,hh23,hh7]
                         ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h5,h9,hh0,hh15,hh18,hh23]
                       ·linarith only[bad,h10,h17,h18,h2,h22,h24,h25,h3,h5,h9,hh0,hh10,hh15,hh18,hh21]
                    ·rcases lt_or_ge (g/4) (4) with hh19|hh19
                     ·linarith only[bad,h13,h20,h23,h24,h5,h9,hh0,hh10,hh16,hh17,hh18,hh19,hh7]
                     ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h5,h9,hh0,hh15,hh19]
                 ·rcases lt_or_ge r (9) with hh16|hh16
                  ·linarith only[bad,h0,h1,h10,h20,h24,h25,h3,h5,hh0,hh10,hh15,hh16]
                  ·rcases lt_or_ge (g/4) (4) with hh17|hh17
                   ·linarith only[bad,h0,h1,h13,h20,h23,h24,h5,hh0,hh10,hh15,hh16,hh17,hh7]
                   ·rcases lt_or_ge (g/8) (2) with hh18|hh18
                    ·linarith only[h13,h14,hh17,hh18]
                    ·rcases lt_or_ge g (20) with hh19|hh19
                     ·linarith only[bad,h0,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh18,hh19]
                     ·rcases lt_or_ge r (14) with hh20|hh20
                      ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh18,hh19,hh20]
                      ·rcases lt_or_ge (g/4) (6) with hh21|hh21
                       ·linarith only[bad,h0,h10,h13,h2,h20,h24,h3,h5,h9,hh0,hh18,hh20,hh21]
                       ·rcases lt_or_ge (g/8) (3) with hh22|hh22
                        ·linarith only[h13,h14,hh21,hh22]
                        ·linarith only[bad,h0,h10,h14,h2,h20,h24,h25,h3,h5,h9,hh0,hh22]
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h15,h20,h23,h24,h5,hh1,hh3,hh4,hh7,hh8]
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·rcases lt_or_ge g (5) with hh10|hh10
            ·linarith only[h12,h15,h24,h5,hh10,hh3,hh8,hh9]
            ·rcases lt_or_ge (g/4) (2) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge (g/8) (1) with hh12|hh12
              ·linarith only[h13,h14,hh11,hh12]
              ·rcases lt_or_ge (g/4) (3) with hh13|hh13
               ·linarith only[bad,h0,h13,h15,h2,h20,h24,h26,h3,h5,h9,hh12,hh13,hh7]
               ·rcases lt_or_ge ((r-e)/2) (5) with hh14|hh14
                ·rcases lt_or_ge u (17) with hh15|hh15
                 ·linarith only[bad,h11,h12,h13,h17,h2,h20,h24,h3,h9,hh0,hh12,hh13,hh14,hh15,hh7]
                 ·linarith only[bad,h12,h17,h2,h20,h22,h24,h25,h26,h3,h9,hh0,hh12,hh14,hh15,hh7]
                ·rcases lt_or_ge k (9) with hh15|hh15
                 ·linarith only[bad,h12,h2,h20,h24,h3,h5,h9,hh0,hh12,hh14,hh15,hh7]
                 ·rcases lt_or_ge g (14) with hh16|hh16
                  ·linarith only[bad,h0,h1,h12,h15,h20,h23,h24,h5,hh12,hh14,hh15,hh16,hh9]
                  ·rcases lt_or_ge (g/4) (4) with hh17|hh17
                   ·linarith only[h13,hh16,hh17]
                   ·rcases lt_or_ge (g/8) (2) with hh20|hh20
                    ·linarith only[h13,h14,hh17,hh20]
                    ·rcases lt_or_ge (g/4) (6) with hh21|hh21
                     ·linarith only[bad,h0,h13,h2,h20,h24,h26,h3,h5,h9,hh0,hh20,hh21,hh7]
                     ·rcases lt_or_ge ((r-e)/2) (9) with hh22|hh22
                      ·linarith only[bad,h12,h13,h14,h15,h2,h20,h24,h25,h26,h3,h9,hh21,hh22,hh7]
                      ·linarith only[bad,h0,h12,h14,h15,h2,h20,h24,h26,h3,h5,h9,hh22,hh7]
           ·rcases lt_or_ge k (4) with hh10|hh10
            ·linarith only[bad,h12,h15,h2,h20,h24,h3,h5,h9,hh1,hh10,hh3,hh9]
            ·rcases lt_or_ge r (5) with hh11|hh11
             ·linarith only[bad,h0,h1,h15,h20,h23,h24,h26,h5,hh1,hh10,hh11,hh9]
             ·rcases lt_or_ge g (6) with hh12|hh12
              ·linarith only[bad,h0,h2,h20,h23,h5,h9,hh1,hh10,hh11,hh12,hh9]
              ·rcases lt_or_ge (g/4) (2) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge (g/8) (1) with hh14|hh14
                ·linarith only[h13,h14,hh13,hh14]
                ·linarith only[bad,h0,h14,h15,h2,h20,h24,h26,h3,h5,h9,hh14,hh9]
       ·rcases lt_or_ge w (6) with hh6|hh6
        ·linarith only[bad,h0,h10,h12,h2,h20,h23,h24,h9,hh0,hh1,hh3,hh4,hh6]
        ·rcases lt_or_ge g (6) with hh7|hh7
         ·linarith only[bad,h0,h12,h2,h20,h23,h9,hh0,hh1,hh3,hh4,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[h13,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·rcases lt_or_ge ((r-e)/2) (4) with hh10|hh10
            ·linarith only[bad,h0,h10,h12,h2,h20,h23,h24,h26,h3,h9,hh0,hh10,hh9]
            ·rcases lt_or_ge k (9) with hh11|hh11
             ·linarith only[bad,h10,h12,h2,h20,h23,h24,h3,h9,hh0,hh10,hh11,hh9]
             ·rcases lt_or_ge g (14) with hh12|hh12
              ·linarith only[bad,h0,h10,h2,h20,h23,h24,h25,h9,hh0,hh11,hh12,hh9]
              ·rcases lt_or_ge (g/4) (4) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge (g/8) (2) with hh15|hh15
                ·linarith only[h13,h14,hh13,hh15]
                ·linarith only[bad,h0,h10,h14,h2,h20,h23,h24,h26,h3,h9,hh0,hh15]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2short72 (mid:Mid72 i k r e w g a y) (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 84*k+19*r-7*e-47*w-14*g+172*i-40*b-127*v+14*D+11*(a-a%2)+12*(g-g%8)+y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=mid
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0: 0≤ i := by omega
  have h1: 0≤ i-b := by omega
  have h2: 0≤ b := by omega
  have h3: 0≤ v := by omega
  have h6: 0≤ 1-e := by omega
  have h7: 0≤ r := by omega
  have h8: 0≤ k+i := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h10: 0≤ a := by omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h13: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
  have h14: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
  have h18: 0≤ D+1 := by omega
  have h19: 0≤ g ∧ 0≤ -(g) := by omega
  have h20: 0≤ r+i-w := by omega
  have h24: 0≤ 1*D+k-r+w ∨ 0≤ 1*D-k+r-w := by omega
  have h26: 0≤ y+i := by exact mi0
  have h27: 0≤ k-1 ∨ 0≤ -1-k ∨ 0≤ r-2 ∨ 0≤ -r ∨ 0≤ w-1 ∨ 0≤ -1-w ∨ 0≤ i-1 ∨ 0≤ y-2 := by clear * - mi4 g0 ii;omega
  by_contra! neg72
  have bad: 0≤ -1-((84)*k+(19)*r+(-7)*e+(-47)*w+(-14)*g+(172)*i+(-40)*b+(-127)*v+(14)*(1*D)+(11)*(2*(a/2))+(12)*(8*(g/8))+(1)*y) := by clear * - neg72;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases lt_or_ge i (1) with hh2|hh2
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·linarith only[h11,h6,h7,hh3]
     ·rcases h24 with h24|h24
      ·linarith only[bad,h0,h1,h11,h19,h20,h24,h26,h3,h9,hh0,hh1,hh3]
      ·rcases h27 with h27|h27|h27|h27|h27|h27|h27|h27
       ·linarith only[bad,h0,h1,h11,h19,h20,h24,h26,h27,h6,h9,hh0,hh1,hh3]
       ·linarith only[h27,h8,hh2]
       ·linarith only[bad,h0,h18,h19,h2,h24,h26,h27,h3,h6,h9,hh0,hh1]
       ·linarith only[bad,h0,h1,h11,h19,h20,h24,h26,h27,h8,h9,hh0,hh1,hh3]
       ·linarith only[bad,h0,h19,h2,h20,h24,h26,h27,h3,h6,h9,hh0,hh1]
       ·linarith only[bad,h0,h1,h11,h18,h19,h24,h26,h27,h8,h9,hh0,hh1,hh3]
       ·linarith only[h27,hh2]
       ·linarith only[bad,h0,h1,h11,h19,h24,h27,h3,h6,h8,h9,hh0,hh1,hh3]
    ·linarith only[bad,h18,h19,h20,h26,h3,h6,h7,h8,h9,hh0,hh1,hh2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i := by omega
  have h1: 0≤ i-b := by omega
  have h2: 0≤ b := by omega
  have h3: 0≤ v := by omega
  have h5: 0≤ e := by omega
  have h6: 0≤ 1-e := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h10: 0≤ a := by omega
  have h11: 0≤ z := by omega
  have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h13: 0≤ g-4*(g/4) ∧ 0≤ -(g-4*(g/4)) := by omega
  have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
  have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
  have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
  have h18: 0≤ D+u-2*(u/2) := by omega
  have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
  have h20: 0≤ D+1 := by omega
  have h21: 0≤ g-4 := by omega
  have h22: 0≤ z ∧ 0≤ -(z) := by omega
  have h23: 0≤ -v ∨ 0≤ e-1 := by omega
  have h24: 0≤ r-g := by omega
  have h25: 0≤ w+r-2*g ∨ 0≤ r+i-2*g := by omega
  have h27: 0≤ r+i-w ∨ 0≤ w-2*g-a+r ∧ 0≤ -w+2*g+a-r := by omega
  have h28: 0≤ 2*r+i-w := by omega
  have h29: 0≤ y+i := by exact mi0
  have h30: 0≤ -e ∨ 0≤ 2-r ∨ 0≤ a-2 ∨ 0≤ i-1 ∧ 0≤ -a ∨ 0≤ y-2 := by clear * - mi1 ge ii an eu;omega
  have h32: 0≤ e-1 ∨ 0≤ i-1 ∨ 0≤ 1-a ∨ 0≤ a-3 ∨ 0≤ y-2 := by clear * - mi3 ii en;omega
  by_contra! neg72
  have bad: 0≤ -1-((84)*k+(19)*r+(-7)*e+(-47)*w+(-14)*g+(172)*i+(-40)*b+(-127)*v+(14)*(1*D)+(11)*(2*(a/2))+(12)*(8*(g/8))+(1)*y) := by clear * - neg72;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h27 with h27|h27
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[h12,h21,h24,h6,hh4]
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·rcases lt_or_ge k (2) with hh6|hh6
        ·linarith only[bad,h12,h2,h20,h21,h24,h25,h29,h3,h9,hh0,hh1,hh4,hh6]
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·rcases h30 with h30|h30|h30|h30|h30
          ·linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h25,h29,h30,h9,hh0,hh1,hh5,hh6,hh7]
          ·linarith only[h21,h24,h30]
          ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h19,h20,h29,h3,h30,h9,hh1,hh4,hh5,hh6,hh7]
          ·linarith only[bad,h1,h11,h13,h17,h19,h20,h25,h29,h30,h6,h9,hh0,hh1,hh5,hh6,hh7]
          ·linarith only[bad,h0,h1,h11,h12,h13,h17,h19,h20,h3,h30,h9,hh0,hh1,hh4,hh5,hh6,hh7]
         ·linarith only[bad,h0,h11,h13,h14,h17,h19,h2,h20,h25,h29,h3,h6,h9,hh0,hh5,hh7]
       ·rcases lt_or_ge g (5) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h17,h18,h22,h27,h29,h3,h9,hh0,hh1,hh4,hh5,hh6]
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·linarith only[h13,hh6,hh7]
         ·rcases lt_or_ge ((r-e)/2) (4) with hh8|hh8
          ·linarith only[h12,h13,h24,h6,hh7,hh8]
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·linarith only[bad,h0,h11,h12,h13,h14,h17,h19,h2,h20,h25,h29,h3,h9,hh0,hh7,hh8,hh9]
           ·linarith only[bad,h0,h1,h12,h14,h17,h18,h22,h25,h27,h29,h3,h6,h9,hh0,hh8,hh9]
     ·linarith only[bad,h0,h2,h20,h21,h25,h27,h29,h3,h6,h9,hh0,hh1]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·linarith only[h12,h21,h24,h6,hh3]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·rcases lt_or_ge w (4) with hh5|hh5
       ·linarith only[bad,h0,h10,h12,h2,h20,h21,h27,h29,h3,h9,hh0,hh1,hh3,hh5]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·rcases h30 with h30|h30|h30|h30|h30
         ·linarith only[bad,h0,h11,h13,h17,h19,h2,h20,h29,h3,h30,h9,hh0,hh1,hh4,hh5,hh6]
         ·linarith only[h21,h24,h30]
         ·linarith only[bad,h0,h11,h15,h17,h19,h2,h20,h21,h27,h29,h3,h30,h6,h9,hh1,hh4]
         ·linarith only[bad,h12,h13,h2,h20,h24,h27,h29,h3,h30,h9,hh0,hh1,hh3,hh6]
         ·linarith only[bad,h0,h11,h12,h13,h17,h19,h2,h20,h3,h30,h9,hh0,hh1,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h27,h29,h3,h6,h9,hh0,hh4,hh6]
      ·rcases lt_or_ge w (5) with hh5|hh5
       ·linarith only[bad,h0,h1,h12,h17,h18,h21,h22,h24,h29,h3,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge k (3) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h2,h3,h9,hh5,hh6,hh7]
         ·linarith only[bad,h15,h2,h20,h24,h27,h29,h3,h6,h9,hh0,hh1,hh7]
        ·rcases lt_or_ge (a/2) (1) with hh7|hh7
         ·rcases h30 with h30|h30|h30|h30|h30
          ·rcases lt_or_ge (g/4) (2) with hh10|hh10
           ·rcases h23 with h23|h23
            ·linarith only[bad,h0,h1,h13,h15,h20,h23,h24,h27,h29,h30,hh1,hh10,hh6,hh7]
            ·linarith only[h23,h30]
           ·rcases lt_or_ge (g/8) (1) with hh11|hh11
            ·linarith only[h13,h14,hh10,hh11]
            ·linarith only[bad,h0,h15,h2,h20,h24,h27,h29,h3,h30,h9,hh0,hh11]
          ·linarith only[h21,h24,h30]
          ·linarith only[h15,h30,hh7]
          ·linarith only[bad,h1,h14,h20,h24,h27,h29,h30,h6,h9,hh0,hh1,hh6]
          ·rcases lt_or_ge w (6) with hh9|hh9
           ·rcases lt_or_ge v (1) with hh10|hh10
            ·linarith only[bad,h0,h1,h12,h20,h24,h30,h6,hh0,hh1,hh10,hh3,hh6,hh9]
            ·linarith only[bad,h0,h12,h2,h20,h24,h30,h6,h9,hh0,hh1,hh10,hh3,hh9]
           ·rcases lt_or_ge (g/4) (2) with hh10|hh10
            ·linarith only[h13,h15,h24,h27,hh10,hh7,hh9]
            ·rcases lt_or_ge (g/8) (1) with hh11|hh11
             ·linarith only[h13,h14,hh10,hh11]
             ·linarith only[bad,h0,h15,h2,h20,h24,h27,h3,h30,h6,h9,hh0,hh11]
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·rcases lt_or_ge u (5) with hh10|hh10
           ·linarith only[bad,h0,h11,h12,h15,h17,h2,h20,h27,h29,h3,h6,h9,hh1,hh10,hh3,hh7]
           ·rcases lt_or_ge r (5) with hh11|hh11
            ·rcases h32 with h32|h32|h32|h32|h32
             ·linarith only[h12,h32,hh11,hh3]
             ·linarith only[h32,hh8]
             ·linarith only[h15,h32,hh7]
             ·rcases lt_or_ge k (4) with hh13|hh13
              ·linarith only[h2,h21,h27,h3,h32,h9,hh11,hh13,hh8]
              ·rcases lt_or_ge (a/2) (2) with hh14|hh14
               ·linarith only[bad,h0,h1,h12,h15,h20,h24,h27,h29,h9,hh1,hh11,hh13,hh14,hh3]
               ·linarith only[bad,h0,h12,h2,h20,h24,h28,h29,h3,h9,hh1,hh11,hh14,hh3]
             ·rcases lt_or_ge k (4) with hh13|hh13
              ·linarith only[bad,h0,h12,h2,h20,h24,h3,h32,h9,hh1,hh11,hh13,hh3,hh7]
              ·linarith only[bad,h0,h1,h12,h15,h20,h24,h27,h3,h32,h9,hh1,hh11,hh13,hh3]
            ·rcases lt_or_ge k (4) with hh12|hh12
             ·linarith only[h17,h2,h22,h3,h9,hh10,hh11,hh12,hh8]
             ·rcases lt_or_ge (g/4) (2) with hh14|hh14
              ·linarith only[bad,h0,h1,h13,h15,h20,h27,h29,h3,h6,h9,hh1,hh11,hh12,hh14]
              ·rcases lt_or_ge ((r-e)/2) (4) with hh15|hh15
               ·linarith only[h12,h13,h24,h6,hh14,hh15]
               ·linarith only[bad,h0,h12,h14,h15,h2,h20,h24,h27,h29,h3,h5,h9,hh15,hh7]
          ·linarith only[bad,h15,h2,h20,h24,h27,h29,h3,h6,h9,hh1,hh7,hh8]
 ·have h0: 0≤ i := by omega
  have h1: 0≤ i-b := by omega
  have h2: 0≤ b := by omega
  have h3: 0≤ v := by omega
  have h6: 0≤ 1-e := by omega
  have h7: 0≤ r := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h10: 0≤ a := by omega
  have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
  have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
  have h18: 0≤ D+u-2*(u/2) := by omega
  have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
  have h21: 0≤ g-4 := by omega
  have h24: 0≤ k-r+w ∧ 0≤ -(k-r+w) := by omega
  have h25: 0≤ u ∧ 0≤ -(u) := by omega
  have h29: 0≤ r+i-g+1*D := by omega
  have h30: 0≤ y+i := by exact mi0
  have h31: 0≤ -e ∨ 0≤ 2-r ∨ 0≤ a-2 ∨ 0≤ i-1 ∧ 0≤ -a ∨ 0≤ y-2 := by clear * - mi1 ge ii an eu;omega
  by_contra! neg72
  have bad: 0≤ -1-((84)*k+(19)*r+(-7)*e+(-47)*w+(-14)*g+(172)*i+(-40)*b+(-127)*v+(14)*(1*D)+(11)*(2*(a/2))+(12)*(8*(g/8))+(1)*y) := by clear * - neg72;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (u/2) (0) with hh1|hh1
   ·linarith only[h19,h25,hh1]
   ·rcases lt_or_ge (g/8) (0) with hh2|hh2
    ·linarith only[h14,h21,hh2]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·linarith only[h12,h6,h7,hh3]
     ·rcases lt_or_ge k (1) with hh4|hh4
      ·linarith only[bad,h0,h12,h2,h24,h29,h3,h30,h9,hh0,hh2,hh3,hh4]
      ·rcases h31 with h31|h31|h31|h31|h31
       ·linarith only[bad,h0,h2,h24,h29,h3,h30,h31,h9,hh0,hh2,hh4]
       ·linarith only[bad,h0,h1,h24,h29,h30,h31,h6,h9,hh0,hh2,hh4]
       ·linarith only[bad,h0,h15,h2,h24,h29,h3,h30,h31,h6,h9,hh2,hh4]
       ·linarith only[bad,h14,h18,h24,h25,h29,h3,h30,h31,h6,h9,hh0,hh1,hh2,hh4]
       ·linarith only[bad,h0,h2,h24,h29,h3,h31,h6,h9,hh0,hh2,hh4]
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
  have h13: 0≤ g-4*(g/4) ∧ 0≤ -(g-4*(g/4)) := by omega
  have h14: 0≤ g-8*(g/8) ∧ 0≤ 7+8*(g/8)-g := by omega
  have h15: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
  have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
  have h18: 0≤ D+u-2*(u/2) := by omega
  have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
  have h20: 0≤ D+1 := by omega
  have h21: 0≤ g-4 := by omega
  have h22: 0≤ z ∧ 0≤ -(z) := by omega
  have h24: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
  have h25: 0≤ 2*r+i-4*v-w := by omega
  have h26: 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by omega
  have h28: 0≤ y+i := by exact mi0
  have h29: 0≤ -e ∨ 0≤ 2-r ∨ 0≤ a-2 ∨ 0≤ i-1 ∧ 0≤ -a ∨ 0≤ y-2 := by clear * - mi1 ge ii an eu;omega
  have h30: 0≤ 2-r ∨ 0≤ -e ∨ 0≤ a-1 ∨ 0≤ i-1 ∨ 0≤ y-3 := by clear * - mi2 ge ii an eu;omega
  have h31: 0≤ e-1 ∨ 0≤ i-1 ∨ 0≤ 1-a ∨ 0≤ a-3 ∨ 0≤ y-2 := by clear * - mi3 ii en;omega
  by_contra! neg72
  have bad: 0≤ -1-((84)*k+(19)*r+(-7)*e+(-47)*w+(-14)*g+(172)*i+(-40)*b+(-127)*v+(14)*(1*D)+(11)*(2*(a/2))+(12)*(8*(g/8))+(1)*y) := by clear * - neg72;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge k (4) with hh4|hh4
      ·rcases h29 with h29|h29|h29|h29|h29
       ·linarith only[h12,h29,hh2,hh3]
       ·linarith only[h29,hh2]
       ·linarith only[bad,h12,h15,h2,h20,h21,h24,h26,h28,h29,h3,h6,h9,hh1,hh3]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h13,h2,h20,h24,h28,h29,h3,h6,h9,hh0,hh1,hh2,hh6]
        ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh6]
       ·rcases h30 with h30|h30|h30|h30|h30
        ·linarith only[h30,hh2]
        ·linarith only[h12,h30,hh2,hh3]
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h12,h21,h24,h26,h30,h6,hh3,hh7]
         ·rcases lt_or_ge g (5) with hh8|hh8
          ·rcases lt_or_ge k (2) with hh9|hh9
           ·linarith only[h12,h2,h21,h24,h3,h30,h4,h6,h9,hh3,hh9]
           ·linarith only[bad,h15,h20,h24,h29,h3,h6,h9,hh0,hh1,hh2,hh7,hh8,hh9]
          ·linarith only[h12,h24,h26,h3,h30,h4,h6,hh3,hh8]
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·rcases lt_or_ge (u/2) (2) with hh8|hh8
          ·linarith only[bad,h10,h11,h17,h19,h2,h20,h24,h29,h3,h30,h6,h9,hh0,hh1,hh2,hh8]
          ·linarith only[bad,h13,h15,h17,h18,h20,h22,h24,h29,h3,h30,h6,h9,hh1,hh2,hh7,hh8]
         ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh7]
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·rcases lt_or_ge (u/2) (3) with hh8|hh8
          ·rcases lt_or_ge k (3) with hh9|hh9
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·linarith only[h10,h12,h2,h21,h24,h3,h6,h9,hh10,hh3,hh9]
            ·rcases lt_or_ge k (2) with hh11|hh11
             ·linarith only[bad,h10,h2,h20,h24,h3,h30,h6,h9,hh0,hh1,hh10,hh11,hh2]
             ·linarith only[bad,h11,h13,h17,h19,h20,h3,h30,h6,h9,hh0,hh1,hh10,hh11,hh2,hh7,hh8]
           ·rcases h27 with h27|h27
            ·linarith only[bad,h0,h1,h11,h12,h13,h17,h19,h20,h27,h30,h6,hh0,hh1,hh3,hh7,hh8,hh9]
            ·linarith only[h11,h12,h17,h19,h21,h24,h27,h6,hh3,hh8,hh9]
          ·linarith only[bad,h1,h12,h13,h17,h18,h19,h22,h25,h26,h30,h6,hh0,hh1,hh3,hh4,hh7,hh8]
         ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh7]
      ·linarith only[bad,h0,h1,h10,h12,h20,h24,h25,h26,h28,h6,hh0,hh1,hh3,hh4]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·rcases lt_or_ge w (4) with hh5|hh5
       ·linarith only[bad,h0,h10,h12,h2,h20,h21,h24,h28,h3,h9,hh0,hh1,hh3,hh5]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·rcases h29 with h29|h29|h29|h29|h29
         ·linarith only[bad,h0,h11,h13,h17,h19,h2,h20,h28,h29,h3,h9,hh0,hh1,hh4,hh5,hh6]
         ·linarith only[h29,hh2]
         ·linarith only[bad,h0,h11,h15,h17,h19,h2,h20,h21,h24,h28,h29,h3,h6,h9,hh1,hh4]
         ·linarith only[bad,h10,h11,h12,h13,h17,h19,h2,h20,h24,h28,h29,h3,h9,hh0,hh1,hh3,hh4,hh6]
         ·linarith only[bad,h0,h11,h12,h13,h17,h19,h2,h20,h29,h3,h9,hh0,hh1,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h28,h3,h6,h9,hh0,hh4,hh6]
      ·rcases lt_or_ge w (5) with hh5|hh5
       ·linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h24,h28,h3,h5,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge k (3) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h2,h3,h9,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h12,h13,h15,h2,h20,h24,h28,h3,h5,h9,hh0,hh1,hh3,hh7,hh8]
          ·linarith only[bad,h10,h13,h14,h2,h20,h24,h28,h3,h4,h6,h9,hh0,hh6,hh8]
        ·rcases lt_or_ge g (5) with hh7|hh7
         ·rcases lt_or_ge (u/2) (2) with hh8|hh8
          ·linarith only[bad,h0,h1,h11,h12,h15,h17,h19,h20,h24,h28,h9,hh1,hh3,hh5,hh6,hh7,hh8]
          ·rcases lt_or_ge D (0) with hh9|hh9
           ·rcases lt_or_ge (a/2) (1) with hh10|hh10
            ·linarith only[bad,h0,h1,h12,h15,h17,h18,h22,h24,h28,h5,h9,hh1,hh10,hh3,hh7,hh8,hh9]
            ·rcases h31 with h31|h31|h31|h31|h31
             ·linarith only[bad,h0,h12,h15,h17,h18,h20,h22,h24,h28,h3,h31,h9,hh1,hh3,hh7,hh8]
             ·linarith only[bad,h1,h12,h20,h26,h28,h31,h5,h9,hh1,hh10,hh3,hh6,hh7]
             ·linarith only[h15,h31,hh10]
             ·rcases lt_or_ge r (5) with hh12|hh12
              ·linarith only[bad,h2,h20,h21,h24,h26,h28,h3,h31,h5,h9,hh1,hh10,hh12]
              ·linarith only[bad,h0,h15,h17,h18,h20,h22,h24,h28,h3,h6,h9,hh1,hh12,hh7,hh8]
             ·rcases lt_or_ge w (7) with hh12|hh12
              ·linarith only[bad,h0,h12,h15,h2,h20,h24,h3,h31,h5,h9,hh1,hh10,hh12,hh3]
              ·linarith only[bad,h0,h15,h2,h20,h24,h26,h3,h31,h5,h9,hh1,hh12,hh7]
           ·linarith only[bad,h0,h1,h12,h15,h24,h28,h3,h5,h9,hh1,hh3,hh6,hh7,hh9]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[h13,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh11|hh11
           ·linarith only[h13,h14,hh11,hh8]
           ·rcases lt_or_ge g (10) with hh12|hh12
            ·linarith only[bad,h0,h10,h2,h20,h24,h26,h28,h3,h6,h9,hh0,hh11,hh12]
            ·rcases lt_or_ge (g/4) (3) with hh13|hh13
             ·linarith only[h13,hh12,hh13]
             ·rcases lt_or_ge w (16) with hh14|hh14
              ·linarith only[bad,h0,h10,h13,h2,h20,h24,h28,h3,h6,h9,hh0,hh11,hh13,hh14]
              ·rcases lt_or_ge k (8) with hh15|hh15
               ·linarith only[bad,h10,h13,h2,h20,h24,h25,h28,h3,h6,h9,hh0,hh11,hh13,hh15]
               ·rcases lt_or_ge (u/2) (8) with hh16|hh16
                ·rcases lt_or_ge (g/4) (4) with hh17|hh17
                 ·rcases h29 with h29|h29|h29|h29|h29
                  ·linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h28,h29,h9,hh0,hh11,hh14,hh15,hh16,hh17]
                  ·linarith only[bad,h1,h10,h14,h20,h24,h25,h26,h28,h29,h5,hh0,hh14,hh15]
                  ·linarith only[bad,h0,h11,h13,h15,h17,h19,h2,h20,h24,h28,h29,h3,h6,h9,hh11,hh13,hh16]
                  ·linarith only[bad,h1,h10,h11,h13,h17,h19,h20,h24,h28,h29,h6,h9,hh0,hh11,hh15,hh16,hh17]
                  ·linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h29,h6,h9,hh0,hh11,hh14,hh15,hh16,hh17]
                 ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h28,h3,h6,h9,hh0,hh16,hh17]
                ·rcases lt_or_ge w (17) with hh17|hh17
                 ·rcases lt_or_ge ((r-e)/2) (4) with hh18|hh18
                  ·linarith only[bad,h1,h10,h12,h17,h18,h22,h24,h25,h26,h28,h6,hh0,hh11,hh14,hh15,hh16,hh18]
                  ·linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h24,h25,h28,h3,h9,hh0,hh11,hh16,hh17,hh18]
                 ·rcases lt_or_ge r (9) with hh18|hh18
                  ·linarith only[bad,h1,h10,h20,h24,h25,h28,h3,h6,hh0,hh11,hh15,hh17,hh18]
                  ·rcases lt_or_ge (g/4) (4) with hh19|hh19
                   ·linarith only[bad,h0,h1,h13,h15,h17,h18,h22,h24,h26,h28,h3,h9,hh11,hh16,hh17,hh18,hh19]
                   ·rcases lt_or_ge (g/8) (2) with hh22|hh22
                    ·linarith only[h13,h14,hh19,hh22]
                    ·rcases lt_or_ge g (22) with hh23|hh23
                     ·linarith only[bad,h0,h10,h2,h20,h24,h26,h28,h3,h6,h9,hh0,hh22,hh23]
                     ·rcases lt_or_ge (g/4) (6) with hh24|hh24
                      ·linarith only[h13,hh23,hh24]
                      ·rcases lt_or_ge (g/8) (3) with hh27|hh27
                       ·linarith only[h13,h14,hh24,hh27]
                       ·linarith only[bad,h0,h10,h14,h2,h20,h24,h26,h28,h3,h6,h9,hh0,hh27]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frthin269 {i b v k r e w g a z u n D:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) :
  0 ≤ 48*k+18*r-5*e-36*w-4*g+103*i-20*b-71*v+4*(4*D)+6*(a-a%2)+12*(g-g%16)+31*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h20 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h21 : 0 ≤ r+i-w := by omega
  have h25 : 0 ≤ 4*D+k-r+w ∨ 0 ≤ 4*D-k+r-w := by omega
  have h26 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ D := by omega
  have h27 : 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h13,h20,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h25 with h25|h25
     ·rcases h26 with h26|h26|h26
      ·linarith only[bad,h0,h1,h20,h21,h25,h26,h27,h3,h6,h9,hh0,hh1]
      ·linarith only[bad,h0,h1,h20,h25,h26,h27,h3,h6,h8,h9,hh0,hh1]
      ·linarith only[bad,h0,h11,h2,h20,h21,h25,h26,h27,h3,h9,hh0,hh1,hh2]
     ·linarith only[bad,h0,h11,h2,h20,h21,h25,h27,h3,h8,h9,hh0,hh1,hh2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h22 : 0 ≤ g-8 := by omega
  have h23 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have thin69 : 0 ≤ g-16 ∨ 0 ≤ 7-r ∨ 0 ≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have h27 : 0 ≤ r-g := by omega
  have h30 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h31 : 0 ≤ 2*r+i-w := by omega
  have h32 : 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
    ·linarith only[h12,h22,h27,h6,hh2]
    ·rcases h30 with h30|h30
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·linarith only[bad,h0,h12,h13,h2,h20,h27,h3,h30,h32,h9,hh0,hh1,hh2,hh5]
      ·linarith only[bad,h0,h13,h14,h2,h20,h27,h3,h30,h32,h6,h9,hh0,hh5]
     ·rcases lt_or_ge w (9) with hh4|hh4
      ·linarith only[bad,h0,h12,h2,h20,h22,h27,h3,h32,h9,hh0,hh1,hh2,hh4]
      ·rcases lt_or_ge k (5) with hh5|hh5
       ·linarith only[bad,h12,h2,h20,h27,h3,h32,h9,hh0,hh1,hh2,hh4,hh5,node69]
       ·rcases lt_or_ge u (2) with hh6|hh6
        ·linarith only[bad,h0,h10,h11,h17,h2,h20,h3,h30,h32,h6,h9,hh0,hh1,hh5,hh6]
        ·rcases lt_or_ge (u/2) (1) with hh7|hh7
         ·linarith only[h19,hh6,hh7]
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·linarith only[bad,h0,h15,h17,h18,h2,h23,h27,h3,h30,h32,h6,h9,hh1,hh7,hh8]
          ·rcases lt_or_ge a (3) with hh9|hh9
           ·linarith only[bad,h0,h17,h18,h2,h23,h27,h3,h30,h32,h6,h9,hh1,hh7,hh8,hh9]
           ·rcases lt_or_ge k (6) with hh10|hh10
            ·linarith only[bad,h12,h15,h17,h18,h2,h23,h27,h3,h30,h32,h9,hh1,hh10,hh2,hh7,hh8,node69]
            ·rcases lt_or_ge u (3) with hh11|hh11
             ·linarith only[bad,h0,h11,h17,h18,h2,h3,h30,h32,h6,h9,hh1,hh10,hh11,hh7,hh8,hh9]
             ·rcases thin69 with thin69|thin69|thin69
              ·rcases lt_or_ge (g/16) (1) with hh13|hh13
               ·linarith only[h14,hh13,thin69]
               ·linarith only[bad,h0,h14,h15,h2,h20,h27,h3,h30,h31,h32,h6,h9,hh13]
              ·linarith only[h22,h27,thin69]
              ·rcases lt_or_ge (g/8) (2) with hh13|hh13
               ·rcases three68 with three68|three68
                ·linarith only[bad,h0,h1,h13,h15,h17,h20,h23,h30,h32,h6,h9,hh1,hh11,hh13,thin69,three68]
                ·linarith only[hh9,three68]
               ·rcases lt_or_ge u (4) with hh14|hh14
                ·linarith only[bad,h0,h11,h13,h14,h17,h2,h20,h3,h30,h32,h6,h9,hh13,hh14,hh8,hh9]
                ·linarith only[bad,h0,h1,h13,h14,h15,h17,h20,h23,h27,h30,h32,h6,h9,hh13,hh14,thin69]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h22 : 0 ≤ g-8 := by omega
  have h27 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h31 : 0 ≤ 4*n-a-2*g+w+r ∨ 0 ≤ 8*n-2*g+r+i := by omega
  have h32 : 0 ≤ D-2*(n/2) := by omega
  have h33 : 0 ≤ n-2*(n/2) ∧ 0 ≤ 1-n+2*(n/2) := by omega
  have h34 : 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases h31 with h31|h31
    ·linarith only[bad,h0,h10,h2,h22,h27,h3,h31,h32,h33,h34,h6,h8,h9,hh0,hh1]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·linarith only[h12,h6,h7,hh3]
     ·rcases lt_or_ge (n/2) (1) with hh5|hh5
      ·linarith only[bad,h0,h2,h22,h27,h3,h31,h32,h33,h34,h6,h9,hh0,hh1,hh5]
      ·rcases lt_or_ge g (9) with hh6|hh6
       ·linarith only[bad,h0,h12,h2,h27,h3,h32,h34,h8,h9,hh0,hh1,hh3,hh5,hh6]
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·linarith only[h13,hh6,hh7]
        ·rcases lt_or_ge (n/2) (2) with hh8|hh8
         ·linarith only[bad,h0,h13,h14,h2,h27,h3,h31,h32,h33,h34,h6,h9,hh0,hh7,hh8]
         ·linarith only[bad,h0,h12,h13,h14,h2,h27,h3,h32,h34,h8,h9,hh0,hh3,hh7,hh8]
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
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h22 : 0 ≤ g-8 := by omega
  have h23 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have thin69 : 0 ≤ g-16 ∨ 0 ≤ 7-r ∨ 0 ≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have h27 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h28 : 0 ≤ 2*r+i-4*v-w := by omega
  have h29 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h31 : 0 ≤ y := by omega
  have h32 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
    ·rcases lt_or_ge u (3) with hh3|hh3
     ·linarith only[h10,h11,h12,h17,h2,h22,h27,h3,h4,h6,h9,hh2,hh3]
     ·linarith only[bad,h1,h10,h12,h17,h20,h23,h27,h28,h3,h31,h4,h6,hh0,hh1,hh2,hh3]
    ·rcases lt_or_ge r (8) with hh3|hh3
     ·rcases lt_or_ge u (2) with hh4|hh4
      ·linarith only[h10,h11,h17,h2,h22,h27,h3,h4,h9,hh3,hh4]
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·linarith only[h19,hh4,hh5]
       ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
        ·rcases lt_or_ge w (10) with hh7|hh7
         ·linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h23,h27,h31,h9,hh0,hh1,hh2,hh4,hh5,hh7]
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·rcases lt_or_ge k (5) with hh9|hh9
           ·rcases lt_or_ge (a/2) (1) with hh10|hh10
            ·linarith only[h12,h13,h15,h17,h2,h23,h27,h3,h9,hh10,hh2,hh4,hh8,hh9,node69]
            ·linarith only[bad,h12,h15,h17,h18,h2,h23,h27,h3,h31,h4,h9,hh1,hh10,hh2,hh5,hh9,node69]
           ·rcases three68 with three68|three68
            ·rcases lt_or_ge u (3) with hh14|hh14
             ·rcases h32 with h32|h32|h32|h32|h32
              ·linarith only[h11,h12,h17,h32,hh14,hh6,hh7,hh9]
              ·linarith only[h11,h13,h17,h27,h32,hh14,hh7,hh8,hh9]
              ·linarith only[bad,h1,h11,h13,h17,h18,h31,h32,h6,hh0,hh1,hh14,hh3,hh5,hh8,hh9,three68]
              ·linarith only[h32,three68]
              ·linarith only[bad,h0,h11,h12,h13,h17,h18,h2,h3,h32,h9,hh0,hh1,hh14,hh2,hh5,hh8,hh9]
             ·rcases lt_or_ge w (12) with hh15|hh15
              ·linarith only[bad,h0,h1,h12,h13,h17,h20,h23,h31,h5,hh0,hh1,hh14,hh15,hh2,hh8,three68]
              ·rcases lt_or_ge r (7) with hh16|hh16
               ·linarith only[h12,h13,h29,hh15,hh16,hh2,hh8,node69]
               ·rcases h32 with h32|h32|h32|h32|h32
                ·linarith only[h12,h32,hh16,hh6]
                ·linarith only[h13,h27,h32,hh15,hh16,hh8]
                ·rcases lt_or_ge (a/2) (2) with hh18|hh18
                 ·linarith only[bad,h1,h13,h15,h17,h20,h23,h27,h31,h32,h6,hh1,hh14,hh16,hh18,hh8,three68]
                 ·linarith only[bad,h1,h15,h17,h20,h23,h27,h29,h31,h4,hh1,hh14,hh18,hh3,node69,three68]
                ·linarith only[h32,three68]
                ·linarith only[bad,h0,h1,h12,h13,h15,h17,h20,h23,h27,h29,h32,hh1,hh14,hh16,hh6,hh8,three68]
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·rcases lt_or_ge k (6) with hh12|hh12
              ·rcases h32 with h32|h32|h32|h32|h32
               ·linarith only[h12,h2,h22,h27,h3,h32,h9,hh11,hh12,hh6,three68]
               ·linarith only[h32,three68]
               ·linarith only[h32,hh11]
               ·linarith only[h2,h32,h9,hh11,hh12,hh7]
               ·linarith only[bad,h12,h17,h18,h2,h22,h23,h27,h3,h32,h9,hh0,hh1,hh11,hh12,hh2,hh5,three68]
              ·rcases lt_or_ge u (3) with hh13|hh13
               ·linarith only[h11,h17,hh12,hh13,hh3,hh7]
               ·rcases h24 with h24|h24
                ·linarith only[bad,h0,h1,h12,h13,h15,h17,h20,h23,h24,h27,h31,h5,hh1,hh13,hh2,hh8,three68]
                ·linarith only[bad,h0,h1,h12,h13,h15,h17,h20,h23,h24,h27,h28,h31,hh1,hh13,hh2,hh8,three68]
             ·linarith only[bad,h1,h12,h13,h15,h17,h18,h23,h27,h31,h4,hh1,hh11,hh2,hh5,hh8,hh9,node69,three68]
          ·linarith only[h10,h13,h27,h29,h3,h4,hh3,hh8,node69]
        ·linarith only[h12,h5,hh3,hh6]
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[h12,h6,hh3,hh4]
      ·rcases lt_or_ge k (5) with hh5|hh5
       ·linarith only[bad,h10,h12,h2,h20,h27,h3,h31,h9,hh0,hh1,hh4,hh5,node69]
       ·rcases lt_or_ge u (2) with hh6|hh6
        ·linarith only[bad,h0,h10,h11,h17,h2,h20,h27,h3,h31,h6,h9,hh0,hh1,hh5,hh6]
        ·rcases lt_or_ge (u/2) (1) with hh7|hh7
         ·linarith only[h19,hh6,hh7]
         ·rcases lt_or_ge w (11) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h12,h17,h18,h23,h27,h31,h9,hh0,hh1,hh3,hh4,hh6,hh7,hh8]
          ·rcases lt_or_ge k (6) with hh9|hh9
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·linarith only[bad,h12,h13,h15,h17,h18,h2,h23,h27,h3,h31,h9,hh1,hh10,hh4,hh6,hh7,hh9,node69]
            ·linarith only[bad,h10,h13,h14,h17,h18,h2,h23,h27,h3,h31,h4,h6,h9,hh0,hh10,hh7,hh9]
           ·rcases lt_or_ge g (10) with hh10|hh10
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·rcases lt_or_ge u (3) with hh12|hh12
              ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h27,h31,h9,hh1,hh11,hh12,hh4,hh7,hh8,hh9]
              ·rcases thin69 with thin69|thin69|thin69
               ·linarith only[hh10,thin69]
               ·linarith only[hh3,thin69]
               ·rcases three68 with three68|three68
                ·linarith only[bad,h0,h1,h13,h15,h17,h20,h23,h27,h31,h6,h9,hh1,hh11,hh12,thin69,three68]
                ·linarith only[h13,h27,hh11,hh3,hh8,three68]
             ·linarith only[h13,hh10,hh11]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge (g/16) (1) with hh12|hh12
              ·linarith only[h13,h14,hh11,hh12]
              ·rcases lt_or_ge k (15) with hh13|hh13
               ·linarith only[bad,h10,h2,h20,h27,h28,h29,h3,h31,h9,hh0,hh12,hh13]
               ·rcases lt_or_ge w (30) with hh14|hh14
                ·linarith only[bad,h0,h1,h10,h20,h27,h28,h31,h6,h9,hh0,hh12,hh13,hh14]
                ·rcases lt_or_ge (g/8) (3) with hh15|hh15
                 ·linarith only[bad,h0,h1,h13,h15,h20,h27,h29,h31,h5,h9,hh12,hh13,hh14,hh15]
                 ·rcases lt_or_ge ((r-e)/2) (8) with hh16|hh16
                  ·linarith only[bad,h1,h10,h12,h13,h20,h27,h28,h3,h31,h6,hh0,hh12,hh13,hh15,hh16]
                  ·rcases lt_or_ge (u/2) (4) with hh17|hh17
                   ·linarith only[bad,h0,h10,h11,h12,h13,h17,h19,h2,h20,h27,h3,h31,h9,hh0,hh12,hh15,hh16,hh17]
                   ·rcases lt_or_ge w (33) with hh18|hh18
                    ·linarith only[bad,h0,h10,h12,h17,h18,h2,h23,h27,h28,h3,h31,h9,hh0,hh12,hh16,hh17,hh18]
                    ·rcases lt_or_ge u (9) with hh20|hh20
                     ·linarith only[bad,h0,h10,h11,h17,h18,h2,h27,h3,h31,h6,h9,hh0,hh12,hh17,hh18,hh20]
                     ·rcases lt_or_ge r (18) with hh21|hh21
                      ·linarith only[bad,h1,h10,h17,h20,h23,h27,h28,h3,h31,h4,h6,hh0,hh12,hh20,hh21]
                      ·rcases lt_or_ge w (36) with hh22|hh22
                       ·linarith only[bad,h0,h1,h10,h17,h20,h23,h27,h28,h31,h6,hh0,hh12,hh20,hh21,hh22]
                       ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                        ·linarith only[bad,h0,h1,h13,h15,h17,h20,h23,h27,h29,h31,h5,h9,hh12,hh20,hh22,hh23]
                        ·rcases lt_or_ge (g/16) (2) with hh24|hh24
                         ·linarith only[h13,h14,hh23,hh24]
                         ·rcases lt_or_ge k (31) with hh25|hh25
                          ·linarith only[bad,h10,h2,h20,h27,h28,h29,h3,h31,h9,hh0,hh24,hh25]
                          ·rcases lt_or_ge (u/2) (8) with hh26|hh26
                           ·linarith only[bad,h0,h1,h11,h14,h15,h17,h19,h20,h27,h31,h6,h9,hh0,hh24,hh25,hh26]
                           ·linarith only[bad,h0,h10,h14,h17,h18,h2,h20,h23,h27,h28,h29,h3,h31,h9,hh0,hh26]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frthin069 {i b v k r e w g a z u n D:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) :
  0 ≤ 29*k+15*r-4*e-19*w-7*g+48*i-53*v+7*(4*D)+4*(a-a%2)+5*(g-g%16):=by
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
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ 4*(u-z/4)-k+r-w ∧ 0 ≤ -(4*(u-z/4)-k+r-w) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h20 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h21 : 0 ≤ r+i-w := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h25 : 0 ≤ 4*D+k-r+w ∨ 0 ≤ 4*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h13,h20,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases lt_or_ge (u-z/4) (1) with hh3|hh3
     ·rcases h25 with h25|h25
      ·linarith only[bad,h11,h15,h2,h20,h21,h25,h7,h9,hh0,hh1,hh2,hh3]
      ·rcases h23 with h23|h23
       ·linarith only[bad,h11,h2,h20,h23,h25,h7,h8,h9,hh0,hh1,hh2]
       ·linarith only[bad,h18,h2,h20,h23,h25,h6,h8,h9,hh0,hh1]
     ·linarith only[bad,h0,h15,h18,h2,h20,h21,h4,h6,h9,hh0,hh1,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h22 : 0 ≤ g-8 := by omega
  have h23 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have thin69 : 0 ≤ g-16 ∨ 0 ≤ 7-r ∨ 0 ≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have h27 : 0 ≤ r-g := by omega
  have h30 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h31 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases h30 with h30|h30
    ·rcases lt_or_ge ((r-e)/2) (4) with hh3|hh3
     ·linarith only[h12,h22,h27,h6,hh3]
     ·linarith only[bad,h12,h2,h20,h27,h3,h30,h6,h9,hh0,hh1,hh3]
    ·rcases thin69 with thin69|thin69|thin69
     ·linarith only[bad,h0,h14,h15,h2,h20,h27,h3,h30,h31,h6,h9,thin69]
     ·linarith only[h22,h27,thin69]
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[h12,h22,h27,h6,hh4]
      ·rcases lt_or_ge w (9) with hh5|hh5
       ·linarith only[bad,h0,h12,h2,h20,h22,h27,h3,h9,hh0,hh1,hh4,hh5]
       ·rcases lt_or_ge u (2) with hh6|hh6
        ·linarith only[bad,h11,h12,h17,h2,h20,h27,h3,h9,hh0,hh1,hh4,hh5,hh6,node69]
        ·rcases three68 with three68|three68
         ·rcases lt_or_ge (u/2) (1) with hh8|hh8
          ·linarith only[h19,hh6,hh8]
          ·linarith only[bad,h0,h15,h17,h18,h2,h23,h27,h30,h6,h9,hh1,hh8,thin69,three68]
         ·linarith only[bad,h0,h12,h15,h17,h2,h20,h23,h27,h30,h6,h9,hh1,hh4,hh6,three68]
 ·have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h22 : 0 ≤ g-8 := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have h27 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h31 : 0 ≤ 4*n-a-2*g+w+r ∨ 0 ≤ 8*n-2*g+r+i := by omega
  have h32 : 0 ≤ D-2*(n/2) := by omega
  have h33 : 0 ≤ n-2*(n/2) ∧ 0 ≤ 1-n+2*(n/2) := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases h31 with h31|h31
    ·linarith only[bad,h10,h2,h22,h27,h3,h31,h32,h33,h4,h6,h8,h9,hh0,hh1]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·linarith only[h12,h6,h7,hh3]
     ·rcases lt_or_ge (n/2) (1) with hh5|hh5
      ·linarith only[bad,h2,h22,h27,h3,h31,h32,h33,h4,h6,h9,hh0,hh1,hh5]
      ·rcases lt_or_ge g (9) with hh6|hh6
       ·linarith only[bad,h12,h2,h27,h32,h7,h8,h9,hh0,hh1,hh3,hh5,hh6]
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·linarith only[h13,hh6,hh7]
        ·rcases lt_or_ge r (4) with hh8|hh8
         ·rcases lt_or_ge (n/2) (2) with hh9|hh9
          ·linarith only[h13,h3,h31,h33,h4,hh7,hh8,hh9]
          ·rcases lt_or_ge (g/8) (3) with hh10|hh10
           ·linarith only[bad,h12,h13,h14,h2,h27,h32,h7,h8,h9,hh0,hh10,hh3,hh9]
           ·linarith only[bad,h12,h13,h14,h2,h27,h3,h31,h32,h33,h8,h9,hh0,hh10,hh3,node69]
         ·linarith only[bad,h13,h14,h2,h27,h3,h31,h32,h33,h4,h6,h9,hh0,hh7,hh8]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h22 : 0 ≤ g-8 := by omega
  have h23 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have thin69 : 0 ≤ g-16 ∨ 0 ≤ 7-r ∨ 0 ≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have h27 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h28 : 0 ≤ 2*r+i-4*v-w := by omega
  have h29 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
    ·rcases lt_or_ge u (3) with hh3|hh3
     ·linarith only[h10,h11,h12,h17,h2,h22,h27,h3,h4,h6,h9,hh2,hh3]
     ·linarith only[bad,h10,h12,h17,h20,h23,h27,h28,h3,h4,h6,hh0,hh1,hh2,hh3]
    ·rcases lt_or_ge r (8) with hh3|hh3
     ·rcases three68 with three68|three68
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·rcases lt_or_ge (u/2) (1) with hh7|hh7
        ·linarith only[h10,h11,h17,h19,h2,h22,h27,h3,h4,h9,hh3,hh7]
        ·rcases lt_or_ge u (3) with hh8|hh8
         ·rcases lt_or_ge r (7) with hh9|hh9
          ·linarith only[h10,h11,h12,h17,h2,h22,h27,h3,h9,hh2,hh8,hh9,node69]
          ·linarith only[bad,h11,h13,h17,h18,h2,h3,h6,h9,hh0,hh1,hh6,hh7,hh8,hh9]
         ·rcases lt_or_ge w (12) with hh9|hh9
          ·linarith only[bad,h0,h12,h13,h17,h20,h23,h5,hh0,hh1,hh2,hh6,hh8,hh9,three68]
          ·rcases lt_or_ge r (7) with hh10|hh10
           ·linarith only[h12,h13,h29,hh10,hh2,hh6,hh9,node69]
           ·rcases lt_or_ge ((r-e)/2) (4) with hh11|hh11
            ·linarith only[bad,h0,h12,h13,h15,h17,h20,h23,h27,h29,hh1,hh10,hh11,hh6,hh8,three68]
            ·linarith only[h12,h5,hh11,hh3]
       ·linarith only[h10,h13,h27,h29,h3,h4,hh3,hh6,node69]
      ·rcases lt_or_ge (u/2) (1) with hh6|hh6
       ·linarith only[h11,h17,h19,h2,h22,h27,h3,h4,h9,hh3,hh6,three68]
       ·rcases h24 with h24|h24
        ·rcases lt_or_ge w (11) with hh10|hh10
         ·linarith only[bad,h0,h12,h17,h18,h2,h22,h23,h24,h27,h9,hh0,hh1,hh10,hh2,hh6,three68]
         ·rcases lt_or_ge k (6) with hh11|hh11
          ·rcases lt_or_ge i (1) with hh12|hh12
           ·linarith only[h2,h3,h9,hh10,hh11,hh12]
           ·rcases lt_or_ge (g/8) (2) with hh13|hh13
            ·linarith only[h12,h13,h27,hh10,hh12,hh13,hh2,node69,three68]
            ·linarith only[h13,h27,h29,h3,h4,hh13,hh3,node69,three68]
          ·rcases lt_or_ge u (3) with hh12|hh12
           ·linarith only[h11,h17,hh10,hh11,hh12,hh3]
           ·rcases lt_or_ge (g/8) (2) with hh13|hh13
            ·linarith only[bad,h0,h12,h13,h15,h17,h20,h23,h24,h27,h5,hh1,hh12,hh13,hh2,three68]
            ·linarith only[h13,h27,h29,h3,h4,hh13,hh3,node69,three68]
        ·rcases lt_or_ge (g/8) (2) with hh10|hh10
         ·rcases lt_or_ge u (3) with hh11|hh11
          ·linarith only[bad,h11,h12,h13,h17,h18,h2,h24,h3,h9,hh0,hh1,hh10,hh11,hh2,hh6]
          ·linarith only[bad,h0,h12,h13,h15,h17,h20,h23,h24,h27,h28,hh1,hh10,hh11,hh2,three68]
         ·linarith only[h13,h27,h29,h3,h4,hh10,hh3,node69,three68]
     ·rcases lt_or_ge w (9) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
       ·linarith only[h12,h6,hh3,hh5]
       ·linarith only[bad,h0,h10,h12,h2,h20,h27,h3,h9,hh0,hh1,hh3,hh4,hh5]
      ·rcases lt_or_ge u (2) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
        ·linarith only[h12,h6,hh3,hh6]
        ·rcases lt_or_ge k (4) with hh7|hh7
         ·linarith only[bad,h10,h12,h2,h20,h27,h3,h4,h9,hh0,hh1,hh6,hh7,node69]
         ·linarith only[bad,h10,h11,h12,h17,h2,h20,h27,h3,h9,hh0,hh1,hh4,hh5,hh6,hh7]
       ·rcases lt_or_ge (u/2) (1) with hh6|hh6
        ·linarith only[h19,hh5,hh6]
        ·rcases lt_or_ge u (3) with hh7|hh7
         ·linarith only[bad,h10,h11,h17,h18,h2,h27,h3,h4,h6,h9,hh0,hh1,hh3,hh6,hh7]
         ·rcases thin69 with thin69|thin69|thin69
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h14,hh9,thin69]
           ·rcases lt_or_ge r (11) with hh10|hh10
            ·linarith only[h10,h27,h28,h3,h4,hh10,thin69]
            ·rcases lt_or_ge g (17) with hh11|hh11
             ·linarith only[bad,h2,h20,h29,h3,h6,h9,hh0,hh10,hh11,hh9]
             ·rcases lt_or_ge (g/8) (3) with hh13|hh13
              ·linarith only[h13,hh11,hh13]
              ·rcases lt_or_ge ((r-e)/2) (8) with hh14|hh14
               ·linarith only[h10,h12,h13,h27,h28,h3,h4,h6,hh13,hh14]
               ·rcases lt_or_ge k (15) with hh15|hh15
                ·linarith only[bad,h10,h12,h2,h20,h27,h3,h4,h9,hh0,hh14,hh15,hh9,node69]
                ·rcases lt_or_ge u (8) with hh16|hh16
                 ·linarith only[bad,h10,h11,h13,h17,h2,h20,h27,h3,h6,h9,hh0,hh13,hh15,hh16,hh9]
                 ·rcases lt_or_ge (u/2) (4) with hh17|hh17
                  ·linarith only[h19,hh16,hh17]
                  ·rcases lt_or_ge g (25) with hh18|hh18
                   ·linarith only[bad,h12,h17,h18,h2,h23,h28,h29,h3,h9,hh0,hh14,hh17,hh18,hh9]
                   ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                    ·linarith only[h13,hh18,hh19]
                    ·rcases lt_or_ge (g/16) (2) with hh20|hh20
                     ·linarith only[h13,h14,hh19,hh20]
                     ·rcases lt_or_ge g (43) with hh21|hh21
                      ·linarith only[bad,h10,h2,h20,h27,h28,h3,h4,h6,h9,hh0,hh20,hh21]
                      ·rcases lt_or_ge (g/8) (6) with hh22|hh22
                       ·linarith only[h13,hh21,hh22]
                       ·rcases lt_or_ge (g/16) (3) with hh23|hh23
                        ·linarith only[h13,h14,hh22,hh23]
                        ·linarith only[bad,h10,h14,h2,h20,h27,h28,h3,h4,h6,h9,hh0,hh23]
          ·linarith only[hh3,thin69]
          ·rcases three68 with three68|three68
           ·rcases lt_or_ge w (15) with hh10|hh10
            ·linarith only[bad,h0,h10,h17,h20,h23,h27,h6,hh0,hh1,hh10,hh7,thin69,three68]
            ·rcases lt_or_ge ((r-e)/2) (5) with hh11|hh11
             ·linarith only[h12,h3,h4,h6,hh10,hh11,thin69]
             ·rcases lt_or_ge r (11) with hh12|hh12
              ·linarith only[h12,hh10,hh11,hh12,node69,thin69]
              ·rcases lt_or_ge (g/8) (2) with hh13|hh13
               ·linarith only[bad,h0,h13,h15,h2,h20,h27,h3,h6,h9,hh1,hh12,hh13,thin69]
               ·rcases lt_or_ge (g/16) (1) with hh14|hh14
                ·linarith only[h13,h14,hh13,hh14]
                ·linarith only[bad,h10,h2,h20,h27,h3,h4,h6,h9,hh0,hh12,hh14,thin69]
           ·rcases lt_or_ge g (10) with hh10|hh10
            ·linarith only[bad,h0,h15,h17,h20,h23,h27,h4,h6,hh1,hh10,hh3,hh7,three68]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge ((r-e)/2) (7) with hh12|hh12
              ·linarith only[h12,h13,h27,h3,h4,h6,hh11,hh12,thin69,three68]
              ·rcases lt_or_ge u (4) with hh13|hh13
               ·linarith only[bad,h11,h12,h13,h14,h17,h2,h20,h27,h3,h9,hh0,hh11,hh12,hh13,node69,three68]
               ·linarith only[bad,h0,h12,h14,h17,h2,h20,h23,h27,h4,h9,hh0,hh12,hh13,thin69,three68]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem frzhfirst64x70 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:6≤j)
 (tw:(e+u)%4≤1) (hb:64=H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (hdv:64∣H) (gt3:g≤2*H ∨ 3*H≤g) (gt4:g≤3*H ∨ 4*H≤g) (cd:g≤H ∨ 3*H≤g ∨ g≤c) (cn:0≤c) (cg:g-H≤c)
 (yl:-((e+u)%2)≤y) (rise:g=H → 5*H+8≤4*(e+u) → 6*H≤4*(y+e+u)) :
  0≤15*k+20*r-8*e-9*w-12*g+44*i-42*v+12*D+1*c+3*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 clear hj gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩

 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ (u-z)-k+r-w ∧ 0≤ -((u-z)-k+r-w):=by clear * - ord;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ D+k-r+w ∨ 0≤ D-k+r-w:=by clear * - zl;omega
  have h27: 0≤ e+(u-z)-4*((e+(u-z))/4) ∧ 0≤ 1-e-(u-z)+4*((e+(u-z))/4):=by clear * - tw zd4;omega
  have h28: 0≤ ((e+(u-z))/2)-2*((e+(u-z))/4) ∧ 0≤ -(((e+(u-z))/2)-2*((e+(u-z))/4)):=by clear * - tw zd4;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h31: 0≤ y+e+(u-z)-2*((e+(u-z))/2):=by clear * - yl zd4;omega
  by_contra! bad64
  have bad: 0≤ -1-(15*k+20*r-8*e-9*w-12*g+44*i-42*v+12*D+1*c+3*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases h19 with h19|h19
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases lt_or_ge ((e+(u-z))/2) (0) with hh3|hh3
     ·linarith only[bad,h0,h12,h16,h19,h21,h27,h28,h29,h31,h5,h7,h8,hh3]
     ·linarith only[bad,h0,h11,h12,h16,h17,h19,h21,h29,h31,hh2,hh3]
   ·linarith only[bad,h0,h16,h19,h2,h21,h27,h28,h29,h31,h4,h6,h9]
  ·rcases h18 with h18|h18
   ·rcases h19 with h19|h19
    ·rcases lt_or_ge ((e+(u-z))/2) (0) with hh3|hh3
     ·linarith only[bad,h12,h16,h18,h19,h2,h21,h27,h28,h29,h31,h8,h9,hh3]
     ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
      ·linarith only[h11,h6,h7,hh4]
      ·linarith only[bad,h0,h11,h12,h16,h18,h2,h21,h29,h31,h8,h9,hh3,hh4]
    ·linarith only[bad,h0,h15,h16,h18,h19,h2,h21,h27,h28,h29,h31,h6,h9]
   ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh3|hh3
    ·linarith only[bad,h0,h12,h15,h16,h18,h2,h27,h28,h29,h31,h4,h5,h9,hh3]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
     ·linarith only[h11,h6,h7,hh4]
     ·rcases h19 with h19|h19
      ·linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h21,h28,h29,h31,h9,hh3,hh4]
      ·linarith only[bad,h0,h12,h15,h16,h19,h2,h21,h28,h29,h31,h4,h6,h9,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-64:=by clear * - ge gd0;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h24: 0≤ 2*r+i-w:=by clear * - wc;omega
  have h27: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h28: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h31: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(15*k+20*r-8*e-9*w-12*g+44*i-42*v+12*D+1*c+3*y):=by clear * - bad64;omega
  linarith only[bad,h0,h15,h16,h2,h20,h24,h27,h28,h29,h31,h4,h6,h9]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h21: 0≤ u ∧ 0≤ -(u):=by clear * - un;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h25: 0≤ r+i-g+D:=by clear * - lg;omega
  have h29: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h30: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h31: 0≤ c:=by clear * - cn;omega
  have h33: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(15*k+20*r-8*e-9*w-12*g+44*i-42*v+12*D+1*c+3*y):=by clear * - bad64;omega
  rcases h23 with h23|h23
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[h11,h6,h7,hh2]
   ·rcases lt_or_ge i (1) with hh3|hh3
    ·rcases lt_or_ge k (1) with hh4|hh4
     ·rcases lt_or_ge ((e+u)/2) (0) with hh5|hh5
      ·linarith only[h21,h29,h30,h5,hh5]
      ·linarith only[bad,h11,h2,h20,h21,h25,h3,h31,h33,h9,hh2,hh3,hh4,hh5]
     ·linarith only[bad,h0,h2,h20,h23,h25,h29,h30,h31,h33,h6,h9,hh4]
    ·linarith only[bad,h11,h2,h20,h23,h25,h29,h30,h31,h33,h6,h9,hh2,hh3]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh2|hh2
   ·linarith only[h11,h23,h6,hh2]
   ·linarith only[bad,h0,h11,h19,h2,h20,h25,h29,h30,h31,h33,h6,h9,hh2]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ u-z-k+r-w ∧ 0≤ -(u-z-k+r-w):=by clear * - ord;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-64:=by clear * - ge gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h27: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h28: 0≤ c:=by clear * - cn;omega
  have h29: 0≤ c+H-g:=by clear * - cg;omega
  have h30: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  have h32: 0≤ H-g ∨ 0≤ g-3*H ∨ 0≤ c-g:=by clear * - cd;omega
  have h33: 0≤ H-g ∨ 0≤ g-2*H:=by clear * - upper;omega
  have h34: 0≤ H-2*g ∨ 0≤ 5*H+7-4*(e+u) ∨ 0≤ 4*(y+e+u)-6*H ∨ 0≤ g-2*H:=by clear * - rise upper lower ge;omega
  have h35: 0≤ g-H:=by clear * - lower ge;omega
  have h36: 0≤ -v ∨ 0≤ v-1:=by clear * - vn;omega
  have h37: 0≤ -i ∨ 0≤ i-1:=by clear * - ii;omega
  have h38: 0≤ -e ∨ 0≤ e-1:=by clear * - en;omega
  have h39: 0≤ D+2*e+u-4*((e+u)/4):=by clear * - tw lo en;omega
  have h40: 0≤ D+2-2*e-u+4*((e+u)/4):=by clear * - tw lo en eu;omega
  have h41: 0≤ 4*((e+u)/4)-e-u ∨ 0≤ e+u-4*((e+u)/4)-1:=by clear * - tw;omega
  have h44: 0≤ a-2 ∨ 0≤ -a ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - an;omega
  have h45: 0≤ r-k ∨ 0≤ k-r-1:=by clear * - er;omega
  have h48: 0≤ 3*r-2*g+2*i:=by clear * - wm wp an en ii;omega
  have h50: 0≤ g-4*H ∨ 0≤ 3*H-g:=by clear * - gt4;omega
  have h53: 0≤ H-g-1 ∨ 0≤ g-H-1 ∨ 0≤ 5*H+4-4*(e+u) ∨ 0≤ 4*(y+e+u)-6*H:=by clear * - rise hdv;omega
  have h55: 0≤ H-64:=by clear * - hb;omega
  have h56: 0≤ 64-H:=by clear * - hb;omega
  by_contra! bad64
  have bad: 0≤ -1-(15*k+20*r-8*e-9*w-12*g+44*i-42*v+12*D+1*c+3*y):=by clear * - bad64;omega
  rcases lt_or_ge r (43) with hh0|hh0
  ·linarith only[h10,h16,h20,h21,h3,h4,hh0]
  ·rcases lt_or_ge ((r-e)/2) (22) with hh1|hh1
   ·rcases h34 with h34|h34|h34|h34
    ·linarith only[h16,h34,h35]
    ·linarith only[h10,h11,h12,h16,h18,h2,h20,h3,h34,h35,h4,h6,h9,hh1]
    ·rcases lt_or_ge (u/2) (42) with hh3|hh3
     ·linarith only[bad,h10,h11,h12,h14,h15,h16,h18,h2,h20,h29,h3,h34,h55,h6,h9,hh1,hh3]
     ·rcases h41 with h41|h41
      ·rcases lt_or_ge ((e+u)/4) (22) with hh5|hh5
       ·linarith only[h11,h14,h41,hh0,hh1,hh3,hh5]
       ·rcases h33 with h33|h33
        ·rcases h44 with h44|h44|h44
         ·linarith only[bad,h11,h12,h15,h16,h18,h20,h21,h22,h26,h29,h34,h44,h55,h6,hh1,hh5]
         ·rcases h23 with h23|h23
          ·linarith only[bad,h0,h12,h18,h20,h23,h29,h33,h34,h39,h44,h56,h6,hh0,hh5]
          ·linarith only[h23,h44]
         ·rcases h36 with h36|h36
          ·linarith only[bad,h11,h12,h15,h18,h20,h22,h26,h29,h33,h34,h36,h44,h56,h6,hh1,hh5]
          ·linarith only[bad,h11,h12,h15,h16,h18,h20,h21,h26,h29,h34,h36,h44,h55,h6,hh1,hh5]
        ·linarith only[h11,h3,h33,h4,h48,h55,h6,hh1]
      ·rcases lt_or_ge ((e+u)/4) (22) with hh5|hh5
       ·rcases h37 with h37|h37
        ·linarith only[h10,h11,h12,h16,h18,h2,h20,h26,h3,h37,h6,h9,hh1,hh5]
        ·linarith only[bad,h10,h11,h12,h18,h2,h20,h29,h34,h37,h4,h40,h41,h55,h9,hh0,hh1,hh5]
       ·linarith only[bad,h11,h12,h18,h21,h22,h29,h3,h34,h40,h41,h48,h55,h6,hh1,hh5]
    ·linarith only[h11,h3,h34,h4,h48,h55,h6,hh1]
   ·rcases lt_or_ge (u/2) (40) with hh2|hh2
    ·rcases h37 with h37|h37
     ·rcases lt_or_ge ((r-e)/2) (23) with hh4|hh4
      ·linarith only[h10,h11,h12,h14,h16,h18,h2,h20,h3,h37,h6,h9,hh2,hh4]
      ·linarith only[bad,h0,h10,h11,h12,h14,h15,h18,h19,h2,h20,h26,h27,h29,h30,h40,h56,h9,hh2,hh4]
     ·linarith only[bad,h10,h11,h12,h14,h15,h16,h18,h2,h20,h27,h28,h3,h30,h37,h40,h9,hh1,hh2]
    ·rcases h38 with h38|h38
     ·rcases lt_or_ge (u/2) (42) with hh4|hh4
      ·rcases h34 with h34|h34|h34|h34
       ·linarith only[h16,h34,h35]
       ·rcases lt_or_ge k (43) with hh6|hh6
        ·rcases lt_or_ge ((e+u)/4) (21) with hh7|hh7
         ·rcases lt_or_ge w (84) with hh8|hh8
          ·linarith only[bad,h0,h10,h12,h13,h16,h18,h19,h2,h20,h26,h27,h28,h30,h38,h9,hh2,hh8]
          ·rcases h33 with h33|h33
           ·rcases lt_or_ge ((r-e)/2) (23) with hh10|hh10
            ·rcases h37 with h37|h37
             ·linarith only[h11,h12,h18,h2,h26,h3,h37,h9,hh10,hh7,hh8]
             ·rcases lt_or_ge k (41) with hh12|hh12
              ·linarith only[h2,h3,h4,h9,hh12,hh8]
              ·linarith only[bad,h11,h12,h18,h19,h27,h29,h30,h33,h37,h38,h40,h56,hh1,hh12,hh7]
            ·linarith only[bad,h0,h11,h12,h13,h15,h18,h2,h26,h27,h29,h30,h33,h5,h56,h9,hh10,hh2,hh6]
           ·linarith only[bad,h10,h12,h15,h18,h2,h20,h26,h27,h29,h3,h30,h33,h34,h40,h55,h9,hh6]
         ·linarith only[h26,h34,h56,hh7]
        ·linarith only[bad,h0,h10,h12,h15,h18,h19,h20,h27,h29,h30,h34,h38,h40,h56,hh6]
       ·linarith only[bad,h0,h10,h11,h12,h14,h18,h19,h2,h20,h29,h34,h38,h39,h40,h55,h9,hh1,hh4]
       ·linarith only[bad,h0,h10,h12,h14,h15,h18,h2,h20,h27,h29,h3,h30,h34,h38,h40,h55,h9,hh4]
      ·rcases h33 with h33|h33
       ·rcases h34 with h34|h34|h34|h34
        ·linarith only[h16,h34,h35]
        ·linarith only[h14,h34,h5,h56,hh4]
        ·linarith only[bad,h0,h11,h12,h15,h18,h19,h2,h22,h29,h33,h34,h38,h56,h9,hh1]
        ·linarith only[h33,h34,h55]
       ·rcases h32 with h32|h32|h32
        ·linarith only[h32,h33,h55]
        ·rcases h45 with h45|h45
         ·rcases lt_or_ge ((e+u)/4) (64) with hh8|hh8
          ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h26,h27,h29,h3,h30,h32,h5,h55,h9,hh8]
          ·rcases h50 with h50|h50
           ·linarith only[bad,h0,h10,h15,h2,h20,h21,h27,h29,h30,h38,h40,h48,h50,h55,h9]
           ·rcases h41 with h41|h41
            ·linarith only[bad,h0,h10,h2,h20,h21,h27,h29,h30,h32,h38,h39,h41,h48,h9]
            ·linarith only[bad,h0,h12,h15,h18,h19,h22,h27,h29,h30,h38,h41,h45,h50,h56,hh8]
         ·linarith only[bad,h0,h10,h20,h21,h27,h29,h30,h32,h38,h39,h40,h45,h48]
        ·linarith only[bad,h0,h10,h15,h2,h20,h21,h27,h30,h32,h33,h38,h40,h48,h55,h9]
     ·rcases h33 with h33|h33
      ·rcases h53 with h53|h53|h53|h53
       ·linarith only[h35,h53]
       ·linarith only[h33,h53]
       ·rcases h23 with h23|h23
        ·rcases h44 with h44|h44|h44
         ·linarith only[bad,h0,h12,h13,h18,h2,h20,h27,h28,h3,h30,h35,h38,h40,h44,h53,h56,h9,hh2]
         ·linarith only[bad,h0,h11,h12,h13,h14,h18,h20,h23,h26,h27,h29,h30,h33,h38,h44,h56,hh1,hh2]
         ·linarith only[bad,h0,h12,h13,h18,h2,h20,h27,h28,h3,h30,h35,h38,h40,h44,h53,h56,h9,hh2]
        ·linarith only[bad,h0,h12,h13,h18,h2,h20,h23,h27,h28,h3,h30,h35,h38,h40,h53,h56,h9,hh2]
       ·rcases h23 with h23|h23
        ·linarith only[bad,h0,h11,h12,h15,h18,h2,h22,h23,h29,h33,h38,h53,h56,h9,hh1]
        ·linarith only[bad,h0,h11,h12,h15,h18,h19,h2,h20,h23,h29,h33,h53,h56,h9,hh1]
      ·rcases h32 with h32|h32|h32
       ·linarith only[h32,h33,h55]
       ·rcases lt_or_ge ((r-e)/2) (64) with hh6|hh6
        ·linarith only[h10,h11,h20,h21,h3,h32,h4,h55,h6,hh6]
        ·rcases h50 with h50|h50
         ·linarith only[bad,h0,h10,h2,h20,h21,h27,h29,h30,h39,h40,h48,h50,h55,h6,h9]
         ·rcases lt_or_ge ((e+u)/4) (64) with hh8|hh8
          ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h27,h29,h3,h30,h32,h38,h40,h55,h9,hh8]
          ·rcases h36 with h36|h36
           ·rcases h44 with h44|h44|h44
            ·linarith only[bad,h0,h15,h2,h20,h22,h27,h29,h30,h32,h36,h40,h44,h6,h9]
            ·linarith only[bad,h0,h11,h12,h18,h20,h27,h29,h30,h36,h38,h39,h44,h50,h56,hh6,hh8]
            ·linarith only[bad,h0,h11,h15,h2,h20,h27,h29,h30,h36,h38,h40,h44,h50,h56,h9,hh6]
           ·linarith only[bad,h0,h12,h15,h18,h2,h21,h27,h29,h30,h36,h39,h50,h56,h6,h9,hh8]
       ·linarith only[bad,h0,h10,h2,h20,h21,h27,h30,h32,h33,h39,h40,h48,h55,h6,h9]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2wide70 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 58*k+14*r-6*e-34*w-8*g+116*i-24*b-88*v+8*D+7*(a-a%2)+8*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h25 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((58)*k+(14)*r+(-6)*e+(-34)*w+(-8)*g+(116)*i+(-24)*b+(-88)*v+(8)*(1*D)+(7)*(2*(a/2))+(8)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h25 with h25|h25|h25
     ·linarith only[bad,h0,h1,h11,h18,h19,h20,h25,h6,h9,hh0,hh1,hh2]
     ·linarith only[bad,h0,h1,h11,h18,h19,h25,h6,h8,h9,hh0,hh1,hh2]
     ·linarith only[bad,h0,h11,h19,h2,h20,h25,h3,h8,h9,hh0,hh1,hh2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h28 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((58)*k+(14)*r+(-6)*e+(-34)*w+(-8)*g+(116)*i+(-24)*b+(-88)*v+(8)*(1*D)+(7)*(2*(a/2))+(8)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h27 with h27|h27
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[h12,h21,h24,h6,hh4]
      ·rcases lt_or_ge (u/2) (1) with hh6|hh6
       ·linarith only[bad,h0,h11,h12,h17,h19,h2,h20,h25,h3,h6,h9,hh0,hh1,hh4,hh6]
       ·rcases lt_or_ge r (5) with hh7|hh7
        ·linarith only[bad,h0,h12,h17,h18,h2,h22,h25,h27,h3,h9,hh0,hh1,hh4,hh6,hh7]
        ·rcases lt_or_ge (g/4) (2) with hh8|hh8
         ·linarith only[bad,h0,h13,h17,h18,h2,h22,h27,h3,h6,h9,hh0,hh1,hh6,hh7,hh8]
         ·linarith only[bad,h0,h13,h14,h2,h20,h25,h27,h3,h6,h9,hh0,hh8]
     ·linarith only[bad,h0,h2,h20,h21,h25,h27,h3,h6,h9,hh0,hh1]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·linarith only[h12,h21,h24,h6,hh3]
     ·rcases lt_or_ge (u/2) (1) with hh5|hh5
      ·linarith only[bad,h0,h10,h11,h12,h17,h19,h2,h20,h27,h3,h6,h9,hh0,hh1,hh3,hh5]
      ·rcases lt_or_ge w (5) with hh6|hh6
       ·linarith only[bad,h0,h12,h17,h18,h2,h21,h22,h24,h3,h9,hh0,hh1,hh3,hh5,hh6]
       ·rcases lt_or_ge k (3) with hh7|hh7
        ·linarith only[bad,h12,h2,h20,h24,h3,h9,hh0,hh1,hh3,hh6,hh7]
        ·rcases lt_or_ge (a/2) (1) with hh8|hh8
         ·rcases lt_or_ge (u/2) (2) with hh9|hh9
          ·rcases lt_or_ge (g/4) (2) with hh10|hh10
           ·linarith only[h11,h13,h15,h17,h19,h27,hh10,hh6,hh7,hh8,hh9]
           ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h27,h3,h6,h9,hh0,hh10,hh9]
          ·rcases lt_or_ge r (5) with hh10|hh10
           ·linarith only[bad,h0,h1,h12,h15,h17,h18,h22,h24,h27,h9,hh1,hh10,hh3,hh7,hh8,hh9]
           ·rcases lt_or_ge w (6) with hh12|hh12
            ·linarith only[bad,h0,h1,h17,h18,h19,h22,h24,h6,h9,hh0,hh1,hh10,hh12,hh9]
            ·rcases lt_or_ge (g/4) (2) with hh13|hh13
             ·linarith only[h13,h15,h27,hh10,hh12,hh13,hh8]
             ·rcases lt_or_ge ((r-e)/2) (4) with hh14|hh14
              ·linarith only[h12,h13,h24,h6,hh13,hh14]
              ·linarith only[bad,h0,h12,h14,h15,h2,h20,h24,h27,h3,h5,h9,hh0,hh14]
         ·rcases lt_or_ge w (7) with hh9|hh9
          ·linarith only[bad,h0,h12,h2,h20,h24,h3,h9,hh1,hh3,hh8,hh9]
          ·rcases lt_or_ge k (4) with hh10|hh10
           ·linarith only[bad,h12,h2,h20,h24,h3,h9,hh1,hh10,hh3,hh8,hh9]
           ·rcases lt_or_ge w (8) with hh11|hh11
            ·linarith only[bad,h0,h1,h12,h20,h24,h9,hh1,hh10,hh11,hh3,hh8]
            ·rcases lt_or_ge (a/2) (2) with hh12|hh12
             ·rcases lt_or_ge (g/4) (2) with hh13|hh13
              ·linarith only[h13,h15,h24,h27,hh11,hh12,hh13]
              ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h6,h9,hh13,hh8]
             ·rcases lt_or_ge (g/4) (2) with hh13|hh13
              ·linarith only[bad,h0,h12,h13,h15,h2,h20,h27,h28,h3,h9,hh1,hh12,hh13,hh3]
              ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h6,h9,hh12,hh13]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((58)*k+(14)*r+(-6)*e+(-34)*w+(-8)*g+(116)*i+(-24)*b+(-88)*v+(8)*(1*D)+(7)*(2*(a/2))+(8)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh2|hh2
   ·linarith only[h14,h21,hh2]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
    ·linarith only[h12,h6,h7,hh3]
    ·rcases lt_or_ge k (1) with hh4|hh4
     ·linarith only[bad,h0,h12,h2,h29,h3,h9,hh0,hh2,hh3,hh4]
     ·linarith only[bad,h0,h2,h24,h29,h3,h6,h9,hh0,hh2,hh4]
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
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((58)*k+(14)*r+(-6)*e+(-34)*w+(-8)*g+(116)*i+(-24)*b+(-88)*v+(8)*(1*D)+(7)*(2*(a/2))+(8)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge k (3) with hh6|hh6
        ·linarith only[h10,h17,h19,h2,h21,h22,h24,h3,h9,hh4,hh5,hh6]
        ·rcases lt_or_ge g (5) with hh7|hh7
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·rcases h27 with h27|h27
           ·linarith only[bad,h0,h1,h10,h20,h24,h27,h6,hh0,hh1,hh2,hh6,hh8]
           ·linarith only[h12,h21,h24,h27,h6,hh3,hh8]
          ·linarith only[h12,h26,h6,hh3,hh5,hh7,hh8]
         ·linarith only[h10,h12,h24,h26,h6,hh3,hh5,hh7]
       ·rcases lt_or_ge k (2) with hh6|hh6
        ·linarith only[h17,h19,h2,h22,h3,h4,h9,hh2,hh4,hh6]
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·rcases lt_or_ge w (7) with hh8|hh8
          ·linarith only[bad,h13,h20,h3,h6,h9,hh0,hh1,hh2,hh5,hh6,hh7,hh8]
          ·linarith only[h12,h13,h26,h3,h4,h6,hh3,hh7,hh8]
         ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh7]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·linarith only[bad,h0,h10,h11,h12,h17,h19,h2,h20,h24,h3,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge u (3) with hh5|hh5
       ·linarith only[bad,h0,h10,h11,h12,h17,h18,h2,h24,h3,h6,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge w (5) with hh6|hh6
        ·linarith only[bad,h0,h1,h10,h12,h17,h20,h22,h24,h5,h9,hh0,hh1,hh3,hh5,hh6]
        ·rcases lt_or_ge k (3) with hh7|hh7
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h12,h13,h2,h20,h3,h5,h9,hh0,hh1,hh3,hh6,hh7,hh8]
          ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h6,h9,hh0,hh7,hh8]
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·rcases lt_or_ge v (1) with hh9|hh9
           ·linarith only[bad,h0,h1,h10,h12,h20,h24,h5,hh0,hh1,hh3,hh7,hh8,hh9]
           ·linarith only[bad,h0,h10,h12,h2,h20,h24,h25,h9,hh0,hh1,hh3,hh8,hh9]
          ·rcases lt_or_ge (g/4) (2) with hh9|hh9
           ·rcases lt_or_ge (a/2) (1) with hh10|hh10
            ·linarith only[h12,h13,h15,h24,h5,hh10,hh3,hh8,hh9]
            ·rcases lt_or_ge w (7) with hh11|hh11
             ·linarith only[bad,h0,h12,h15,h2,h20,h24,h3,h5,h9,hh1,hh10,hh11,hh3]
             ·linarith only[bad,h0,h13,h15,h2,h20,h24,h26,h3,h5,h9,hh1,hh11,hh9]
           ·rcases lt_or_ge (g/8) (1) with hh10|hh10
            ·linarith only[h13,h14,hh10,hh9]
            ·rcases lt_or_ge r (7) with hh11|hh11
             ·linarith only[bad,h0,h10,h2,h20,h24,h26,h3,h9,hh0,hh10,hh11]
             ·rcases lt_or_ge g (11) with hh12|hh12
              ·linarith only[bad,h0,h2,h20,h26,h3,h6,h9,hh0,hh10,hh11,hh12]
              ·rcases lt_or_ge (g/4) (3) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge k (8) with hh14|hh14
                ·linarith only[bad,h10,h13,h2,h20,h24,h25,h3,h6,h9,hh0,hh10,hh13,hh14]
                ·rcases lt_or_ge r (8) with hh15|hh15
                 ·linarith only[bad,h1,h10,h13,h20,h24,h25,h26,h3,hh0,hh10,hh13,hh14,hh15]
                 ·rcases lt_or_ge (u/2) (8) with hh16|hh16
                  ·rcases lt_or_ge e (1) with hh17|hh17
                   ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h9,hh0,hh10,hh14,hh16,hh17]
                   ·rcases lt_or_ge ((r-e)/2) (4) with hh18|hh18
                    ·linarith only[h12,h6,hh15,hh18]
                    ·rcases lt_or_ge (g/4) (4) with hh19|hh19
                     ·linarith only[bad,h0,h11,h12,h13,h17,h19,h2,h20,h3,h9,hh0,hh10,hh16,hh17,hh18,hh19]
                     ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h6,h9,hh0,hh16,hh19]
                  ·rcases lt_or_ge w (17) with hh17|hh17
                   ·rcases lt_or_ge ((r-e)/2) (4) with hh18|hh18
                    ·linarith only[h12,h6,hh15,hh18]
                    ·linarith only[bad,h0,h10,h12,h17,h18,h2,h22,h24,h3,h9,hh0,hh10,hh15,hh16,hh17,hh18]
                   ·rcases lt_or_ge r (9) with hh18|hh18
                    ·linarith only[bad,h1,h10,h20,h24,h25,h3,h6,hh0,hh10,hh14,hh17,hh18]
                    ·rcases lt_or_ge u (17) with hh19|hh19
                     ·linarith only[bad,h0,h10,h11,h17,h18,h2,h24,h3,h6,h9,hh0,hh10,hh16,hh17,hh19]
                     ·rcases lt_or_ge (g/4) (4) with hh20|hh20
                      ·linarith only[bad,h0,h1,h13,h15,h17,h20,h22,h24,h26,h3,h9,hh10,hh18,hh19,hh20]
                      ·rcases lt_or_ge (g/8) (2) with hh21|hh21
                       ·linarith only[h13,h14,hh20,hh21]
                       ·rcases lt_or_ge r (15) with hh22|hh22
                        ·linarith only[bad,h0,h10,h2,h20,h24,h26,h3,h9,hh0,hh21,hh22]
                        ·rcases lt_or_ge g (23) with hh23|hh23
                         ·linarith only[bad,h0,h2,h20,h26,h3,h6,h9,hh0,hh21,hh22,hh23]
                         ·rcases lt_or_ge (g/4) (6) with hh24|hh24
                          ·linarith only[h13,hh23,hh24]
                          ·rcases lt_or_ge (g/8) (3) with hh26|hh26
                           ·linarith only[h13,h14,hh24,hh26]
                           ·linarith only[bad,h0,h10,h14,h2,h20,h24,h26,h3,h6,h9,hh0,hh26]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2short70 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 8*k+2*r-4*w-2*g+16*i-4*b-16*v+2*D+1*(a-a%2)+1*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((8)*k+(2)*r+(-4)*w+(-2)*g+(16)*i+(-4)*b+(-16)*v+(2)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases h22 with h22|h22
    ·rcases h24 with h24|h24
     ·linarith only[bad,h0,h1,h19,h20,h22,h24,h7,h9,hh0,hh1]
     ·linarith only[bad,h0,h1,h19,h22,h24,h8,h9,hh0,hh1]
    ·linarith only[bad,h0,h18,h19,h22,h9,hh0,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((8)*k+(2)*r+(-4)*w+(-2)*g+(16)*i+(-4)*b+(-16)*v+(2)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases h25 with h25|h25
  ·rcases lt_or_ge (a/2) (0) with hh1|hh1
   ·linarith only[h10,h15,hh1]
   ·rcases lt_or_ge (g/8) (0) with hh2|hh2
    ·linarith only[h14,h21,hh2]
    ·rcases h23 with h23|h23
     ·rcases h27 with h27|h27
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·rcases lt_or_ge w (4) with hh6|hh6
        ·linarith only[bad,h0,h20,h21,h25,h9,hh1,hh2,hh6]
        ·rcases lt_or_ge g (5) with hh7|hh7
         ·linarith only[bad,h0,h11,h17,h19,h2,h20,h3,h9,hh1,hh2,hh5,hh6,hh7]
         ·linarith only[bad,h0,h11,h17,h19,h2,h20,h25,h3,h9,hh1,hh2,hh5,hh7]
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·rcases lt_or_ge r (6) with hh8|hh8
         ·linarith only[bad,h1,h17,h18,h22,h23,h24,h27,hh1,hh2,hh5,hh6,hh8]
         ·rcases lt_or_ge g (6) with hh9|hh9
          ·linarith only[bad,h0,h20,h9,hh1,hh2,hh8,hh9]
          ·rcases lt_or_ge (g/4) (2) with hh10|hh10
           ·linarith only[h13,hh10,hh9]
           ·rcases lt_or_ge (u/2) (2) with hh11|hh11
            ·linarith only[bad,h0,h11,h13,h14,h17,h19,h2,h20,h25,h3,h9,hh1,hh10,hh11]
            ·linarith only[bad,h0,h1,h14,h17,h18,h22,h23,h25,h27,h9,hh1,hh11]
        ·linarith only[bad,h0,h25,h27,h9,hh1,hh2,hh6]
      ·rcases lt_or_ge w (4) with hh5|hh5
       ·linarith only[bad,h0,h20,h21,h25,h9,hh1,hh2,hh5]
       ·rcases lt_or_ge (u/2) (1) with hh6|hh6
        ·rcases lt_or_ge g (5) with hh7|hh7
         ·linarith only[bad,h0,h11,h17,h19,h2,h20,h3,h9,hh1,hh2,hh5,hh6,hh7]
         ·linarith only[bad,h0,h11,h17,h19,h2,h20,h25,h3,h9,hh1,hh2,hh6,hh7]
        ·rcases lt_or_ge k (3) with hh8|hh8
         ·linarith only[bad,h17,h18,h2,h20,h21,h22,h24,h3,h9,hh1,hh2,hh6,hh8]
         ·rcases lt_or_ge w (6) with hh9|hh9
          ·linarith only[bad,h0,h1,h20,h23,h24,hh1,hh2,hh8,hh9]
          ·rcases lt_or_ge (g/4) (2) with hh10|hh10
           ·rcases lt_or_ge (a/2) (1) with hh11|hh11
            ·linarith only[h13,h15,h24,h27,hh10,hh11,hh9]
            ·linarith only[bad,h0,h20,h24,h9,hh11,hh2]
           ·rcases lt_or_ge (g/8) (1) with hh11|hh11
            ·linarith only[h13,h14,hh10,hh11]
            ·linarith only[bad,h0,h20,h24,h9,hh1,hh11]
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[h12,h21,h24,h6,hh4]
      ·rcases lt_or_ge (g/8) (1) with hh6|hh6
       ·rcases lt_or_ge (g/4) (2) with hh7|hh7
        ·linarith only[bad,h0,h12,h13,h20,h23,h9,hh1,hh2,hh4,hh7]
        ·linarith only[h13,h14,hh6,hh7]
       ·linarith only[bad,h0,h20,h24,h9,hh1,hh6]
  ·linarith only[bad,h0,h10,h14,h15,h20,h21,h25,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((8)*k+(2)*r+(-4)*w+(-2)*g+(16)*i+(-4)*b+(-16)*v+(2)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·linarith only[bad,h0,h29,h9,hh0,hh1]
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
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((8)*k+(2)*r+(-4)*w+(-2)*g+(16)*i+(-4)*b+(-16)*v+(2)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge u (5) with hh5|hh5
       ·linarith only[bad,h10,h11,h12,h17,h18,h2,h21,h24,h3,h6,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·rcases lt_or_ge w (6) with hh7|hh7
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h1,h10,h17,h20,h22,h24,h27,hh0,hh1,hh2,hh5,hh7]
          ·linarith only[h12,h21,h24,h27,h6,hh3,hh7]
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·linarith only[h12,h13,h26,h6,hh3,hh6,hh7,hh8]
          ·linarith only[bad,h13,h20,h9,hh0,hh1,hh2,hh6,hh8]
        ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh6]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·rcases lt_or_ge w (4) with hh5|hh5
       ·linarith only[bad,h0,h10,h20,h21,h24,h9,hh0,hh1,hh5]
       ·rcases lt_or_ge g (5) with hh6|hh6
        ·linarith only[bad,h0,h11,h17,h19,h2,h20,h3,h9,hh0,hh1,hh4,hh5,hh6]
        ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h9,hh0,hh1,hh4,hh6]
      ·rcases lt_or_ge u (3) with hh5|hh5
       ·linarith only[bad,h0,h10,h11,h12,h17,h18,h2,h24,h3,h5,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge k (3) with hh6|hh6
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·linarith only[bad,h12,h13,h17,h2,h20,h22,h3,h5,h9,hh0,hh1,hh3,hh5,hh6,hh7]
         ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h9,hh0,hh6,hh7]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h12,h20,h23,h24,h5,hh0,hh1,hh3,hh6,hh8]
          ·rcases lt_or_ge g (6) with hh9|hh9
           ·rcases lt_or_ge (g/4) (2) with hh10|hh10
            ·rcases lt_or_ge (a/2) (1) with hh11|hh11
             ·linarith only[h12,h13,h15,h24,h5,hh10,hh11,hh3,hh8]
             ·linarith only[bad,h0,h12,h13,h20,h5,h9,hh1,hh10,hh11,hh3]
            ·linarith only[h13,hh10,hh9]
           ·rcases lt_or_ge (g/4) (2) with hh10|hh10
            ·linarith only[h13,hh10,hh9]
            ·rcases lt_or_ge (g/8) (1) with hh11|hh11
             ·linarith only[h13,h14,hh10,hh11]
             ·rcases lt_or_ge g (11) with hh12|hh12
              ·linarith only[bad,h0,h10,h20,h24,h25,h3,h9,hh0,hh11,hh12]
              ·rcases lt_or_ge (g/4) (3) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge w (16) with hh14|hh14
                ·linarith only[bad,h0,h10,h13,h20,h24,h9,hh0,hh11,hh13,hh14]
                ·rcases lt_or_ge (u/2) (8) with hh16|hh16
                 ·rcases lt_or_ge g (13) with hh17|hh17
                  ·linarith only[bad,h0,h11,h17,h19,h2,h20,h3,h9,hh0,hh11,hh14,hh16,hh17]
                  ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h9,hh0,hh11,hh16,hh17]
                 ·rcases lt_or_ge r (9) with hh17|hh17
                  ·linarith only[bad,h0,h1,h10,h17,h18,h22,h24,h25,h3,h9,hh0,hh11,hh16,hh17]
                  ·rcases lt_or_ge k (9) with hh18|hh18
                   ·linarith only[bad,h10,h17,h18,h2,h20,h22,h24,h3,h9,hh0,hh11,hh16,hh17,hh18]
                   ·rcases lt_or_ge w (18) with hh19|hh19
                    ·linarith only[bad,h0,h1,h10,h20,h23,h24,hh0,hh11,hh17,hh18,hh19]
                    ·rcases lt_or_ge (g/4) (4) with hh20|hh20
                     ·linarith only[bad,h0,h13,h15,h20,h24,h26,h5,h9,hh11,hh19,hh20]
                     ·rcases lt_or_ge (g/8) (2) with hh21|hh21
                      ·linarith only[h13,h14,hh20,hh21]
                      ·rcases lt_or_ge g (23) with hh22|hh22
                       ·linarith only[bad,h0,h10,h20,h24,h25,h3,h9,hh0,hh21,hh22]
                       ·rcases lt_or_ge (g/4) (6) with hh23|hh23
                        ·linarith only[h13,hh22,hh23]
                        ·rcases lt_or_ge (u/2) (16) with hh24|hh24
                         ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h9,hh0,hh23,hh24]
                         ·linarith only[bad,h0,h1,h10,h14,h17,h18,h20,h22,h24,h25,h3,h9,hh0,hh24]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h12,h13,h20,h23,h9,hh0,hh1,hh3,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·rcases lt_or_ge g (11) with hh10|hh10
            ·linarith only[bad,h0,h10,h20,h23,h24,h26,h9,hh0,hh10,hh9]
            ·rcases lt_or_ge (g/4) (3) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge w (16) with hh12|hh12
              ·linarith only[bad,h0,h10,h13,h20,h24,h9,hh0,hh11,hh12,hh9]
              ·rcases lt_or_ge i (1) with hh13|hh13
               ·rcases lt_or_ge g (13) with hh14|hh14
                ·rcases lt_or_ge ((r-e)/2) (4) with hh15|hh15
                 ·linarith only[h10,h12,h24,h26,h6,hh12,hh13,hh15]
                 ·linarith only[bad,h0,h12,h20,h23,h9,hh0,hh14,hh15,hh9]
                ·rcases lt_or_ge (g/4) (4) with hh15|hh15
                 ·linarith only[h13,hh14,hh15]
                 ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                  ·linarith only[h13,h14,hh15,hh16]
                  ·rcases lt_or_ge g (23) with hh17|hh17
                   ·linarith only[bad,h0,h10,h20,h23,h24,h26,h9,hh0,hh16,hh17]
                   ·rcases lt_or_ge (g/4) (6) with hh18|hh18
                    ·linarith only[h13,hh17,hh18]
                    ·rcases lt_or_ge ((r-e)/2) (8) with hh19|hh19
                     ·linarith only[h10,h12,h13,h24,h26,h6,hh13,hh18,hh19]
                     ·linarith only[bad,h0,h10,h12,h14,h20,h23,h24,h26,h9,hh0,hh19]
               ·linarith only[bad,h10,h14,h20,h24,h25,h3,h9,hh0,hh13,hh9]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem fruhstd70 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:4≤j)
 (hl : -2≤y) (tw : -((e+u)%4)≤y) (near:u=0 → 4*((e+n)/4)≤e+y) :
  0≤54*k+36*r-17*e-4*w-50*g+108*i+6*b-108*v+19*D+35*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 clear hj gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩

 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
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
  have h13: 0≤ D+(u-z)-2*((u-z)/2):=by clear * - lo zd4;omega
  have h14: 0≤ (u-z)-2*((u-z)/2) ∧ 0≤ 1-(u-z)+2*((u-z)/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h20: 0≤ -v ∨ 0≤ w ∨ 0≤ k+w-1:=by clear * - z3 iv ii;omega
  have h21: 0≤ D+k-r+w ∨ 0≤ D-k+r-w:=by clear * - zl;omega
  have h23: 0≤ -v ∨ 0≤ k-1+2*w ∧ 0≤ 1-2*w-k ∨ 0≤ 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h24: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h25: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h27: 0≤ 2+y:=by clear * - hl;omega
  have h28: 0≤ e+(u-z)-4*((e+(u-z))/4) ∧ 0≤ 3-e-(u-z)+4*((e+(u-z))/4):=by clear * - ii;omega
  have h29: 0≤ y+e+(u-z)-4*((e+(u-z))/4):=by clear * - tw zd4;omega
  have h30: 0≤ k-r+w+e-1 ∨ 0≤ -1-k+r-w-e ∨ 0≤ y+0:=by clear * - tw zd4 ord;omega
  have h31: 0≤ k-r+w+e-2 ∨ 0≤ -1-k+r-w-e ∨ 0≤ y+1:=by clear * - tw zd4 ord;omega
  by_contra! bad64
  have bad: 0≤ -1-(54*k+36*r-17*e-4*w-50*g+108*i+6*b-108*v+19*D+35*y):=by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·linarith only[h11,h6,h7,hh0]
  ·rcases h18 with h18|h18
   ·rcases lt_or_ge k (2) with hh2|hh2
    ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh3|hh3
     ·rcases lt_or_ge k (1) with hh4|hh4
      ·rcases h25 with h25|h25
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·linarith only[h10,h11,h12,h16,h25,h28,h3,h4,h8,hh3,hh6]
        ·rcases lt_or_ge ((u-z)/2) (-1) with hh7|hh7
         ·linarith only[bad,h0,h10,h11,h12,h14,h15,h16,h2,h25,h27,h9,hh4,hh6,hh7]
         ·linarith only[bad,h0,h10,h11,h12,h13,h16,h2,h25,h27,h5,h9,hh4,hh6,hh7]
       ·linarith only[bad,h12,h15,h16,h2,h25,h27,h28,h3,h5,h9,hh3,hh4]
      ·rcases lt_or_ge v (1) with hh5|hh5
       ·linarith only[bad,h0,h12,h15,h16,h18,h2,h27,h28,h5,hh3,hh4,hh5]
       ·linarith only[h18,h2,h4,h9,hh2,hh5]
     ·rcases h24 with h24|h24|h24|h24
      ·rcases h19 with h19|h19
       ·rcases h21 with h21|h21
        ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h24,h29,hh0,hh3]
        ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h24,h29,h9,hh0,hh3]
       ·linarith only[h19,h24]
      ·linarith only[bad,h0,h12,h15,h16,h2,h24,h27,h29,h6,h9,hh2,hh3]
      ·rcases lt_or_ge ((u-z)/2) (0) with hh5|hh5
       ·linarith only[bad,h0,h11,h14,h15,h16,h18,h2,h29,h6,h9,hh0,hh3,hh5]
       ·rcases h19 with h19|h19
        ·linarith only[bad,h0,h11,h12,h13,h16,h17,h19,h2,h24,h29,hh0,hh3,hh5]
        ·linarith only[h12,h14,h19,h24,hh2,hh5]
      ·linarith only[bad,h12,h15,h16,h17,h2,h24,h27,h29,h4,h6,h9,hh3]
    ·rcases h19 with h19|h19
     ·linarith only[bad,h0,h11,h15,h16,h17,h19,h2,h27,h7,hh0,hh2]
     ·rcases h31 with h31|h31|h31
      ·linarith only[bad,h0,h15,h16,h19,h2,h27,h31,h4,h6]
      ·linarith only[bad,h0,h15,h16,h18,h2,h27,h31,h5,h9,hh2]
      ·linarith only[bad,h0,h15,h16,h18,h19,h2,h31,h6,h9]
   ·rcases h21 with h21|h21
    ·rcases lt_or_ge k (2) with hh3|hh3
     ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[h11,h12,h18,h28,hh4,hh5]
       ·linarith only[bad,h0,h11,h16,h18,h2,h21,h27,h5,h9,hh3,hh5]
      ·rcases h19 with h19|h19
       ·rcases h24 with h24|h24|h24|h24
        ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h24,h29,hh0,hh4]
        ·linarith only[bad,h0,h16,h19,h2,h21,h24,h27,h6,h9,hh3]
        ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h24,h29,hh0,hh4]
        ·linarith only[bad,h15,h16,h17,h19,h2,h21,h24,h27,h6,h9]
       ·linarith only[bad,h0,h12,h16,h19,h2,h21,h29,h6,h9,hh3,hh4]
     ·rcases h19 with h19|h19
      ·linarith only[bad,h0,h11,h15,h16,h17,h19,h2,h27,h7,hh0,hh3]
      ·rcases h31 with h31|h31|h31
       ·linarith only[bad,h0,h16,h19,h2,h21,h27,h31,h4,h6]
       ·linarith only[bad,h0,h16,h19,h2,h21,h27,h31,h4,h5,hh3]
       ·linarith only[bad,h0,h16,h19,h2,h21,h31,h4,h6,h9]
    ·rcases lt_or_ge ((u-z)/2) (0) with hh3|hh3
     ·rcases h19 with h19|h19
      ·rcases h30 with h30|h30|h30
       ·linarith only[h12,h14,h30,h6,hh3]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·linarith only[h11,h18,h30,hh6]
        ·rcases lt_or_ge k (1) with hh7|hh7
         ·rcases lt_or_ge ((u-z)/2) (-1) with hh8|hh8
          ·linarith only[bad,h0,h11,h12,h14,h15,h16,h18,h2,h27,h9,hh6,hh7,hh8]
          ·linarith only[bad,h0,h11,h12,h13,h16,h18,h2,h27,h5,h9,hh6,hh7,hh8]
         ·linarith only[bad,h0,h11,h15,h16,h19,h2,h21,h27,h5,hh6,hh7]
       ·linarith only[bad,h0,h11,h16,h18,h19,h2,h21,h30,h9,hh0]
      ·rcases h30 with h30|h30|h30
       ·linarith only[h12,h14,h30,h6,hh3]
       ·rcases lt_or_ge ((u-z)/2) (-1) with hh7|hh7
        ·rcases h20 with h20|h20|h20
         ·linarith only[bad,h0,h12,h14,h15,h16,h18,h2,h20,h27,h6,h9,hh7]
         ·linarith only[bad,h0,h12,h14,h15,h16,h18,h2,h20,h27,h6,h9,hh7]
         ·linarith only[bad,h0,h12,h14,h15,h16,h2,h20,h27,h4,h6,h9,hh7]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
         ·linarith only[h11,h18,h30,hh8]
         ·rcases h23 with h23|h23|h23
          ·linarith only[bad,h0,h11,h12,h13,h16,h19,h2,h23,h27,h9,hh7,hh8]
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·linarith only[bad,h0,h11,h15,h16,h19,h2,h23,h27,hh10,hh8]
           ·rcases lt_or_ge r (3) with hh11|hh11
            ·linarith only[h2,h23,h30,h4,h5,h9,hh10,hh11]
            ·linarith only[bad,h0,h12,h13,h16,h2,h23,h27,h30,h4,h9,hh11,hh7]
          ·linarith only[bad,h0,h16,h2,h21,h23,h27,h30,h4,h5,h9]
       ·linarith only[bad,h0,h15,h16,h18,h19,h2,h30,h4,h6,h9]
     ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh4|hh4
      ·linarith only[h14,h28,h5,hh3,hh4]
      ·rcases h19 with h19|h19
       ·rcases h24 with h24|h24|h24|h24
        ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h21,h24,h29,h9,hh0,hh4]
        ·linarith only[bad,h0,h12,h16,h19,h2,h21,h24,h27,h29,h6,h9,hh4]
        ·linarith only[bad,h0,h11,h12,h16,h19,h2,h21,h24,h29,h9,hh0,hh4]
        ·linarith only[bad,h11,h12,h16,h17,h2,h21,h24,h27,h29,h6,h9,hh0,hh4]
       ·linarith only[bad,h0,h12,h16,h19,h2,h21,h29,h4,h6,h9,hh4]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-16:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h27: 0≤ 2+y:=by clear * - hl;omega
  by_contra! bad64
  have bad: 0≤ -1-(54*k+36*r-17*e-4*w-50*g+108*i+6*b-108*v+19*D+35*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·linarith only[bad,h0,h15,h16,h2,h20,h21,h27,h6,h9]
  ·linarith only[bad,h0,h15,h16,h19,h2,h21,h27,h6,h8,h9]
 ·have ny:=near un
  have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0≤ g-16:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h24: 0≤ n-a-2*g+w+r ∨ 0≤ 2*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+D:=by clear * - lg;omega
  have h26: 0≤ D:=by clear * - lo un;omega
  have h29: 0≤ 2+y:=by clear * - hl;omega
  have h32: 0≤ e+n-4*((e+n)/4) ∧ 0≤ 3-e-n+4*((e+n)/4):=by clear * - ii;omega
  have h33: 0≤ e+y-4*((e+n)/4):=by clear * - ny;omega
  have h34: 0≤ g-1-n-e ∨ 0≤ y+e-g+0:=by clear * - ny gd0;omega
  have h35: 0≤ g-5-n-e ∨ 0≤ y+e-g+4:=by clear * - ny gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(54*k+36*r-17*e-4*w-50*g+108*i+6*b-108*v+19*D+35*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·linarith only[bad,h0,h10,h16,h2,h20,h24,h26,h29,h3,h32,h33,h6,h9]
  ·rcases lt_or_ge w (3) with hh3|hh3
   ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
    ·linarith only[h11,h6,h7,hh4]
    ·rcases h34 with h34|h34
     ·rcases lt_or_ge k (1) with hh6|hh6
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·linarith only[h11,h24,h3,h34,h4,h5,hh7]
       ·rcases h35 with h35|h35
        ·linarith only[bad,h16,h19,h2,h20,h24,h25,h32,h33,h35,h5,hh3,hh6]
        ·linarith only[bad,h11,h16,h2,h20,h25,h3,h35,h9,hh3,hh6,hh7]
      ·rcases lt_or_ge r (3) with hh7|hh7
       ·linarith only[bad,h0,h16,h19,h2,h20,h24,h25,h32,h33,h34,hh6,hh7]
       ·rcases h35 with h35|h35
        ·linarith only[bad,h0,h16,h19,h2,h20,h24,h25,h32,h33,h35,h4,hh3]
        ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
         ·linarith only[bad,h11,h16,h2,h20,h24,h25,h32,h33,h34,h4,hh6,hh7,hh9]
         ·linarith only[bad,h0,h11,h16,h2,h20,h25,h35,h4,h6,h9,hh9]
     ·linarith only[bad,h0,h11,h16,h2,h20,h25,h34,h4,h6,h9,hh4]
   ·linarith only[bad,h16,h2,h20,h24,h25,h3,h32,h33,h4,h6,h9,hh3]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ u-z-k+r-w ∧ 0≤ -(u-z-k+r-w):=by clear * - ord;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-16:=by clear * - ge gd0;omega
  have h17: 0≤ g-16*(g/16) ∧ 0≤ -(g-16*(g/16)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ 2+y:=by clear * - hl;omega
  have h27: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 3-e-u+4*((e+u)/4):=by clear * - ii;omega
  have h28: 0≤ y+e+u-4*((e+u)/4):=by clear * - tw;omega
  by_contra! bad64
  have bad: 0≤ -1-(54*k+36*r-17*e-4*w-50*g+108*i+6*b-108*v+19*D+35*y):=by clear * - bad64;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[h10,h16,h20,h21,h3,h4,hh0]
  ·rcases lt_or_ge ((r-e)/2) (6) with hh1|hh1
   ·rcases lt_or_ge ((e+u)/4) (5) with hh2|hh2
    ·linarith only[h10,h11,h12,h16,h18,h2,h20,h27,h3,h4,h6,h9,hh1,hh2]
    ·rcases lt_or_ge (g/16) (2) with hh3|hh3
     ·rcases h23 with h23|h23
      ·rcases lt_or_ge w (22) with hh5|hh5
       ·rcases lt_or_ge u (21) with hh6|hh6
        ·linarith only[bad,h0,h10,h12,h15,h16,h18,h2,h20,h28,h3,h6,h9,hh2,hh6]
        ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h23,h26,h6,hh0,hh5,hh6]
       ·linarith only[bad,h15,h17,h2,h22,h26,h6,h9,hh0,hh3,hh5]
      ·linarith only[bad,h11,h15,h16,h2,h20,h22,h23,h26,h6,h9,hh1]
     ·linarith only[h10,h11,h17,h20,h22,h3,h4,h6,hh1,hh3]
   ·rcases lt_or_ge k (10) with hh2|hh2
    ·linarith only[bad,h10,h11,h15,h16,h2,h20,h26,h3,h6,h9,hh1,hh2]
    ·rcases lt_or_ge (g/16) (2) with hh4|hh4
     ·rcases h23 with h23|h23
      ·linarith only[bad,h0,h10,h11,h15,h17,h2,h20,h23,h26,h9,hh1,hh2,hh4]
      ·linarith only[bad,h0,h11,h15,h17,h2,h20,h23,h26,h6,h9,hh1,hh4]
     ·linarith only[bad,h0,h10,h15,h17,h2,h20,h22,h26,h6,h9,hh4]
end ProximityPrize.SubmissionBinaryLower.T60
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem frzhfirst71 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:7≤j)
 (tw:(e+u)%4≤1) (hb:128≤H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (hdv:128∣H) (gt3:g≤2*H ∨ 3*H≤g) (cd:g≤H ∨ 3*H≤g ∨ g≤c) (cn:0≤c) (cg:g-H≤c)
 (yl:-((e+u)%2)≤y) (rise:g=H → H+2≤e+u → 3*H≤2*(y+e+u)) :
 0≤5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ (u-z)-k+r-w ∧ 0≤ -((u-z)-k+r-w):=by clear * - ord;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ D+k-r+w ∨ 0≤ D-k+r-w:=by clear * - zl;omega
  have h22: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ D:=by clear * - lo ord zd4;omega
  have h27: 0≤ e+(u-z)-4*((e+(u-z))/4) ∧ 0≤ 1-e-(u-z)+4*((e+(u-z))/4):=by clear * - tw zd4;omega
  have h28: 0≤ ((e+(u-z))/2)-2*((e+(u-z))/4) ∧ 0≤ -(((e+(u-z))/2)-2*((e+(u-z))/4)):=by clear * - tw zd4;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h30: 0≤ y+e+(u-z)-2*((e+(u-z))/2):=by clear * - yl zd4;omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases h19 with h19|h19
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h22 with h22|h22|h22
     ·linarith only[bad,h0,h11,h16,h17,h19,h21,h22,h27,h28,h29,h30,hh2]
     ·linarith only[bad,h0,h11,h16,h19,h21,h22,h27,h28,h29,h30,h8,hh2]
     ·rcases lt_or_ge ((e+(u-z))/2) (0) with hh4|hh4
      ·linarith only[bad,h0,h12,h16,h19,h21,h27,h28,h29,h30,h5,h7,h8,hh4]
      ·linarith only[bad,h0,h11,h12,h16,h17,h19,h2,h22,h27,h28,h29,h30,h9,hh2,hh4]
   ·linarith only[bad,h0,h16,h19,h2,h21,h27,h28,h29,h30,h4,h6,h9]
  ·rcases h19 with h19|h19
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh3|hh3
     ·linarith only[bad,h0,h12,h15,h16,h19,h27,h28,h29,h30,h5,h7,h8,hh3]
     ·linarith only[bad,h0,h11,h12,h16,h19,h2,h21,h28,h29,h30,h8,h9,hh2,hh3]
   ·linarith only[bad,h0,h15,h16,h19,h2,h21,h27,h28,h29,h30,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-128:=by clear * - ge gd0;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h24: 0≤ 2*r+i-w:=by clear * - wc;omega
  have h27: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h28: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h36: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y):=by clear * - bad64;omega
  linarith only[bad,h0,h15,h16,h2,h20,h24,h27,h28,h29,h36,h4,h6,h9]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h21: 0≤ u ∧ 0≤ -(u):=by clear * - un;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h25: 0≤ r+i-g+D:=by clear * - lg;omega
  have h29: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h30: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h31: 0≤ c:=by clear * - cn;omega
  have h38: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y):=by clear * - bad64;omega
  rcases lt_or_ge w (2) with hh1|hh1
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[h11,h6,h7,hh2]
   ·rcases lt_or_ge ((e+u)/2) (0) with hh3|hh3
    ·linarith only[h21,h29,h30,h5,hh3]
    ·rcases lt_or_ge e (1) with hh4|hh4
     ·linarith only[bad,h0,h19,h2,h20,h21,h25,h31,h38,h7,h9,hh3,hh4]
     ·rcases lt_or_ge w (1) with hh7|hh7
      ·rcases h23 with h23|h23
       ·linarith only[bad,h0,h11,h20,h21,h23,h25,h31,h38,hh2,hh3,hh4,hh7]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
        ·linarith only[h11,h23,h6,hh9]
        ·linarith only[bad,h0,h11,h19,h20,h25,h29,h30,h31,h38,h4,hh7,hh9]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
       ·rcases lt_or_ge i (1) with hh9|hh9
        ·linarith only[h11,h2,h20,h3,h6,h9,hh7,hh8,hh9]
        ·linarith only[bad,h11,h20,h21,h25,h31,h38,h4,hh1,hh2,hh3,hh4,hh9]
       ·linarith only[bad,h11,h2,h20,h25,h29,h30,h31,h38,h6,h9,hh7,hh8]
  ·linarith only[bad,h2,h20,h25,h29,h3,h30,h31,h38,h4,h6,h9,hh1]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h12: 0≤ u-z-k+r-w ∧ 0≤ -(u-z-k+r-w):=by clear * - ord;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-128:=by clear * - ge gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h26: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h27: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h28: 0≤ c:=by clear * - cn;omega
  have h29: 0≤ H-128:=by clear * - hb;omega
  have h30: 0≤ c+H-g:=by clear * - cg;omega
  have h31: 0≤ g-H:=by clear * - lower ge;omega
  have h32: 0≤ H-g ∨ 0≤ g-2*H:=by clear * - upper;omega
  have h39: 0≤ D+2-2*e-u+4*((e+u)/4):=by clear * - tw lo en eu;omega
  have h44: 0≤ 3*r-2*g+2*i:=by clear * - wm wp an en ii;omega
  have h49: 0≤ y+e+u-2*((e+u)/2):=by clear * - yl;omega
  have h50: 0≤ 3*k+7*r-4*e-5*w+12*i-12*v+3*D:=by
   clear * - wm wp wv er en eu ii iv vn bn so tw ord zz lo an
   have a0:w=2*r+1 → k=r-1 → 0≤D:=by
    intro hw hk
    have t:u=2*r:=by omega
    rw[t] at lo;omega
   have b0:w=2*r → k=r → 0≤D:=by
    intro hw hk
    have t:u=2*r:=by omega
    rw[t] at lo;omega
   have c0:w=2*r-1 → k=r → e=1 → False:=by
    intro hw hk he
    have t:e+u=2*(r-e)+2:=by omega
    rw[t] at tw
    clear * - tw er
    omega
   have d0:w=2*r → i=0 → e=0:=by
    intro hw hi
    by_contra h
    have g0:3*r=2*g:=by omega
    have t:r=2*(g-r):=by omega
    omega
   by_cases h0:w=2*r+1 <;>by_cases h1:w=2*r <;>by_cases h2:w=2*r-1 <;>by_cases ki:k=r-1 <;>by_cases kj:k=r <;> by_cases he:e=1 <;> omega
  have h51: 0≤ g-2*H ∨ 0≤ H+1-e-u ∨ 0≤ 2*(y+e+u)-3*H:=by clear * - rise upper lower ge lower ge;omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y):=by clear * - bad64;omega
  rcases h51 with h51|h51|h51
  ·linarith only[bad,h0,h10,h15,h19,h2,h20,h27,h29,h30,h39,h44,h49,h50,h51,h9]
  ·linarith only[bad,h0,h10,h12,h15,h16,h18,h2,h20,h26,h27,h28,h3,h31,h49,h5,h51,h9]
  ·rcases h32 with h32|h32
   ·linarith only[bad,h12,h18,h30,h32,h50,h51]
   ·linarith only[bad,h0,h10,h15,h19,h2,h20,h27,h29,h30,h32,h39,h44,h49,h50,h9]
theorem frzhmiddle71 (mid:Middle69 i v k r e w g a)
 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:7≤j)
 (tw:(e+u)%4≤1) (hb:128≤H) (lower:g≤0∨H≤g) (upper:g≤H∨2*H≤g)
 (hdv:128∣H) (gt3:g≤2*H ∨ 3*H≤g) (cd:g≤H ∨ 3*H≤g ∨ g≤c) (cn:0≤c) (cg:g-H≤c)
 (hh:4*E=H)
 (yl:-E-(e+u)%2≤ y) (ny0:u=0 → 0<n → n-E-(n+e)%2≤ y)
 (zy0:g=0 → (0≤e+u-z → -(e+u-z)≤y) ∧ (e+u-z<0 → e+u-z-2≤y))
 (roundG:e+u+y≤g ∨ g+2*E≤e+u+y) (round2:e+u+y≤g+2*E ∨ g+4*E≤e+u+y) :
  0≤24*k+36*r-15*e-13*w-23*g+57*i-10*b-100*v+21*D+1*c+3*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 have gd0:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ hj) gd
 have zd4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 clear hj gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩

 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have zy:=zy0 g0
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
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
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ D+k-r+w ∨ 0≤ D-k+r-w:=by clear * - zl;omega
  have h23: 0≤ -v ∨ 0≤ k-1+2*w ∧ 0≤ 1-2*w-k ∨ 0≤ 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h25: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h31: 0≤ e+(u-z)+y ∨ 0≤ -(e+(u-z))-1 ∧ 0≤ y-e-(u-z)+2:=by clear * - zy;omega
  by_contra! bad64
  have bad: 0≤ -1-(24*k+36*r-15*e-13*w-23*g+57*i-10*b-100*v+21*D+1*c+3*y):=by clear * - bad64;omega
  rcases h31 with h31|h31
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases h21 with h21|h21
    ·rcases h19 with h19|h19
     ·linarith only[bad,h0,h1,h11,h12,h16,h17,h19,h21,h29,h31,h7,hh1]
     ·linarith only[bad,h0,h1,h12,h16,h19,h21,h29,h31,h4,h6]
    ·rcases h18 with h18|h18
     ·rcases h19 with h19|h19
      ·linarith only[bad,h11,h12,h16,h18,h19,h2,h21,h29,h31,h8,h9,hh1]
      ·linarith only[bad,h0,h12,h16,h18,h19,h2,h21,h29,h31,h4,h6,h9]
     ·rcases h19 with h19|h19
      ·linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h21,h29,h31,h9,hh1]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[h11,h19,h6,hh5]
       ·linarith only[bad,h0,h11,h12,h15,h16,h19,h2,h21,h29,h31,h4,h9,hh5]
  ·rcases h23 with h23|h23|h23
   ·rcases h25 with h25|h25
    ·linarith only[bad,h10,h12,h15,h16,h2,h23,h25,h29,h31,h5,h8,h9]
    ·linarith only[bad,h0,h12,h15,h16,h2,h23,h25,h29,h31,h5,h9]
   ·linarith only[bad,h0,h12,h15,h16,h2,h23,h29,h31,h4,h5,h9]
   ·linarith only[bad,h0,h12,h15,h16,h2,h23,h29,h31,h4,h5,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-128:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h24: 0≤ 2*r+i-w:=by clear * - wc;omega
  have h27: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h28: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h29: 0≤ c:=by clear * - cn;omega
  have h30: 0≤ y+E+e+u-2*((e+u)/2):=by clear * - yl;omega
  have h35: 0≤ H-4*E ∧ 0≤ -(H-4*E):=by clear * - hh;omega
  have h38: 0≤ g-H:=by clear * - lower ge;omega
  by_contra! bad64
  have bad: 0≤ -1-(24*k+36*r-15*e-13*w-23*g+57*i-10*b-100*v+21*D+1*c+3*y):=by clear * - bad64;omega
  linarith only[bad,h0,h15,h16,h19,h2,h20,h24,h27,h28,h29,h30,h35,h38,h6,h9]
 ·have ny:=ny0 un np
  have h2: 0≤ b:=by clear * - bn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0≤ g-128:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h24: 0≤ n-a-2*g+w+r ∨ 0≤ 2*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+D:=by clear * - lg;omega
  have h31: 0≤ c:=by clear * - cn;omega
  have h33: 0≤ n+e-2*((e+n)/2) ∧ 0≤ 1-n-e+2*((e+n)/2):=by clear * - ii;omega
  have h34: 0≤ y+E+e-2*((e+n)/2):=by clear * - ny;omega
  have h39: 0≤ H-4*E ∧ 0≤ -(H-4*E):=by clear * - hh;omega
  have h42: 0≤ g-H:=by clear * - lower ge;omega
  by_contra! bad64
  have bad: 0≤ -1-(24*k+36*r-15*e-13*w-23*g+57*i-10*b-100*v+21*D+1*c+3*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·linarith only[bad,h10,h16,h19,h2,h20,h24,h25,h31,h33,h34,h39,h4,h42,h6,h7,h9]
  ·rcases h23 with h23|h23
   ·linarith only[bad,h16,h2,h20,h23,h24,h25,h31,h33,h34,h39,h4,h42,h6,h7,h9]
   ·rcases lt_or_ge ((r-e)/2) (1) with hh2|hh2
    ·linarith only[h11,h23,h6,hh2]
    ·linarith only[bad,h11,h16,h19,h2,h20,h24,h25,h31,h33,h34,h39,h4,h42,h6,h9,hh2]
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
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-128:=by clear * - ge gd0;omega
  have h17: 0≤ g-128*(g/128) ∧ 0≤ -(g-128*(g/128)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  have h27: 0≤ ((e+u)/2)-2*((e+u)/4) ∧ 0≤ -(((e+u)/2)-2*((e+u)/4)):=by clear * - tw;omega
  have h28: 0≤ c:=by clear * - cn;omega
  have h29: 0≤ y+E+e+u-2*((e+u)/2):=by clear * - yl;omega
  have h31: 0≤ c+H-g:=by clear * - cg;omega
  have h32: 0≤ H-g ∨ 0≤ g-3*H ∨ 0≤ c-g:=by clear * - cd;omega
  have h34: 0≤ H-4*E ∧ 0≤ -(H-4*E):=by clear * - hh;omega
  have h36: 0≤ g-e-u-y ∨ 0≤ e+u+y-g-2*E:=by clear * - roundG;omega
  have h37: 0≤ g-H:=by clear * - lower ge;omega
  have h38: 0≤ -v ∨ 0≤ v-1:=by clear * - vn;omega
  have h39: 0≤ -i ∨ 0≤ i-1:=by clear * - ii;omega
  have h40: 0≤ -e ∨ 0≤ e-1:=by clear * - en;omega
  have h41: 0≤ D+2*e+u-4*((e+u)/4):=by clear * - tw lo en;omega
  have h42: 0≤ D+2-2*e-u+4*((e+u)/4):=by clear * - tw lo en eu;omega
  have h43: 0≤ 4*((e+u)/4)-e-u ∨ 0≤ e+u-4*((e+u)/4)-1:=by clear * - tw;omega
  have h44: 0≤ D ∨ 0≤ u-2*(u/2)-1:=by clear * - lo;omega
  have h46: 0≤ a-2 ∨ 0≤ -a ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - an;omega
  have h47: 0≤ r-k ∨ 0≤ k-r-1:=by clear * - er;omega
  have h48: 0≤ 3*r-2*g-1 ∨ 0≤ 2*g-3*r:=by clear * - er;omega
  have h50: 0≤ g+2*E-e-u-y ∨ 0≤ e+u+y-g-4*E:=by clear * - round2;omega
  have h51: 0≤ H-g ∨ 0≤ g-2*H:=by clear * - upper;omega
  have h52: 0≤ H-128:=by clear * - hb;omega
  by_contra! bad64
  have bad: 0≤ -1-(24*k+36*r-15*e-13*w-23*g+57*i-10*b-100*v+21*D+1*c+3*y):=by clear * - bad64;omega
  rcases h36 with h36|h36
  ·rcases lt_or_ge ((r-e)/2) (45) with hh1|hh1
   ·linarith only[bad,h10,h11,h12,h16,h18,h2,h20,h26,h27,h28,h29,h3,h34,h36,h37,h4,h42,h9,hh1]
   ·rcases lt_or_ge ((e+u)/2) (80) with hh2|hh2
    ·linarith only[bad,h0,h10,h12,h15,h16,h18,h19,h2,h20,h27,h28,h29,h34,h37,h4,h42,h9,hh2]
    ·rcases h46 with h46|h46|h46
     ·linarith only[bad,h0,h12,h15,h16,h18,h19,h2,h20,h27,h28,h29,h34,h36,h37,h4,h42,h46,h9]
     ·rcases h23 with h23|h23
      ·rcases lt_or_ge g (129) with hh5|hh5
       ·linarith only[bad,h0,h1,h11,h12,h18,h19,h20,h23,h27,h28,h29,h34,h37,h41,h46,hh1,hh2,hh5]
       ·rcases h39 with h39|h39
        ·rcases lt_or_ge (g/128) (2) with hh7|hh7
         ·linarith only[h17,hh5,hh7]
         ·linarith only[bad,h10,h12,h17,h18,h19,h2,h20,h23,h27,h28,h29,h34,h36,h37,h39,h41,h42,h9,hh7]
        ·rcases lt_or_ge g (130) with hh7|hh7
         ·linarith only[bad,h11,h12,h15,h18,h19,h2,h20,h23,h28,h29,h34,h37,h39,h46,h9,hh1,hh2,hh7]
         ·rcases lt_or_ge y (-32) with hh8|hh8
          ·rcases lt_or_ge w (170) with hh9|hh9
           ·linarith only[bad,h10,h15,h2,h20,h23,h27,h28,h29,h34,h37,h39,h42,h9,hh7,hh8,hh9]
           ·rcases lt_or_ge k (84) with hh10|hh10
            ·linarith only[h2,h3,h4,h9,hh10,hh9]
            ·rcases lt_or_ge ((e+u)/2) (82) with hh11|hh11
             ·linarith only[bad,h10,h12,h18,h19,h20,h23,h26,h27,h28,h29,h34,h37,h39,h42,h9,hh10,hh11,hh9]
             ·rcases lt_or_ge ((r-e)/2) (46) with hh12|hh12
              ·linarith only[h10,h11,h12,h18,h20,h26,h27,h29,h34,h36,h37,h6,hh10,hh11,hh12]
              ·rcases lt_or_ge k (85) with hh13|hh13
               ·linarith only[bad,h10,h11,h12,h15,h18,h2,h20,h27,h28,h29,h3,h34,h37,h4,h41,h9,hh11,hh12,hh13]
               ·rcases lt_or_ge w (173) with hh14|hh14
                ·linarith only[bad,h10,h11,h15,h19,h20,h23,h27,h28,h29,h34,h37,h39,h42,h9,hh12,hh13,hh14]
                ·rcases lt_or_ge g (133) with hh15|hh15
                 ·linarith only[h11,h20,h46,h5,hh12,hh14,hh15]
                 ·rcases h51 with h51|h51
                  ·rcases lt_or_ge E (34) with hh18|hh18
                   ·linarith only[h34,h51,hh15,hh18]
                   ·rcases lt_or_ge (g/128) (2) with hh19|hh19
                    ·linarith only[h17,h34,h37,hh18,hh19]
                    ·rcases h40 with h40|h40
                     ·rcases lt_or_ge y (-64) with hh21|hh21
                      ·rcases lt_or_ge k (166) with hh22|hh22
                       ·linarith only[bad,h10,h15,h2,h20,h26,h27,h28,h29,h3,h34,h37,h4,h42,h9,hh21,hh22]
                       ·rcases lt_or_ge y (-65) with hh23|hh23
                        ·rcases lt_or_ge ((r-e)/2) (91) with hh24|hh24
                         ·linarith only[h10,h11,h12,h18,h2,h20,h26,h27,h29,h3,h34,h36,h37,h4,h40,h9,hh23,hh24]
                         ·linarith only[bad,h10,h11,h12,h15,h18,h19,h2,h20,h23,h27,h28,h29,h34,h36,h37,h4,h42,h9,hh24]
                        ·linarith only[bad,h10,h12,h18,h19,h2,h20,h23,h28,h36,h39,h41,h42,h9,hh22,hh23]
                      ·linarith only[bad,h10,h12,h17,h18,h2,h20,h23,h28,h36,h4,h40,h41,h42,h9,hh19,hh21]
                     ·linarith only[bad,h10,h12,h15,h17,h18,h2,h20,h23,h27,h28,h29,h34,h36,h37,h4,h40,h42,h9,hh19]
                  ·linarith only[bad,h10,h12,h15,h18,h19,h2,h20,h23,h27,h29,h31,h34,h36,h4,h42,h51,h52,h9]
          ·linarith only[bad,h10,h11,h12,h18,h2,h20,h23,h28,h36,h4,h41,h42,h9,hh1,hh7,hh8]
      ·linarith only[h23,h46]
     ·rcases lt_or_ge w (166) with hh4|hh4
      ·linarith only[bad,h0,h1,h12,h15,h16,h18,h20,h26,h27,h28,h29,h34,h37,h4,h46,h6,hh2,hh4]
      ·rcases h43 with h43|h43
       ·rcases h38 with h38|h38
        ·linarith only[bad,h11,h12,h15,h18,h2,h20,h27,h28,h29,h34,h36,h37,h38,h4,h42,h43,h46,h9,hh1]
        ·rcases lt_or_ge r (92) with hh7|hh7
         ·linarith only[h12,h18,h19,h2,h20,h27,h29,h34,h36,h37,h38,h4,h43,h46,h9,hh4,hh7]
         ·rcases lt_or_ge ((r-e)/2) (46) with hh8|hh8
          ·linarith only[h11,h6,hh7,hh8]
          ·rcases lt_or_ge y (-32) with hh9|hh9
           ·rcases lt_or_ge k (88) with hh10|hh10
            ·linarith only[bad,h15,h2,h20,h27,h28,h29,h34,h37,h38,h4,h42,h43,h46,h9,hh10,hh9]
            ·rcases lt_or_ge y (-33) with hh11|hh11
             ·rcases lt_or_ge (g/128) (2) with hh12|hh12
              ·linarith only[h17,h27,h29,h34,h37,h43,hh11,hh12]
              ·linarith only[bad,h0,h12,h15,h17,h18,h19,h2,h20,h27,h28,h29,h34,h36,h37,h4,h42,h46,h9,hh12]
             ·linarith only[bad,h0,h12,h15,h18,h19,h2,h20,h28,h36,h4,h46,h9,hh10,hh11]
           ·linarith only[bad,h0,h11,h12,h15,h18,h19,h2,h20,h28,h36,h4,h46,h9,hh8,hh9]
       ·linarith only[bad,h0,h12,h18,h19,h2,h20,h27,h28,h29,h34,h36,h37,h4,h42,h43,h46,h9,hh4]
  ·rcases lt_or_ge ((e+u)/4) (43) with hh1|hh1
   ·linarith only[bad,h0,h10,h12,h15,h16,h18,h19,h2,h20,h31,h34,h36,h4,h42,h52,h9,hh1]
   ·rcases h50 with h50|h50
    ·rcases lt_or_ge ((r-e)/2) (43) with hh3|hh3
     ·linarith only[bad,h1,h10,h11,h12,h15,h16,h18,h20,h21,h26,h3,h31,h34,h36,h52,h6,hh1,hh3]
     ·rcases h32 with h32|h32|h32
      ·rcases h40 with h40|h40
       ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h21,h3,h31,h32,h34,h36,h40,h41,h9,hh1]
       ·rcases lt_or_ge E (33) with hh6|hh6
        ·linarith only[bad,h0,h1,h11,h12,h15,h18,h21,h26,h31,h32,h34,h36,h6,h9,hh1,hh3,hh6]
        ·rcases lt_or_ge r (88) with hh7|hh7
         ·linarith only[h10,h20,h21,h3,h34,h37,h4,hh6,hh7]
         ·rcases lt_or_ge ((r-e)/2) (44) with hh8|hh8
          ·linarith only[h11,h6,hh7,hh8]
          ·rcases lt_or_ge k (89) with hh9|hh9
           ·rcases lt_or_ge ((e+u)/4) (45) with hh10|hh10
            ·linarith only[bad,h10,h11,h12,h15,h18,h2,h20,h31,h32,h34,h36,h4,h40,h42,h9,hh10,hh8,hh9]
            ·linarith only[h12,h18,h2,h21,h26,h3,h4,h6,h9,hh10,hh9]
           ·rcases h48 with h48|h48
            ·rcases h23 with h23|h23
             ·rcases h46 with h46|h46|h46
              ·linarith only[bad,h0,h12,h15,h18,h2,h20,h22,h23,h31,h32,h34,h36,h46,h6,h9,hh9]
              ·rcases lt_or_ge r (90) with hh13|hh13
               ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h31,h32,h34,h36,h46,h48,h6,hh13,hh9]
               ·rcases lt_or_ge ((r-e)/2) (45) with hh14|hh14
                ·linarith only[h11,h6,hh13,hh14]
                ·rcases lt_or_ge k (91) with hh15|hh15
                 ·linarith only[bad,h10,h11,h12,h15,h18,h2,h20,h23,h31,h32,h34,h36,h48,h6,h9,hh14,hh15]
                 ·rcases lt_or_ge u (182) with hh16|hh16
                  ·linarith only[bad,h0,h1,h10,h12,h15,h18,h20,h23,h31,h32,h34,h36,h48,h6,hh15,hh16]
                  ·rcases lt_or_ge E (35) with hh17|hh17
                   ·linarith only[bad,h0,h1,h12,h15,h18,h20,h23,h31,h32,h34,h36,h46,h48,h6,hh16,hh17]
                   ·linarith only[bad,h0,h12,h15,h18,h2,h20,h23,h31,h32,h34,h36,h46,h48,h6,h9,hh17]
              ·linarith only[bad,h0,h12,h15,h18,h2,h20,h22,h23,h31,h32,h34,h36,h46,h6,h9,hh9]
             ·rcases h38 with h38|h38
              ·linarith only[bad,h0,h12,h15,h18,h2,h20,h22,h23,h31,h32,h34,h36,h38,h6,h9,hh9]
              ·rcases lt_or_ge r (90) with hh13|hh13
               ·linarith only[h20,h21,h23,h34,h37,h38,h4,hh13,hh6]
               ·rcases lt_or_ge ((r-e)/2) (45) with hh14|hh14
                ·linarith only[h11,h6,hh13,hh14]
                ·rcases lt_or_ge u (178) with hh15|hh15
                 ·linarith only[bad,h0,h11,h12,h15,h18,h19,h2,h20,h23,h31,h32,h34,h36,h4,h9,hh14,hh15]
                 ·rcases h47 with h47|h47
                  ·rcases lt_or_ge (u/2) (89) with hh17|hh17
                   ·linarith only[h14,hh15,hh17]
                   ·rcases h44 with h44|h44
                    ·linarith only[bad,h0,h11,h12,h18,h2,h20,h21,h23,h31,h32,h34,h36,h38,h44,h6,h9,hh14]
                    ·rcases lt_or_ge r (92) with hh19|hh19
                     ·linarith only[h12,h18,h21,h38,h4,h44,h47,hh17,hh19]
                     ·rcases lt_or_ge ((r-e)/2) (46) with hh20|hh20
                      ·linarith only[h11,h6,hh19,hh20]
                      ·rcases lt_or_ge y (23) with hh21|hh21
                       ·linarith only[h11,h12,h18,h20,h21,h23,h32,h34,h36,h38,h4,h47,h6,hh20,hh21]
                       ·rcases lt_or_ge g (139) with hh22|hh22
                        ·linarith only[bad,h0,h12,h15,h18,h2,h20,h23,h28,h34,h37,h4,h50,h6,h9,hh21,hh22]
                        ·rcases lt_or_ge r (95) with hh23|hh23
                         ·linarith only[h20,h21,h23,h38,h4,hh22,hh23]
                         ·rcases lt_or_ge u (186) with hh24|hh24
                          ·linarith only[bad,h0,h12,h15,h18,h2,h20,h23,h31,h32,h34,h36,h4,h6,h9,hh23,hh24]
                          ·rcases lt_or_ge (g/128) (2) with hh25|hh25
                           ·linarith only[h17,h34,h37,h40,h50,hh21,hh24,hh25]
                           ·linarith only[bad,h0,h12,h15,h17,h18,h2,h20,h21,h23,h31,h32,h34,h36,h38,h6,h9,hh25]
                  ·linarith only[bad,h0,h1,h11,h12,h15,h18,h20,h21,h23,h31,h32,h34,h36,h38,h47,h6,hh14]
            ·rcases lt_or_ge g (134) with hh11|hh11
             ·linarith only[h11,h40,h48,hh11,hh8]
             ·rcases lt_or_ge E (34) with hh12|hh12
              ·linarith only[h32,h34,hh11,hh12]
              ·rcases lt_or_ge w (182) with hh13|hh13
               ·linarith only[h10,h20,h34,h37,h48,hh12,hh13]
               ·rcases lt_or_ge r (91) with hh15|hh15
                ·linarith only[h21,h3,h4,hh13,hh15]
                ·rcases lt_or_ge E (35) with hh17|hh17
                 ·linarith only[h32,h34,h48,hh15,hh17]
                 ·rcases lt_or_ge (g/128) (2) with hh18|hh18
                  ·linarith only[h17,h34,h37,hh17,hh18]
                  ·linarith only[bad,h0,h10,h12,h15,h17,h18,h2,h20,h21,h22,h31,h32,h34,h36,h6,h9,hh18]
      ·linarith only[bad,h0,h10,h12,h15,h18,h19,h2,h20,h27,h29,h31,h32,h34,h4,h42,h50,h52,h9]
      ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h21,h27,h29,h32,h34,h36,h42,h52,h6,h9]
    ·linarith only[bad,h0,h10,h12,h15,h18,h2,h20,h21,h27,h29,h31,h34,h42,h50,h52,h6,h9]
end ProximityPrize.SubmissionBinaryLower.T60
