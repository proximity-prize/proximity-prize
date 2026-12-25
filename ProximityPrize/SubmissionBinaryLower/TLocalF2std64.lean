import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2std64 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 46*k+11*r-1*e-24*w-10*g+92*i-21*b-78*v+10*D+6*(a-a%2)+6*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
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
  have h21 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((46)*k+(11)*r+(-1)*e+(-24)*w+(-10)*g+(92)*i+(-21)*b+(-78)*v+(10)*(1*D)+(6)*(2*(a/2))+(6)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h21 with h21|h21
     ·rcases h24 with h24|h24
      ·rcases h22 with h22|h22
       ·linarith only[bad,h0,h1,h11,h19,h20,h21,h22,h24,h9,hh0,hh1,hh2]
       ·linarith only[bad,h0,h1,h18,h19,h22,h24,h6,h9,hh0,hh1]
      ·linarith only[bad,h0,h1,h11,h19,h21,h24,h8,h9,hh0,hh1,hh2]
     ·rcases h24 with h24|h24
      ·rcases h22 with h22|h22
       ·linarith only[bad,h0,h1,h11,h19,h20,h22,h24,h7,h9,hh0,hh1,hh2]
       ·linarith only[bad,h0,h1,h18,h19,h22,h24,h6,h9,hh0,hh1]
      ·linarith only[bad,h0,h1,h11,h19,h21,h24,h8,h9,hh0,hh1,hh2]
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
  by_contra! bad64
  have bad : 0 ≤ -1-((46)*k+(11)*r+(-1)*e+(-24)*w+(-10)*g+(92)*i+(-21)*b+(-78)*v+(10)*(1*D)+(6)*(2*(a/2))+(6)*(8*(g/8))) := by clear * - bad64;omega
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
        ·linarith only[bad,h12,h2,h20,h21,h24,h25,h3,h9,hh0,hh1,hh4,hh6]
        ·rcases lt_or_ge r (5) with hh7|hh7
         ·linarith only[h11,h17,h19,h21,h25,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h11,h13,h17,h19,h2,h20,h3,h6,h9,hh0,hh1,hh5,hh7,hh8]
          ·linarith only[bad,h0,h11,h13,h14,h17,h19,h2,h20,h25,h3,h6,h9,hh0,hh5,hh8]
       ·rcases lt_or_ge u (3) with hh6|hh6
        ·linarith only[bad,h0,h11,h12,h17,h18,h2,h25,h27,h3,h9,hh0,hh1,hh4,hh5,hh6]
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (3) with hh8|hh8
          ·linarith only[bad,h1,h12,h17,h20,h22,h24,h25,h27,h6,hh0,hh1,hh6,hh7,hh8]
          ·rcases lt_or_ge g (6) with hh9|hh9
           ·linarith only[bad,h0,h12,h17,h20,h22,h27,h3,h5,h9,hh0,hh1,hh6,hh8,hh9]
           ·rcases lt_or_ge (g/4) (2) with hh10|hh10
            ·linarith only[h13,hh10,hh9]
            ·rcases lt_or_ge (u/2) (2) with hh11|hh11
             ·linarith only[bad,h0,h11,h13,h14,h17,h19,h2,h20,h25,h3,h6,h9,hh0,hh10,hh11]
             ·linarith only[bad,h0,h1,h13,h14,h17,h18,h22,h25,h27,h6,h9,hh0,hh10,hh11,hh7]
         ·linarith only[bad,h0,h2,h20,h25,h27,h6,h9,hh0,hh1,hh7]
     ·linarith only[bad,h0,h2,h20,h21,h25,h27,h3,h6,h9,hh0,hh1]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·linarith only[h12,h21,h24,h6,hh3]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·rcases lt_or_ge w (4) with hh5|hh5
       ·linarith only[bad,h0,h10,h12,h2,h20,h21,h27,h3,h9,hh0,hh1,hh3,hh5]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h11,h12,h13,h17,h19,h2,h20,h3,h9,hh0,hh1,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h27,h3,h6,h9,hh0,hh4,hh6]
      ·rcases lt_or_ge k (3) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[bad,h12,h17,h18,h2,h21,h22,h24,h3,h9,hh0,hh1,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h15,h2,h20,h24,h27,h3,h6,h9,hh0,hh1,hh6]
       ·rcases lt_or_ge (a/2) (1) with hh6|hh6
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h20,h24,hh0,hh1,hh3,hh5,hh7,hh8]
          ·rcases lt_or_ge (g/4) (2) with hh9|hh9
           ·linarith only[h13,h15,h24,h27,hh6,hh8,hh9]
           ·rcases lt_or_ge (g/8) (1) with hh10|hh10
            ·linarith only[h13,h14,hh10,hh9]
            ·linarith only[bad,h0,h15,h2,h20,h24,h27,h3,h6,h9,hh0,hh10]
         ·linarith only[bad,h0,h15,h2,h20,h24,h27,h6,h9,hh0,hh1,hh7]
        ·rcases lt_or_ge k (4) with hh7|hh7
         ·linarith only[bad,h0,h12,h2,h20,h24,h3,h9,hh1,hh3,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h13,h15,h20,h24,h27,h9,hh1,hh3,hh6,hh7,hh8]
          ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h6,h9,hh6,hh8]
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
  have bad : 0 ≤ -1-((46)*k+(11)*r+(-1)*e+(-24)*w+(-10)*g+(92)*i+(-21)*b+(-78)*v+(10)*(1*D)+(6)*(2*(a/2))+(6)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh2|hh2
   ·linarith only[h14,h21,hh2]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
    ·linarith only[h12,h6,h7,hh3]
    ·linarith only[bad,h0,h12,h2,h24,h29,h3,h6,h9,hh0,hh2,hh3]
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
  have bad : 0 ≤ -1-((46)*k+(11)*r+(-1)*e+(-24)*w+(-10)*g+(92)*i+(-21)*b+(-78)*v+(10)*(1*D)+(6)*(2*(a/2))+(6)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge (u/2) (3) with hh5|hh5
       ·rcases lt_or_ge g (5) with hh7|hh7
        ·rcases lt_or_ge k (3) with hh8|hh8
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·linarith only[h10,h17,h19,h2,h21,h22,h24,h3,h9,hh4,hh8,hh9]
          ·linarith only[bad,h15,h17,h18,h2,h20,h22,h24,h3,h6,h9,hh1,hh2,hh4,hh7,hh9]
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h1,h11,h12,h17,h19,h20,h27,h6,hh0,hh1,hh3,hh5,hh7,hh8]
          ·linarith only[h11,h12,h17,h19,h21,h24,h27,h6,hh3,hh5,hh8]
        ·linarith only[h10,h11,h12,h17,h19,h2,h24,h3,h4,h6,h9,hh3,hh5,hh7]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h13,h17,h18,h19,h22,h25,h26,h6,hh0,hh1,hh3,hh5,hh6]
        ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh6]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·rcases lt_or_ge w (4) with hh5|hh5
       ·linarith only[bad,h0,h10,h12,h2,h20,h21,h24,h3,h9,hh0,hh1,hh3,hh5]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h11,h12,h13,h17,h19,h2,h20,h3,h9,hh0,hh1,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h6,h9,hh0,hh4,hh6]
      ·rcases lt_or_ge u (3) with hh5|hh5
       ·linarith only[bad,h0,h10,h11,h12,h17,h18,h2,h24,h3,h5,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge k (3) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h12,h17,h2,h22,h3,h5,h9,hh3,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h12,h13,h15,h2,h20,h24,h3,h5,h9,hh0,hh1,hh3,hh7,hh8]
          ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h6,h9,hh0,hh6,hh8]
        ·rcases lt_or_ge g (5) with hh7|hh7
         ·rcases h23 with h23|h23
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·linarith only[bad,h0,h1,h12,h15,h20,h23,h24,h5,hh1,hh3,hh6,hh7,hh9]
           ·linarith only[bad,h0,h12,h2,h20,h26,h3,h5,h9,hh1,hh3,hh7,hh9]
          ·linarith only[bad,h0,h1,h12,h15,h17,h20,h22,h23,h24,h9,hh1,hh3,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[h13,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·rcases lt_or_ge g (10) with hh10|hh10
            ·linarith only[bad,h0,h10,h2,h20,h24,h25,h26,h3,h9,hh0,hh10,hh9]
            ·rcases lt_or_ge (g/4) (3) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge k (8) with hh12|hh12
              ·linarith only[bad,h10,h13,h2,h20,h24,h25,h3,h6,h9,hh0,hh11,hh12,hh9]
              ·rcases lt_or_ge r (8) with hh13|hh13
               ·linarith only[bad,h1,h10,h13,h20,h24,h25,h26,h3,hh0,hh11,hh12,hh13,hh9]
               ·rcases lt_or_ge (u/2) (8) with hh14|hh14
                ·rcases h27 with h27|h27
                 ·rcases lt_or_ge (g/4) (4) with hh16|hh16
                  ·linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h27,h6,h9,hh0,hh12,hh14,hh16,hh9]
                  ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h6,h9,hh0,hh14,hh16]
                 ·linarith only[bad,h0,h11,h17,h19,h2,h20,h24,h27,h3,h6,h9,hh0,hh12,hh14,hh9]
                ·rcases lt_or_ge w (17) with hh15|hh15
                 ·rcases lt_or_ge ((r-e)/2) (4) with hh16|hh16
                  ·linarith only[h12,h6,hh13,hh16]
                  ·linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h24,h25,h9,hh0,hh13,hh14,hh15,hh16,hh9]
                 ·rcases lt_or_ge r (9) with hh16|hh16
                  ·linarith only[bad,h1,h10,h20,h24,h25,h3,h6,hh0,hh12,hh15,hh16,hh9]
                  ·rcases lt_or_ge u (17) with hh17|hh17
                   ·linarith only[bad,h0,h10,h11,h17,h18,h2,h24,h3,h6,h9,hh0,hh14,hh15,hh17,hh9]
                   ·rcases lt_or_ge (g/4) (4) with hh18|hh18
                    ·linarith only[bad,h0,h1,h13,h15,h17,h20,h22,h24,h26,h3,h9,hh16,hh17,hh18,hh9]
                    ·rcases lt_or_ge (g/8) (2) with hh20|hh20
                     ·linarith only[h13,h14,hh18,hh20]
                     ·rcases lt_or_ge g (22) with hh21|hh21
                      ·linarith only[bad,h0,h10,h2,h20,h24,h25,h26,h3,h9,hh0,hh20,hh21]
                      ·rcases lt_or_ge (g/4) (6) with hh22|hh22
                       ·linarith only[h13,hh21,hh22]
                       ·rcases lt_or_ge (g/8) (3) with hh23|hh23
                        ·linarith only[h13,h14,hh22,hh23]
                        ·linarith only[bad,h0,h10,h14,h2,h20,h24,h25,h26,h3,h9,hh0,hh23]
end ProximityPrize.SubmissionBinaryLower.T60
