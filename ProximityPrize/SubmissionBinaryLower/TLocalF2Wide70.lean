import ProximityPrize.SubmissionBinaryLower.TZH4New66

section ProofsTLocalF2Wide70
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
end ProofsTLocalF2Wide70

section ProofsTLocalThin069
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
end ProofsTLocalThin069

section ProofsTLocalThin269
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
end ProofsTLocalThin269

section ProofsTLocalF2Guard70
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
end ProofsTLocalF2Guard70

section ProofsTLocalLong64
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
end ProofsTLocalLong64

section ProofsTLongWide69
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long69wide0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long69wide1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-1024 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem long69wide2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h21 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h30 : 0 ≤ r-1 ∨ 0 ≤ -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·rcases h21 with h21|h21
  ·rcases h30 with h30|h30
   ·linarith only[bad,h2,h21,h23,h30,h34,h36,h6,h9]
   ·linarith only[bad,h2,h20,h23,h24,h25,h30,h34,h9]
  ·linarith only[bad,h0,h20,h21,h24,h25,h34,h6]
 ·linarith only[bad,h0,h2,h23,h34,h36,h4,h6,h9]
private theorem long69wide3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+128 := by omega
 have h18 : 0 ≤ g-1024 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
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
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h25,h4,h6,h9]
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·linarith only[h18,h25,h26]
   ·linarith only[h25,h26]
   ·linarith only[h16,h26]
   ·linarith only[bad,h0,h10,h16,h18,h2,h20,h26,h4,h6,h9]
   ·rcases h23 with h23|h23
    ·rcases lt_or_ge k (726) with hh5|hh5
     ·linarith only[bad,h16,h18,h20,h22,h23,h26,h31,h6,hh5]
     ·linarith only[bad,h0,h17,h20,h23,h25,h26,h31,h6,hh5]
    ·rcases lt_or_ge e (1) with hh5|hh5
     ·linarith only[bad,h0,h16,h20,h21,h23,h26,h31,hh5]
     ·rcases lt_or_ge ((r-e)/2) (342) with hh6|hh6
      ·linarith only[bad,h11,h16,h18,h20,h21,h23,h26,h31,h6,hh6]
      ·linarith only[bad,h0,h11,h17,h20,h23,h25,h26,h4,hh5,hh6]
  ·linarith only[h25,h31]
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h25,h4,h6,h9]
theorem frllwide69 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=7) :
  0≤16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*((2:ℤ)^l*D)+15*(if 0<g then e else 0):=by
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
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-128≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long69wide0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long69wide1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=long69wide2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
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
 have pay:=long69wide3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long71wide0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long71wide1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-1024 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem long71wide2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·linarith only[bad,h2,h24,h34,h5,h7,h8,h9]
 ·linarith only[bad,h2,h22,h3,h34,h36,h4,h5,h9]
private theorem long71wide3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-1024 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d) := by clear * - bad65;omega
 linarith only[bad,h10,h16,h18,h2,h20,h21,h3,h4,h5,h9]
theorem frllwide71 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=7) :
  0≤13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*((2:ℤ)^l*D)+37*(if 0<g then e else 0):=by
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
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-128≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long71wide0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long71wide1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=long71wide2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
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
 have pay:=long71wide3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long72wide0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤7000*k+7000*r-14000*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long72wide1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-1024 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem long72wide2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·linarith only[bad,h2,h22,h24,h34,h36,h5,h7,h9]
 ·linarith only[bad,h0,h2,h22,h34,h36,h4,h5,h9]
private theorem long72wide3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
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
 have h12 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+128 := by omega
 have h18 : 0 ≤ g-1024 := by omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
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
 have bad : 0 ≤ -1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h10,h18,h2,h20,h21,h22,h25,h4,h5,h9]
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge r (683) with hh3|hh3
   ·linarith only[h10,h18,h3,h31,h4,hh3]
   ·rcases lt_or_ge a (3) with hh5|hh5
    ·rcases h26 with h26|h26|h26|h26|h26
     ·linarith only[h18,h25,h26]
     ·linarith only[h25,h26]
     ·linarith only[h16,h26]
     ·linarith only[bad,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
     ·rcases lt_or_ge (a/2) (1) with hh7|hh7
      ·rcases lt_or_ge w (1366) with hh8|hh8
       ·rcases lt_or_ge ((r-e)/2) (342) with hh9|hh9
        ·linarith only[bad,h11,h16,h18,h20,h26,h3,h31,hh3,hh8,hh9]
        ·rcases h19 with h19|h19
         ·linarith only[bad,h0,h11,h16,h18,h19,h26,h5,hh8,hh9]
         ·linarith only[bad,h0,h11,h12,h16,h19,h20,h26,h31,hh7,hh8,hh9]
       ·rcases lt_or_ge i (1) with hh9|hh9
        ·linarith only[h12,h17,h20,h25,h3,h31,hh7,hh8,hh9]
        ·rcases lt_or_ge ((r-e)/2) (342) with hh10|hh10
         ·linarith only[bad,h11,h12,h17,h20,h25,h26,h4,hh10,hh3,hh7,hh9]
         ·linarith only[bad,h11,h12,h17,h20,h25,h26,h4,h5,hh10,hh7,hh9]
      ·rcases lt_or_ge ((r-e)/2) (342) with hh8|hh8
       ·linarith only[bad,h11,h12,h16,h18,h20,h22,h26,h4,h6,hh7,hh8]
       ·rcases h19 with h19|h19
        ·linarith only[bad,h0,h11,h17,h19,h20,h25,h26,h5,hh5,hh8]
        ·linarith only[bad,h0,h11,h17,h19,h20,h25,h26,h31,hh5,hh8]
    ·rcases lt_or_ge (a/2) (2) with hh6|hh6
     ·rcases h26 with h26|h26|h26|h26|h26
      ·linarith only[h18,h25,h26]
      ·linarith only[h25,h26]
      ·linarith only[h16,h26]
      ·linarith only[bad,h16,h18,h2,h20,h26,h3,h4,h5,h9,hh5]
      ·rcases lt_or_ge ((r-e)/2) (343) with hh8|hh8
       ·rcases h23 with h23|h23
        ·rcases lt_or_ge e (1) with hh10|hh10
         ·rcases lt_or_ge r (684) with hh11|hh11
          ·linarith only[h18,h20,h22,h3,h4,h5,hh11,hh5]
          ·rcases lt_or_ge i (1) with hh12|hh12
           ·linarith only[h11,h18,h20,h22,hh10,hh12,hh5,hh8]
           ·linarith only[bad,h12,h17,h20,h23,h25,h26,h5,hh11,hh12,hh6]
         ·linarith only[bad,h16,h17,h20,h22,h23,h26,h4,hh10,hh5]
        ·linarith only[h23,hh5]
       ·linarith only[bad,h0,h11,h12,h17,h20,h25,h26,h4,h5,hh6,hh8]
     ·rcases lt_or_ge r (685) with hh7|hh7
      ·linarith only[h12,h18,h20,h22,h3,h4,h5,hh6,hh7]
      ·rcases h23 with h23|h23
       ·rcases h26 with h26|h26|h26|h26|h26
        ·linarith only[h18,h25,h26]
        ·linarith only[h25,h26]
        ·linarith only[h16,h26]
        ·linarith only[bad,h16,h18,h2,h20,h26,h3,h4,h5,h9,hh5]
        ·linarith only[bad,h0,h17,h22,h23,h25,h26,h5,hh7]
       ·linarith only[h23,hh5]
  ·linarith only[h25,h31]
 ·linarith only[bad,h10,h18,h2,h20,h21,h22,h25,h4,h5,h9]
theorem frllwide72 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=7) :
  0≤7000*k+7000*r-14000*e-1322*w-7000*g+12008*i-17061*v+7000*((2:ℤ)^l*D)+19678*(if 0<g then e else 0):=by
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
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-128≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long72wide0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long72wide1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=long72wide2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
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
 have pay:=long72wide3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongWide69
