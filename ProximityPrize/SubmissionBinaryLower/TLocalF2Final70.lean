import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2final72 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 96*k+35*r-17*e-61*w-18*g+192*i-26*b-161*v+18*D+14*(a-a%2)+18*(g-g%8)+19*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  have h25 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((96)*k+(35)*r+(-17)*e+(-61)*w+(-18)*g+(192)*i+(-26)*b+(-161)*v+(18)*(1*D)+(14)*(2*(a/2))+(18)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h24 with h24|h24
     ·rcases h22 with h22|h22
      ·rcases h25 with h25|h25|h25
       ·linarith only[bad,h0,h19,h20,h22,h24,h25,h6,h9,hh0,hh1]
       ·linarith only[bad,h0,h11,h19,h2,h24,h25,h6,h8,h9,hh0,hh1,hh2]
       ·linarith only[bad,h0,h11,h19,h2,h20,h24,h25,h3,h9,hh0,hh1,hh2]
      ·linarith only[bad,h0,h18,h19,h2,h22,h24,h6,h9,hh0,hh1]
     ·linarith only[bad,h0,h11,h19,h2,h24,h3,h8,h9,hh0,hh1,hh2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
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
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h28 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((96)*k+(35)*r+(2)*e+(-61)*w+(-18)*g+(192)*i+(-26)*b+(-161)*v+(18)*(1*D)+(14)*(2*(a/2))+(18)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h27 with h27|h27
    ·rcases lt_or_ge (u/2) (1) with hh3|hh3
     ·linarith only[bad,h0,h11,h17,h19,h2,h20,h21,h24,h3,h5,h9,hh0,hh1,hh3]
     ·linarith only[bad,h0,h17,h18,h2,h20,h22,h24,h27,h3,h5,h9,hh0,hh1,hh3]
    ·rcases lt_or_ge (a/2) (2) with hh3|hh3
     ·rcases lt_or_ge k (4) with hh4|hh4
      ·rcases lt_or_ge (a/2) (1) with hh5|hh5
       ·rcases lt_or_ge (u/2) (2) with hh6|hh6
        ·rcases lt_or_ge k (3) with hh7|hh7
         ·rcases lt_or_ge (u/2) (1) with hh8|hh8
          ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h21,h27,h3,h5,h9,hh0,hh1,hh8]
          ·linarith only[bad,h17,h18,h2,h20,h21,h22,h24,h3,h5,h9,hh0,hh1,hh7,hh8]
         ·linarith only[bad,h0,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh1,hh6,hh7]
        ·linarith only[bad,h0,h15,h17,h18,h2,h22,h24,h27,h3,h5,h9,hh1,hh4,hh5,hh6]
       ·linarith only[bad,h0,h2,h20,h21,h24,h3,h5,h9,hh1,hh4,hh5]
      ·rcases lt_or_ge v (1) with hh5|hh5
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h1,h13,h15,h20,h24,h27,h5,hh1,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h5,h9,hh0,hh6]
       ·linarith only[bad,h0,h15,h2,h20,h21,h24,h27,h5,h9,hh0,hh1,hh5]
     ·rcases lt_or_ge w (9) with hh4|hh4
      ·linarith only[bad,h0,h2,h20,h24,h28,h3,h5,h9,hh1,hh3,hh4]
      ·rcases lt_or_ge (g/4) (2) with hh5|hh5
       ·linarith only[bad,h0,h13,h15,h2,h20,h27,h28,h3,h5,h9,hh1,hh4,hh5]
       ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h5,h9,hh3,hh5]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((96)*k+(35)*r+(2)*e+(-61)*w+(-18)*g+(192)*i+(-26)*b+(-161)*v+(18)*(1*D)+(14)*(2*(a/2))+(18)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·linarith only[bad,h0,h2,h24,h29,h3,h5,h8,h9,hh0,hh1]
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
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((96)*k+(35)*r+(2)*e+(-61)*w+(-18)*g+(192)*i+(-26)*b+(-161)*v+(18)*(1*D)+(14)*(2*(a/2))+(18)*(8*(g/8))) := by clear * - bad64;omega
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
           ·linarith only[bad,h0,h1,h10,h12,h20,h24,h27,hh0,hh1,hh2,hh3,hh6,hh8]
           ·linarith only[h12,h21,h24,h27,h6,hh3,hh8]
          ·linarith only[h12,h26,h6,hh3,hh5,hh7,hh8]
         ·linarith only[h10,h12,h24,h26,h6,hh3,hh5,hh7]
       ·rcases lt_or_ge k (2) with hh6|hh6
        ·linarith only[h17,h19,h2,h22,h3,h4,h9,hh2,hh4,hh6]
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·rcases lt_or_ge w (7) with hh8|hh8
          ·linarith only[bad,h12,h13,h20,h4,h9,hh0,hh1,hh2,hh3,hh5,hh6,hh7,hh8]
          ·linarith only[h12,h13,h26,h3,h4,h6,hh3,hh7,hh8]
         ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh7]
     ·rcases lt_or_ge w (4) with hh4|hh4
      ·linarith only[bad,h0,h10,h2,h20,h21,h24,h3,h5,h9,hh0,hh1,hh4]
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh1,hh4,hh5]
       ·rcases lt_or_ge u (3) with hh6|hh6
        ·linarith only[bad,h0,h10,h11,h12,h17,h18,h2,h24,h3,h5,h9,hh0,hh1,hh3,hh5,hh6]
        ·rcases lt_or_ge w (5) with hh7|hh7
         ·linarith only[bad,h0,h10,h12,h17,h2,h20,h22,h24,h5,h9,hh0,hh1,hh3,hh6,hh7]
         ·rcases lt_or_ge k (3) with hh8|hh8
          ·rcases lt_or_ge (g/4) (2) with hh9|hh9
           ·linarith only[bad,h12,h13,h2,h20,h3,h5,h9,hh0,hh1,hh3,hh7,hh8,hh9]
           ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h5,h9,hh0,hh8,hh9]
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh1,hh8,hh9]
           ·rcases lt_or_ge w (6) with hh10|hh10
            ·linarith only[bad,h0,h10,h12,h17,h18,h2,h20,h22,h24,h5,h9,hh0,hh1,hh10,hh3,hh9]
            ·rcases lt_or_ge (g/4) (2) with hh11|hh11
             ·rcases lt_or_ge (a/2) (1) with hh12|hh12
              ·linarith only[h12,h13,h15,h24,h5,hh10,hh11,hh12,hh3]
              ·rcases lt_or_ge (u/2) (3) with hh13|hh13
               ·linarith only[bad,h0,h11,h12,h15,h17,h19,h2,h20,h24,h3,h5,h9,hh1,hh12,hh13,hh3]
               ·linarith only[bad,h0,h12,h13,h17,h18,h2,h22,h25,h26,h5,h9,hh1,hh11,hh12,hh13,hh3]
             ·rcases lt_or_ge (g/8) (1) with hh14|hh14
              ·linarith only[h13,h14,hh11,hh14]
              ·rcases lt_or_ge g (11) with hh15|hh15
               ·linarith only[bad,h0,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh14,hh15]
               ·rcases lt_or_ge r (8) with hh16|hh16
                ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh14,hh15,hh16]
                ·rcases lt_or_ge k (8) with hh18|hh18
                 ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh14,hh16,hh18]
                 ·rcases lt_or_ge (u/2) (8) with hh20|hh20
                  ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh14,hh18,hh20]
                  ·rcases lt_or_ge w (17) with hh21|hh21
                   ·linarith only[bad,h0,h10,h17,h18,h2,h22,h24,h25,h5,h9,hh0,hh14,hh16,hh20,hh21]
                   ·rcases lt_or_ge r (9) with hh22|hh22
                    ·linarith only[bad,h1,h10,h20,h24,h25,h3,h5,hh0,hh14,hh18,hh21,hh22]
                    ·rcases lt_or_ge u (17) with hh23|hh23
                     ·linarith only[bad,h0,h10,h11,h17,h18,h2,h24,h3,h5,h9,hh0,hh14,hh20,hh21,hh23]
                     ·rcases lt_or_ge (g/4) (4) with hh24|hh24
                      ·linarith only[bad,h0,h13,h15,h17,h2,h20,h22,h24,h3,h5,h9,hh14,hh22,hh23,hh24]
                      ·rcases lt_or_ge (g/8) (2) with hh25|hh25
                       ·linarith only[h13,h14,hh24,hh25]
                       ·rcases lt_or_ge ((r-e)/2) (8) with hh26|hh26
                        ·linarith only[bad,h0,h10,h12,h2,h20,h24,h26,h3,h6,h9,hh0,hh25,hh26]
                        ·linarith only[bad,h0,h12,h14,h2,h20,h25,h3,h5,h9,hh0,hh26]
end ProximityPrize.SubmissionBinaryLower.T60
