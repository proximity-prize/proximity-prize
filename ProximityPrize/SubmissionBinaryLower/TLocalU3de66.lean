import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fru3de66 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y) :
  0 ≤ 22*k+21*r-12*e-11*w-11*g+69*i-14*b-50*v+5*(2*D)+16*y-31*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hu0:=h0z g0
  rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by omega
  have h19 : 0 ≤ 2+y := by omega
  have h20 : 0 ≤ (u-z/2)-4*((u-z/2)/4) ∧ 0 ≤ 3-(u-z/2)+4*((u-z/2)/4) := by omega
  have h21 : 0 ≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0 ≤ y+0 := by omega
  have h22 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h23 : 0 ≤ r+i-w := by omega
  have h24 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h26 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by omega
  have h27 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  have h29 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((22)*k+(21)*r+(-12)*e+(-11)*w+(-11)*g+(69)*i+(-14)*b+(-50)*v+(5)*(2*D)+(16)*y) := by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[h11,h6,h7,hh1]
  ·rcases h27 with h27|h27
   ·rcases h25 with h25|h25
    ·rcases lt_or_ge k (2) with hh4|hh4
     ·rcases lt_or_ge D (0) with hh5|hh5
      ·linarith only[bad,h1,h11,h19,h22,h23,h25,h27,h6,hh1,hh4,hh5]
      ·rcases lt_or_ge (u-z/2) (1) with hh6|hh6
       ·rcases h29 with h29|h29|h29
        ·linarith only[h15,h29,hh6]
        ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
         ·rcases h24 with h24|h24
          ·linarith only[bad,h0,h1,h15,h19,h22,h24,h27,h6,h8,h9,hh8]
          ·linarith only[bad,h0,h1,h15,h19,h22,h24,h25,h27,h6,h9,hh8]
         ·linarith only[h15,h29,hh8]
        ·linarith only[bad,h0,h1,h11,h22,h25,h29,h7,h9,hh1,hh5]
       ·linarith only[bad,h1,h11,h15,h19,h22,h23,h25,h6,hh1,hh4,hh5,hh6]
     ·linarith only[bad,h0,h1,h11,h19,h22,h23,h25,h27,h6,hh1,hh4]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[h11,h25,h6,hh4]
     ·linarith only[bad,h0,h1,h11,h19,h22,h25,h27,h4,h9,hh4]
   ·rcases h24 with h24|h24
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·rcases lt_or_ge D (0) with hh5|hh5
      ·linarith only[bad,h1,h11,h19,h22,h24,h27,h6,h8,h9,hh4,hh5]
      ·rcases lt_or_ge i (1) with hh6|hh6
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh7|hh7
        ·linarith only[h11,h15,h17,h24,h6,h8,hh4,hh6,hh7]
        ·rcases h29 with h29|h29|h29
         ·rcases lt_or_ge (u-z/2) (1) with hh9|hh9
          ·linarith only[h15,h29,hh9]
          ·rcases h25 with h25|h25
           ·linarith only[bad,h0,h1,h11,h15,h19,h22,h23,h25,h27,h6,hh1,hh9]
           ·linarith only[h11,h25,h6,hh4]
         ·linarith only[h15,h17,h29,hh7]
         ·linarith only[bad,h0,h1,h11,h22,h24,h27,h29,h7,h8,h9,hh1]
       ·linarith only[bad,h1,h11,h19,h22,h4,h7,h9,hh1,hh5,hh6]
     ·linarith only[bad,h0,h1,h11,h19,h22,h24,h27,h5,h8,h9,hh4]
    ·rcases lt_or_ge r (2) with hh5|hh5
     ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
      ·linarith only[h15,h17,h24,hh5,hh6]
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
       ·linarith only[h17,h20,hh6,hh7]
       ·rcases h21 with h21|h21
        ·rcases h25 with h25|h25
         ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h25,h27,h6,hh1,hh7]
         ·linarith only[h25,hh5]
        ·rcases h25 with h25|h25
         ·linarith only[bad,h0,h1,h11,h21,h22,h24,h25,h27,h7,h9,hh1]
         ·linarith only[h25,hh5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[h11,h6,hh5,hh6]
      ·rcases h26 with h26|h26|h26
       ·linarith only[bad,h0,h1,h11,h19,h22,h24,h26,h27,h9,hh5,hh6]
       ·linarith only[bad,h0,h1,h11,h19,h22,h24,h26,h27,h9,hh5,hh6]
       ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
        ·linarith only[bad,h0,h1,h11,h15,h19,h22,h26,h27,h4,h9,hh6,hh8]
        ·linarith only[bad,h0,h1,h11,h15,h19,h22,h27,h4,h9,hh5,hh6,hh8]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ 2+y := by omega
  have h25 : 0 ≤ g-8 := by omega
  have h28 : 0 ≤ r-g := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((22)*k+(21)*r+(-43)*e+(-11)*w+(-11)*g+(69)*i+(-14)*b+(-50)*v+(5)*(2*D)+(16)*y) := by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
  ·linarith only[h12,h25,h28,h6,hh2]
  ·rcases lt_or_ge (g/8) (2) with hh3|hh3
   ·linarith only[bad,h0,h1,h12,h13,h20,h21,h4,h6,h9,hh2,hh3]
   ·linarith only[bad,h0,h1,h13,h20,h21,h28,h4,h6,h9,hh3]
 ·have hn:=hnu un np
  rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h25 : 0 ≤ y+2-n := by omega
  have h26 : 0 ≤ 3-n ∨ 0 ≤ y-3 := by omega
  have h27 : 0 ≤ g-8 := by omega
  have h30 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h34 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h35 : 0 ≤ r+i-g+2*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((22)*k+(21)*r+(-43)*e+(-11)*w+(-11)*g+(69)*i+(-14)*b+(-50)*v+(5)*(2*D)+(16)*y) := by clear * - bad64;omega
  rcases h34 with h34|h34
  ·linarith only[bad,h0,h1,h10,h25,h27,h30,h34,h35,h6,h7,h8,h9]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
   ·linarith only[h12,h6,h7,hh3]
   ·rcases h26 with h26|h26
    ·rcases lt_or_ge i (1) with hh5|hh5
     ·rcases lt_or_ge ((r-e)/2) (2) with hh6|hh6
      ·linarith only[h12,h26,h27,h34,h6,hh5,hh6]
      ·rcases lt_or_ge n (3) with hh7|hh7
       ·linarith only[bad,h0,h1,h25,h27,h34,h35,h4,h6,h9,hh7]
       ·rcases lt_or_ge D (2) with hh8|hh8
        ·linarith only[bad,h0,h1,h25,h27,h35,h4,h6,h9,hh7,hh8]
        ·rcases lt_or_ge g (9) with hh9|hh9
         ·linarith only[bad,h0,h1,h12,h25,h4,h6,h9,hh6,hh7,hh8,hh9]
         ·linarith only[bad,h0,h1,h25,h26,h34,h4,h6,h9,hh8,hh9]
     ·linarith only[bad,h1,h25,h26,h27,h34,h35,h4,h6,h9,hh5]
    ·rcases lt_or_ge i (1) with hh6|hh6
     ·rcases h33 with h33|h33
      ·rcases lt_or_ge k (2) with hh8|hh8
       ·rcases lt_or_ge r (1) with hh9|hh9
        ·rcases lt_or_ge (g/8) (2) with hh10|hh10
         ·linarith only[bad,h0,h1,h12,h13,h26,h33,h35,h9,hh10,hh3,hh9]
         ·linarith only[bad,h0,h1,h12,h13,h25,h33,h34,h35,h9,hh10,hh3,hh9]
        ·rcases lt_or_ge k (1) with hh10|hh10
         ·linarith only[h2,h3,h30,h9,hh10,hh6,hh9]
         ·rcases lt_or_ge D (4) with hh11|hh11
          ·rcases lt_or_ge (g/8) (2) with hh12|hh12
           ·linarith only[bad,h0,h1,h13,h26,h30,h33,h35,h6,hh10,hh11,hh12]
           ·linarith only[bad,h13,h2,h26,h3,h30,h35,h6,h9,hh11,hh12,hh8]
          ·rcases lt_or_ge g (9) with hh12|hh12
           ·linarith only[bad,h0,h1,h26,h30,h33,h6,hh10,hh11,hh12,hh9]
           ·rcases lt_or_ge (g/8) (2) with hh13|hh13
            ·linarith only[h13,hh12,hh13]
            ·rcases lt_or_ge D (8) with hh14|hh14
             ·rcases lt_or_ge n (8) with hh15|hh15
              ·linarith only[h13,h2,h3,h30,h34,h9,hh13,hh15,hh6,hh8]
              ·rcases lt_or_ge (g/8) (3) with hh16|hh16
               ·linarith only[bad,h0,h1,h13,h25,h30,h33,h35,h6,hh10,hh14,hh15,hh16]
               ·linarith only[bad,h13,h2,h25,h3,h30,h34,h35,h6,h9,hh14,hh16,hh8]
             ·rcases lt_or_ge n (8) with hh15|hh15
              ·linarith only[bad,h0,h1,h13,h25,h33,h34,h6,h9,hh13,hh14,hh15]
              ·rcases lt_or_ge (g/8) (3) with hh16|hh16
               ·linarith only[bad,h0,h1,h13,h25,h30,h33,h6,hh10,hh14,hh15,hh16,hh9]
               ·linarith only[bad,h0,h1,h13,h25,h30,h33,h34,h35,h6,hh10,hh16,hh9]
       ·linarith only[bad,h0,h1,h12,h25,h26,h30,h33,h34,h35,h6,hh3,hh8]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
       ·linarith only[h12,h33,h6,hh8]
       ·rcases lt_or_ge D (3) with hh9|hh9
        ·linarith only[bad,h0,h1,h26,h27,h35,h4,h6,h9,hh9]
        ·rcases lt_or_ge g (9) with hh10|hh10
         ·linarith only[bad,h0,h1,h12,h26,h4,h6,h9,hh10,hh8,hh9]
         ·rcases lt_or_ge (g/8) (2) with hh11|hh11
          ·linarith only[h13,hh10,hh11]
          ·rcases lt_or_ge k (3) with hh12|hh12
           ·rcases lt_or_ge r (4) with hh13|hh13
            ·rcases lt_or_ge D (7) with hh14|hh14
             ·linarith only[h13,h35,hh11,hh13,hh14,hh6]
             ·rcases lt_or_ge n (8) with hh15|hh15
              ·linarith only[h13,h34,hh11,hh13,hh15,hh6]
              ·rcases lt_or_ge (g/8) (3) with hh16|hh16
               ·linarith only[bad,h0,h1,h12,h13,h25,h30,h6,h9,hh12,hh14,hh15,hh16,hh8]
               ·linarith only[bad,h0,h1,h12,h13,h25,h30,h34,h35,h6,h9,hh12,hh16,hh8]
            ·linarith only[bad,h0,h1,h13,h25,h30,h34,h35,h6,h9,hh11,hh12,hh13]
           ·linarith only[bad,h0,h1,h12,h13,h25,h30,h34,h35,h4,h6,hh11,hh12,hh8]
     ·rcases lt_or_ge g (9) with hh7|hh7
      ·linarith only[bad,h1,h12,h26,h35,h4,h6,h9,hh3,hh6,hh7]
      ·rcases lt_or_ge (g/8) (2) with hh8|hh8
       ·linarith only[h13,hh7,hh8]
       ·rcases lt_or_ge w (2) with hh9|hh9
        ·linarith only[bad,h1,h12,h13,h25,h30,h34,h35,h4,h6,hh3,hh6,hh8,hh9]
        ·linarith only[bad,h13,h2,h25,h3,h30,h34,h35,h6,h9,hh6,hh8,hh9]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ 2+y := by omega
  have h22 : 0 ≤ u-4*(u/4) ∧ 0 ≤ 3-u+4*(u/4) := by omega
  have h23 : 0 ≤ u-4*(u/4)-1 ∨ 0 ≤ y+1 := by omega
  have h24 : 0 ≤ y ∨ 0 ≤ g-9 ∨ 0 ≤ -u ∨ 0 ≤ u-4*(u/4)-2 ∨ 0 ≤ 4*(u/4)-u := by omega
  have h25 : 0 ≤ g-8 := by omega
  have h26 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h28 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h29 : 0 ≤ 2*r+i-4*v-w := by omega
  have h30 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h31 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((22)*k+(21)*r+(-43)*e+(-11)*w+(-11)*g+(69)*i+(-14)*b+(-50)*v+(5)*(2*D)+(16)*y) := by clear * - bad64;omega
  rcases h23 with h23|h23
  ·rcases lt_or_ge k (5) with hh2|hh2
   ·rcases lt_or_ge ((r-e)/2) (3) with hh4|hh4
    ·rcases lt_or_ge (u/4) (1) with hh5|hh5
     ·linarith only[h10,h11,h12,h17,h2,h22,h25,h28,h3,h4,h6,h9,hh4,hh5]
     ·rcases h24 with h24|h24|h24|h24|h24
      ·linarith only[bad,h10,h2,h20,h24,h25,h28,h29,h3,h6,h9,hh2]
      ·linarith only[h10,h12,h2,h24,h28,h3,h4,h6,h9,hh2,hh4]
      ·linarith only[h23,h24,hh5]
      ·linarith only[h17,h2,h24,h26,h29,h3,h4,h9,hh2,hh5]
      ·linarith only[h23,h24]
    ·rcases lt_or_ge i (1) with hh5|hh5
     ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
      ·linarith only[h10,h12,h2,h25,h28,h3,h6,h9,hh2,hh5,hh6]
      ·linarith only[bad,h0,h10,h12,h2,h20,h21,h28,h3,h6,h9,hh2,hh6]
     ·rcases lt_or_ge (u/2) (2) with hh6|hh6
      ·linarith only[bad,h1,h10,h11,h12,h17,h19,h20,h21,h28,h3,h6,h9,hh4,hh5,hh6]
      ·linarith only[bad,h10,h12,h17,h18,h2,h21,h26,h28,h3,h6,h9,hh2,hh4,hh5,hh6]
   ·rcases lt_or_ge r (6) with hh3|hh3
    ·rcases lt_or_ge (u/2) (3) with hh4|hh4
     ·linarith only[h10,h11,h17,h19,h25,h28,hh2,hh3,hh4]
     ·linarith only[bad,h1,h10,h17,h18,h19,h21,h25,h26,h28,h29,h3,h6,hh3,hh4]
    ·rcases lt_or_ge u (5) with hh4|hh4
     ·rcases lt_or_ge (u/4) (1) with hh5|hh5
      ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
       ·linarith only[h10,h11,h12,h17,h22,h25,h28,h6,hh2,hh5,hh6]
       ·linarith only[bad,h0,h1,h10,h11,h12,h17,h20,h21,h22,h28,h3,h6,h9,hh5,hh6]
      ·linarith only[h23,hh4,hh5]
     ·rcases lt_or_ge (u/4) (1) with hh5|hh5
      ·linarith only[h22,hh4,hh5]
      ·rcases lt_or_ge w (11) with hh6|hh6
       ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
        ·linarith only[h12,h6,hh3,hh7]
        ·rcases h31 with h31|h31
         ·linarith only[bad,h0,h1,h10,h12,h17,h20,h21,h26,h28,h31,h6,hh4,hh6,hh7]
         ·rcases h24 with h24|h24|h24|h24|h24
          ·linarith only[bad,h0,h1,h12,h20,h24,h28,h29,h31,h6,h9,hh6,hh7]
          ·linarith only[bad,h0,h1,h17,h20,h21,h24,h26,h28,h31,h4,h6,hh4,hh6]
          ·linarith only[h24,hh4]
          ·linarith only[bad,h0,h1,h12,h17,h20,h21,h24,h26,h28,h29,h31,h6,hh5,hh6,hh7]
          ·linarith only[h23,h24]
       ·rcases lt_or_ge g (9) with hh8|hh8
        ·rcases lt_or_ge ((r-e)/2) (3) with hh11|hh11
         ·linarith only[h12,h6,hh11,hh3]
         ·rcases h24 with h24|h24|h24|h24|h24
          ·linarith only[bad,h0,h1,h12,h20,h24,h29,h6,h9,hh11,hh6,hh8]
          ·linarith only[h24,hh8]
          ·linarith only[h24,hh4]
          ·rcases lt_or_ge (u/2) (3) with hh13|hh13
           ·linarith only[h19,h24,hh13,hh5]
           ·rcases h31 with h31|h31
            ·linarith only[bad,h0,h1,h12,h17,h18,h19,h21,h26,h30,h31,h6,hh11,hh13,hh8]
            ·linarith only[bad,h0,h1,h12,h17,h18,h19,h21,h26,h28,h29,h31,hh11,hh13,hh6,hh8]
          ·linarith only[h23,h24]
        ·rcases lt_or_ge (g/8) (2) with hh9|hh9
         ·linarith only[h13,hh8,hh9]
         ·rcases lt_or_ge r (11) with hh11|hh11
          ·linarith only[h10,h13,h28,h29,h3,h4,hh11,hh9]
          ·rcases lt_or_ge ((r-e)/2) (6) with hh16|hh16
           ·rcases lt_or_ge i (1) with hh18|hh18
            ·rcases lt_or_ge g (17) with hh19|hh19
             ·rcases h31 with h31|h31
              ·rcases lt_or_ge u (11) with hh22|hh22
               ·linarith only[h10,h11,h12,h13,h17,h2,h28,h3,h6,h9,hh16,hh18,hh22,hh9]
               ·rcases lt_or_ge w (22) with hh23|hh23
                ·linarith only[bad,h0,h1,h10,h17,h20,h21,h26,h28,h31,h6,hh11,hh22,hh23]
                ·linarith only[h12,h30,h6,hh16,hh18,hh19,hh23]
              ·linarith only[h12,h13,h28,h30,h31,h6,hh16,hh18,hh9]
             ·linarith only[h10,h12,h28,h30,h6,hh16,hh18,hh19]
            ·rcases lt_or_ge (g/8) (3) with hh19|hh19
             ·linarith only[bad,h1,h13,h20,h21,h4,h6,h9,hh11,hh18,hh19]
             ·linarith only[h10,h12,h13,h28,h3,h30,h4,h6,hh16,hh19]
           ·rcases lt_or_ge (g/8) (3) with hh17|hh17
            ·linarith only[bad,h0,h1,h12,h13,h20,h21,h4,h6,h9,hh16,hh17]
            ·rcases lt_or_ge w (32) with hh19|hh19
             ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h29,h6,h9,hh17,hh19]
             ·rcases lt_or_ge k (16) with hh20|hh20
              ·linarith only[bad,h10,h2,h20,h21,h28,h29,h3,h6,h9,hh19,hh20]
              ·rcases lt_or_ge i (1) with hh21|hh21
               ·rcases lt_or_ge ((r-e)/2) (8) with hh22|hh22
                ·linarith only[h10,h12,h28,h30,h6,hh19,hh21,hh22]
                ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                 ·linarith only[bad,h0,h1,h12,h13,h20,h21,h29,h6,h9,hh19,hh22,hh23]
                 ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h29,h30,h6,h9,hh23]
               ·linarith only[bad,h1,h10,h20,h21,h28,h29,h3,h6,h9,hh20,hh21]
  ·rcases lt_or_ge k (5) with hh2|hh2
   ·rcases lt_or_ge (u/4) (2) with hh3|hh3
    ·rcases lt_or_ge (u/4) (1) with hh5|hh5
     ·linarith only[bad,h10,h11,h17,h2,h20,h22,h23,h25,h28,h3,h6,h9,hh2,hh5]
     ·rcases h24 with h24|h24|h24|h24|h24
      ·linarith only[bad,h10,h2,h20,h24,h25,h28,h29,h3,h6,h9,hh2]
      ·linarith only[bad,h10,h2,h20,h23,h24,h28,h3,h4,h6,h9,hh2]
      ·linarith only[h22,h24,hh5]
      ·linarith only[h17,h2,h24,h26,h29,h3,h4,h9,hh2,hh5]
      ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
       ·linarith only[h10,h11,h12,h17,h2,h24,h25,h28,h3,h4,h6,h9,hh3,hh7]
       ·linarith only[bad,h10,h12,h17,h2,h20,h22,h23,h26,h28,h3,h6,h9,hh2,hh5,hh7]
    ·linarith only[h17,h2,h22,h26,h29,h3,h4,h9,hh2,hh3]
   ·rcases lt_or_ge r (6) with hh3|hh3
    ·rcases lt_or_ge u (6) with hh4|hh4
     ·linarith only[h10,h11,h17,h25,h28,hh2,hh3,hh4]
     ·linarith only[bad,h1,h10,h17,h20,h23,h25,h26,h28,h29,h3,h6,hh3,hh4]
    ·rcases lt_or_ge ((r-e)/2) (3) with hh4|hh4
     ·linarith only[h12,h6,hh3,hh4]
     ·rcases lt_or_ge u (4) with hh5|hh5
      ·rcases h31 with h31|h31
       ·linarith only[bad,h0,h1,h10,h11,h17,h20,h23,h28,h31,h6,h9,hh2,hh5]
       ·linarith only[bad,h0,h1,h11,h17,h20,h23,h25,h28,h31,h6,h9,hh2,hh5]
      ·rcases lt_or_ge (u/2) (2) with hh6|hh6
       ·linarith only[h19,hh5,hh6]
       ·rcases lt_or_ge e (1) with hh7|hh7
        ·linarith only[bad,h0,h1,h10,h20,h23,h28,h29,h3,h9,hh3,hh7]
        ·rcases lt_or_ge (a/2) (1) with hh8|hh8
         ·rcases lt_or_ge g (9) with hh9|hh9
          ·rcases lt_or_ge k (6) with hh10|hh10
           ·linarith only[bad,h0,h12,h17,h18,h2,h23,h26,h3,h6,h9,hh10,hh4,hh6,hh9]
           ·rcases lt_or_ge v (1) with hh11|hh11
            ·linarith only[bad,h0,h1,h12,h15,h17,h18,h23,h26,h28,h6,hh10,hh11,hh4,hh6,hh8,hh9]
            ·rcases h31 with h31|h31
             ·linarith only[h31,hh11]
             ·rcases lt_or_ge r (8) with hh13|hh13
              ·rcases lt_or_ge (u/4) (2) with hh14|hh14
               ·rcases h24 with h24|h24|h24|h24|h24
                ·linarith only[bad,h0,h1,h12,h20,h24,h28,h29,h31,h6,h9,hh11,hh4]
                ·linarith only[h24,hh9]
                ·linarith only[h24,hh5]
                ·rcases lt_or_ge (u/4) (1) with hh16|hh16
                 ·linarith only[h22,hh16,hh5]
                 ·linarith only[bad,h0,h1,h17,h20,h23,h24,h26,h28,h29,h31,h6,hh11,hh16,hh9]
                ·linarith only[h11,h17,h2,h24,h25,h28,h31,h4,h9,hh11,hh13,hh14]
               ·linarith only[bad,h0,h1,h17,h20,h22,h23,h26,h28,h29,h31,h6,hh11,hh14,hh9]
              ·linarith only[bad,h0,h1,h17,h18,h23,h26,h28,h31,h4,h6,h9,hh13,hh6,hh9]
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·linarith only[h13,hh10,hh9]
           ·rcases lt_or_ge w (21) with hh11|hh11
            ·linarith only[bad,h0,h1,h10,h13,h20,h23,h28,h29,h6,h9,hh10,hh11]
            ·rcases lt_or_ge r (11) with hh12|hh12
             ·linarith only[bad,h1,h10,h13,h20,h23,h28,h29,h3,h6,h9,hh10,hh12]
             ·rcases lt_or_ge i (1) with hh13|hh13
              ·rcases lt_or_ge (u/2) (5) with hh14|hh14
               ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h23,h28,h3,h6,h9,hh11,hh14]
               ·rcases lt_or_ge k (11) with hh15|hh15
                ·linarith only[h2,h3,h9,hh11,hh13,hh15]
                ·rcases lt_or_ge (g/8) (3) with hh16|hh16
                 ·rcases lt_or_ge w (22) with hh18|hh18
                  ·rcases h31 with h31|h31
                   ·linarith only[bad,h0,h1,h10,h17,h18,h23,h26,h28,h31,h6,hh12,hh14,hh15,hh18]
                   ·linarith only[bad,h0,h1,h13,h17,h18,h23,h26,h28,h29,h31,h6,h9,hh10,hh14,hh18]
                  ·linarith only[h13,h15,h28,h30,hh13,hh16,hh18,hh7,hh8]
                 ·linarith only[bad,h0,h1,h10,h13,h20,h23,h28,h29,h30,h6,h9,hh16]
              ·linarith only[bad,h1,h10,h20,h23,h28,h29,h3,h6,h9,hh12,hh13]
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·rcases lt_or_ge u (5) with hh10|hh10
           ·linarith only[bad,h0,h11,h15,h17,h18,h2,h23,h25,h28,h3,h6,h9,hh10,hh6,hh8]
           ·rcases lt_or_ge k (6) with hh11|hh11
            ·linarith only[h12,h17,h2,h26,h3,h9,hh10,hh11,hh4,hh7,hh9]
            ·rcases h31 with h31|h31
             ·rcases lt_or_ge w (12) with hh13|hh13
              ·linarith only[bad,h0,h1,h12,h15,h20,h23,h28,h31,h6,hh11,hh13,hh4,hh8]
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·rcases lt_or_ge (u/2) (3) with hh15|hh15
                ·linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h23,h6,h9,hh11,hh13,hh14,hh15]
                ·linarith only[bad,h0,h1,h12,h13,h17,h18,h19,h23,h26,h30,h31,h6,hh14,hh15,hh4]
               ·linarith only[bad,h0,h1,h13,h15,h20,h23,h28,h30,h31,h6,h9,hh14,hh8]
             ·linarith only[h15,h31,hh8]
          ·linarith only[bad,h1,h12,h15,h20,h23,h28,h30,h4,h6,h9,hh4,hh8,hh9]
end ProximityPrize.SubmissionBinaryLower.T60
