import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fruhstd63 (pol : g = 0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (ft:Frame j 0 i b v k r e w g a z u n D) (hj:4≤j) (hl : -2≤y) (t : -((e+u)%4)≤y)
  (near:u=0 → 4*((e+n)/4)≤e+y) :
  0 ≤ 40*k+39*r-18*e-8*w-39*g+99*i+3*b-96*v+21*D+3*(a-a%2)+19*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have gv:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zv:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) zd
 clear gd zd hj
 norm_num at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h14 : 0 ≤ 1*(u-z/1)-k+r-w ∧ 0 ≤ -(1*(u-z/1)-k+r-w) := by omega
  have h16 : 0 ≤ (u-z/1)-2*((u-z/1)/2) ∧ 0 ≤ 1-(u-z/1)+2*((u-z/1)/2) := by omega
  have h17 : 0 ≤ D+1 := by omega
  have h18 : 0 ≤ 2+y := by omega
  have h19 : 0 ≤ e+(u-z/1)-4*((e+(u-z/1))/4) ∧ 0 ≤ 3-e-(u-z/1)+4*((e+(u-z/1))/4) := by omega
  have h20 : 0 ≤ y+e+(u-z/1)-4*((e+(u-z/1))/4) := by omega
  have h21 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h22 : 0 ≤ r+i-w := by omega
  have hyp67:=pol g0
  have pol0 : 0 ≤ -w ∨ 0 ≤ i-1 ∨ 0 ≤ a-2 := by omega
  have h24 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h26 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by omega
  have h27 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  have h30 : 0 ≤ k-r+w+e-2 ∨ 0 ≤ -1-k+r-w-e ∨ 0 ≤ y+1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((40)*k+(39)*r+(-18)*e+(-8)*w+(-39)*g+(99)*i+(3)*b+(-96)*v+(21)*(1*D)+(3)*(2*(a/2))+(19)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h13,hh0]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases h24 with h24|h24
    ·rcases lt_or_ge k (2) with hh3|hh3
     ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[bad,h11,h14,h17,h18,h19,h2,h21,h24,h4,h5,h8,hh0,hh4,hh5]
       ·linarith only[bad,h0,h11,h17,h18,h2,h21,h24,h5,h9,hh0,hh3,hh5]
      ·rcases h25 with h25|h25
       ·rcases h27 with h27|h27
        ·rcases pol0 with pol0|pol0|pol0
         ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h25,h27,hh0,hh1,hh4,pol0]
         ·linarith only[bad,h11,h14,h18,h2,h20,h21,h22,h25,h27,h9,hh0,hh1,hh4,pol0]
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·linarith only[h13,hh8,pol0]
          ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h25,h27,h6,hh1,hh4,hh8]
        ·linarith only[bad,h0,h11,h14,h2,h20,h21,h24,h25,h27,h9,hh0,hh1,hh4]
       ·linarith only[bad,h0,h14,h17,h2,h20,h21,h25,h6,h9,hh0,hh3,hh4]
     ·rcases h25 with h25|h25
      ·linarith only[bad,h0,h11,h17,h18,h2,h21,h22,h25,h7,hh0,hh1,hh3]
      ·rcases h27 with h27|h27
       ·linarith only[bad,h0,h18,h2,h21,h25,h27,h4,h6,h9,hh0]
       ·linarith only[bad,h0,h18,h2,h21,h24,h25,h27,h6,h9,hh0,hh3]
    ·rcases lt_or_ge k (2) with hh3|hh3
     ·rcases h27 with h27|h27
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge ((u-z/1)/2) (0) with hh6|hh6
        ·rcases h25 with h25|h25
         ·linarith only[bad,h0,h11,h14,h16,h18,h2,h21,h24,h25,h27,h9,hh0,hh1,hh6]
         ·linarith only[bad,h0,h18,h2,h21,h25,h27,h6,h9,hh0,hh3]
        ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh7|hh7
         ·linarith only[h16,h19,h5,hh6,hh7]
         ·rcases h25 with h25|h25
          ·rcases pol0 with pol0|pol0|pol0
           ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h25,h27,hh0,hh1,hh7,pol0]
           ·linarith only[hh5,pol0]
           ·rcases lt_or_ge (a/2) (1) with hh10|hh10
            ·linarith only[h13,hh10,pol0]
            ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h25,h27,h6,hh1,hh10,hh7]
          ·linarith only[bad,h0,h14,h2,h20,h21,h25,h27,h6,h9,hh0,hh3,hh7]
       ·linarith only[bad,h11,h18,h2,h21,h22,h27,h4,h7,h9,hh0,hh1,hh5]
      ·rcases h30 with h30|h30|h30
       ·linarith only[bad,h0,h11,h18,h2,h21,h27,h30,h9,hh0,hh1,hh3]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·linarith only[h11,h24,h30,hh6]
        ·rcases h26 with h26|h26|h26
         ·linarith only[bad,h0,h11,h17,h18,h2,h21,h24,h26,h5,h9,hh0,hh6]
         ·linarith only[bad,h0,h11,h17,h18,h2,h21,h26,h27,h5,h9,hh0,hh6]
         ·linarith only[bad,h0,h18,h2,h21,h26,h27,h30,h9,hh0,hh3]
       ·rcases lt_or_ge v (1) with hh7|hh7
        ·rcases lt_or_ge k (1) with hh8|hh8
         ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh9|hh9
          ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
           ·linarith only[h11,h14,h19,h24,hh10,hh9]
           ·linarith only[bad,h0,h11,h17,h2,h21,h24,h30,h5,h9,hh0,hh10,hh8]
          ·linarith only[bad,h0,h11,h14,h2,h20,h21,h24,h27,h9,hh0,hh1,hh8,hh9]
         ·linarith only[bad,h0,h11,h2,h21,h24,h27,h30,hh0,hh1,hh7,hh8]
        ·linarith only[h2,h24,h4,h9,hh3,hh7]
     ·rcases h25 with h25|h25
      ·linarith only[bad,h0,h11,h17,h18,h2,h21,h22,h25,h7,hh0,hh1,hh3]
      ·rcases h30 with h30|h30|h30
       ·linarith only[bad,h0,h17,h18,h2,h21,h25,h30,h4,h6,hh0]
       ·linarith only[bad,h0,h17,h18,h2,h21,h24,h25,h30,h4,hh0,hh3]
       ·linarith only[bad,h0,h17,h2,h21,h25,h30,h4,h6,h9,hh0,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h19 : 0 ≤ D+1 := by omega
  have h20 : 0 ≤ 2+y := by omega
  have h23 : 0 ≤ g-16 := by omega
  have h26 : 0 ≤ r-g := by omega
  have h27 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((40)*k+(39)*r+(-18)*e+(-8)*w+(-39)*g+(99)*i+(3)*b+(-96)*v+(21)*(1*D)+(3)*(2*(a/2))+(19)*y) := by clear * - bad64;omega
  rcases h27 with h27|h27
  ·linarith only[bad,h0,h10,h14,h19,h2,h20,h23,h26,h27,h4,h6,h9]
  ·linarith only[bad,h0,h10,h14,h19,h2,h20,h23,h27,h4,h6,h8,h9]
 ·have hn:=near un
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h19 : 0 ≤ D+1 := by omega
  have h23 : 0 ≤ e+n-4*((e+n)/4) ∧ 0 ≤ 3-e-n+4*((e+n)/4) := by omega
  have h24 : 0 ≤ e+y-4*((e+n)/4) := by omega
  have h25 : 0 ≤ g-16 := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h28 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h31 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h32 : 0 ≤ 1*n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by omega
  have h33 : 0 ≤ r+i-g+1*D := by omega
  have h34 : 0 ≤ g-1-n-e ∨ 0 ≤ y+e-g+0 := by omega
  have h35 : 0 ≤ g-5-n-e ∨ 0 ≤ y+e-g+4 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((40)*k+(39)*r+(-18)*e+(-8)*w+(-39)*g+(99)*i+(3)*b+(-96)*v+(21)*(1*D)+(3)*(2*(a/2))+(19)*y) := by clear * - bad64;omega
  rcases h32 with h32|h32
  ·linarith only[bad,h0,h10,h14,h19,h2,h23,h24,h25,h28,h32,h33,h4,h6,h9]
  ·rcases lt_or_ge (a/2) (0) with hh1|hh1
   ·linarith only[h10,h14,hh1]
   ·rcases lt_or_ge w (3) with hh4|hh4
    ·rcases h34 with h34|h34
     ·rcases h35 with h35|h35
      ·linarith only[bad,h0,h2,h23,h24,h25,h28,h32,h33,h35,h4,h5,hh1,hh4]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
       ·linarith only[h12,h3,h32,h34,h4,h5,hh8]
       ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
        ·rcases h27 with h27|h27
         ·rcases lt_or_ge k (1) with hh11|hh11
          ·linarith only[bad,h12,h2,h25,h28,h3,h33,h35,h9,hh1,hh11,hh4,hh8]
          ·linarith only[bad,h0,h12,h2,h23,h24,h25,h27,h28,h32,h33,h34,hh1,hh11,hh9]
         ·linarith only[bad,h12,h2,h23,h24,h25,h27,h28,h32,h33,h34,h4,hh1,hh4,hh9]
        ·linarith only[bad,h0,h12,h2,h25,h28,h33,h35,h4,h6,h9,hh1,hh9]
     ·rcases lt_or_ge ((r-e)/2) (0) with hh6|hh6
      ·linarith only[h12,h6,h7,hh6]
      ·rcases h31 with h31|h31
       ·linarith only[bad,h0,h12,h2,h25,h28,h31,h33,h34,h6,h9,hh1,hh6]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
        ·linarith only[h12,h31,h6,hh9]
        ·linarith only[bad,h0,h12,h2,h25,h28,h33,h34,h4,h6,h9,hh1,hh9]
    ·linarith only[bad,h2,h23,h24,h25,h28,h3,h32,h33,h4,h6,h9,hh1,hh4]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ -(g-16*(g/16)) := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h16 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h19 : 0 ≤ D+1 := by omega
  have h20 : 0 ≤ 2+y := by omega
  have h21 : 0 ≤ e+u-4*((e+u)/4) ∧ 0 ≤ 3-e-u+4*((e+u)/4) := by omega
  have h22 : 0 ≤ y+e+u-4*((e+u)/4) := by omega
  have h23 : 0 ≤ g-16 := by omega
  have h24 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h26 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h27 : 0 ≤ 2*r+i-4*v-w := by omega
  have h28 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((40)*k+(39)*r+(-18)*e+(-8)*w+(-39)*g+(99)*i+(3)*b+(-96)*v+(21)*(1*D)+(3)*(2*(a/2))+(19)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge r (11) with hh1|hh1
   ·linarith only[h10,h23,h26,h27,h3,h4,hh1]
   ·rcases lt_or_ge ((e+u)/4) (5) with hh2|hh2
    ·linarith only[bad,h0,h10,h11,h16,h19,h2,h20,h21,h23,h26,h3,h6,h9,hh0,hh2]
    ·rcases lt_or_ge u (21) with hh3|hh3
     ·linarith only[bad,h0,h10,h11,h16,h19,h2,h22,h23,h26,h3,h6,h9,hh0,hh2,hh3]
     ·rcases lt_or_ge i (1) with hh5|hh5
      ·rcases lt_or_ge k (11) with hh6|hh6
       ·linarith only[h16,h2,h24,h3,h9,hh1,hh3,hh5,hh6]
       ·rcases lt_or_ge (g/16) (2) with hh7|hh7
        ·rcases lt_or_ge v (1) with hh8|hh8
         ·rcases lt_or_ge w (22) with hh9|hh9
          ·linarith only[bad,h0,h10,h19,h2,h20,h26,h6,hh0,hh1,hh6,hh8,hh9]
          ·linarith only[bad,h13,h19,h2,h20,h27,h28,h9,hh0,hh5,hh7,hh8,hh9]
         ·linarith only[bad,h0,h13,h16,h19,h2,h20,h24,h27,h6,h9,hh0,hh3,hh7,hh8]
        ·linarith only[bad,h0,h10,h13,h19,h2,h20,h26,h27,h28,h6,h9,hh0,hh7]
      ·linarith only[bad,h10,h19,h2,h20,h26,h27,h3,h6,h9,hh0,hh1,hh5]
end ProximityPrize.SubmissionBinaryLower.T60
