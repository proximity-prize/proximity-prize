import ProximityPrize.SubmissionBinaryLower.TThird60
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fru3hi63 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y) :
  0 ≤ 361*k+303*r-199*e-218*w-166*g+1200*i-334*b-773*v+84*(2*D)+23*(a-a%2)+39*(g-g%16)+219*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hu0:=h0z g0
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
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
  have h19 : 0 ≤ 2+y := by omega
  have h23 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h24 : 0 ≤ r+i-w := by omega
  have h25 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h26 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by omega
  have h28 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  have h30 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ y := by omega
  by_contra! bad63
  have bad : 0 ≤ -1-((361)*k+(303)*r+(-199)*e+(-218)*w+(-166)*g+(1200)*i+(-334)*b+(-773)*v+(84)*(2*D)+(23)*(2*(a/2))+(39)*(16*(g/16))+(219)*y) := by clear * - bad63;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h13,h23,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h26 with h26|h26
     ·rcases lt_or_ge k (2) with hh4|hh4
      ·rcases h25 with h25|h25
       ·rcases lt_or_ge (u-z/2) (1) with hh6|hh6
        ·rcases h28 with h28|h28
         ·rcases h30 with h30|h30|h30
          ·linarith only[h15,h30,hh6]
          ·rcases lt_or_ge (u-z/2) (0) with hh9|hh9
           ·linarith only[bad,h0,h1,h15,h19,h23,h25,h28,h6,h8,h9,hh0,hh1,hh9]
           ·linarith only[h15,h30,hh9]
          ·linarith only[bad,h0,h1,h11,h23,h24,h26,h28,h30,h7,h9,hh0,hh1,hh2]
         ·rcases h30 with h30|h30|h30
          ·linarith only[h15,h30,hh6]
          ·rcases lt_or_ge (u-z/2) (0) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
            ·linarith only[bad,h1,h11,h15,h19,h23,h25,h28,h6,h8,h9,hh0,hh1,hh10,hh9]
            ·linarith only[bad,h0,h1,h11,h19,h23,h25,h28,h5,h8,h9,hh0,hh1,hh10]
           ·linarith only[h15,h30,hh9]
          ·linarith only[bad,h0,h1,h11,h23,h24,h25,h28,h30,h8,h9,hh0,hh1,hh2]
        ·linarith only[bad,h1,h11,h15,h18,h19,h23,h24,h26,h6,hh0,hh1,hh2,hh4,hh6]
       ·rcases h28 with h28|h28
        ·rcases lt_or_ge w (0) with hh7|hh7
         ·linarith only[bad,h0,h1,h11,h19,h23,h25,h26,h28,h7,hh0,hh1,hh2,hh7]
         ·rcases lt_or_ge D (0) with hh8|hh8
          ·linarith only[bad,h1,h11,h19,h23,h24,h26,h28,h6,hh0,hh1,hh2,hh4,hh8]
          ·rcases lt_or_ge (u-z/2) (1) with hh9|hh9
           ·rcases h30 with h30|h30|h30
            ·linarith only[h15,h30,hh9]
            ·rcases lt_or_ge (u-z/2) (0) with hh11|hh11
             ·linarith only[bad,h0,h1,h15,h19,h23,h28,h6,h8,h9,hh0,hh1,hh11,hh7]
             ·linarith only[h15,h30,hh11]
            ·linarith only[bad,h0,h1,h11,h23,h24,h26,h30,h9,hh0,hh1,hh2,hh7,hh8]
           ·linarith only[bad,h1,h11,h15,h19,h23,h24,h26,h6,hh0,hh1,hh2,hh4,hh8,hh9]
        ·rcases lt_or_ge w (0) with hh7|hh7
         ·linarith only[bad,h0,h1,h11,h19,h23,h25,h26,h28,h7,hh0,hh1,hh2,hh7]
         ·rcases h30 with h30|h30|h30
          ·rcases lt_or_ge (u-z/2) (1) with hh9|hh9
           ·linarith only[h15,h30,hh9]
           ·linarith only[bad,h1,h11,h15,h19,h23,h24,h26,h28,h6,hh0,hh1,hh2,hh4,hh9]
          ·rcases lt_or_ge (u-z/2) (0) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
            ·linarith only[h11,h15,h25,h6,hh10,hh9]
            ·linarith only[bad,h0,h1,h11,h19,h23,h25,h28,h5,h9,hh0,hh1,hh10,hh7]
           ·linarith only[h15,h30,hh9]
          ·linarith only[bad,h0,h1,h11,h23,h24,h25,h28,h30,h9,hh0,hh1,hh2,hh7]
      ·linarith only[bad,h0,h1,h11,h18,h19,h23,h24,h26,h6,hh0,hh1,hh2,hh4]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[h11,h26,h6,hh4]
      ·rcases h28 with h28|h28
       ·linarith only[bad,h0,h1,h11,h19,h23,h26,h28,h4,h9,hh0,hh1,hh4]
       ·rcases h27 with h27|h27|h27
        ·linarith only[bad,h0,h1,h11,h18,h19,h23,h26,h27,h28,h9,hh0,hh1,hh4]
        ·linarith only[bad,h0,h1,h11,h19,h23,h26,h27,h28,h8,h9,hh0,hh1,hh4]
        ·linarith only[bad,h0,h1,h11,h19,h23,h26,h27,h28,h4,h9,hh0,hh1,hh4]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ 2+y := by omega
  have h25 : 0 ≤ g-8 := by omega
  have h28 : 0 ≤ r-g := by omega
  have h31 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h32 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad63
  have bad : 0 ≤ -1-((361)*k+(303)*r+(-199)*e+(-218)*w+(-166)*g+(1200)*i+(-334)*b+(-773)*v+(84)*(2*D)+(23)*(2*(a/2))+(39)*(16*(g/16))+(219)*y) := by clear * - bad63;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h25,hh1]
   ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
    ·linarith only[h12,h25,h28,h6,hh2]
    ·rcases h31 with h31|h31
     ·linarith only[bad,h0,h1,h12,h20,h21,h28,h31,h4,h6,h9,hh0,hh1,hh2]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·linarith only[bad,h0,h1,h12,h13,h15,h20,h21,h28,h31,h32,h4,h9,hh1,hh2,hh4]
      ·linarith only[bad,h0,h1,h13,h14,h15,h20,h21,h28,h31,h32,h4,h6,h9,hh4]
 ·have hn:=hnu un np
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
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
  have h25 : 0 ≤ y+2-n := by omega
  have h26 : 0 ≤ 3-n ∨ 0 ≤ y-3 := by omega
  have h27 : 0 ≤ g-8 := by omega
  have h30 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h34 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h35 : 0 ≤ r+i-g+2*D := by omega
  by_contra! bad63
  have bad : 0 ≤ -1-((361)*k+(303)*r+(-199)*e+(-218)*w+(-166)*g+(1200)*i+(-334)*b+(-773)*v+(84)*(2*D)+(23)*(2*(a/2))+(39)*(16*(g/16))+(219)*y) := by clear * - bad63;omega
  rcases h34 with h34|h34
  ·linarith only[bad,h0,h1,h10,h14,h15,h25,h27,h3,h30,h34,h35,h6,h8,h9]
  ·rcases lt_or_ge (a/2) (0) with hh1|hh1
   ·linarith only[h10,h15,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh3|hh3
    ·linarith only[h14,h27,hh3]
    ·rcases h26 with h26|h26
     ·linarith only[bad,h0,h1,h25,h26,h27,h30,h34,h35,h4,h6,h9,hh1,hh3]
     ·rcases lt_or_ge D (4) with hh5|hh5
      ·linarith only[bad,h0,h1,h26,h27,h30,h35,h4,h6,h9,hh1,hh3,hh5]
      ·rcases lt_or_ge ((r-e)/2) (0) with hh6|hh6
       ·linarith only[h12,h6,h7,hh6]
       ·rcases lt_or_ge g (9) with hh7|hh7
        ·linarith only[bad,h0,h1,h12,h26,h30,h35,h4,h9,hh1,hh3,hh5,hh6,hh7]
        ·rcases lt_or_ge (g/8) (2) with hh9|hh9
         ·linarith only[h13,hh7,hh9]
         ·rcases lt_or_ge D (8) with hh10|hh10
          ·linarith only[bad,h0,h1,h13,h14,h25,h30,h34,h35,h4,h6,h9,hh1,hh10,hh9]
          ·linarith only[bad,h0,h1,h12,h14,h25,h30,h34,h35,h4,h7,h9,hh1,hh10,hh6]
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
  have h21 : 0 ≤ 2+y := by omega
  have h22 : 0 ≤ u-4*(u/4) ∧ 0 ≤ 3-u+4*(u/4) := by omega
  have h23 : 0 ≤ u-4*(u/4)-1 ∨ 0 ≤ y+1 := by omega
  have h24 : 0 ≤ y ∨ 0 ≤ g-9 ∨ 0 ≤ -u ∨ 0 ≤ u-4*(u/4)-2 ∨ 0 ≤ 4*(u/4)-u := by omega
  have h25 : 0 ≤ g-8 := by omega
  have h26 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h28 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h29 : 0 ≤ 2*r+i-4*v-w := by omega
  have h30 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h31 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad63
  have bad : 0 ≤ -1-((361)*k+(303)*r+(-199)*e+(-218)*w+(-166)*g+(1200)*i+(-334)*b+(-773)*v+(84)*(2*D)+(23)*(2*(a/2))+(39)*(16*(g/16))+(219)*y) := by clear * - bad63;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h25,hh1]
   ·rcases h23 with h23|h23
    ·rcases lt_or_ge (u/2) (3) with hh3|hh3
     ·rcases lt_or_ge (u/4) (1) with hh4|hh4
      ·rcases lt_or_ge k (5) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h10,h12,h2,h25,h28,h3,h6,h9,hh5,hh6,hh7]
         ·linarith only[bad,h1,h10,h11,h17,h20,h21,h22,h25,h28,h3,h6,h9,hh0,hh1,hh4,hh7]
        ·linarith only[bad,h0,h1,h10,h12,h20,h21,h28,h3,h5,h9,hh0,hh1,hh5,hh6]
       ·rcases lt_or_ge r (8) with hh6|hh6
        ·linarith only[h10,h11,h17,h22,h25,h28,hh4,hh5,hh6]
        ·rcases lt_or_ge ((r-e)/2) (4) with hh7|hh7
         ·linarith only[h12,h6,hh6,hh7]
         ·rcases lt_or_ge g (10) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h11,h12,h17,h20,h21,h22,h28,h9,hh0,hh1,hh4,hh5,hh7,hh8]
          ·linarith only[bad,h0,h1,h10,h11,h17,h20,h21,h22,h28,h3,h6,h9,hh0,hh1,hh4,hh8]
      ·rcases h24 with h24|h24|h24|h24|h24
       ·rcases lt_or_ge r (6) with hh7|hh7
        ·linarith only[bad,h10,h11,h17,h19,h20,h24,h25,h28,h29,h3,h6,h9,hh0,hh1,hh3,hh7]
        ·rcases lt_or_ge w (11) with hh8|hh8
         ·rcases h31 with h31|h31
          ·linarith only[bad,h0,h1,h10,h17,h20,h23,h24,h26,h28,h31,h6,hh0,hh1,hh4,hh7,hh8]
          ·linarith only[bad,h0,h1,h15,h20,h24,h25,h28,h29,h31,h6,h9,hh1,hh8]
         ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
          ·rcases lt_or_ge e (1) with hh10|hh10
           ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h24,h28,h3,h9,hh0,hh1,hh10,hh3,hh8,hh9]
           ·rcases lt_or_ge ((r-e)/2) (3) with hh11|hh11
            ·linarith only[h12,h6,hh11,hh7]
            ·rcases lt_or_ge (g/8) (2) with hh12|hh12
             ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h19,h20,h24,h28,h9,hh1,hh10,hh11,hh12,hh3,hh8]
             ·linarith only[bad,h10,h11,h12,h13,h14,h17,h19,h2,h20,h24,h28,h3,h6,h9,hh0,hh12,hh3,hh9]
          ·linarith only[bad,h0,h1,h10,h11,h12,h17,h19,h20,h24,h28,h3,h6,h9,hh0,hh1,hh3,hh9]
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·linarith only[h13,h24,hh7]
        ·linarith only[bad,h0,h1,h10,h11,h13,h14,h17,h19,h20,h21,h28,h3,h6,h9,hh0,hh3,hh7]
       ·linarith only[h23,h24,hh4]
       ·linarith only[h19,h24,hh3,hh4]
       ·linarith only[h23,h24]
     ·rcases lt_or_ge r (6) with hh5|hh5
      ·linarith only[bad,h1,h10,h17,h18,h19,h21,h25,h26,h28,h29,h3,h6,hh0,hh1,hh3,hh5]
      ·rcases lt_or_ge w (11) with hh6|hh6
       ·linarith only[bad,h0,h1,h10,h17,h18,h19,h21,h26,h28,h29,h6,hh0,hh1,hh3,hh5,hh6]
       ·rcases h27 with h27|h27
        ·rcases lt_or_ge g (9) with hh8|hh8
         ·rcases lt_or_ge k (7) with hh9|hh9
          ·rcases lt_or_ge i (1) with hh10|hh10
           ·linarith only[h17,h19,h26,h30,h5,hh10,hh3,hh5,hh8,hh9]
           ·linarith only[bad,h1,h15,h17,h18,h19,h21,h26,h27,h28,h30,h9,hh1,hh10,hh3,hh5,hh8]
          ·rcases lt_or_ge u (7) with hh10|hh10
           ·rcases lt_or_ge ((r-e)/2) (3) with hh11|hh11
            ·linarith only[h12,h6,hh11,hh5]
            ·linarith only[bad,h0,h1,h11,h12,h15,h17,h18,h21,h27,h28,h30,hh1,hh10,hh11,hh3,hh8,hh9]
           ·linarith only[bad,h0,h1,h15,h17,h20,h21,h26,h27,h28,h29,h30,hh1,hh10,hh5,hh8]
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[h13,hh8,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·linarith only[h13,h14,hh10,hh9]
           ·rcases lt_or_ge w (21) with hh11|hh11
            ·linarith only[bad,h0,h1,h10,h13,h20,h21,h27,h28,h6,h9,hh0,hh10,hh11,hh9]
            ·rcases lt_or_ge r (11) with hh12|hh12
             ·linarith only[h10,h13,h28,h29,h3,h4,hh12,hh9]
             ·rcases lt_or_ge (u/2) (5) with hh13|hh13
              ·linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h21,h28,h3,h6,h9,hh0,hh10,hh11,hh13]
              ·rcases lt_or_ge k (11) with hh15|hh15
               ·linarith only[bad,h10,h17,h18,h2,h21,h26,h28,h3,h6,h9,hh0,hh10,hh11,hh12,hh13,hh15]
               ·rcases lt_or_ge u (11) with hh16|hh16
                ·linarith only[bad,h0,h1,h10,h11,h17,h18,h21,h27,h28,h6,h9,hh0,hh10,hh13,hh15,hh16]
                ·rcases lt_or_ge ((r-e)/2) (6) with hh17|hh17
                 ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                  ·rcases lt_or_ge k (12) with hh19|hh19
                   ·linarith only[bad,h1,h12,h13,h17,h20,h21,h26,h27,h30,hh0,hh10,hh12,hh16,hh17,hh18,hh19]
                   ·linarith only[bad,h0,h1,h13,h20,h21,h27,h30,h6,hh0,hh10,hh12,hh18,hh19]
                  ·linarith only[h10,h12,h13,h28,h3,h30,h4,h6,hh17,hh18]
                 ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                  ·linarith only[bad,h0,h1,h12,h13,h15,h20,h21,h27,h28,h30,h5,h9,hh10,hh17,hh18]
                  ·rcases lt_or_ge ((r-e)/2) (8) with hh19|hh19
                   ·linarith only[h10,h12,h13,h28,h29,h3,h4,h6,hh18,hh19]
                   ·rcases lt_or_ge (u/2) (8) with hh20|hh20
                    ·rcases lt_or_ge k (16) with hh22|hh22
                     ·linarith only[bad,h10,h12,h13,h2,h20,h21,h28,h3,h6,h9,hh0,hh10,hh18,hh19,hh22]
                     ·rcases lt_or_ge ((r-e)/2) (9) with hh23|hh23
                      ·linarith only[bad,h0,h1,h10,h11,h12,h17,h19,h20,h21,h27,h28,h6,hh0,hh10,hh20,hh22,hh23]
                      ·linarith only[bad,h0,h1,h10,h11,h12,h17,h19,h20,h21,h28,h3,h6,h9,hh0,hh10,hh20,hh23]
                    ·rcases lt_or_ge (u/4) (4) with hh21|hh21
                     ·linarith only[h19,h22,hh20,hh21]
                     ·rcases lt_or_ge (g/8) (4) with hh22|hh22
                      ·linarith only[bad,h0,h1,h12,h13,h17,h18,h21,h23,h26,h27,h29,h30,hh0,hh10,hh19,hh20,hh21,hh22]
                      ·rcases lt_or_ge (g/16) (2) with hh25|hh25
                       ·linarith only[h13,h14,hh22,hh25]
                       ·rcases lt_or_ge k (22) with hh26|hh26
                        ·linarith only[bad,h10,h13,h2,h20,h21,h28,h3,h30,h6,h9,hh0,hh22,hh25,hh26]
                        ·rcases lt_or_ge g (33) with hh27|hh27
                         ·linarith only[bad,h0,h1,h20,h21,h27,h29,h30,h6,hh0,hh25,hh26,hh27]
                         ·rcases lt_or_ge (g/8) (5) with hh28|hh28
                          ·linarith only[h13,hh27,hh28]
                          ·rcases lt_or_ge k (27) with hh29|hh29
                           ·linarith only[bad,h10,h13,h2,h20,h21,h28,h29,h3,h6,h9,hh0,hh25,hh28,hh29]
                           ·rcases lt_or_ge w (54) with hh30|hh30
                            ·linarith only[bad,h0,h1,h10,h13,h20,h21,h27,h28,h6,hh0,hh25,hh28,hh29,hh30]
                            ·rcases lt_or_ge g (41) with hh31|hh31
                             ·linarith only[bad,h0,h1,h15,h20,h21,h27,h28,h30,h6,h9,hh25,hh30,hh31]
                             ·rcases lt_or_ge k (28) with hh32|hh32
                              ·linarith only[bad,h10,h2,h20,h21,h28,h29,h3,h6,h9,hh0,hh25,hh31,hh32]
                              ·rcases lt_or_ge g (42) with hh33|hh33
                               ·linarith only[bad,h0,h1,h20,h21,h27,h29,h30,h6,hh0,hh25,hh32,hh33]
                               ·rcases lt_or_ge (g/8) (6) with hh34|hh34
                                ·linarith only[h13,hh33,hh34]
                                ·rcases lt_or_ge (g/16) (3) with hh36|hh36
                                 ·linarith only[h13,h14,hh34,hh36]
                                 ·linarith only[bad,h0,h1,h10,h14,h20,h21,h28,h29,h30,h6,h9,hh0,hh36]
        ·rcases lt_or_ge ((r-e)/2) (3) with hh8|hh8
         ·linarith only[h12,h6,hh5,hh8]
         ·rcases h31 with h31|h31
          ·rcases lt_or_ge g (9) with hh10|hh10
           ·linarith only[bad,h0,h1,h12,h15,h17,h18,h19,h21,h26,h27,h28,h30,h31,hh1,hh10,hh3,hh8]
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·linarith only[h13,hh10,hh11]
            ·rcases lt_or_ge (g/16) (1) with hh12|hh12
             ·linarith only[h13,h14,hh11,hh12]
             ·rcases lt_or_ge w (21) with hh13|hh13
              ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h31,h6,h9,hh0,hh11,hh12,hh13]
              ·rcases lt_or_ge ((r-e)/2) (5) with hh14|hh14
               ·linarith only[h12,h29,h3,h4,h6,hh13,hh14]
               ·rcases lt_or_ge (u/2) (5) with hh15|hh15
                ·linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h21,h28,h3,h6,h9,hh0,hh12,hh13,hh15]
                ·rcases lt_or_ge k (11) with hh17|hh17
                 ·linarith only[bad,h10,h12,h17,h18,h2,h21,h26,h27,h28,h3,h9,hh0,hh12,hh13,hh14,hh15,hh17]
                 ·rcases lt_or_ge u (11) with hh18|hh18
                  ·linarith only[bad,h0,h1,h10,h11,h17,h18,h21,h28,h31,h6,h9,hh0,hh12,hh15,hh17,hh18]
                  ·rcases lt_or_ge (u/4) (3) with hh19|hh19
                   ·rcases lt_or_ge k (12) with hh20|hh20
                    ·rcases lt_or_ge (g/8) (3) with hh21|hh21
                     ·linarith only[bad,h1,h12,h13,h17,h20,h21,h26,h27,h30,h31,hh0,hh12,hh14,hh18,hh20,hh21]
                     ·linarith only[bad,h10,h11,h13,h17,h2,h20,h21,h22,h28,h3,h6,h9,hh0,hh12,hh19,hh20,hh21]
                    ·linarith only[bad,h0,h1,h10,h11,h17,h20,h21,h22,h28,h31,h6,h9,hh0,hh12,hh19,hh20]
                   ·rcases lt_or_ge g (19) with hh20|hh20
                    ·linarith only[bad,h0,h1,h17,h20,h21,h23,h26,h29,h30,h31,h6,hh0,hh12,hh19,hh20]
                    ·rcases lt_or_ge (g/8) (3) with hh21|hh21
                     ·linarith only[h13,hh20,hh21]
                     ·rcases lt_or_ge ((r-e)/2) (8) with hh22|hh22
                      ·linarith only[h10,h12,h13,h28,h29,h3,h4,h6,hh21,hh22]
                      ·rcases lt_or_ge w (31) with hh23|hh23
                       ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h31,h6,h9,hh0,hh12,hh21,hh23]
                       ·rcases lt_or_ge k (16) with hh24|hh24
                        ·linarith only[bad,h10,h12,h2,h20,h21,h27,h28,h3,h9,hh0,hh12,hh22,hh23,hh24]
                        ·rcases lt_or_ge w (32) with hh25|hh25
                         ·linarith only[bad,h0,h1,h10,h12,h20,h21,h27,h28,h31,hh0,hh12,hh22,hh24,hh25]
                         ·rcases lt_or_ge u (16) with hh26|hh26
                          ·rcases lt_or_ge ((r-e)/2) (9) with hh27|hh27
                           ·linarith only[h11,h12,h17,h6,hh24,hh25,hh26,hh27]
                           ·linarith only[bad,h0,h1,h10,h11,h12,h17,h20,h21,h28,h3,h6,h9,hh0,hh12,hh26,hh27]
                          ·rcases lt_or_ge (u/2) (8) with hh27|hh27
                           ·linarith only[h19,hh26,hh27]
                           ·rcases lt_or_ge (u/4) (4) with hh28|hh28
                            ·linarith only[h22,hh26,hh28]
                            ·rcases lt_or_ge (g/8) (4) with hh29|hh29
                             ·linarith only[bad,h0,h1,h12,h13,h15,h17,h18,h21,h23,h26,h27,h28,h30,h31,hh12,hh22,hh27,hh28,hh29]
                             ·rcases lt_or_ge u (22) with hh31|hh31
                              ·rcases lt_or_ge (g/16) (2) with hh32|hh32
                               ·linarith only[h13,h14,hh29,hh32]
                               ·linarith only[bad,h0,h1,h10,h11,h13,h17,h20,h21,h28,h3,h6,h9,hh0,hh29,hh31,hh32]
                              ·rcases lt_or_ge (u/2) (11) with hh32|hh32
                               ·linarith only[h19,hh31,hh32]
                               ·rcases lt_or_ge (g/16) (2) with hh34|hh34
                                ·linarith only[bad,h0,h1,h14,h17,h18,h21,h26,h29,h30,h31,h6,hh0,hh31,hh32,hh34]
                                ·rcases lt_or_ge w (46) with hh35|hh35
                                 ·linarith only[bad,h0,h1,h10,h17,h18,h21,h26,h28,h29,h30,h6,h9,hh0,hh32,hh34,hh35]
                                 ·rcases lt_or_ge g (35) with hh36|hh36
                                  ·linarith only[bad,h0,h1,h15,h20,h21,h28,h30,h31,h6,h9,hh34,hh35,hh36]
                                  ·rcases lt_or_ge (g/8) (5) with hh37|hh37
                                   ·linarith only[h13,hh36,hh37]
                                   ·rcases lt_or_ge k (27) with hh38|hh38
                                    ·linarith only[bad,h10,h13,h2,h20,h21,h28,h29,h3,h6,h9,hh0,hh34,hh37,hh38]
                                    ·rcases lt_or_ge w (54) with hh39|hh39
                                     ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h31,h6,hh0,hh34,hh37,hh38,hh39]
                                     ·rcases lt_or_ge g (41) with hh40|hh40
                                      ·linarith only[bad,h0,h1,h15,h20,h21,h28,h30,h31,h6,h9,hh34,hh39,hh40]
                                      ·rcases lt_or_ge (g/8) (6) with hh41|hh41
                                       ·linarith only[h13,hh40,hh41]
                                       ·rcases lt_or_ge (g/16) (3) with hh42|hh42
                                        ·linarith only[h13,h14,hh41,hh42]
                                        ·linarith only[bad,h0,h1,h10,h14,h20,h21,h28,h29,h30,h6,h9,hh0,hh42]
          ·rcases lt_or_ge g (9) with hh10|hh10
           ·linarith only[h12,h27,h28,h31,hh10,hh6,hh8]
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·linarith only[h13,hh10,hh11]
            ·rcases lt_or_ge (g/16) (1) with hh14|hh14
             ·linarith only[h13,h14,hh11,hh14]
             ·rcases lt_or_ge i (1) with hh16|hh16
              ·rcases lt_or_ge r (12) with hh17|hh17
               ·linarith only[h13,h27,h28,h30,h31,hh11,hh16,hh17]
               ·rcases lt_or_ge ((r-e)/2) (6) with hh18|hh18
                ·linarith only[h12,h6,hh17,hh18]
                ·rcases lt_or_ge g (18) with hh20|hh20
                 ·linarith only[bad,h0,h1,h12,h15,h20,h21,h27,h28,h29,h31,h9,hh14,hh18,hh20]
                 ·rcases lt_or_ge (g/8) (3) with hh21|hh21
                  ·linarith only[h13,hh20,hh21]
                  ·rcases lt_or_ge w (32) with hh22|hh22
                   ·linarith only[bad,h0,h1,h13,h15,h20,h21,h28,h31,h4,h6,h9,hh14,hh21,hh22]
                   ·rcases lt_or_ge u (16) with hh24|hh24
                    ·linarith only[bad,h0,h1,h11,h15,h17,h20,h21,h28,h3,h31,h6,h9,hh14,hh22,hh24]
                    ·rcases lt_or_ge (u/2) (8) with hh25|hh25
                     ·linarith only[h19,hh24,hh25]
                     ·rcases lt_or_ge (u/4) (4) with hh26|hh26
                      ·linarith only[h22,hh24,hh26]
                      ·rcases lt_or_ge k (18) with hh27|hh27
                       ·linarith only[h17,h2,h23,h26,h27,h28,h3,h30,h31,h9,hh16,hh26,hh27]
                       ·rcases lt_or_ge w (34) with hh28|hh28
                        ·linarith only[bad,h0,h1,h15,h17,h18,h21,h23,h26,h28,h29,h31,h6,hh14,hh25,hh26,hh27,hh28]
                        ·rcases lt_or_ge r (18) with hh29|hh29
                         ·linarith only[h27,h28,h30,h31,hh16,hh28,hh29]
                         ·rcases lt_or_ge ((r-e)/2) (9) with hh30|hh30
                          ·linarith only[h12,h6,hh29,hh30]
                          ·rcases lt_or_ge (g/8) (4) with hh31|hh31
                           ·linarith only[h12,h13,h27,h28,h31,hh28,hh30,hh31]
                           ·rcases lt_or_ge (g/16) (2) with hh33|hh33
                            ·linarith only[h13,h14,hh31,hh33]
                            ·rcases lt_or_ge k (29) with hh34|hh34
                             ·linarith only[bad,h0,h1,h15,h20,h21,h28,h29,h30,h31,h6,h9,hh33,hh34]
                             ·rcases lt_or_ge g (43) with hh35|hh35
                              ·linarith only[bad,h0,h1,h15,h20,h21,h28,h29,h31,h6,h9,hh33,hh34,hh35]
                              ·rcases lt_or_ge (g/8) (6) with hh36|hh36
                               ·linarith only[h13,hh35,hh36]
                               ·rcases lt_or_ge r (33) with hh37|hh37
                                ·linarith only[h13,h27,h28,h30,h31,hh16,hh36,hh37]
                                ·rcases lt_or_ge (g/8) (7) with hh39|hh39
                                 ·linarith only[bad,h0,h1,h13,h14,h15,h20,h21,h28,h29,h31,h6,h9,hh37,hh39]
                                 ·linarith only[bad,h0,h1,h13,h14,h15,h20,h21,h28,h29,h30,h31,h6,h9,hh39]
              ·rcases lt_or_ge g (21) with hh17|hh17
               ·linarith only[bad,h1,h20,h21,h28,h29,h30,h31,h6,h9,hh0,hh14,hh16,hh17]
               ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                ·linarith only[h13,hh17,hh18]
                ·rcases lt_or_ge ((r-e)/2) (8) with hh19|hh19
                 ·linarith only[h12,h13,h28,h3,h30,h31,h4,h6,hh18,hh19]
                 ·rcases lt_or_ge w (35) with hh20|hh20
                  ·linarith only[bad,h1,h12,h15,h20,h21,h27,h28,h31,h4,h9,hh14,hh16,hh19,hh20]
                  ·rcases lt_or_ge g (26) with hh21|hh21
                   ·linarith only[h27,h28,h3,h30,h31,h4,hh20,hh21]
                   ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                    ·linarith only[h13,hh21,hh23]
                    ·rcases lt_or_ge r (22) with hh24|hh24
                     ·linarith only[h13,h27,h28,h3,h30,h31,h4,hh23,hh24]
                     ·rcases lt_or_ge (g/8) (5) with hh25|hh25
                      ·linarith only[bad,h1,h13,h14,h15,h20,h21,h28,h31,h4,h6,h9,hh16,hh24,hh25]
                      ·linarith only[bad,h1,h13,h14,h20,h21,h28,h29,h30,h31,h6,h9,hh0,hh16,hh25]
    ·rcases lt_or_ge (u/4) (2) with hh3|hh3
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases lt_or_ge (u/2) (3) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
        ·rcases h27 with h27|h27
         ·rcases lt_or_ge w (11) with hh8|hh8
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h23,h25,h28,h3,h6,h9,hh0,hh1,hh6,hh9]
           ·rcases lt_or_ge r (7) with hh10|hh10
            ·rcases lt_or_ge ((r-e)/2) (3) with hh11|hh11
             ·linarith only[h10,h12,h25,h28,h6,hh11,hh8]
             ·rcases lt_or_ge u (5) with hh12|hh12
              ·linarith only[bad,h10,h11,h12,h17,h18,h2,h23,h25,h28,h3,h9,hh0,hh1,hh10,hh11,hh12,hh9]
              ·linarith only[bad,h0,h1,h10,h12,h17,h20,h23,h26,h27,h28,h5,hh0,hh1,hh11,hh12,hh8]
            ·linarith only[bad,h0,h1,h13,h17,h18,h23,h26,h27,h6,h9,hh0,hh1,hh10,hh4,hh8,hh9]
          ·rcases h24 with h24|h24|h24|h24|h24
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·rcases lt_or_ge r (7) with hh11|hh11
             ·linarith only[h11,h17,h19,h2,h3,h9,hh10,hh11,hh5,hh8]
             ·linarith only[bad,h0,h1,h11,h13,h15,h17,h19,h20,h24,h27,h28,h6,h9,hh1,hh11,hh4,hh5]
            ·linarith only[bad,h1,h11,h13,h17,h19,h20,h24,h3,h6,h9,hh0,hh1,hh10,hh4,hh5,hh8]
           ·linarith only[h13,h24,hh4]
           ·linarith only[bad,h10,h11,h12,h14,h17,h2,h20,h23,h24,h28,h3,h6,h9,hh0,hh6,hh8]
           ·rcases lt_or_ge (u/4) (1) with hh10|hh10
            ·linarith only[bad,h11,h12,h13,h17,h2,h20,h22,h23,h3,h6,h9,hh0,hh1,hh10,hh4,hh6,hh8]
            ·linarith only[h19,h24,hh10,hh5]
           ·linarith only[bad,h11,h12,h13,h15,h17,h2,h20,h23,h24,h28,h3,h6,h9,hh1,hh3,hh4,hh6,hh8]
         ·rcases lt_or_ge ((r-e)/2) (3) with hh9|hh9
          ·rcases h24 with h24|h24|h24|h24|h24
           ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h24,h25,h28,h3,h6,h9,hh0,hh1,hh5,hh9]
           ·linarith only[h13,h24,hh4]
           ·linarith only[bad,h10,h11,h12,h17,h2,h20,h23,h24,h25,h28,h3,h6,h9,hh0,hh1,hh9]
           ·rcases lt_or_ge (u/4) (1) with hh11|hh11
            ·linarith only[bad,h10,h11,h12,h17,h2,h20,h22,h23,h25,h28,h3,h6,h9,hh0,hh1,hh11,hh9]
            ·linarith only[h19,h24,hh11,hh5]
           ·linarith only[h10,h11,h12,h17,h2,h24,h25,h28,h3,h4,h6,h9,hh3,hh9]
          ·rcases h24 with h24|h24|h24|h24|h24
           ·linarith only[bad,h0,h1,h11,h12,h13,h17,h19,h20,h24,h27,h29,h9,hh0,hh1,hh4,hh5,hh9]
           ·linarith only[h13,h24,hh4]
           ·linarith only[bad,h10,h11,h12,h17,h2,h20,h23,h24,h25,h28,h3,h6,h9,hh0,hh1,hh6]
           ·rcases lt_or_ge (u/4) (1) with hh11|hh11
            ·linarith only[bad,h10,h11,h12,h17,h2,h20,h22,h23,h25,h28,h3,h6,h9,hh0,hh1,hh11,hh6]
            ·linarith only[h19,h24,hh11,hh5]
           ·rcases lt_or_ge (u/2) (2) with hh11|hh11
            ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h23,h25,h28,h3,h6,h9,hh0,hh1,hh11,hh6]
            ·linarith only[bad,h0,h1,h10,h11,h12,h13,h17,h18,h23,h24,h27,h28,h9,hh0,hh1,hh11,hh3,hh4,hh9]
        ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h19,h20,h23,h28,h4,h5,h9,hh1,hh4,hh5,hh6]
       ·rcases lt_or_ge r (6) with hh6|hh6
        ·linarith only[bad,h1,h10,h17,h18,h19,h23,h25,h26,h28,h29,h3,h6,hh0,hh1,hh5,hh6]
        ·rcases h31 with h31|h31
         ·linarith only[bad,h0,h1,h13,h15,h17,h18,h19,h23,h26,h28,h30,h31,h5,hh1,hh4,hh5,hh6]
         ·linarith only[bad,h0,h1,h13,h15,h17,h18,h19,h23,h26,h28,h29,h31,h6,hh1,hh4,hh5,hh6]
      ·linarith only[bad,h0,h1,h10,h11,h13,h14,h17,h20,h22,h23,h28,h3,h6,h9,hh0,hh3,hh4]
     ·rcases lt_or_ge (u/2) (4) with hh4|hh4
      ·linarith only[h19,h22,hh3,hh4]
      ·rcases lt_or_ge r (8) with hh5|hh5
       ·linarith only[bad,h0,h1,h10,h17,h18,h19,h23,h26,h28,h29,h3,h30,hh0,hh1,hh4,hh5]
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·linarith only[bad,h0,h1,h13,h15,h17,h18,h19,h23,h26,h28,h29,h30,h6,hh1,hh4,hh5,hh6]
        ·rcases lt_or_ge r (11) with hh7|hh7
         ·linarith only[h10,h13,h28,h29,h3,h4,hh6,hh7]
         ·rcases lt_or_ge (g/16) (1) with hh8|hh8
          ·linarith only[h13,h14,hh6,hh8]
          ·rcases lt_or_ge k (11) with hh9|hh9
           ·linarith only[bad,h10,h13,h2,h20,h23,h28,h3,h6,h9,hh0,hh6,hh7,hh8,hh9]
           ·rcases lt_or_ge g (17) with hh10|hh10
            ·rcases lt_or_ge v (1) with hh12|hh12
             ·rcases lt_or_ge w (22) with hh13|hh13
              ·linarith only[bad,h0,h1,h10,h20,h23,h28,h6,hh0,hh12,hh13,hh7,hh8,hh9]
              ·linarith only[bad,h0,h1,h15,h20,h23,h28,h30,h6,h9,hh10,hh12,hh13,hh8]
             ·linarith only[bad,h0,h1,h10,h20,h23,h28,h29,h6,h9,hh0,hh10,hh12,hh8]
            ·rcases lt_or_ge (g/8) (3) with hh13|hh13
             ·linarith only[h13,hh10,hh13]
             ·rcases lt_or_ge (u/2) (8) with hh14|hh14
              ·rcases lt_or_ge k (16) with hh15|hh15
               ·linarith only[bad,h10,h11,h13,h17,h19,h2,h20,h23,h28,h3,h6,h9,hh0,hh13,hh14,hh15,hh8]
               ·linarith only[bad,h0,h1,h10,h11,h13,h17,h19,h20,h23,h28,h6,h9,hh0,hh13,hh14,hh15,hh8]
              ·rcases lt_or_ge ((r-e)/2) (8) with hh15|hh15
               ·linarith only[bad,h1,h10,h12,h17,h18,h19,h23,h26,h28,h29,h3,h30,h6,hh0,hh14,hh15,hh8]
               ·rcases lt_or_ge g (25) with hh16|hh16
                ·linarith only[bad,h0,h1,h12,h17,h18,h23,h26,h29,h3,h30,h9,hh0,hh14,hh15,hh16,hh8]
                ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                 ·linarith only[h13,hh16,hh18]
                 ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                  ·linarith only[h13,h14,hh18,hh19]
                  ·linarith only[bad,h0,h1,h10,h14,h20,h23,h28,h29,h30,h6,h9,hh0,hh19]
end ProximityPrize.SubmissionBinaryLower.T60
