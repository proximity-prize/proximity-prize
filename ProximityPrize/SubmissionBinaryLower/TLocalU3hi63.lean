import ProximityPrize.SubmissionBinaryLower.TThird60
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 14000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fru3hi63 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y) :
  0 ≤ 21*k+16*r-21*e-14*w-6*g+65*i-17*b-44*v+3*(2*D)+2*(a-a%2)+1*(g-g%16)+8*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hu0:=h0z g0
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
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by omega
  have h16 : 0 ≤ D+(u-z/2)-2*((u-z/2)/2) := by omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ 2+y := by omega
  have h20 : 0 ≤ (u-z/2)-4*((u-z/2)/4) ∧ 0 ≤ 3-(u-z/2)+4*((u-z/2)/4) := by omega
  have h21 : 0 ≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0 ≤ y+0 := by omega
  have h23 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h24 : 0 ≤ r+i-w := by omega
  have h25 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h26 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h28 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((21)*k+(16)*r+(-21)*e+(-14)*w+(-6)*g+(65)*i+(-17)*b+(-44)*v+(3)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(8)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·linarith only[h13,h23,hh2]
    ·rcases lt_or_ge k (0) with hh3|hh3
     ·linarith only[bad,h1,h11,h18,h19,h23,h3,h6,h8,h9,hh0,hh1,hh2,hh3]
     ·rcases h21 with h21|h21
      ·rcases h28 with h28|h28
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh7|hh7
        ·rcases h25 with h25|h25
         ·linarith only[bad,h0,h1,h15,h17,h19,h23,h25,h28,h6,h8,h9,hh0,hh2,hh7]
         ·linarith only[bad,h0,h1,h15,h17,h19,h23,h25,h28,h6,h8,h9,hh0,hh2,hh7]
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh8|hh8
         ·linarith only[h17,h20,hh7,hh8]
         ·rcases h26 with h26|h26
          ·linarith only[bad,h0,h1,h11,h15,h19,h21,h23,h24,h26,h28,h6,hh0,hh1,hh2,hh8]
          ·linarith only[bad,h0,h1,h15,h19,h21,h23,h26,h28,h4,h6,hh0,hh2,hh8]
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·rcases h25 with h25|h25
         ·rcases lt_or_ge k (1) with hh9|hh9
          ·rcases lt_or_ge ((u-z/2)/4) (0) with hh10|hh10
           ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
            ·linarith only[h11,h15,h20,h25,h6,hh10,hh11,hh3]
            ·linarith only[bad,h0,h1,h11,h18,h19,h23,h3,h6,h9,hh0,hh11,hh2,hh9]
           ·linarith only[h15,h21,h24,hh10,hh7,hh9]
          ·rcases lt_or_ge ((u-z/2)/4) (0) with hh10|hh10
           ·linarith only[bad,h0,h1,h15,h19,h20,h23,h25,h28,h6,h9,hh0,hh10,hh2,hh9]
           ·rcases h26 with h26|h26
            ·linarith only[bad,h0,h1,h11,h15,h19,h21,h23,h24,h26,h28,h6,hh0,hh1,hh10,hh2]
            ·linarith only[bad,h0,h1,h15,h19,h21,h23,h26,h28,h4,h6,hh0,hh10,hh2]
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh9|hh9
          ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
           ·linarith only[h11,h15,h17,h25,h6,hh10,hh9]
           ·linarith only[bad,h0,h1,h11,h18,h19,h23,h28,h3,h6,h9,hh0,hh10,hh2]
          ·rcases lt_or_ge ((u-z/2)/4) (0) with hh10|hh10
           ·linarith only[h17,h20,hh10,hh9]
           ·rcases h26 with h26|h26
            ·linarith only[bad,h0,h1,h11,h15,h19,h21,h23,h24,h26,h28,h6,hh0,hh1,hh10,hh2]
            ·linarith only[bad,h0,h1,h15,h19,h21,h23,h26,h28,h4,h6,hh0,hh10,hh2]
        ·linarith only[bad,h1,h11,h19,h23,h28,h6,h9,hh0,hh1,hh2,hh3,hh7]
      ·rcases h25 with h25|h25
       ·rcases lt_or_ge (u-z/2) (0) with hh7|hh7
        ·linarith only[bad,h0,h1,h15,h18,h21,h23,h25,h6,h8,h9,hh0,hh2,hh7]
        ·rcases lt_or_ge ((u-z/2)/2) (0) with hh8|hh8
         ·linarith only[h17,hh7,hh8]
         ·rcases lt_or_ge k (1) with hh10|hh10
          ·linarith only[bad,h0,h11,h15,h16,h2,h21,h23,h3,h9,hh0,hh1,hh10,hh2,hh7,hh8]
          ·rcases h26 with h26|h26
           ·rcases lt_or_ge (u-z/2) (1) with hh12|hh12
            ·linarith only[bad,h0,h1,h11,h15,h16,h21,h23,h26,h6,hh0,hh1,hh10,hh12,hh2,hh8]
            ·linarith only[bad,h0,h1,h11,h15,h18,h21,h23,h24,h26,h6,hh0,hh1,hh12,hh2]
           ·linarith only[bad,h0,h1,h15,h16,h21,h23,h26,h4,h6,h9,hh0,hh2,hh8]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·rcases h26 with h26|h26
         ·rcases lt_or_ge (u-z/2) (0) with hh9|hh9
          ·linarith only[h11,h15,h25,h6,hh7,hh9]
          ·rcases lt_or_ge ((u-z/2)/2) (0) with hh10|hh10
           ·linarith only[h17,hh10,hh9]
           ·rcases lt_or_ge e (1) with hh12|hh12
            ·linarith only[bad,h0,h1,h15,h16,h21,h23,h24,h26,h7,h9,hh0,hh10,hh12,hh2]
            ·rcases lt_or_ge k (1) with hh13|hh13
             ·linarith only[bad,h11,h15,h16,h2,h21,h23,h3,h9,hh0,hh1,hh10,hh12,hh13,hh2,hh9]
             ·rcases lt_or_ge (u-z/2) (1) with hh14|hh14
              ·linarith only[bad,h0,h1,h11,h15,h16,h21,h23,h26,h6,hh0,hh1,hh10,hh13,hh14,hh2]
              ·linarith only[bad,h0,h1,h11,h15,h18,h21,h23,h24,h26,h6,hh0,hh1,hh14,hh2]
         ·linarith only[h11,h26,h6,hh7]
        ·linarith only[bad,h0,h1,h11,h18,h21,h23,h24,h4,h6,h9,hh0,hh2,hh7]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ 2+y := by omega
  have h25 : 0 ≤ g-8 := by omega
  have h26 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h28 : 0 ≤ r-g := by omega
  have h31 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h32 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((21)*k+(16)*r+(-21)*e+(-14)*w+(-6)*g+(65)*i+(-17)*b+(-44)*v+(3)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(8)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases h31 with h31|h31
   ·linarith only[bad,h0,h1,h14,h20,h21,h25,h28,h31,h4,h6,h9,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·linarith only[h14,h25,hh2]
    ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
     ·linarith only[h12,h25,h28,h6,hh4]
     ·rcases lt_or_ge (a/2) (4) with hh5|hh5
      ·linarith only[bad,h0,h1,h12,h15,h20,h21,h28,h31,h4,h6,h9,hh2,hh4,hh5]
      ·rcases lt_or_ge (u/2) (5) with hh6|hh6
       ·linarith only[bad,h0,h1,h11,h12,h17,h19,h20,h21,h28,h32,h6,h9,hh2,hh4,hh5,hh6]
       ·linarith only[bad,h0,h1,h15,h17,h18,h20,h21,h26,h28,h31,h32,h4,h6,h9,hh2,hh6]
 ·have hn:=hnu un np
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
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
  have h25 : 0 ≤ y+2-n := by omega
  have h26 : 0 ≤ 3-n ∨ 0 ≤ y-3 := by omega
  have h27 : 0 ≤ g-8 := by omega
  have h30 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h34 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h35 : 0 ≤ r+i-g+2*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((21)*k+(16)*r+(-21)*e+(-14)*w+(-6)*g+(65)*i+(-17)*b+(-44)*v+(3)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(8)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh2|hh2
   ·linarith only[h14,h27,hh2]
   ·rcases h34 with h34|h34
    ·linarith only[bad,h0,h1,h10,h25,h27,h30,h34,h35,h6,h7,h8,h9,hh0,hh2]
    ·rcases h26 with h26|h26
     ·linarith only[bad,h0,h1,h25,h26,h27,h3,h30,h34,h35,h6,h9,hh0,hh2]
     ·rcases lt_or_ge D (4) with hh5|hh5
      ·linarith only[bad,h0,h1,h26,h27,h3,h30,h35,h6,h9,hh0,hh2,hh5]
      ·rcases lt_or_ge ((r-e)/2) (0) with hh7|hh7
       ·linarith only[h12,h6,h7,hh7]
       ·rcases lt_or_ge k (1) with hh8|hh8
        ·rcases lt_or_ge g (9) with hh9|hh9
         ·linarith only[bad,h0,h12,h2,h26,h3,h30,h9,hh0,hh2,hh5,hh7,hh8,hh9]
         ·rcases lt_or_ge (g/8) (2) with hh10|hh10
          ·linarith only[h13,hh10,hh9]
          ·rcases lt_or_ge D (8) with hh11|hh11
           ·linarith only[bad,h1,h13,h14,h25,h3,h30,h34,h35,h6,h9,hh0,hh10,hh11,hh8]
           ·linarith only[bad,h12,h14,h2,h25,h3,h30,h34,h35,h6,h9,hh0,hh11,hh7,hh8]
        ·rcases h33 with h33|h33
         ·linarith only[bad,h0,h1,h25,h26,h30,h33,h34,h35,h6,h9,hh0,hh2,hh8]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
          ·linarith only[h12,h33,h6,hh10]
          ·linarith only[bad,h0,h1,h12,h25,h26,h3,h30,h34,h35,h6,h9,hh0,hh10,hh2]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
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
  by_contra! bad64
  have bad : 0 ≤ -1-((21)*k+(16)*r+(-21)*e+(-14)*w+(-6)*g+(65)*i+(-17)*b+(-44)*v+(3)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(8)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h25,hh1]
   ·rcases h23 with h23|h23
    ·rcases lt_or_ge k (7) with hh3|hh3
     ·rcases lt_or_ge (u/2) (3) with hh4|hh4
      ·rcases lt_or_ge (u/4) (1) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
        ·linarith only[bad,h10,h11,h12,h17,h2,h20,h21,h22,h25,h28,h3,h6,h9,hh0,hh1,hh5,hh6]
        ·linarith only[bad,h0,h1,h10,h11,h12,h17,h20,h21,h22,h28,h3,h6,h9,hh0,hh1,hh5,hh6]
       ·rcases h24 with h24|h24|h24|h24|h24
        ·rcases lt_or_ge r (6) with hh7|hh7
         ·linarith only[bad,h10,h11,h17,h19,h20,h24,h25,h28,h29,h3,h6,h9,hh0,hh1,hh4,hh7]
         ·rcases lt_or_ge ((r-e)/2) (3) with hh8|hh8
          ·linarith only[h12,h6,hh7,hh8]
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h19,h20,h24,h28,h6,h9,hh1,hh4,hh8,hh9]
           ·linarith only[bad,h10,h11,h13,h14,h17,h19,h2,h20,h24,h28,h3,h6,h9,hh0,hh3,hh4,hh9]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[h13,h24,hh7]
         ·linarith only[bad,h10,h11,h13,h14,h17,h19,h2,h20,h21,h28,h3,h6,h9,hh0,hh3,hh4,hh7]
        ·linarith only[h23,h24,hh5]
        ·linarith only[h19,h24,hh4,hh5]
        ·linarith only[h23,h24]
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·linarith only[bad,h1,h13,h15,h17,h18,h19,h21,h26,h28,h29,h30,h6,hh0,hh1,hh3,hh4,hh6]
       ·linarith only[bad,h10,h13,h14,h2,h20,h21,h28,h3,h4,h6,h9,hh0,hh3,hh6]
     ·rcases lt_or_ge (u/4) (1) with hh4|hh4
      ·linarith only[bad,h0,h1,h10,h11,h17,h20,h21,h22,h28,h4,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge u (7) with hh5|hh5
       ·rcases lt_or_ge r (6) with hh6|hh6
        ·linarith only[h10,h11,h17,h25,h28,hh3,hh5,hh6]
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·linarith only[h12,h6,hh6,hh7]
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·rcases h27 with h27|h27
           ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h20,h21,h27,h28,h6,hh1,hh3,hh5,hh7,hh8]
           ·rcases h31 with h31|h31
            ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h20,h21,h28,h31,h6,hh1,hh3,hh5,hh7,hh8]
            ·rcases h24 with h24|h24|h24|h24|h24
             ·linarith only[bad,h0,h1,h12,h13,h15,h20,h24,h28,h29,h31,h6,h9,hh1,hh7,hh8]
             ·linarith only[h13,h24,hh8]
             ·linarith only[h23,h24,hh4]
             ·linarith only[bad,h0,h1,h12,h13,h15,h17,h20,h21,h24,h26,h27,h28,h29,h31,hh1,hh4,hh7,hh8]
             ·linarith only[h23,h24]
          ·linarith only[bad,h0,h1,h10,h11,h13,h14,h17,h20,h21,h28,h3,h6,h9,hh0,hh5,hh8]
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·linarith only[bad,h0,h1,h13,h15,h17,h20,h21,h26,h28,h29,h30,h6,h9,hh1,hh5,hh6]
        ·rcases lt_or_ge r (11) with hh7|hh7
         ·linarith only[h10,h13,h28,h29,h3,h4,hh6,hh7]
         ·rcases lt_or_ge w (20) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h13,h14,h20,h21,h28,h4,h6,h9,hh0,hh6,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h13,h14,hh6,hh9]
           ·rcases lt_or_ge ((r-e)/2) (6) with hh10|hh10
            ·rcases lt_or_ge v (1) with hh11|hh11
             ·rcases lt_or_ge k (10) with hh12|hh12
              ·linarith only[bad,h10,h13,h2,h20,h21,h28,h3,h6,h9,hh0,hh12,hh6,hh7,hh9]
              ·rcases lt_or_ge (u/2) (5) with hh13|hh13
               ·linarith only[h11,h12,h17,h19,h6,hh10,hh12,hh13,hh8]
               ·rcases lt_or_ge (u/4) (3) with hh14|hh14
                ·rcases lt_or_ge k (11) with hh15|hh15
                 ·rcases lt_or_ge i (1) with hh16|hh16
                  ·linarith only[h17,h19,h2,h26,h3,h9,hh13,hh15,hh16,hh7]
                  ·linarith only[bad,h10,h20,h21,h28,h3,h6,h9,hh0,hh15,hh16,hh7,hh9]
                 ·rcases lt_or_ge k (12) with hh16|hh16
                  ·rcases lt_or_ge u (11) with hh17|hh17
                   ·linarith only[bad,h0,h1,h10,h11,h12,h17,h18,h21,h28,h6,hh0,hh10,hh11,hh13,hh15,hh17,hh9]
                   ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                    ·rcases lt_or_ge i (1) with hh19|hh19
                     ·linarith only[h12,h13,h17,h26,h30,hh10,hh16,hh17,hh18,hh19,hh7]
                     ·linarith only[bad,h1,h11,h13,h17,h20,h21,h22,h29,h6,hh0,hh11,hh14,hh15,hh18,hh19,hh9]
                    ·linarith only[h10,h12,h13,h28,h3,h30,h4,h6,hh10,hh18]
                  ·linarith only[bad,h0,h1,h10,h11,h12,h17,h20,h21,h22,h28,h6,hh0,hh10,hh11,hh14,hh16,hh9]
                ·linarith only[bad,h1,h10,h12,h17,h20,h21,h23,h26,h28,h29,h3,h30,h6,hh0,hh10,hh14,hh9]
             ·linarith only[h12,h29,h4,h6,hh10,hh11,hh8]
            ·rcases lt_or_ge (g/8) (3) with hh11|hh11
             ·linarith only[bad,h0,h1,h12,h13,h15,h20,h21,h28,h29,h30,h6,h9,hh10,hh11,hh9]
             ·rcases lt_or_ge w (31) with hh12|hh12
              ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h4,h6,h9,hh0,hh11,hh12,hh9]
              ·rcases lt_or_ge u (15) with hh13|hh13
               ·linarith only[bad,h0,h10,h11,h17,h20,h21,h28,h3,h6,h9,hh0,hh12,hh13,hh9]
               ·rcases lt_or_ge (u/2) (8) with hh14|hh14
                ·rcases lt_or_ge ((r-e)/2) (8) with hh15|hh15
                 ·linarith only[h10,h11,h12,h13,h17,h19,h2,h28,h3,h4,h6,h9,hh11,hh14,hh15]
                 ·rcases lt_or_ge k (16) with hh16|hh16
                  ·linarith only[bad,h10,h12,h17,h2,h20,h21,h26,h28,h3,h6,h9,hh0,hh13,hh15,hh16,hh9]
                  ·rcases lt_or_ge v (1) with hh17|hh17
                   ·rcases lt_or_ge ((r-e)/2) (9) with hh18|hh18
                    ·linarith only[bad,h0,h1,h10,h11,h12,h17,h19,h20,h21,h28,h6,hh0,hh14,hh16,hh17,hh18,hh9]
                    ·linarith only[bad,h0,h1,h10,h11,h12,h17,h19,h20,h21,h28,h3,h6,h9,hh0,hh14,hh18,hh9]
                   ·linarith only[bad,h0,h10,h11,h17,h19,h20,h21,h28,h6,h9,hh0,hh12,hh14,hh17,hh9]
                ·rcases lt_or_ge (u/4) (4) with hh15|hh15
                 ·linarith only[h19,h22,hh14,hh15]
                 ·rcases lt_or_ge g (25) with hh16|hh16
                  ·linarith only[bad,h0,h1,h15,h17,h18,h21,h23,h26,h28,h29,h30,h6,h9,hh14,hh15,hh16,hh9]
                  ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                   ·linarith only[h13,hh16,hh17]
                   ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                    ·linarith only[h13,h14,hh17,hh19]
                    ·rcases lt_or_ge r (22) with hh22|hh22
                     ·linarith only[bad,h1,h10,h13,h20,h21,h28,h29,h3,h6,h9,hh0,hh17,hh19,hh22]
                     ·rcases lt_or_ge ((r-e)/2) (11) with hh23|hh23
                      ·linarith only[h12,h6,hh22,hh23]
                      ·rcases lt_or_ge (g/8) (5) with hh26|hh26
                       ·linarith only[bad,h0,h1,h12,h13,h15,h20,h21,h28,h29,h30,h6,h9,hh19,hh23,hh26]
                       ·rcases lt_or_ge k (27) with hh27|hh27
                        ·linarith only[bad,h10,h13,h2,h20,h21,h28,h29,h3,h6,h9,hh0,hh19,hh26,hh27]
                        ·rcases lt_or_ge u (27) with hh29|hh29
                         ·linarith only[bad,h0,h1,h10,h11,h13,h17,h20,h21,h28,h6,h9,hh0,hh19,hh26,hh27,hh29]
                         ·rcases lt_or_ge g (41) with hh30|hh30
                          ·linarith only[bad,h0,h1,h15,h17,h20,h21,h26,h28,h29,h30,h6,h9,hh19,hh29,hh30]
                          ·rcases lt_or_ge (g/8) (6) with hh31|hh31
                           ·linarith only[h13,hh30,hh31]
                           ·rcases lt_or_ge (g/16) (3) with hh33|hh33
                            ·linarith only[h13,h14,hh31,hh33]
                            ·linarith only[bad,h0,h1,h10,h20,h21,h28,h29,h30,h6,h9,hh0,hh33]
    ·rcases lt_or_ge (u/4) (2) with hh3|hh3
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases lt_or_ge (u/4) (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h10,h11,h17,h20,h22,h23,h25,h28,h3,h6,h9,hh0,hh1,hh5]
       ·rcases lt_or_ge (u/2) (2) with hh6|hh6
        ·linarith only[h19,h22,hh5,hh6]
        ·rcases lt_or_ge u (5) with hh7|hh7
         ·rcases lt_or_ge r (7) with hh8|hh8
          ·linarith only[bad,h10,h11,h17,h18,h2,h23,h25,h28,h3,h6,h9,hh0,hh1,hh6,hh7,hh8]
          ·linarith only[bad,h0,h1,h11,h13,h17,h18,h23,h3,h6,h9,hh0,hh1,hh4,hh6,hh7,hh8]
         ·rcases h24 with h24|h24|h24|h24|h24
          ·rcases lt_or_ge (u/2) (3) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (3) with hh10|hh10
            ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h24,h25,h28,h3,h6,h9,hh0,hh1,hh10,hh9]
            ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h19,h20,h24,h28,h6,h9,hh1,hh10,hh4,hh9]
           ·linarith only[bad,h0,h1,h13,h15,h17,h18,h19,h24,h26,h28,h29,h30,h6,h9,hh1,hh4,hh9]
          ·linarith only[h13,h24,hh4]
          ·linarith only[h24,hh7]
          ·rcases lt_or_ge (u/2) (3) with hh9|hh9
           ·linarith only[h19,h24,hh5,hh9]
           ·rcases lt_or_ge w (11) with hh10|hh10
            ·linarith only[bad,h0,h1,h10,h17,h18,h19,h23,h25,h26,h28,h29,h6,hh0,hh1,hh10,hh9]
            ·rcases h27 with h27|h27
             ·linarith only[bad,h0,h1,h13,h17,h18,h19,h23,h26,h27,h30,h6,hh0,hh1,hh10,hh4,hh9]
             ·rcases h31 with h31|h31
              ·linarith only[bad,h0,h1,h13,h17,h18,h19,h23,h26,h30,h31,h6,hh0,hh1,hh10,hh4,hh9]
              ·rcases lt_or_ge ((r-e)/2) (3) with hh13|hh13
               ·linarith only[bad,h1,h12,h17,h18,h19,h23,h26,h28,h29,h30,h31,h4,h6,hh0,hh1,hh13,hh9]
               ·linarith only[bad,h0,h1,h12,h13,h15,h17,h18,h19,h23,h26,h27,h28,h29,h31,hh1,hh13,hh4,hh9]
          ·linarith only[h24,hh3,hh7]
      ·linarith only[bad,h0,h1,h10,h11,h13,h14,h17,h20,h22,h23,h28,h3,h6,h9,hh0,hh3,hh4]
     ·rcases lt_or_ge (u/2) (4) with hh4|hh4
      ·linarith only[h19,h22,hh3,hh4]
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·linarith only[bad,h0,h1,h13,h15,h17,h18,h19,h23,h26,h28,h29,h30,h6,h9,hh1,hh4,hh6]
       ·rcases h27 with h27|h27
        ·rcases lt_or_ge (g/16) (1) with hh9|hh9
         ·linarith only[h13,h14,hh6,hh9]
         ·rcases lt_or_ge w (21) with hh10|hh10
          ·linarith only[bad,h0,h1,h10,h13,h20,h23,h27,h28,h6,h9,hh0,hh10,hh6,hh9]
          ·rcases lt_or_ge r (11) with hh11|hh11
           ·linarith only[bad,h1,h10,h13,h20,h23,h28,h29,h3,h6,h9,hh0,hh11,hh6,hh9]
           ·rcases lt_or_ge e (1) with hh12|hh12
            ·linarith only[bad,h0,h1,h10,h20,h23,h28,h29,h3,h9,hh0,hh12,hh9]
            ·rcases lt_or_ge (u/2) (5) with hh13|hh13
             ·linarith only[bad,h0,h10,h11,h17,h19,h20,h23,h28,h3,h6,h9,hh0,hh10,hh13,hh9]
             ·rcases lt_or_ge u (11) with hh14|hh14
              ·linarith only[bad,h0,h10,h11,h17,h18,h23,h28,h3,h6,h9,hh0,hh10,hh13,hh14,hh9]
              ·rcases lt_or_ge w (22) with hh15|hh15
               ·linarith only[bad,h0,h1,h10,h17,h20,h23,h26,h27,h28,h6,hh0,hh11,hh14,hh15,hh9]
               ·rcases lt_or_ge (a/2) (1) with hh16|hh16
                ·rcases lt_or_ge g (17) with hh17|hh17
                 ·linarith only[bad,h1,h15,h17,h20,h23,h26,h27,h28,h30,h6,hh0,hh14,hh15,hh17,hh9]
                 ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                  ·linarith only[h13,hh17,hh18]
                  ·rcases lt_or_ge k (16) with hh19|hh19
                   ·linarith only[bad,h10,h13,h2,h20,h23,h28,h29,h3,h6,h9,hh0,hh18,hh19,hh9]
                   ·rcases lt_or_ge ((r-e)/2) (8) with hh20|hh20
                    ·linarith only[bad,h1,h10,h12,h13,h20,h23,h28,h29,h30,h6,hh0,hh18,hh19,hh20,hh9]
                    ·rcases lt_or_ge w (32) with hh21|hh21
                     ·linarith only[bad,h0,h1,h10,h12,h20,h23,h27,h28,h6,hh0,hh19,hh20,hh21,hh9]
                     ·rcases lt_or_ge u (16) with hh22|hh22
                      ·linarith only[bad,h0,h1,h10,h11,h17,h20,h23,h28,h6,h9,hh0,hh19,hh21,hh22,hh9]
                      ·rcases lt_or_ge (u/2) (8) with hh23|hh23
                       ·linarith only[h19,hh22,hh23]
                       ·rcases lt_or_ge k (17) with hh24|hh24
                        ·linarith only[bad,h10,h12,h17,h18,h2,h23,h26,h28,h3,h6,h9,hh0,hh20,hh22,hh23,hh24,hh9]
                        ·rcases lt_or_ge u (17) with hh25|hh25
                         ·linarith only[bad,h0,h1,h10,h11,h17,h18,h23,h27,h28,h6,h9,hh0,hh23,hh24,hh25,hh9]
                         ·rcases lt_or_ge w (34) with hh26|hh26
                          ·linarith only[bad,h0,h1,h10,h12,h17,h20,h23,h26,h27,h28,hh0,hh12,hh20,hh25,hh26,hh9]
                          ·rcases lt_or_ge (g/8) (4) with hh27|hh27
                           ·linarith only[bad,h1,h13,h15,h20,h23,h27,h28,h30,h6,hh16,hh24,hh26,hh27,hh9]
                           ·rcases lt_or_ge r (22) with hh29|hh29
                            ·linarith only[bad,h1,h10,h13,h14,h20,h23,h28,h29,h3,h6,h9,hh0,hh27,hh29]
                            ·rcases lt_or_ge ((r-e)/2) (11) with hh30|hh30
                             ·linarith only[h12,h6,hh29,hh30]
                             ·rcases lt_or_ge w (44) with hh31|hh31
                              ·linarith only[bad,h0,h1,h10,h12,h14,h20,h23,h27,h28,h6,h9,hh0,hh30,hh31]
                              ·rcases lt_or_ge (g/16) (2) with hh32|hh32
                               ·linarith only[h12,h14,h15,h28,hh12,hh16,hh30,hh31,hh32]
                               ·rcases lt_or_ge g (35) with hh33|hh33
                                ·linarith only[bad,h0,h1,h12,h20,h23,h27,h30,h6,h9,hh0,hh30,hh32,hh33]
                                ·rcases lt_or_ge (g/8) (5) with hh34|hh34
                                 ·linarith only[h13,hh33,hh34]
                                 ·rcases lt_or_ge k (27) with hh35|hh35
                                  ·linarith only[bad,h10,h13,h2,h20,h23,h28,h3,h30,h6,h9,hh0,hh32,hh34,hh35]
                                  ·rcases lt_or_ge g (41) with hh36|hh36
                                   ·linarith only[bad,h0,h1,h20,h23,h27,h29,h30,h6,hh0,hh32,hh35,hh36]
                                   ·rcases lt_or_ge (g/8) (6) with hh38|hh38
                                    ·linarith only[h13,hh36,hh38]
                                    ·rcases lt_or_ge ((r-e)/2) (16) with hh39|hh39
                                     ·linarith only[bad,h1,h10,h12,h13,h14,h20,h23,h28,h29,h30,h6,h9,hh0,hh38,hh39]
                                     ·linarith only[bad,h0,h1,h10,h12,h14,h20,h23,h28,h29,h30,h6,h9,hh0,hh39]
                ·linarith only[bad,h0,h1,h15,h20,h23,h27,h28,h30,h6,h9,hh16,hh9]
        ·rcases lt_or_ge w (20) with hh8|hh8
         ·linarith only[bad,h0,h1,h10,h13,h14,h20,h23,h28,h4,h6,h9,hh0,hh6,hh8]
         ·rcases lt_or_ge r (11) with hh9|hh9
          ·linarith only[h10,h13,h28,h29,h3,h4,hh6,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·linarith only[h13,h14,hh10,hh6]
           ·rcases lt_or_ge u (10) with hh11|hh11
            ·linarith only[bad,h0,h10,h11,h17,h20,h23,h28,h3,h6,h9,hh0,hh10,hh11,hh8]
            ·rcases lt_or_ge (u/2) (5) with hh12|hh12
             ·linarith only[h19,hh11,hh12]
             ·rcases lt_or_ge k (11) with hh13|hh13
              ·linarith only[bad,h10,h17,h18,h2,h23,h26,h28,h3,h6,h9,hh0,hh10,hh11,hh12,hh13,hh9]
              ·rcases lt_or_ge u (11) with hh14|hh14
               ·linarith only[bad,h0,h1,h10,h11,h13,h17,h18,h23,h28,h6,h9,hh0,hh10,hh12,hh13,hh14,hh6]
               ·rcases lt_or_ge w (22) with hh15|hh15
                ·linarith only[bad,h0,h1,h10,h17,h20,h23,h26,h28,h29,h6,hh0,hh10,hh14,hh15,hh9]
                ·rcases lt_or_ge i (1) with hh16|hh16
                 ·rcases lt_or_ge g (17) with hh17|hh17
                  ·rcases h31 with h31|h31
                   ·linarith only[bad,h1,h15,h17,h20,h23,h26,h28,h30,h31,h6,hh10,hh14,hh15,hh16,hh17]
                   ·linarith only[h27,h28,h30,h31,hh15,hh16,hh17]
                  ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                   ·linarith only[h13,hh17,hh18]
                   ·rcases lt_or_ge k (16) with hh19|hh19
                    ·linarith only[bad,h10,h13,h2,h20,h23,h28,h3,h6,h9,hh0,hh10,hh16,hh18,hh19]
                    ·rcases lt_or_ge v (1) with hh20|hh20
                     ·rcases lt_or_ge ((r-e)/2) (8) with hh21|hh21
                      ·linarith only[h10,h12,h13,h28,h30,h6,hh16,hh18,hh21]
                      ·rcases lt_or_ge w (32) with hh22|hh22
                       ·linarith only[bad,h0,h1,h10,h12,h20,h23,h28,h6,hh0,hh10,hh19,hh20,hh21,hh22]
                       ·rcases lt_or_ge u (16) with hh23|hh23
                        ·linarith only[bad,h0,h1,h10,h11,h17,h20,h23,h28,h6,h9,hh0,hh10,hh19,hh22,hh23]
                        ·rcases lt_or_ge (u/2) (8) with hh24|hh24
                         ·linarith only[h19,hh23,hh24]
                         ·rcases lt_or_ge k (17) with hh25|hh25
                          ·linarith only[h12,h17,h2,h26,h27,h3,h9,hh16,hh21,hh23,hh25]
                          ·rcases lt_or_ge u (17) with hh26|hh26
                           ·linarith only[bad,h0,h1,h10,h11,h17,h18,h23,h28,h6,h9,hh0,hh10,hh20,hh24,hh25,hh26]
                           ·rcases lt_or_ge w (34) with hh27|hh27
                            ·linarith only[bad,h0,h1,h10,h12,h17,h20,h23,h26,h27,h28,hh0,hh10,hh20,hh21,hh26,hh27]
                            ·rcases lt_or_ge (g/8) (4) with hh28|hh28
                             ·linarith only[bad,h1,h13,h15,h17,h20,h23,h26,h28,h30,h6,hh10,hh16,hh20,hh26,hh27,hh28]
                             ·rcases lt_or_ge ((r-e)/2) (11) with hh29|hh29
                              ·linarith only[h10,h12,h13,h28,h30,h6,hh16,hh28,hh29]
                              ·rcases lt_or_ge w (44) with hh30|hh30
                               ·linarith only[bad,h0,h1,h10,h12,h14,h20,h23,h28,h6,h9,hh0,hh20,hh29,hh30]
                               ·rcases lt_or_ge u (22) with hh31|hh31
                                ·linarith only[bad,h0,h10,h11,h14,h17,h2,h20,h23,h28,h3,h6,h9,hh0,hh30,hh31]
                                ·rcases lt_or_ge (u/2) (11) with hh32|hh32
                                 ·linarith only[h19,hh31,hh32]
                                 ·rcases lt_or_ge k (23) with hh33|hh33
                                  ·linarith only[h12,h17,h2,h26,h27,h3,h9,hh16,hh29,hh31,hh33]
                                  ·rcases lt_or_ge u (23) with hh34|hh34
                                   ·linarith only[bad,h0,h1,h10,h11,h14,h17,h18,h23,h28,h6,h9,hh0,hh20,hh32,hh33,hh34]
                                   ·rcases lt_or_ge g (35) with hh35|hh35
                                    ·linarith only[bad,h0,h1,h12,h14,h17,h20,h23,h26,h27,h30,hh0,hh20,hh29,hh34,hh35]
                                    ·rcases lt_or_ge (g/8) (5) with hh36|hh36
                                     ·linarith only[h13,hh35,hh36]
                                     ·rcases lt_or_ge (g/16) (2) with hh37|hh37
                                      ·linarith only[h13,h14,hh36,hh37]
                                      ·rcases lt_or_ge r (27) with hh38|hh38
                                       ·linarith only[h10,h13,h27,h28,h30,hh16,hh36,hh38]
                                       ·rcases lt_or_ge g (41) with hh39|hh39
                                        ·linarith only[bad,h0,h1,h20,h23,h30,h6,h9,hh0,hh20,hh37,hh38,hh39]
                                        ·rcases lt_or_ge (g/8) (6) with hh41|hh41
                                         ·linarith only[h13,hh39,hh41]
                                         ·rcases lt_or_ge ((r-e)/2) (16) with hh42|hh42
                                          ·linarith only[h10,h12,h13,h28,h30,h6,hh16,hh41,hh42]
                                          ·linarith only[bad,h0,h1,h10,h12,h14,h20,h23,h28,h29,h30,h6,h9,hh0,hh42]
                     ·linarith only[bad,h0,h1,h10,h20,h23,h28,h29,h6,h9,hh0,hh10,hh20]
                 ·linarith only[bad,h1,h10,h20,h23,h28,h29,h3,h6,h9,hh0,hh10,hh16]
end ProximityPrize.SubmissionBinaryLower.T60
