import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false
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
