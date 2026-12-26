import ProximityPrize.SubmissionBinaryLower.TZH4New66

set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fru3lo63 (src:g=0 → e=1 → i+v=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y) :
  0 ≤ 32*k+26*r-23*e-20*w-16*g+99*i-25*b-69*v+10*(2*D)+1*(a-a%2)+8*(g-g%16)+16*y+34*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hu0:=h0z g0
  rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by clear * - an;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by clear * - ord zd;omega
  have h16 : 0 ≤ D+(u-z/2)-2*((u-z/2)/2) := by clear * - lo zd;omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by clear * - zn;omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h19 : 0 ≤ 2+y := by clear * - hl;omega
  have h20 : 0 ≤ (u-z/2)-4*((u-z/2)/4) ∧ 0 ≤ 3-(u-z/2)+4*((u-z/2)/4) := by clear * - zn;omega
  have h21 : 0 ≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0 ≤ y+0 := by clear * - hu0 zd;omega
  have h22 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h23 : 0 ≤ r+i-w := by clear * - wi;omega
  have hh68:=src g0
  have source0 : 0 ≤ -e ∨ 0 ≤ -i-v := by clear * - hh68 eu;omega
  have sh68:=sharp g0
  have sharp0 : 0 ≤ r-2 ∨ 0 ≤ -r ∨ 0 ≤ -w ∨ 0 ≤ w-2 ∨ 0 ≤ 1-k := by clear * - sh68;omega
  have h26 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h27 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 iv ii vn;omega
  have h29 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by clear * - zl;omega
  have h31 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ y := by clear * - ord zd hu0;omega
  by_contra! bad64
  have bad : 0 ≤ -1-((32)*k+(26)*r+(-23)*e+(-20)*w+(-16)*g+(99)*i+(-25)*b+(-69)*v+(10)*(2*D)+(1)*(2*(a/2))+(8)*(16*(g/16))+(16)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·linarith only[h13,h22,hh2]
    ·rcases source0 with source0|source0
     ·rcases h29 with h29|h29
      ·rcases h27 with h27|h27
       ·rcases lt_or_ge k (2) with hh6|hh6
        ·rcases lt_or_ge D (0) with hh7|hh7
         ·linarith only[bad,h1,h19,h22,h23,h27,h29,h7,hh0,hh2,hh6,hh7,source0]
         ·rcases h31 with h31|h31|h31
          ·linarith only[bad,h0,h1,h19,h22,h23,h27,h31,h7,hh0,hh2,hh7,source0]
          ·rcases h26 with h26|h26
           ·linarith only[bad,h0,h1,h19,h22,h26,h29,h31,h8,h9,hh0,hh2,source0]
           ·linarith only[bad,h0,h1,h19,h22,h26,h29,h31,h8,h9,hh0,hh2,source0]
          ·linarith only[bad,h0,h1,h22,h23,h27,h31,h7,h9,hh0,hh2,hh7,source0]
        ·linarith only[bad,h0,h1,h19,h22,h23,h27,h29,h7,hh0,hh2,hh6,source0]
       ·linarith only[bad,h0,h1,h19,h22,h27,h29,h4,h9,hh0,hh2,source0]
      ·rcases h26 with h26|h26
       ·rcases lt_or_ge ((u-z/2)/4) (0) with hh6|hh6
        ·linarith only[bad,h0,h1,h15,h19,h20,h22,h26,h29,h8,h9,hh0,hh2,hh6,source0]
        ·rcases h21 with h21|h21
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h1,h15,h19,h21,h22,h23,h27,h29,h7,hh0,hh2,hh6,source0]
          ·linarith only[bad,h0,h1,h15,h19,h21,h22,h27,h29,h4,hh0,hh2,hh6,source0]
         ·linarith only[bad,h0,h1,h21,h22,h23,h26,h29,h8,h9,hh0,hh2,source0]
       ·rcases lt_or_ge r (2) with hh7|hh7
        ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
         ·linarith only[h15,h26,hh7,hh8]
         ·rcases h31 with h31|h31|h31
          ·rcases h27 with h27|h27
           ·linarith only[bad,h0,h1,h19,h22,h23,h27,h29,h31,h7,hh0,hh2,source0]
           ·linarith only[h27,hh7]
          ·linarith only[h15,h31,hh8]
          ·linarith only[bad,h0,h1,h22,h26,h29,h31,h7,h8,h9,hh0,hh2,source0]
        ·linarith only[bad,h0,h1,h19,h22,h26,h29,h8,h9,hh0,hh2,hh7,source0]
     ·rcases h26 with h26|h26
      ·rcases h29 with h29|h29
       ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
        ·linarith only[bad,h0,h1,h15,h19,h20,h22,h26,h29,h6,h8,h9,hh0,hh2,hh7]
        ·rcases h21 with h21|h21
         ·rcases sharp0 with sharp0|sharp0|sharp0|sharp0|sharp0
          ·linarith only[bad,h0,h1,h15,h19,h21,h22,h23,h29,h6,hh0,hh2,hh7,sharp0,source0]
          ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h29,hh0,hh1,hh2,hh7,sharp0,source0]
          ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h29,hh0,hh1,hh2,hh7,sharp0,source0]
          ·linarith only[bad,h0,h1,h15,h19,h21,h22,h23,h29,h6,hh0,hh2,hh7,sharp0,source0]
          ·linarith only[h15,h21,h23,h3,hh7,sharp0,source0]
         ·rcases lt_or_ge k (1) with hh11|hh11
          ·linarith only[bad,h0,h1,h11,h21,h22,h23,h26,h29,h9,hh0,hh1,hh11,hh2]
          ·linarith only[bad,h0,h1,h11,h21,h22,h23,h29,h6,hh0,hh1,hh11,hh2,source0]
       ·rcases lt_or_ge (u-z/2) (1) with hh8|hh8
        ·rcases h31 with h31|h31|h31
         ·linarith only[h15,h31,hh8]
         ·rcases lt_or_ge (u-z/2) (0) with hh11|hh11
          ·rcases lt_or_ge ((r-e)/2) (1) with hh12|hh12
           ·linarith only[h11,h15,h26,h3,h6,h8,hh11,hh12,source0]
           ·linarith only[bad,h0,h1,h11,h18,h19,h22,h26,h29,h8,h9,hh0,hh12,hh2]
          ·linarith only[h15,h31,hh11]
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh11|hh11
          ·linarith only[bad,h0,h1,h15,h17,h22,h26,h29,h31,h6,h8,h9,hh0,hh11,hh2]
          ·linarith only[bad,h0,h1,h11,h15,h16,h22,h26,h29,h31,h8,h9,hh0,hh1,hh11,hh2]
        ·linarith only[bad,h0,h1,h11,h15,h19,h22,h23,h29,h6,hh0,hh1,hh2,hh8,source0]
      ·rcases h29 with h29|h29
       ·rcases lt_or_ge w (0) with hh7|hh7
        ·linarith only[bad,h0,h1,h11,h19,h22,h26,h29,h7,hh0,hh1,hh2,hh7,source0]
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh8|hh8
         ·linarith only[bad,h0,h1,h15,h19,h20,h22,h26,h29,h6,h8,h9,hh0,hh2,hh8]
         ·rcases h21 with h21|h21
          ·rcases sharp0 with sharp0|sharp0|sharp0|sharp0|sharp0
           ·linarith only[bad,h0,h1,h15,h19,h21,h22,h23,h29,h6,hh0,hh2,hh8,sharp0,source0]
           ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h29,hh0,hh1,hh2,hh8,sharp0,source0]
           ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h29,hh0,hh1,hh2,hh8,sharp0,source0]
           ·linarith only[bad,h0,h1,h15,h19,h21,h22,h23,h29,h6,hh0,hh2,hh8,sharp0,source0]
           ·linarith only[h15,h21,h23,h3,hh8,sharp0,source0]
          ·rcases lt_or_ge k (1) with hh12|hh12
           ·linarith only[bad,h0,h1,h11,h21,h22,h23,h29,h9,hh0,hh1,hh12,hh2,hh7]
           ·linarith only[bad,h0,h1,h11,h21,h22,h23,h29,h6,hh0,hh1,hh12,hh2,source0]
       ·rcases lt_or_ge (u-z/2) (1) with hh9|hh9
        ·rcases h31 with h31|h31|h31
         ·linarith only[h15,h31,hh9]
         ·rcases lt_or_ge (u-z/2) (0) with hh12|hh12
          ·rcases lt_or_ge ((r-e)/2) (1) with hh13|hh13
           ·linarith only[h11,h15,h26,h6,hh12,hh13]
           ·linarith only[bad,h0,h1,h11,h18,h19,h22,h26,h29,h8,h9,hh0,hh13,hh2]
          ·linarith only[h15,h31,hh12]
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh12|hh12
          ·linarith only[bad,h0,h1,h15,h17,h22,h26,h29,h31,h6,h8,h9,hh0,hh12,hh2]
          ·linarith only[bad,h0,h1,h11,h15,h16,h22,h26,h29,h31,h8,h9,hh0,hh1,hh12,hh2]
        ·linarith only[bad,h0,h1,h11,h15,h19,h22,h23,h29,h6,hh0,hh1,hh2,hh9,source0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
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
  have h11 : 0 ≤ z := by clear * - zn;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by clear * - gd;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by clear * - an;omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by clear * - ord;omega
  have h18 : 0 ≤ D+u-2*(u/2) := by clear * - lo;omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by clear * - an;omega
  have h20 : 0 ≤ D+1 := by clear * - lo;omega
  have h21 : 0 ≤ 2+y := by clear * - hl;omega
  have h22 : 0 ≤ u-4*(u/4) ∧ 0 ≤ 3-u+4*(u/4) := by clear * - an;omega
  have h23 : 0 ≤ u-4*(u/4)-1 ∨ 0 ≤ y+1 := by clear * - hu1;omega
  have h24 : 0 ≤ y ∨ 0 ≤ g-9 ∨ 0 ≤ -u ∨ 0 ≤ u-4*(u/4)-2 ∨ 0 ≤ 4*(u/4)-u := by clear * - hs gd ge;omega
  have h25 : 0 ≤ g-8 := by clear * - gd ge;omega
  have h26 : 0 ≤ z ∧ 0 ≤ -(z) := by clear * - zz;omega
  have h27 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve iv ii vn;omega
  have h28 : 0 ≤ r-g := by clear * - gr;omega
  have h29 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
  have h31 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by clear * - wf;omega
  have h32 : 0 ≤ 2*r+i-w := by clear * - wc;omega
  by_contra! bad64
  have bad : 0 ≤ -1-((32)*k+(26)*r+(11)*e+(-20)*w+(-16)*g+(99)*i+(-25)*b+(-69)*v+(10)*(2*D)+(1)*(2*(a/2))+(8)*(16*(g/16))+(16)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h25,hh1]
   ·rcases h23 with h23|h23
    ·rcases h27 with h27|h27
     ·rcases h31 with h31|h31
      ·rcases h29 with h29|h29
       ·rcases lt_or_ge (u/2) (1) with hh6|hh6
        ·linarith only[bad,h0,h1,h11,h17,h19,h20,h21,h25,h29,h3,h5,h9,hh0,hh1,hh6]
        ·linarith only[bad,h0,h1,h17,h18,h21,h25,h26,h27,h29,h31,h5,h9,hh0,hh1,hh6]
       ·linarith only[bad,h0,h1,h14,h20,h21,h25,h27,h29,h31,h5,h9,hh0]
      ·rcases lt_or_ge (a/2) (4) with hh5|hh5
       ·rcases lt_or_ge (u/2) (4) with hh6|hh6
        ·rcases lt_or_ge (a/2) (3) with hh7|hh7
         ·rcases lt_or_ge (u/2) (3) with hh10|hh10
          ·rcases lt_or_ge k (7) with hh11|hh11
           ·rcases lt_or_ge (a/2) (2) with hh12|hh12
            ·rcases lt_or_ge u (5) with hh13|hh13
             ·rcases lt_or_ge (u/4) (1) with hh14|hh14
              ·rcases lt_or_ge a (2) with hh15|hh15
               ·rcases lt_or_ge (u/2) (1) with hh16|hh16
                ·linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h21,h25,h3,h31,h5,h9,hh0,hh1,hh16]
                ·rcases lt_or_ge D (0) with hh17|hh17
                 ·rcases lt_or_ge ((r-e)/2) (5) with hh18|hh18
                  ·linarith only[bad,h0,h1,h12,h15,h17,h18,h21,h26,h27,h28,h31,h5,hh1,hh15,hh16,hh17,hh18]
                  ·linarith only[bad,h0,h1,h11,h12,h17,h20,h21,h22,h28,h3,h5,h9,hh0,hh1,hh14,hh18]
                 ·linarith only[bad,h0,h1,h15,h21,h25,h27,h28,h31,h5,h9,hh1,hh15,hh17]
               ·linarith only[bad,h0,h1,h11,h15,h17,h20,h21,h22,h25,h3,h31,h5,h9,hh1,hh14,hh15]
              ·linarith only[h23,hh13,hh14]
             ·linarith only[h15,h17,h26,h28,h31,hh11,hh12,hh13]
            ·rcases lt_or_ge (u/4) (1) with hh13|hh13
             ·linarith only[bad,h0,h1,h11,h15,h17,h20,h21,h22,h25,h3,h31,h5,h9,hh1,hh12,hh13]
             ·rcases h24 with h24|h24|h24|h24|h24
              ·linarith only[bad,h0,h1,h20,h24,h25,h28,h3,h5,h9,hh1,hh11,hh12]
              ·linarith only[bad,h15,h2,h20,h21,h24,h28,h3,h31,h5,h9,hh1,hh11,hh12]
              ·linarith only[h23,h24,hh13]
              ·linarith only[h19,h24,hh10,hh13]
              ·linarith only[h23,h24]
           ·linarith only[bad,h0,h1,h11,h15,h17,h19,h20,h21,h27,h28,h31,h5,h9,hh1,hh10,hh11]
          ·linarith only[bad,h0,h1,h15,h17,h18,h19,h21,h26,h27,h28,h31,h5,h9,hh1,hh10,hh7]
         ·rcases lt_or_ge w (15) with hh8|hh8
          ·rcases lt_or_ge u (7) with hh9|hh9
           ·rcases lt_or_ge (u/2) (3) with hh10|hh10
            ·linarith only[bad,h0,h1,h11,h15,h17,h19,h20,h21,h25,h3,h31,h5,h9,hh1,hh10,hh7]
            ·linarith only[bad,h0,h1,h11,h15,h17,h18,h21,h25,h3,h31,h5,h9,hh1,hh10,hh7,hh9]
           ·linarith only[bad,h0,h1,h17,h20,h21,h25,h26,h27,h28,h5,hh1,hh7,hh8,hh9]
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·linarith only[h11,h13,h15,h17,h19,h2,h3,h31,h9,hh10,hh5,hh6,hh8,hh9]
            ·linarith only[bad,h1,h15,h20,h21,h25,h27,h28,h31,h5,h9,hh1,hh10,hh5]
           ·linarith only[bad,h0,h1,h11,h13,h14,h15,h17,h19,h20,h21,h3,h31,h5,h9,hh6,hh7,hh9]
        ·linarith only[bad,h0,h1,h15,h17,h18,h19,h21,h26,h27,h28,h31,h5,h9,hh1,hh5,hh6]
       ·rcases lt_or_ge u (9) with hh6|hh6
        ·rcases lt_or_ge (u/4) (2) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (5) with hh8|hh8
          ·linarith only[bad,h0,h1,h11,h12,h15,h17,h20,h21,h22,h25,h3,h31,h9,hh1,hh5,hh7,hh8]
          ·linarith only[bad,h0,h1,h11,h12,h15,h17,h20,h21,h22,h3,h31,h5,h9,hh1,hh5,hh7,hh8]
         ·linarith only[h23,hh6,hh7]
        ·rcases lt_or_ge (u/4) (2) with hh7|hh7
         ·linarith only[h22,hh6,hh7]
         ·rcases lt_or_ge r (9) with hh8|hh8
          ·linarith only[bad,h0,h1,h17,h20,h21,h26,h27,h28,h32,h5,hh1,hh5,hh6,hh8]
          ·rcases lt_or_ge w (18) with hh9|hh9
           ·linarith only[bad,h0,h1,h17,h20,h21,h26,h27,h28,h5,hh1,hh5,hh6,hh8,hh9]
           ·rcases h24 with h24|h24|h24|h24|h24
            ·linarith only[bad,h0,h1,h20,h24,h27,h28,h32,h5,h9,hh1,hh5,hh9]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[h13,h24,hh11]
             ·linarith only[bad,h0,h1,h13,h14,h15,h20,h21,h27,h28,h31,h32,h5,h9,hh11]
            ·linarith only[h24,hh6]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[bad,h0,h1,h13,h15,h17,h20,h21,h24,h26,h27,h31,h32,h5,h9,hh1,hh11,hh7]
             ·linarith only[bad,h0,h1,h13,h14,h15,h20,h21,h27,h28,h31,h32,h5,h9,hh11]
            ·linarith only[h23,h24]
     ·rcases h31 with h31|h31
      ·linarith only[bad,h0,h1,h20,h21,h25,h27,h28,h31,h4,h9,hh0,hh1]
      ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
       ·linarith only[h12,h25,h28,h6,hh5]
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·rcases lt_or_ge (u/2) (5) with hh8|hh8
         ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h19,h20,h21,h27,h31,h4,h9,hh1,hh5,hh7,hh8]
         ·linarith only[bad,h0,h1,h12,h13,h15,h17,h18,h21,h26,h27,h31,h32,h4,h9,hh1,hh5,hh7,hh8]
        ·linarith only[bad,h0,h1,h13,h14,h15,h20,h21,h27,h28,h31,h32,h4,h9,hh7]
    ·rcases h31 with h31|h31
     ·linarith only[bad,h0,h1,h20,h23,h25,h28,h31,h4,h5,h9,hh0,hh1]
     ·rcases lt_or_ge i (1) with hh4|hh4
      ·rcases lt_or_ge (a/2) (2) with hh5|hh5
       ·rcases h27 with h27|h27
        ·linarith only[bad,h0,h1,h15,h20,h23,h25,h27,h28,h31,h5,h9,hh1,hh5]
        ·linarith only[bad,h0,h1,h15,h20,h23,h25,h27,h28,h31,h4,h9,hh1,hh5]
       ·rcases lt_or_ge k (7) with hh6|hh6
        ·linarith only[bad,h0,h1,h20,h23,h25,h28,h3,h5,h9,hh1,hh5,hh6]
        ·rcases lt_or_ge (u/2) (3) with hh7|hh7
         ·linarith only[bad,h0,h1,h11,h15,h17,h19,h20,h23,h25,h31,h5,h9,hh1,hh5,hh6,hh7]
         ·rcases lt_or_ge D (0) with hh8|hh8
          ·rcases lt_or_ge k (8) with hh9|hh9
           ·linarith only[h17,h18,h2,h25,h26,h28,h3,h9,hh4,hh7,hh8,hh9]
           ·rcases h27 with h27|h27
            ·rcases lt_or_ge w (16) with hh11|hh11
             ·linarith only[bad,h0,h1,h15,h20,h23,h25,h27,h28,h31,h5,hh1,hh11,hh9]
             ·rcases lt_or_ge (g/8) (2) with hh13|hh13
              ·rcases lt_or_ge (u/2) (4) with hh14|hh14
               ·linarith only[bad,h0,h1,h11,h13,h15,h17,h19,h20,h23,h31,h5,h9,hh1,hh11,hh13,hh14,hh9]
               ·linarith only[bad,h0,h1,h13,h15,h17,h18,h23,h26,h27,h31,h32,h5,h9,hh1,hh13,hh14,hh8]
              ·linarith only[bad,h0,h1,h13,h14,h15,h20,h23,h27,h28,h31,h32,h5,h9,hh13]
            ·rcases lt_or_ge ((r-e)/2) (4) with hh11|hh11
             ·linarith only[h12,h25,h28,h6,hh11]
             ·rcases lt_or_ge (g/8) (2) with hh12|hh12
              ·linarith only[bad,h0,h1,h12,h13,h15,h20,h23,h27,h31,h32,h4,h9,hh1,hh11,hh12]
              ·linarith only[bad,h0,h1,h13,h14,h15,h20,h23,h27,h28,h31,h32,h4,h9,hh12]
          ·linarith only[bad,h0,h1,h15,h23,h25,h28,h31,h32,h4,h5,h9,hh1,hh8]
      ·linarith only[bad,h1,h15,h20,h23,h25,h28,h31,h32,h4,h5,h9,hh1,hh4]
 ·have hn:=hnu un np
  rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by clear * - gd;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by clear * - an;omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h25 : 0 ≤ y+2-n := by clear * - hn;omega
  have h26 : 0 ≤ 3-n ∨ 0 ≤ y-3 := by clear * - hn;omega
  have h27 : 0 ≤ g-8 := by clear * - gd ge;omega
  have h30 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h34 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by clear * - nv0;omega
  have h35 : 0 ≤ r+i-g+2*D := by clear * - lg;omega
  by_contra! bad64
  have bad : 0 ≤ -1-((32)*k+(26)*r+(11)*e+(-20)*w+(-16)*g+(99)*i+(-25)*b+(-69)*v+(10)*(2*D)+(1)*(2*(a/2))+(8)*(16*(g/16))+(16)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh2|hh2
   ·linarith only[h14,h27,hh2]
   ·rcases h34 with h34|h34
    ·linarith only[bad,h0,h1,h10,h25,h27,h3,h30,h34,h35,h5,h9,hh0,hh2]
    ·rcases h26 with h26|h26
     ·linarith only[bad,h0,h1,h25,h26,h27,h3,h30,h34,h35,h5,h9,hh0,hh2]
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·linarith only[bad,h0,h1,h13,h26,h30,h35,h5,h7,h8,h9,hh0,hh2,hh5]
      ·linarith only[bad,h0,h1,h13,h14,h25,h30,h34,h35,h5,h7,h8,h9,hh0,hh5]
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
  have h11 : 0 ≤ z := by clear * - zn;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by clear * - gd;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by clear * - an;omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by clear * - ord;omega
  have h18 : 0 ≤ D+u-2*(u/2) := by clear * - lo;omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by clear * - an;omega
  have h20 : 0 ≤ D+1 := by clear * - lo;omega
  have h21 : 0 ≤ 2+y := by clear * - hl;omega
  have h22 : 0 ≤ u-4*(u/4) ∧ 0 ≤ 3-u+4*(u/4) := by clear * - an;omega
  have h23 : 0 ≤ u-4*(u/4)-1 ∨ 0 ≤ y+1 := by clear * - hu1;omega
  have h24 : 0 ≤ y ∨ 0 ≤ g-9 ∨ 0 ≤ -u ∨ 0 ≤ u-4*(u/4)-2 ∨ 0 ≤ 4*(u/4)-u := by clear * - hs gd ge;omega
  have h25 : 0 ≤ g-8 := by clear * - gd ge;omega
  have h26 : 0 ≤ z ∧ 0 ≤ -(z) := by clear * - zz;omega
  have h27 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve iv ii vn;omega
  have h28 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h29 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h30 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h31 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va iv ii vn;omega
  by_contra! bad64
  have bad : 0 ≤ -1-((32)*k+(26)*r+(11)*e+(-20)*w+(-16)*g+(99)*i+(-25)*b+(-69)*v+(10)*(2*D)+(1)*(2*(a/2))+(8)*(16*(g/16))+(16)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h25,hh1]
   ·rcases h23 with h23|h23
    ·rcases lt_or_ge u (7) with hh3|hh3
     ·rcases lt_or_ge (u/2) (3) with hh4|hh4
      ·rcases lt_or_ge (u/4) (1) with hh5|hh5
       ·rcases lt_or_ge r (8) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h10,h11,h17,h2,h22,h25,h28,h3,h9,hh5,hh6,hh7]
         ·linarith only[bad,h1,h10,h11,h17,h20,h21,h22,h25,h28,h3,h5,h9,hh0,hh1,hh5,hh7]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·rcases h27 with h27|h27
          ·rcases lt_or_ge k (5) with hh9|hh9
           ·rcases lt_or_ge (u/2) (1) with hh10|hh10
            ·linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h21,h25,h28,h3,h5,h9,hh0,hh1,hh10]
            ·linarith only[bad,h10,h13,h17,h18,h2,h21,h26,h28,h3,h5,h9,hh0,hh1,hh10,hh6,hh7,hh9]
           ·linarith only[bad,h0,h1,h11,h13,h17,h20,h21,h22,h27,h5,hh0,hh1,hh5,hh6,hh7,hh9]
          ·linarith only[bad,h0,h1,h11,h13,h15,h17,h20,h21,h22,h27,h28,h9,hh0,hh1,hh5,hh6,hh7]
         ·linarith only[bad,h0,h1,h10,h11,h13,h14,h17,h20,h21,h22,h28,h3,h5,h9,hh0,hh5,hh7]
       ·rcases h24 with h24|h24|h24|h24|h24
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h24,h25,h28,h3,h6,h9,hh0,hh1,hh4,hh7]
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·rcases lt_or_ge w (11) with hh9|hh9
           ·rcases h27 with h27|h27
            ·linarith only[bad,h0,h1,h10,h12,h17,h20,h23,h24,h26,h27,h28,h5,hh0,hh1,hh5,hh7,hh9]
            ·linarith only[bad,h0,h1,h12,h13,h20,h24,h27,h29,h9,hh0,hh1,hh7,hh8,hh9]
           ·rcases lt_or_ge e (1) with hh10|hh10
            ·rcases lt_or_ge ((r-e)/2) (4) with hh11|hh11
             ·rcases lt_or_ge i (1) with hh12|hh12
              ·linarith only[h11,h12,h17,h19,h2,h3,h9,hh10,hh11,hh12,hh4,hh9]
              ·linarith only[bad,h1,h11,h12,h13,h15,h17,h19,h20,h24,h28,h4,h5,h9,hh1,hh12,hh4,hh7,hh8]
             ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h19,h20,h24,h28,h5,h9,hh1,hh11,hh4,hh8,hh9]
            ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h19,h20,h24,h28,h9,hh1,hh10,hh4,hh7,hh8,hh9]
          ·linarith only[bad,h0,h1,h10,h11,h13,h14,h17,h19,h20,h24,h28,h3,h5,h9,hh0,hh4,hh8]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[h13,h24,hh7]
         ·linarith only[bad,h0,h1,h10,h11,h13,h14,h17,h19,h20,h21,h28,h3,h5,h9,hh0,hh4,hh7]
        ·linarith only[h23,h24,hh5]
        ·linarith only[h19,h24,hh4,hh5]
        ·linarith only[h23,h24]
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·rcases h27 with h27|h27
        ·rcases lt_or_ge r (6) with hh8|hh8
         ·linarith only[bad,h1,h10,h17,h18,h19,h21,h25,h26,h28,h29,h3,h5,hh0,hh1,hh4,hh8]
         ·rcases lt_or_ge k (7) with hh9|hh9
          ·rcases lt_or_ge (a/2) (1) with hh10|hh10
           ·linarith only[h13,h15,h17,h19,h26,h28,hh10,hh4,hh6,hh8,hh9]
           ·rcases lt_or_ge i (1) with hh11|hh11
            ·linarith only[h13,h15,h17,h19,h26,h28,h30,h5,hh10,hh11,hh4,hh6,hh9]
            ·rcases lt_or_ge k (6) with hh12|hh12
             ·linarith only[h13,h17,h19,h26,h3,h30,h4,h5,hh12,hh4,hh6,hh8]
             ·linarith only[bad,h1,h11,h13,h15,h17,h18,h21,h27,h28,h5,hh1,hh10,hh11,hh12,hh3,hh4,hh6]
          ·linarith only[bad,h0,h1,h11,h13,h17,h18,h21,h27,h5,hh0,hh1,hh3,hh4,hh6,hh8,hh9]
        ·rcases lt_or_ge v (1) with hh8|hh8
         ·rcases lt_or_ge k (7) with hh9|hh9
          ·linarith only[bad,h1,h13,h17,h18,h19,h21,h26,h27,h29,h3,h30,hh0,hh1,hh4,hh6,hh9]
          ·linarith only[bad,h0,h1,h10,h11,h13,h17,h18,h21,h27,h28,hh0,hh1,hh3,hh4,hh6,hh8,hh9]
         ·linarith only[bad,h0,h1,h13,h15,h17,h18,h19,h21,h26,h27,h28,h29,h9,hh1,hh4,hh6,hh8]
       ·linarith only[bad,h0,h1,h10,h11,h13,h14,h17,h18,h21,h28,h3,h5,h9,hh0,hh3,hh4,hh6]
     ·rcases lt_or_ge w (12) with hh4|hh4
      ·linarith only[bad,h0,h1,h10,h17,h20,h21,h26,h28,h29,h3,h5,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·rcases h27 with h27|h27
        ·linarith only[bad,h0,h1,h13,h15,h17,h20,h21,h26,h27,h28,h30,h5,hh1,hh3,hh4,hh5]
        ·linarith only[bad,h0,h1,h13,h15,h17,h20,h21,h26,h27,h28,h29,h30,h4,hh1,hh3,hh5]
       ·rcases lt_or_ge r (11) with hh6|hh6
        ·linarith only[h10,h13,h28,h29,h3,h4,hh5,hh6]
        ·rcases lt_or_ge (g/16) (1) with hh7|hh7
         ·linarith only[h13,h14,hh5,hh7]
         ·rcases lt_or_ge (g/8) (3) with hh8|hh8
          ·linarith only[bad,h0,h1,h13,h20,h21,h29,h3,h5,h9,hh0,hh6,hh7,hh8]
          ·rcases lt_or_ge w (32) with hh9|hh9
           ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h29,h5,h9,hh0,hh7,hh8,hh9]
           ·rcases lt_or_ge u (16) with hh10|hh10
            ·linarith only[bad,h0,h10,h11,h17,h20,h21,h28,h3,h5,h9,hh0,hh10,hh7,hh9]
            ·rcases lt_or_ge (u/2) (8) with hh11|hh11
             ·linarith only[h19,hh10,hh11]
             ·rcases lt_or_ge (u/4) (4) with hh12|hh12
              ·linarith only[h22,hh10,hh12]
              ·rcases lt_or_ge (g/8) (4) with hh13|hh13
               ·linarith only[bad,h0,h1,h13,h15,h17,h18,h21,h23,h26,h28,h29,h30,h5,h9,hh11,hh12,hh13,hh7]
               ·rcases lt_or_ge (g/16) (2) with hh14|hh14
                ·linarith only[h13,h14,hh13,hh14]
                ·linarith only[bad,h0,h1,h10,h14,h20,h21,h28,h29,h3,h5,h9,hh0,hh14]
    ·rcases lt_or_ge k (8) with hh3|hh3
     ·rcases lt_or_ge (u/4) (2) with hh4|hh4
      ·rcases lt_or_ge (u/2) (3) with hh5|hh5
       ·rcases lt_or_ge k (7) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·rcases lt_or_ge r (6) with hh8|hh8
          ·linarith only[h10,h25,h28,h29,h3,hh7,hh8]
          ·rcases lt_or_ge k (5) with hh9|hh9
           ·linarith only[bad,h10,h2,h20,h23,h25,h28,h3,h5,h9,hh0,hh1,hh7,hh9]
           ·rcases lt_or_ge (u/2) (2) with hh10|hh10
            ·rcases h27 with h27|h27
             ·linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h23,h27,h28,h5,h9,hh0,hh1,hh10,hh9]
             ·linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h23,h25,h27,h28,h9,hh0,hh1,hh10,hh9]
            ·rcases lt_or_ge r (7) with hh11|hh11
             ·rcases lt_or_ge u (5) with hh12|hh12
              ·linarith only[h10,h11,h17,h25,h28,hh11,hh12,hh9]
              ·rcases lt_or_ge (u/4) (1) with hh13|hh13
               ·linarith only[h22,hh12,hh13]
               ·rcases h24 with h24|h24|h24|h24|h24
                ·rcases lt_or_ge k (6) with hh15|hh15
                 ·linarith only[h17,h2,h26,h3,h9,hh12,hh15,hh7,hh8]
                 ·rcases h31 with h31|h31
                  ·linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h24,h28,h31,h5,hh0,hh1,hh11,hh15,hh5]
                  ·linarith only[h11,h17,h19,h25,h28,h31,hh11,hh15,hh5]
                ·linarith only[h10,h11,h17,h19,h2,h24,h28,h3,h9,hh11,hh5,hh7]
                ·linarith only[h24,hh12]
                ·linarith only[h19,h24,hh13,hh5]
                ·linarith only[h24,hh12,hh4]
             ·rcases lt_or_ge ((r-e)/2) (4) with hh12|hh12
              ·rcases lt_or_ge (g/8) (2) with hh13|hh13
               ·rcases h24 with h24|h24|h24|h24|h24
                ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h19,h20,h24,h28,h9,hh1,hh11,hh12,hh13,hh5,hh6]
                ·linarith only[h13,h24,hh13]
                ·linarith only[h19,h24,hh10]
                ·rcases lt_or_ge (u/4) (1) with hh15|hh15
                 ·linarith only[h19,h22,hh10,hh15]
                 ·linarith only[h19,h24,hh15,hh5]
                ·linarith only[bad,h0,h1,h11,h12,h13,h17,h18,h23,h24,h3,h9,hh0,hh1,hh10,hh11,hh12,hh13,hh4]
               ·linarith only[h10,h11,h12,h13,h17,h19,h2,h28,h3,h6,h9,hh12,hh13,hh5,hh7]
              ·rcases lt_or_ge (a/2) (2) with hh13|hh13
               ·rcases lt_or_ge (g/8) (2) with hh15|hh15
                ·linarith only[bad,h0,h1,h12,h13,h15,h17,h18,h23,h26,h28,h5,h9,hh1,hh10,hh12,hh13,hh15,hh6]
                ·linarith only[bad,h10,h13,h14,h17,h18,h2,h23,h26,h28,h3,h5,h9,hh0,hh10,hh15,hh6,hh7]
               ·linarith only[bad,h0,h1,h11,h12,h15,h17,h19,h20,h23,h28,h3,h5,h9,hh1,hh12,hh13,hh5]
         ·rcases lt_or_ge ((r-e)/2) (3) with hh8|hh8
          ·rcases h24 with h24|h24|h24|h24|h24
           ·linarith only[bad,h10,h11,h12,h17,h19,h20,h24,h25,h28,h3,h6,h9,hh0,hh1,hh5,hh7,hh8]
           ·linarith only[h10,h11,h12,h17,h19,h2,h24,h28,h3,h4,h6,h9,hh5,hh8]
           ·linarith only[bad,h10,h11,h12,h17,h2,h20,h23,h24,h25,h28,h3,h6,h9,hh0,hh1,hh8]
           ·rcases lt_or_ge (u/4) (1) with hh10|hh10
            ·linarith only[h10,h11,h12,h17,h2,h22,h25,h28,h3,h4,h6,h9,hh10,hh8]
            ·linarith only[h19,h24,hh10,hh5]
           ·linarith only[h10,h11,h12,h17,h2,h24,h25,h28,h3,h4,h6,h9,hh4,hh8]
          ·rcases lt_or_ge k (4) with hh9|hh9
           ·linarith only[bad,h10,h2,h20,h23,h25,h28,h3,h4,h5,h9,hh0,hh1,hh9]
           ·rcases lt_or_ge k (6) with hh10|hh10
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·rcases lt_or_ge (a/2) (1) with hh12|hh12
              ·rcases lt_or_ge (u/2) (2) with hh13|hh13
               ·linarith only[bad,h1,h10,h11,h17,h19,h20,h23,h28,h4,h5,h9,hh0,hh1,hh13,hh7,hh9]
               ·rcases lt_or_ge u (5) with hh14|hh14
                ·linarith only[bad,h1,h10,h11,h12,h17,h18,h23,h28,h3,h5,h9,hh0,hh1,hh13,hh14,hh7,hh8]
                ·linarith only[bad,h1,h12,h13,h15,h17,h20,h23,h26,h28,h4,h5,hh1,hh11,hh12,hh14,hh7,hh8]
              ·linarith only[bad,h1,h11,h15,h17,h19,h20,h23,h25,h28,h3,h5,h9,hh1,hh12,hh5,hh7]
             ·linarith only[bad,h10,h13,h14,h2,h20,h23,h28,h3,h4,h5,h9,hh0,hh10,hh11]
            ·linarith only[bad,h1,h10,h11,h17,h19,h20,h23,h28,h4,h5,h9,hh0,hh1,hh10,hh5,hh7]
        ·rcases lt_or_ge r (7) with hh7|hh7
         ·linarith only[h10,h11,h17,h19,h25,h28,hh5,hh6,hh7]
         ·rcases h27 with h27|h27
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h23,h27,h5,hh0,hh1,hh5,hh6,hh7,hh9]
           ·linarith only[bad,h10,h11,h13,h14,h17,h19,h2,h20,h23,h28,h3,h5,h9,hh0,hh3,hh5,hh9]
          ·rcases h31 with h31|h31
           ·linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h23,h27,h28,h31,h9,hh0,hh1,hh5,hh6]
           ·rcases lt_or_ge v (1) with hh10|hh10
            ·linarith only[bad,h0,h1,h11,h15,h17,h19,h20,h23,h27,h28,h31,h9,hh1,hh10,hh5,hh6]
            ·rcases h24 with h24|h24|h24|h24|h24
             ·linarith only[bad,h0,h1,h15,h20,h24,h27,h28,h29,h31,h9,hh1,hh10,hh3]
             ·linarith only[bad,h2,h20,h23,h24,h27,h28,h31,h4,h9,hh0,hh1,hh10,hh3]
             ·linarith only[bad,h0,h1,h11,h17,h20,h23,h24,h27,h28,h31,h4,h9,hh0,hh1,hh6]
             ·rcases lt_or_ge (u/4) (1) with hh12|hh12
              ·linarith only[bad,h0,h1,h11,h17,h20,h22,h23,h27,h28,h31,h4,h9,hh0,hh1,hh12,hh6]
              ·linarith only[h19,h24,hh12,hh5]
             ·linarith only[bad,h0,h1,h11,h15,h17,h20,h23,h24,h27,h28,h31,h4,h9,hh1,hh4,hh6]
       ·rcases lt_or_ge w (11) with hh6|hh6
        ·linarith only[h10,h17,h19,h25,h26,h28,hh3,hh5,hh6]
        ·rcases lt_or_ge r (6) with hh7|hh7
         ·linarith only[bad,h1,h10,h17,h18,h19,h23,h26,h28,h29,h3,h5,hh0,hh1,hh5,hh6,hh7]
         ·rcases lt_or_ge k (7) with hh8|hh8
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·rcases lt_or_ge i (1) with hh11|hh11
            ·linarith only[h13,h17,h19,h26,h30,h5,hh10,hh11,hh5,hh7,hh8]
            ·linarith only[bad,h1,h13,h15,h17,h18,h23,h26,h28,h30,h4,h5,h9,hh1,hh10,hh11,hh5,hh7]
           ·linarith only[bad,h10,h13,h14,h17,h18,h2,h23,h26,h28,h3,h4,h5,h9,hh0,hh10,hh5,hh8]
          ·rcases lt_or_ge a (2) with hh9|hh9
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·rcases h27 with h27|h27
             ·linarith only[bad,h0,h1,h13,h15,h17,h18,h23,h26,h27,h28,h5,hh1,hh10,hh5,hh7,hh8,hh9]
             ·linarith only[bad,h0,h1,h13,h15,h17,h18,h23,h26,h27,h28,h29,h30,hh1,hh10,hh5,hh8,hh9]
            ·linarith only[bad,h10,h13,h14,h2,h20,h23,h28,h3,h4,h5,h9,hh0,hh10,hh3]
           ·rcases lt_or_ge (a/2) (1) with hh10|hh10
            ·linarith only[h15,hh10,hh9]
            ·rcases lt_or_ge w (12) with hh11|hh11
             ·linarith only[h17,h19,h25,h26,h28,hh11,hh3,hh5,hh9]
             ·rcases lt_or_ge (g/8) (2) with hh12|hh12
              ·rcases h27 with h27|h27
               ·linarith only[bad,h0,h1,h13,h17,h18,h23,h26,h27,h30,h5,hh1,hh10,hh11,hh12,hh5,hh8]
               ·linarith only[bad,h0,h1,h13,h17,h18,h23,h26,h27,h29,h30,h9,hh1,hh10,hh12,hh5,hh8]
              ·linarith only[bad,h13,h14,h2,h20,h23,h28,h3,h4,h5,h9,hh10,hh12,hh3,hh9]
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·linarith only[bad,h1,h13,h15,h17,h20,h22,h23,h26,h28,h29,h3,h30,h5,hh1,hh3,hh4,hh5]
       ·linarith only[h10,h13,h17,h2,h22,h26,h28,h3,h4,h9,hh3,hh4,hh5]
     ·rcases lt_or_ge r (6) with hh4|hh4
      ·linarith only[bad,h1,h10,h20,h23,h25,h28,h29,h3,h5,hh0,hh1,hh3,hh4]
      ·rcases h27 with h27|h27
       ·rcases lt_or_ge g (9) with hh6|hh6
        ·linarith only[bad,h0,h1,h15,h20,h23,h27,h28,h30,h5,hh1,hh3,hh4,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[h13,hh6,hh7]
         ·rcases lt_or_ge (g/16) (1) with hh9|hh9
          ·linarith only[h13,h14,hh7,hh9]
          ·rcases lt_or_ge k (16) with hh10|hh10
           ·linarith only[bad,h0,h1,h10,h20,h23,h28,h29,h3,h5,h9,hh0,hh10,hh9]
           ·rcases lt_or_ge w (32) with hh11|hh11
            ·linarith only[bad,h0,h1,h10,h20,h23,h27,h28,h29,h5,hh0,hh10,hh11,hh9]
            ·rcases lt_or_ge u (16) with hh13|hh13
             ·linarith only[bad,h0,h1,h10,h11,h17,h20,h23,h28,h5,h9,hh0,hh10,hh11,hh13,hh9]
             ·rcases lt_or_ge (u/2) (8) with hh14|hh14
              ·linarith only[h19,hh13,hh14]
              ·rcases lt_or_ge k (17) with hh15|hh15
               ·linarith only[bad,h0,h1,h10,h17,h18,h23,h26,h28,h29,h3,h5,h9,hh0,hh14,hh15,hh9]
               ·rcases lt_or_ge ((r-e)/2) (9) with hh16|hh16
                ·linarith only[bad,h0,h1,h10,h12,h20,h23,h28,h29,h30,h9,hh0,hh15,hh16,hh9]
                ·rcases lt_or_ge g (27) with hh17|hh17
                 ·linarith only[bad,h0,h1,h12,h15,h20,h23,h27,h28,h30,h5,h9,hh16,hh17,hh9]
                 ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                  ·linarith only[h13,hh17,hh18]
                  ·rcases lt_or_ge (g/16) (2) with hh21|hh21
                   ·linarith only[h13,h14,hh18,hh21]
                   ·linarith only[bad,h0,h1,h10,h14,h20,h23,h28,h29,h3,h5,h9,hh0,hh21]
       ·rcases lt_or_ge (u/2) (3) with hh6|hh6
        ·linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h23,h27,h28,h4,h9,hh0,hh1,hh3,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·linarith only[bad,h0,h1,h13,h15,h17,h18,h23,h26,h27,h28,h29,h30,h9,hh1,hh3,hh6,hh8]
         ·rcases lt_or_ge (g/16) (1) with hh11|hh11
          ·linarith only[h13,h14,hh11,hh8]
          ·rcases lt_or_ge w (35) with hh12|hh12
           ·linarith only[bad,h0,h1,h10,h20,h23,h27,h28,h29,h30,h9,hh0,hh11,hh12]
           ·rcases lt_or_ge g (27) with hh13|hh13
            ·linarith only[bad,h0,h1,h20,h23,h27,h29,h30,h9,hh0,hh11,hh12,hh13]
            ·rcases lt_or_ge (g/8) (4) with hh14|hh14
             ·linarith only[h13,hh13,hh14]
             ·rcases lt_or_ge i (1) with hh15|hh15
              ·rcases lt_or_ge r (22) with hh16|hh16
               ·linarith only[h10,h13,h27,h28,h30,hh14,hh15,hh16]
               ·rcases lt_or_ge ((r-e)/2) (11) with hh17|hh17
                ·linarith only[h12,h6,hh16,hh17]
                ·rcases lt_or_ge (g/8) (5) with hh18|hh18
                 ·linarith only[bad,h0,h1,h12,h13,h14,h15,h20,h23,h27,h28,h29,h30,h9,hh17,hh18]
                 ·linarith only[bad,h0,h1,h10,h13,h14,h20,h23,h27,h28,h29,h30,h9,hh0,hh18]
              ·linarith only[bad,h1,h10,h13,h14,h20,h23,h27,h28,h29,h3,h9,hh0,hh14,hh15]
end ProximityPrize.SubmissionBinaryLower.T60
