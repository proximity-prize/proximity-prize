import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fru3hi63 (mid:Middle69 i v k r e w g a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y) :
  0 ≤ 102*k+102*r-126*e-60*w-52*g+328*i-69*b-242*v+22*(2*D)+5*(g-g%16)+80*y:=by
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
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by omega
  have h16 : 0 ≤ D+(u-z/2)-2*((u-z/2)/2) := by omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ 2+y := by omega
  have h20 : 0 ≤ (u-z/2)-4*((u-z/2)/4) ∧ 0 ≤ 3-(u-z/2)+4*((u-z/2)/4) := by omega
  have h21 : 0 ≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0 ≤ y+0 := by omega
  have h22 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h23 : 0 ≤ r+i-w := by omega
  have h24 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h27 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  have h29 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ y := by omega
  have shift:=mid.shift
  have move69 : 0 ≤ k-a-2*g+2*w ∨ 0 ≤ 2*k-r+2*w := by omega
  have tri:=(or_iff_not_imp_left.mpr (fun h:¬v≠1=>mid.three g0 (by omega)))
  have three69 : 0 ≤ 1-v-1 ∨ 0 ≤ k-1+2*w ∧ 0 ≤ 1-2*w-k ∨ 0 ≤ 2*k-2-r+2*w := by omega
  have avoid:¬(r=1 ∧ w=1):=fun h=>mid.small g0 h.1 h.2
  have small69 : 0 ≤ -r ∨ 0 ≤ r-2 ∨ 0 ≤ -w ∨ 0 ≤ w-2 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((102)*k+(102)*r+(-126)*e+(-60)*w+(-52)*g+(328)*i+(-69)*b+(-242)*v+(22)*(2*D)+(5)*(16*(g/16))+(80)*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh1|hh1
  ·linarith only[h13,h22,hh1]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[h11,h6,h7,hh2]
   ·rcases h27 with h27|h27
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge k (3) with hh5|hh5
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh6|hh6
       ·rcases move69 with move69|move69
        ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
         ·linarith only[bad,h10,h11,h15,h19,h20,h22,h27,h3,h6,h8,h9,hh1,hh6,hh8,move69]
         ·linarith only[bad,h0,h1,h11,h15,h19,h20,h22,h25,h27,h6,h9,hh1,hh6,hh8]
        ·linarith only[bad,h0,h1,h15,h19,h20,h22,h25,h27,h6,h9,hh1,hh6,move69]
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh7|hh7
        ·linarith only[h17,h20,hh6,hh7]
        ·rcases lt_or_ge r (1) with hh10|hh10
         ·rcases h21 with h21|h21
          ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h25,h27,hh1,hh10,hh2,hh6]
          ·linarith only[bad,h0,h1,h11,h21,h22,h23,h25,h27,h9,hh1,hh10,hh2]
         ·rcases h21 with h21|h21
          ·rcases lt_or_ge i (1) with hh13|hh13
           ·rcases small69 with small69|small69|small69|small69
            ·linarith only[hh10,small69]
            ·rcases lt_or_ge ((r-e)/2) (1) with hh16|hh16
             ·linarith only[h11,h6,hh16,small69]
             ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h25,h27,h6,hh1,hh16,hh6]
            ·linarith only[h15,h21,hh10,hh5,hh6,small69]
            ·rcases lt_or_ge ((r-e)/2) (1) with hh16|hh16
             ·linarith only[h11,h23,h6,hh13,hh16,small69]
             ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h25,h27,h6,hh1,hh16,hh6]
           ·linarith only[bad,h1,h15,h19,h21,h22,h23,h25,h27,h6,hh1,hh10,hh13,hh6]
          ·rcases small69 with small69|small69|small69|small69
           ·linarith only[hh10,small69]
           ·linarith only[bad,h0,h1,h21,h22,h23,h25,h27,h6,h9,hh1,small69]
           ·linarith only[bad,h0,h1,h15,h17,h21,h22,h25,h27,h6,hh1,hh10,hh7,small69]
           ·linarith only[bad,h0,h1,h21,h22,h23,h25,h27,h6,h9,hh1,small69]
      ·linarith only[bad,h0,h1,h11,h18,h19,h22,h23,h25,h6,hh1,hh2,hh5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[h11,h25,h6,hh5]
      ·linarith only[bad,h0,h1,h11,h19,h22,h25,h27,h4,h6,h9,hh1,hh5]
    ·rcases h24 with h24|h24
     ·rcases lt_or_ge k (2) with hh5|hh5
      ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·rcases move69 with move69|move69
         ·linarith only[h10,h11,h15,h17,h22,h3,h4,h6,h8,hh6,hh7,move69]
         ·linarith only[h11,h15,h17,h6,hh6,hh7,move69]
        ·rcases lt_or_ge r (3) with hh8|hh8
         ·linarith only[bad,h0,h1,h11,h18,h19,h22,h24,h27,h9,hh1,hh7,hh8]
         ·rcases lt_or_ge w (1) with hh9|hh9
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·rcases lt_or_ge (u-z/2) (-1) with hh11|hh11
            ·linarith only[bad,h0,h1,h15,h18,h19,h22,h24,h6,h8,h9,hh1,hh11]
            ·linarith only[bad,h0,h1,h15,h18,h19,h22,h6,hh1,hh10,hh11,hh8,hh9]
           ·linarith only[h2,h24,h4,h9,hh10,hh5]
          ·linarith only[bad,h0,h15,h17,h19,h2,h22,h27,h3,h6,h9,hh1,hh6,hh9]
       ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
        ·linarith only[h17,h20,hh6,hh7]
        ·rcases h21 with h21|h21
         ·linarith only[bad,h1,h11,h15,h19,h21,h22,h23,h27,h4,h6,hh1,hh2,hh5,hh7]
         ·rcases h25 with h25|h25
          ·rcases small69 with small69|small69|small69|small69
           ·linarith only[bad,h0,h1,h11,h21,h22,h24,h27,h8,h9,hh1,hh2,small69]
           ·linarith only[bad,h0,h1,h15,h16,h21,h22,h25,h27,h6,h9,hh1,hh6,small69]
           ·linarith only[bad,h0,h1,h11,h15,h16,h17,h21,h22,h25,h9,hh1,hh2,hh6,small69]
           ·linarith only[bad,h0,h1,h21,h22,h23,h27,h3,h6,h9,hh1,small69]
          ·linarith only[h15,h17,h25,hh5,hh6]
      ·rcases h25 with h25|h25
       ·linarith only[bad,h0,h1,h11,h19,h22,h23,h25,h27,h6,hh1,hh2,hh5]
       ·rcases h29 with h29|h29|h29
        ·linarith only[bad,h0,h1,h19,h22,h25,h27,h29,h4,h6,hh1]
        ·rcases three69 with three69|three69|three69
         ·linarith only[bad,h0,h1,h19,h22,h24,h27,h29,h6,hh1,hh5,three69]
         ·linarith only[h24,hh5,three69]
         ·linarith only[bad,h0,h1,h19,h22,h25,h27,h29,h4,h6,hh1,three69]
        ·linarith only[bad,h0,h1,h22,h24,h25,h27,h29,h6,h9,hh1,hh5]
     ·rcases lt_or_ge ((u-z/2)/2) (0) with hh5|hh5
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[h11,h15,h17,h24,h6,hh5,hh6]
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·rcases lt_or_ge w (1) with hh8|hh8
         ·rcases three69 with three69|three69|three69
          ·rcases lt_or_ge (u-z/2) (-1) with hh10|hh10
           ·linarith only[bad,h0,h1,h15,h18,h19,h22,h24,h6,h9,hh1,hh10,three69]
           ·linarith only[bad,h0,h1,h11,h15,h18,h19,h22,h9,hh1,hh10,hh6,hh8,three69]
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·linarith only[bad,h0,h1,h11,h19,h22,h27,h6,hh1,hh10,hh6,hh8,three69]
           ·rcases lt_or_ge w (0) with hh11|hh11
            ·linarith only[bad,h0,h1,h15,h17,h19,h22,h27,h4,h6,hh1,hh11,hh5,three69]
            ·linarith only[h2,h9,hh10,hh11,hh7,three69]
          ·linarith only[bad,h0,h1,h15,h17,h19,h22,h27,h4,h6,hh1,hh5,hh8,three69]
         ·linarith only[bad,h0,h15,h17,h19,h2,h22,h27,h3,h6,h9,hh1,hh5,hh8]
        ·linarith only[bad,h1,h11,h18,h19,h22,h27,h4,h6,h9,hh1,hh6,hh7]
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh6|hh6
       ·linarith only[h17,h20,hh5,hh6]
       ·rcases h21 with h21|h21
        ·rcases h25 with h25|h25
         ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h25,h27,h6,hh1,hh2,hh6]
         ·linarith only[bad,h0,h1,h15,h19,h21,h22,h25,h27,h4,h6,hh1,hh6]
        ·rcases lt_or_ge k (1) with hh8|hh8
         ·linarith only[bad,h0,h11,h15,h16,h17,h2,h21,h22,h3,h9,hh1,hh2,hh5,hh8]
         ·rcases h25 with h25|h25
          ·linarith only[bad,h0,h1,h11,h21,h22,h23,h25,h27,h6,hh1,hh2,hh8]
          ·linarith only[bad,h0,h1,h15,h16,h21,h22,h25,h27,h4,h6,h9,hh1,hh5]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ 2+y := by omega
  have h25 : 0 ≤ g-8 := by omega
  have h28 : 0 ≤ r-g := by omega
  have h32 : 0 ≤ 2*r+i-w := by omega
  have mlarge:=mid.large
  have large69 : 0 ≤ r+i-w ∨ 0 ≤ r+2*g+2*i-2*w-e ∨ 0 ≤ 8*r+8*g+10*i+4-10*w-4*e := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((102)*k+(102)*r+(-126)*e+(-60)*w+(-52)*g+(328)*i+(-69)*b+(-242)*v+(22)*(2*D)+(5)*(16*(g/16))+(80)*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h14,h25,hh0]
  ·rcases lt_or_ge ((r-e)/2) (4) with hh1|hh1
   ·linarith only[h12,h25,h28,h6,hh1]
   ·rcases lt_or_ge w (10) with hh4|hh4
    ·linarith only[bad,h0,h1,h12,h20,h21,h28,h4,h6,h9,hh0,hh1,hh4]
    ·rcases lt_or_ge (g/8) (2) with hh5|hh5
     ·rcases large69 with large69|large69|large69
      ·linarith only[bad,h0,h1,h13,h20,h21,h4,h6,h9,hh0,hh4,hh5,large69]
      ·linarith only[bad,h0,h1,h12,h13,h20,h21,h4,h6,h9,hh0,hh1,hh5,large69]
      ·linarith only[bad,h0,h1,h12,h13,h20,h21,h4,h6,h9,hh0,hh1,hh5,large69]
     ·linarith only[bad,h0,h1,h13,h14,h20,h21,h28,h32,h4,h6,h9,hh5]
 ·have hn:=hnu un np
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
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h25 : 0 ≤ y+2-n := by omega
  have h26 : 0 ≤ 3-n ∨ 0 ≤ y-3 := by omega
  have h27 : 0 ≤ g-8 := by omega
  have h29 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h30 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h34 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h35 : 0 ≤ r+i-g+2*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((102)*k+(102)*r+(-126)*e+(-60)*w+(-52)*g+(328)*i+(-69)*b+(-242)*v+(22)*(2*D)+(5)*(16*(g/16))+(80)*y) := by clear * - bad64;omega
  rcases h34 with h34|h34
  ·linarith only[bad,h0,h1,h10,h14,h25,h27,h30,h34,h35,h6,h7,h8,h9]
  ·rcases lt_or_ge (g/16) (0) with hh2|hh2
   ·linarith only[h14,h27,hh2]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
    ·linarith only[h12,h6,h7,hh3]
    ·rcases h26 with h26|h26
     ·rcases lt_or_ge ((r-e)/2) (2) with hh5|hh5
      ·linarith only[bad,h1,h12,h25,h26,h27,h30,h34,h35,h4,h6,h9,hh2,hh5]
      ·linarith only[bad,h0,h1,h12,h25,h27,h30,h34,h35,h4,h6,h9,hh2,hh5]
     ·rcases lt_or_ge D (4) with hh6|hh6
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·linarith only[bad,h1,h12,h26,h27,h30,h35,h4,h6,h9,hh2,hh6,hh7]
       ·linarith only[bad,h0,h1,h12,h26,h30,h35,h4,h6,h9,hh2,hh6,hh7]
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·rcases lt_or_ge k (3) with hh8|hh8
        ·rcases lt_or_ge r (1) with hh9|hh9
         ·rcases lt_or_ge g (9) with hh10|hh10
          ·rcases h29 with h29|h29
           ·linarith only[bad,h0,h1,h12,h26,h29,h30,h35,h9,hh10,hh2,hh3,hh9]
           ·linarith only[h12,h29,hh3,hh9]
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·linarith only[h13,hh10,hh11]
           ·rcases h29 with h29|h29
            ·linarith only[bad,h0,h1,h12,h13,h14,h25,h29,h30,h34,h35,h9,hh11,hh3,hh9]
            ·linarith only[h12,h29,hh3,hh9]
         ·rcases lt_or_ge k (1) with hh10|hh10
          ·linarith only[h2,h3,h30,h9,hh10,hh7,hh9]
          ·rcases h33 with h33|h33
           ·rcases lt_or_ge (g/8) (2) with hh12|hh12
            ·linarith only[bad,h0,h1,h13,h26,h30,h33,h6,hh10,hh12,hh2,hh6,hh9]
            ·linarith only[bad,h0,h1,h13,h14,h25,h30,h33,h34,h35,h6,hh10,hh12]
           ·rcases lt_or_ge ((r-e)/2) (1) with hh12|hh12
            ·linarith only[h12,h33,h6,hh12]
            ·rcases lt_or_ge (g/8) (2) with hh13|hh13
             ·linarith only[bad,h0,h1,h12,h13,h26,h30,h6,h9,hh12,hh13,hh2,hh6,hh8]
             ·linarith only[bad,h0,h1,h12,h13,h14,h25,h30,h34,h35,h6,h9,hh12,hh13,hh8]
        ·linarith only[bad,h0,h1,h12,h25,h26,h30,h34,h35,h4,h6,hh2,hh3,hh8]
       ·rcases lt_or_ge w (2) with hh8|hh8
        ·linarith only[bad,h1,h12,h25,h26,h30,h34,h35,h4,h9,hh2,hh3,hh7,hh8]
        ·linarith only[bad,h2,h25,h26,h3,h30,h34,h35,h6,h9,hh2,hh7,hh8]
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
  have bad : 0 ≤ -1-((102)*k+(102)*r+(-126)*e+(-60)*w+(-52)*g+(328)*i+(-69)*b+(-242)*v+(22)*(2*D)+(5)*(16*(g/16))+(80)*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h14,h25,hh0]
  ·rcases h23 with h23|h23
   ·rcases lt_or_ge (u/2) (3) with hh2|hh2
    ·rcases lt_or_ge (u/4) (1) with hh3|hh3
     ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
      ·rcases lt_or_ge i (1) with hh6|hh6
       ·linarith only[h10,h11,h12,h17,h2,h22,h25,h28,h3,h6,h9,hh3,hh5,hh6]
       ·linarith only[bad,h10,h11,h17,h2,h20,h21,h22,h25,h28,h3,h6,h9,hh0,hh3,hh6]
      ·linarith only[bad,h0,h1,h10,h11,h12,h17,h20,h21,h22,h28,h3,h6,h9,hh0,hh3,hh5]
     ·rcases h24 with h24|h24|h24|h24|h24
      ·rcases lt_or_ge r (6) with hh5|hh5
       ·linarith only[bad,h10,h11,h17,h19,h20,h24,h25,h28,h29,h3,h6,h9,hh0,hh2,hh5]
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·linarith only[h12,h6,hh5,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[bad,h0,h1,h12,h13,h20,h24,h29,h4,h6,h9,hh0,hh6,hh7]
         ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h28,h3,h6,h9,hh2,hh7]
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·linarith only[h13,h24,hh5]
       ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h21,h28,h3,h6,h9,hh2,hh5]
      ·linarith only[h23,h24,hh3]
      ·linarith only[h19,h24,hh2,hh3]
      ·linarith only[h23,h24]
    ·rcases lt_or_ge r (6) with hh4|hh4
     ·linarith only[bad,h1,h10,h17,h18,h19,h21,h25,h26,h28,h29,h3,h6,hh0,hh2,hh4]
     ·rcases lt_or_ge k (8) with hh5|hh5
      ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
       ·linarith only[h12,h6,hh4,hh6]
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·rcases h31 with h31|h31
         ·rcases lt_or_ge w (12) with hh9|hh9
          ·linarith only[bad,h0,h1,h12,h13,h17,h18,h19,h21,h26,h31,hh0,hh2,hh4,hh6,hh7,hh9]
          ·linarith only[bad,h0,h1,h12,h13,h17,h18,h19,h21,h26,h30,h31,hh0,hh2,hh6,hh7,hh9]
         ·linarith only[bad,h0,h1,h12,h13,h17,h18,h19,h21,h26,h28,h29,h31,hh0,hh2,hh4,hh6,hh7]
        ·linarith only[bad,h10,h13,h14,h2,h20,h21,h28,h3,h4,h6,h9,hh5,hh7]
      ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
       ·linarith only[h12,h6,hh4,hh6]
       ·rcases lt_or_ge r (7) with hh7|hh7
        ·linarith only[bad,h0,h1,h10,h12,h20,h21,h28,h29,h3,hh0,hh5,hh6,hh7]
        ·rcases lt_or_ge u (7) with hh8|hh8
         ·rcases h31 with h31|h31
          ·linarith only[bad,h0,h1,h10,h11,h17,h18,h21,h28,h31,h6,h9,hh0,hh2,hh5,hh8]
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·linarith only[bad,h0,h1,h13,h17,h18,h19,h21,h26,h28,h29,h31,h6,hh0,hh10,hh2,hh7]
           ·linarith only[bad,h0,h11,h13,h14,h17,h18,h2,h21,h28,h3,h31,h6,h9,hh10,hh2,hh8]
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[bad,h0,h1,h13,h17,h20,h21,h26,h29,h30,h6,hh0,hh7,hh8,hh9]
          ·rcases lt_or_ge (u/4) (3) with hh10|hh10
           ·rcases lt_or_ge e (1) with hh11|hh11
            ·rcases lt_or_ge r (11) with hh12|hh12
             ·linarith only[h10,h13,h28,h29,h3,h4,hh12,hh9]
             ·rcases lt_or_ge ((r-e)/2) (6) with hh13|hh13
              ·linarith only[h12,hh11,hh12,hh13]
              ·rcases lt_or_ge (g/16) (1) with hh15|hh15
               ·linarith only[h13,h14,hh15,hh9]
               ·rcases lt_or_ge (g/8) (3) with hh16|hh16
                ·linarith only[bad,h0,h1,h10,h12,h13,h20,h21,h28,h29,h9,hh11,hh13,hh15,hh16]
                ·linarith only[bad,h0,h10,h11,h13,h17,h2,h20,h21,h22,h28,h3,h9,hh10,hh11,hh15,hh16]
            ·rcases lt_or_ge r (11) with hh12|hh12
             ·linarith only[h10,h13,h28,h29,h3,h4,hh12,hh9]
             ·rcases lt_or_ge (g/16) (1) with hh13|hh13
              ·linarith only[h13,h14,hh13,hh9]
              ·rcases lt_or_ge k (10) with hh14|hh14
               ·linarith only[bad,h10,h13,h2,h20,h21,h28,h3,h6,h9,hh12,hh13,hh14,hh9]
               ·rcases lt_or_ge ((r-e)/2) (6) with hh16|hh16
                ·rcases lt_or_ge (u/2) (5) with hh17|hh17
                 ·linarith only[h10,h11,h12,h13,h17,h19,h28,h6,hh14,hh16,hh17,hh9]
                 ·rcases lt_or_ge k (11) with hh18|hh18
                  ·rcases lt_or_ge i (1) with hh19|hh19
                   ·linarith only[h17,h19,h2,h26,h3,h9,hh12,hh17,hh18,hh19]
                   ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                    ·linarith only[bad,h13,h17,h18,h21,h26,h3,h30,h6,h9,hh12,hh13,hh17,hh18,hh19,hh20]
                    ·linarith only[h10,h12,h13,h2,h28,h3,h4,h6,h9,hh16,hh18,hh20]
                  ·rcases lt_or_ge u (11) with hh19|hh19
                   ·linarith only[h10,h11,h12,h13,h17,h28,h6,hh16,hh18,hh19,hh9]
                   ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                    ·rcases lt_or_ge k (12) with hh22|hh22
                     ·rcases lt_or_ge i (1) with hh23|hh23
                      ·linarith only[h13,h17,h26,h30,hh11,hh12,hh19,hh20,hh22,hh23]
                      ·linarith only[bad,h1,h11,h13,h17,h20,h21,h22,h4,h6,hh10,hh12,hh13,hh18,hh20,hh23]
                     ·rcases h31 with h31|h31
                      ·linarith only[bad,h0,h1,h10,h11,h13,h17,h20,h21,h22,h28,h31,h6,hh10,hh13,hh20,hh22]
                      ·linarith only[h11,h12,h13,h17,h22,h28,h31,h6,hh10,hh16,hh22,hh9]
                    ·linarith only[h10,h12,h13,h28,h3,h30,h4,h6,hh16,hh20]
                ·rcases lt_or_ge (g/8) (3) with hh17|hh17
                 ·linarith only[bad,h0,h1,h12,h13,h20,h21,h29,h4,h6,h9,hh13,hh16,hh17]
                 ·linarith only[bad,h0,h10,h11,h13,h17,h2,h20,h21,h22,h28,h3,h6,h9,hh10,hh13,hh17]
           ·rcases lt_or_ge (g/16) (1) with hh11|hh11
            ·linarith only[bad,h0,h1,h10,h14,h17,h20,h21,h23,h26,h28,h29,h30,h6,hh10,hh11]
            ·rcases lt_or_ge r (13) with hh12|hh12
             ·linarith only[bad,h1,h10,h17,h20,h21,h23,h26,h28,h29,h3,h30,h6,hh10,hh11,hh12]
             ·rcases lt_or_ge (g/8) (3) with hh13|hh13
              ·linarith only[bad,h0,h1,h13,h17,h20,h21,h23,h26,h29,h30,h6,hh10,hh11,hh12,hh13]
              ·rcases lt_or_ge w (31) with hh14|hh14
               ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h4,h6,h9,hh11,hh13,hh14]
               ·rcases lt_or_ge u (15) with hh15|hh15
                ·linarith only[bad,h0,h10,h11,h17,h2,h20,h21,h28,h3,h6,h9,hh11,hh14,hh15]
                ·rcases lt_or_ge (u/2) (8) with hh16|hh16
                 ·rcases lt_or_ge k (15) with hh18|hh18
                  ·linarith only[bad,h10,h13,h2,h20,h21,h28,h3,h4,h6,h9,hh11,hh13,hh18]
                  ·rcases lt_or_ge r (17) with hh19|hh19
                   ·linarith only[h10,h11,h13,h17,h19,h28,hh13,hh16,hh18,hh19]
                   ·rcases lt_or_ge k (16) with hh20|hh20
                    ·linarith only[bad,h10,h17,h2,h20,h21,h26,h28,h3,h6,h9,hh11,hh15,hh19,hh20]
                    ·rcases lt_or_ge v (1) with hh21|hh21
                     ·rcases lt_or_ge ((r-e)/2) (9) with hh22|hh22
                      ·linarith only[bad,h0,h1,h10,h11,h12,h17,h19,h20,h21,h28,h6,hh11,hh16,hh20,hh21,hh22]
                      ·linarith only[bad,h0,h1,h10,h11,h12,h17,h19,h20,h21,h28,h3,h6,h9,hh11,hh16,hh22]
                     ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h21,h28,h6,h9,hh11,hh14,hh16,hh21]
                 ·rcases lt_or_ge (u/4) (4) with hh17|hh17
                  ·linarith only[h19,h22,hh16,hh17]
                  ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                   ·linarith only[bad,h0,h1,h10,h13,h17,h18,h21,h23,h26,h28,h29,h30,h6,hh11,hh16,hh17,hh18]
                   ·rcases lt_or_ge w (42) with hh19|hh19
                    ·linarith only[bad,h0,h1,h10,h13,h14,h20,h21,h28,h4,h6,h9,hh18,hh19]
                    ·rcases lt_or_ge r (22) with hh20|hh20
                     ·linarith only[bad,h1,h10,h13,h14,h20,h21,h28,h29,h3,h6,h9,hh18,hh20]
                     ·rcases lt_or_ge ((r-e)/2) (11) with hh21|hh21
                      ·linarith only[h12,h6,hh20,hh21]
                      ·rcases lt_or_ge (g/16) (2) with hh22|hh22
                       ·linarith only[bad,h0,h1,h12,h14,h20,h21,h29,h6,h9,hh19,hh21,hh22]
                       ·rcases lt_or_ge k (23) with hh23|hh23
                        ·linarith only[bad,h0,h10,h12,h2,h20,h21,h28,h3,h6,h9,hh21,hh22,hh23]
                        ·rcases lt_or_ge (g/8) (5) with hh24|hh24
                         ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h29,h6,h9,hh22,hh23,hh24]
                         ·rcases lt_or_ge k (27) with hh25|hh25
                          ·linarith only[bad,h10,h13,h2,h20,h21,h28,h29,h3,h6,h9,hh22,hh24,hh25]
                          ·rcases lt_or_ge (g/8) (6) with hh26|hh26
                           ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h29,h6,h9,hh22,hh25,hh26]
                           ·linarith only[bad,h0,h1,h10,h13,h14,h20,h21,h28,h29,h30,h6,h9,hh26]
   ·rcases lt_or_ge (u/4) (2) with hh2|hh2
    ·rcases lt_or_ge (g/8) (2) with hh3|hh3
     ·rcases lt_or_ge k (8) with hh4|hh4
      ·rcases lt_or_ge (u/2) (3) with hh5|hh5
       ·rcases h27 with h27|h27
        ·rcases lt_or_ge r (6) with hh7|hh7
         ·rcases h24 with h24|h24|h24|h24|h24
          ·linarith only[bad,h10,h11,h17,h19,h20,h24,h25,h28,h29,h3,h6,h9,hh0,hh5,hh7]
          ·linarith only[h10,h24,h28,h29,h3,h4,hh7]
          ·linarith only[bad,h10,h11,h14,h17,h2,h20,h23,h24,h25,h28,h3,h6,h9,hh7]
          ·rcases lt_or_ge (u/4) (1) with hh9|hh9
           ·linarith only[h10,h11,h17,h2,h22,h25,h28,h3,h4,h9,hh7,hh9]
           ·linarith only[h19,h24,hh5,hh9]
          ·linarith only[h10,h11,h17,h2,h24,h25,h28,h3,h4,h9,hh2,hh7]
         ·rcases lt_or_ge ((r-e)/2) (3) with hh8|hh8
          ·linarith only[h12,h6,hh7,hh8]
          ·rcases lt_or_ge k (6) with hh9|hh9
           ·rcases lt_or_ge w (11) with hh10|hh10
            ·rcases lt_or_ge u (5) with hh11|hh11
             ·rcases lt_or_ge k (5) with hh12|hh12
              ·linarith only[bad,h10,h12,h2,h20,h23,h25,h28,h3,h6,h9,hh0,hh12,hh8]
              ·rcases lt_or_ge (u/2) (2) with hh13|hh13
               ·linarith only[bad,h0,h1,h10,h11,h13,h17,h19,h20,h23,h27,h28,h6,hh0,hh12,hh13,hh3]
               ·linarith only[bad,h0,h1,h12,h13,h17,h18,h23,h26,h6,h9,hh0,hh11,hh13,hh3,hh8,hh9]
             ·linarith only[h17,h26,hh10,hh11,hh7,hh9]
            ·linarith only[bad,h12,h13,h2,h20,h23,h3,h6,h9,hh0,hh10,hh3,hh8,hh9]
           ·linarith only[bad,h0,h1,h11,h12,h13,h17,h19,h20,h23,h27,h6,hh0,hh3,hh5,hh8,hh9]
        ·rcases h31 with h31|h31
         ·rcases lt_or_ge ((r-e)/2) (3) with hh9|hh9
          ·rcases h24 with h24|h24|h24|h24|h24
           ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h24,h25,h28,h3,h6,h9,hh0,hh5,hh9]
           ·linarith only[h10,h11,h12,h17,h19,h2,h24,h28,h3,h4,h6,h9,hh5,hh9]
           ·linarith only[bad,h10,h11,h12,h17,h2,h20,h23,h24,h25,h28,h3,h6,h9,hh0,hh9]
           ·rcases lt_or_ge (u/4) (1) with hh11|hh11
            ·linarith only[h10,h11,h12,h17,h2,h22,h25,h28,h3,h4,h6,h9,hh11,hh9]
            ·linarith only[h19,h24,hh11,hh5]
           ·linarith only[h10,h11,h12,h17,h2,h24,h25,h28,h3,h4,h6,h9,hh2,hh9]
          ·rcases lt_or_ge w (12) with hh10|hh10
           ·rcases lt_or_ge k (5) with hh11|hh11
            ·linarith only[bad,h10,h12,h2,h20,h23,h25,h28,h3,h6,h9,hh0,hh11,hh9]
            ·rcases lt_or_ge w (10) with hh12|hh12
             ·linarith only[bad,h0,h1,h10,h12,h20,h23,h28,h31,h6,hh0,hh11,hh12,hh9]
             ·rcases lt_or_ge (u/2) (2) with hh13|hh13
              ·linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h23,h6,h9,hh0,hh11,hh12,hh13,hh3]
              ·rcases lt_or_ge u (5) with hh14|hh14
               ·linarith only[bad,h0,h1,h11,h12,h13,h17,h18,h23,h31,h6,h9,hh0,hh13,hh14,hh3,hh9]
               ·linarith only[bad,h0,h1,h12,h13,h17,h20,h23,h26,h27,h31,hh0,hh10,hh14,hh3,hh9]
           ·linarith only[bad,h0,h11,h13,h17,h19,h2,h20,h23,h3,h6,h9,hh0,hh10,hh3,hh5]
         ·rcases h24 with h24|h24|h24|h24|h24
          ·rcases lt_or_ge ((r-e)/2) (3) with hh9|hh9
           ·linarith only[bad,h11,h12,h17,h19,h20,h24,h25,h28,h3,h30,h31,h6,h9,hh0,hh5,hh9]
           ·linarith only[bad,h0,h1,h11,h12,h13,h17,h19,h20,h24,h28,h31,h6,h9,hh0,hh3,hh5,hh9]
          ·linarith only[h13,h24,hh3]
          ·linarith only[bad,h0,h11,h17,h2,h20,h23,h24,h25,h28,h3,h31,h6,h9,hh0]
          ·rcases lt_or_ge (u/4) (1) with hh9|hh9
           ·linarith only[bad,h0,h11,h17,h2,h20,h22,h23,h25,h28,h3,h31,h6,h9,hh0,hh9]
           ·linarith only[h19,h24,hh5,hh9]
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·linarith only[bad,h0,h11,h17,h19,h2,h20,h23,h25,h28,h3,h31,h6,h9,hh0,hh9]
           ·linarith only[bad,h0,h11,h17,h18,h2,h23,h24,h25,h28,h3,h31,h6,h9,hh0,hh2,hh9]
       ·rcases lt_or_ge w (11) with hh6|hh6
        ·linarith only[h10,h17,h19,h25,h26,h28,hh4,hh5,hh6]
        ·rcases lt_or_ge r (6) with hh7|hh7
         ·linarith only[bad,h1,h10,h17,h18,h19,h23,h26,h28,h29,h3,h6,hh0,hh5,hh6,hh7]
         ·rcases lt_or_ge v (1) with hh8|hh8
          ·linarith only[bad,h0,h1,h13,h17,h18,h19,h23,h26,h30,h6,hh0,hh3,hh5,hh7,hh8]
          ·linarith only[h17,h19,h2,h26,h29,h4,h9,hh4,hh5,hh8]
      ·linarith only[bad,h0,h1,h13,h20,h23,h29,h4,h6,h9,hh0,hh3,hh4]
     ·linarith only[bad,h0,h10,h11,h13,h14,h17,h2,h20,h22,h23,h28,h3,h6,h9,hh2,hh3]
    ·rcases lt_or_ge (u/2) (4) with hh3|hh3
     ·linarith only[h19,h22,hh2,hh3]
     ·rcases lt_or_ge r (8) with hh4|hh4
      ·linarith only[bad,h1,h10,h17,h18,h19,h23,h26,h28,h29,h3,h30,h6,hh0,hh3,hh4]
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·linarith only[bad,h0,h1,h13,h17,h18,h19,h23,h26,h29,h30,h6,hh0,hh3,hh4,hh5]
       ·rcases lt_or_ge r (11) with hh6|hh6
        ·linarith only[h10,h13,h28,h29,h3,h4,hh5,hh6]
        ·rcases lt_or_ge (g/16) (1) with hh7|hh7
         ·linarith only[h13,h14,hh5,hh7]
         ·rcases lt_or_ge w (21) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h13,h20,h23,h28,h29,h6,h9,hh5,hh7,hh8]
          ·rcases lt_or_ge u (10) with hh10|hh10
           ·linarith only[bad,h0,h10,h11,h17,h2,h20,h23,h28,h3,h6,h9,hh10,hh7,hh8]
           ·rcases lt_or_ge (u/2) (5) with hh11|hh11
            ·linarith only[h19,hh10,hh11]
            ·rcases lt_or_ge k (11) with hh12|hh12
             ·linarith only[bad,h10,h17,h18,h2,h23,h26,h28,h3,h6,h9,hh11,hh12,hh6,hh7,hh8]
             ·rcases lt_or_ge u (11) with hh13|hh13
              ·linarith only[bad,h0,h1,h10,h11,h17,h18,h23,h28,h6,h9,hh11,hh12,hh13,hh7,hh8]
              ·rcases lt_or_ge w (22) with hh14|hh14
               ·linarith only[bad,h0,h1,h10,h17,h20,h23,h26,h28,h29,h6,hh13,hh14,hh6,hh7]
               ·rcases lt_or_ge g (17) with hh15|hh15
                ·rcases h31 with h31|h31
                 ·linarith only[bad,h0,h1,h17,h20,h23,h26,h30,h31,h6,hh13,hh14,hh15,hh7]
                 ·linarith only[bad,h1,h17,h20,h23,h26,h28,h29,h30,h31,h6,hh13,hh14,hh15,hh7]
                ·rcases lt_or_ge (g/8) (3) with hh16|hh16
                 ·linarith only[h13,hh15,hh16]
                 ·rcases lt_or_ge w (32) with hh17|hh17
                  ·linarith only[bad,h0,h1,h10,h13,h20,h23,h28,h29,h6,h9,hh16,hh17,hh7]
                  ·rcases lt_or_ge ((r-e)/2) (8) with hh18|hh18
                   ·linarith only[bad,h1,h10,h12,h20,h23,h28,h29,h3,h6,h9,hh17,hh18,hh7]
                   ·rcases lt_or_ge g (25) with hh19|hh19
                    ·linarith only[bad,h0,h1,h12,h20,h23,h29,h6,h9,hh17,hh18,hh19,hh7]
                    ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                     ·linarith only[h13,hh19,hh20]
                     ·rcases lt_or_ge r (22) with hh21|hh21
                      ·linarith only[bad,h1,h10,h13,h14,h20,h23,h28,h29,h3,h6,h9,hh20,hh21]
                      ·rcases lt_or_ge ((r-e)/2) (11) with hh22|hh22
                       ·linarith only[h12,h6,hh21,hh22]
                       ·rcases lt_or_ge (g/8) (5) with hh23|hh23
                        ·linarith only[bad,h0,h1,h10,h12,h13,h14,h20,h23,h28,h29,h6,h9,hh22,hh23]
                        ·linarith only[bad,h0,h1,h10,h13,h14,h20,h23,h28,h29,h30,h6,h9,hh23]
end ProximityPrize.SubmissionBinaryLower.T60
