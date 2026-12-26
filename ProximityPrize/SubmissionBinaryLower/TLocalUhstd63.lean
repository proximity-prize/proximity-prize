import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fruhstd63 (mid:Middle69 i v k r e w g a) (ft:Frame j 0 i b v k r e w g a z u n D) (hj:4≤j) (hl : -2≤y) (t : -((e+u)%4)≤y)
  (near:u=0 → 4*((e+n)/4)≤e+y) :
  0 ≤ 36*k+26*r-12*e-4*w-33*g+64*i+15*b-75*v+14*D+22*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have gv:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zv:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) zd
 clear gd zd hj
 norm_num at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ 1*(u-z/1)-k+r-w ∧ 0 ≤ -(1*(u-z/1)-k+r-w) := by omega
  have h15 : 0 ≤ D+(u-z/1)-2*((u-z/1)/2) := by omega
  have h16 : 0 ≤ (u-z/1)-2*((u-z/1)/2) ∧ 0 ≤ 1-(u-z/1)+2*((u-z/1)/2) := by omega
  have h17 : 0 ≤ D+1 := by omega
  have h18 : 0 ≤ 2+y := by omega
  have h19 : 0 ≤ e+(u-z/1)-4*((e+(u-z/1))/4) ∧ 0 ≤ 3-e-(u-z/1)+4*((e+(u-z/1))/4) := by omega
  have h20 : 0 ≤ y+e+(u-z/1)-4*((e+(u-z/1))/4) := by omega
  have h21 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h22 : 0 ≤ r+i-w := by omega
  have h23 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h24 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h26 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  have h28 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ y+e := by omega
  have shift:=mid.shift
  have move69 : 0 ≤ k-a-2*g+2*w ∨ 0 ≤ 2*k-r+2*w := by omega
  have tri:=(or_iff_not_imp_left.mpr (fun h:¬v≠1=>mid.three g0 (by omega)))
  have three69 : 0 ≤ 1-v-1 ∨ 0 ≤ k-1+2*w ∧ 0 ≤ 1-2*w-k ∨ 0 ≤ 2*k-2-r+2*w := by omega
  have avoid:¬(r=1 ∧ w=1):=fun h=>mid.small g0 h.1 h.2
  have small69 : 0 ≤ -r ∨ 0 ≤ r-2 ∨ 0 ≤ -w ∨ 0 ≤ w-2 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((36)*k+(26)*r+(-12)*e+(-4)*w+(-33)*g+(64)*i+(15)*b+(-75)*v+(14)*(1*D)+(22)*y) := by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[h11,h6,h7,hh1]
  ·rcases h23 with h23|h23
   ·rcases lt_or_ge k (2) with hh3|hh3
    ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh4|hh4
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·rcases move69 with move69|move69
       ·linarith only[h10,h11,h14,h19,h21,h3,h4,h8,hh4,hh5,move69]
       ·linarith only[h11,h14,h19,h5,hh4,hh5,move69]
      ·rcases lt_or_ge w (1) with hh7|hh7
       ·rcases lt_or_ge v (1) with hh8|hh8
        ·rcases lt_or_ge ((u-z/1)/2) (-1) with hh9|hh9
         ·linarith only[bad,h11,h14,h16,h17,h18,h2,h21,h23,h8,h9,hh5,hh8,hh9]
         ·linarith only[bad,h0,h11,h14,h15,h18,h2,h21,h5,h9,hh5,hh7,hh8,hh9]
        ·linarith only[h2,h23,h4,h9,hh3,hh8]
       ·linarith only[bad,h11,h14,h17,h18,h19,h2,h21,h3,h5,h9,hh4,hh5,hh7]
     ·rcases h24 with h24|h24
      ·rcases h26 with h26|h26
       ·rcases small69 with small69|small69|small69|small69
        ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h24,h26,hh1,hh4,small69]
        ·linarith only[bad,h0,h18,h2,h21,h24,h26,h6,h9,hh3,small69]
        ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h24,h26,hh1,hh4,small69]
        ·linarith only[bad,h14,h18,h2,h20,h21,h22,h24,h26,h6,h9,hh4,small69]
       ·linarith only[bad,h0,h11,h14,h2,h20,h21,h23,h24,h26,h9,hh1,hh4]
      ·linarith only[bad,h0,h14,h17,h2,h20,h21,h24,h6,h9,hh3,hh4]
    ·rcases h24 with h24|h24
     ·linarith only[bad,h0,h11,h17,h18,h2,h21,h22,h24,h7,hh1,hh3]
     ·rcases h28 with h28|h28|h28
      ·linarith only[bad,h0,h17,h18,h2,h21,h24,h28,h4,h6]
      ·linarith only[bad,h0,h17,h18,h2,h21,h23,h28,h6,h9,hh3]
      ·linarith only[bad,h0,h17,h2,h21,h23,h24,h28,h4,h6,h9]
   ·rcases h26 with h26|h26
    ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh5|hh5
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[h11,h14,h19,h23,hh5,hh6]
      ·linarith only[bad,h0,h11,h14,h18,h19,h2,h21,h26,h4,h5,h9,hh5,hh6]
     ·rcases h24 with h24|h24
      ·rcases small69 with small69|small69|small69|small69
       ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h24,h26,hh1,hh5,small69]
       ·linarith only[bad,h0,h17,h18,h2,h21,h24,h26,h6,h9,small69]
       ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h24,h26,hh1,hh5,small69]
       ·linarith only[bad,h14,h18,h2,h20,h21,h22,h24,h26,h6,h9,hh5,small69]
      ·linarith only[bad,h0,h14,h2,h20,h21,h24,h26,h4,h6,hh5]
    ·rcases move69 with move69|move69
     ·rcases lt_or_ge ((u-z/1)/2) (0) with hh6|hh6
      ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh7|hh7
       ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
        ·linarith only[h11,h14,h19,h23,hh7,hh8]
        ·rcases lt_or_ge w (1) with hh9|hh9
         ·rcases lt_or_ge v (1) with hh10|hh10
          ·rcases lt_or_ge ((u-z/1)/2) (-1) with hh11|hh11
           ·linarith only[bad,h0,h10,h11,h14,h16,h17,h18,h2,h21,h9,hh10,hh11,hh8,move69]
           ·linarith only[bad,h0,h11,h14,h15,h18,h2,h21,h5,h9,hh10,hh11,hh8,hh9]
          ·rcases three69 with three69|three69|three69
           ·linarith only[hh10,three69]
           ·rcases lt_or_ge r (3) with hh12|hh12
            ·linarith only[h14,h16,h2,h4,h9,hh10,hh12,hh6,three69]
            ·linarith only[bad,h0,h14,h17,h18,h19,h2,h21,h4,h9,hh12,hh7,three69]
           ·linarith only[bad,h0,h14,h16,h18,h19,h2,h21,h26,h4,h9,hh6,hh7,three69]
         ·linarith only[bad,h11,h17,h18,h2,h21,h26,h3,h5,h9,hh8,hh9]
       ·linarith only[bad,h0,h10,h11,h14,h16,h2,h20,h21,h26,h6,h9,hh1,hh6,hh7,move69]
      ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh7|hh7
       ·linarith only[h16,h19,h5,hh6,hh7]
       ·rcases h24 with h24|h24
        ·linarith only[bad,h0,h10,h11,h14,h2,h20,h21,h24,h26,h9,hh1,hh7,move69]
        ·linarith only[bad,h0,h14,h15,h2,h20,h21,h24,h26,h4,h6,h9,hh6,hh7]
     ·rcases lt_or_ge ((u-z/1)/2) (0) with hh6|hh6
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·linarith only[h11,h14,h16,h6,hh6,hh7,move69]
       ·rcases h24 with h24|h24
        ·linarith only[bad,h0,h11,h18,h2,h21,h24,h26,h5,h9,hh7,move69]
        ·rcases lt_or_ge v (1) with hh9|hh9
         ·linarith only[bad,h0,h11,h18,h2,h21,h24,h26,hh7,hh9,move69]
         ·rcases three69 with three69|three69|three69
          ·linarith only[hh9,three69]
          ·rcases lt_or_ge r (3) with hh11|hh11
           ·linarith only[h14,h16,h2,h4,h9,hh11,hh6,hh9,three69]
           ·linarith only[bad,h0,h17,h18,h2,h21,h4,h6,hh11,move69,three69]
          ·linarith only[bad,h0,h14,h16,h18,h2,h21,h26,h4,h6,h9,hh6,three69]
      ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh7|hh7
       ·linarith only[h16,h19,h5,hh6,hh7]
       ·rcases h24 with h24|h24
        ·linarith only[bad,h0,h11,h14,h2,h20,h21,h23,h24,h26,h9,hh1,hh7]
        ·linarith only[bad,h0,h14,h15,h2,h20,h21,h24,h26,h4,h6,h9,hh6,hh7]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h19 : 0 ≤ D+1 := by omega
  have h20 : 0 ≤ 2+y := by omega
  have h23 : 0 ≤ g-16 := by omega
  have h26 : 0 ≤ r-g := by omega
  have h27 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((36)*k+(26)*r+(-12)*e+(-4)*w+(-33)*g+(64)*i+(15)*b+(-75)*v+(14)*(1*D)+(22)*y) := by clear * - bad64;omega
  rcases h27 with h27|h27
  ·linarith only[bad,h0,h19,h2,h20,h23,h26,h27,h4,h6,h9]
  ·linarith only[bad,h0,h19,h2,h20,h23,h27,h4,h6,h8,h9]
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
  have h19 : 0 ≤ D+1 := by omega
  have h20 : 0 ≤ 2+y := by omega
  have h23 : 0 ≤ e+n-4*((e+n)/4) ∧ 0 ≤ 3-e-n+4*((e+n)/4) := by omega
  have h24 : 0 ≤ e+y-4*((e+n)/4) := by omega
  have h25 : 0 ≤ g-16 := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h28 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h32 : 0 ≤ 1*n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by omega
  have h33 : 0 ≤ r+i-g+1*D := by omega
  have h34 : 0 ≤ g-1-n-e ∨ 0 ≤ y+e-g+0 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((36)*k+(26)*r+(-12)*e+(-4)*w+(-33)*g+(64)*i+(15)*b+(-75)*v+(14)*(1*D)+(22)*y) := by clear * - bad64;omega
  rcases h32 with h32|h32
  ·linarith only[bad,h0,h10,h19,h2,h20,h23,h24,h25,h28,h3,h32,h6,h9]
  ·rcases lt_or_ge w (3) with hh3|hh3
   ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
    ·linarith only[h12,h6,h7,hh4]
    ·rcases h34 with h34|h34
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[h12,h3,h32,h34,h4,h5,hh6]
      ·rcases h27 with h27|h27
       ·linarith only[bad,h12,h2,h23,h24,h25,h27,h28,h32,h33,h34,h9,hh3,hh6]
       ·rcases lt_or_ge ((r-e)/2) (2) with hh8|hh8
        ·linarith only[bad,h12,h2,h23,h24,h25,h27,h28,h32,h33,h34,h4,hh3,hh8]
        ·linarith only[bad,h0,h12,h2,h23,h24,h25,h28,h32,h33,h4,h6,h9,hh8]
     ·linarith only[bad,h0,h12,h2,h25,h28,h33,h34,h4,h6,h9,hh4]
   ·linarith only[bad,h2,h23,h24,h25,h28,h3,h32,h33,h4,h6,h9,hh3]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ -(g-16*(g/16)) := by omega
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
  have h29 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((36)*k+(26)*r+(-12)*e+(-4)*w+(-33)*g+(64)*i+(15)*b+(-75)*v+(14)*(1*D)+(22)*y) := by clear * - bad64;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[h10,h23,h26,h27,h3,h4,hh0]
  ·rcases lt_or_ge ((r-e)/2) (6) with hh1|hh1
   ·rcases lt_or_ge ((e+u)/4) (5) with hh2|hh2
    ·linarith only[h10,h11,h12,h16,h2,h21,h23,h26,h3,h4,h6,h9,hh1,hh2]
    ·rcases lt_or_ge (g/16) (2) with hh3|hh3
     ·rcases lt_or_ge y (-1) with hh4|hh4
      ·rcases lt_or_ge w (22) with hh5|hh5
       ·rcases h29 with h29|h29
        ·linarith only[bad,h0,h10,h16,h19,h2,h22,h24,h26,h29,h6,hh0,hh2,hh4,hh5]
        ·linarith only[h12,h23,h26,h29,h6,hh1,hh5]
       ·linarith only[bad,h13,h19,h2,h20,h27,h28,h6,h9,hh0,hh3,hh5]
      ·linarith only[bad,h0,h10,h13,h19,h2,h26,h27,h6,h9,hh0,hh3,hh4]
     ·linarith only[h10,h12,h13,h26,h28,h3,h4,h6,hh1,hh3]
   ·rcases lt_or_ge ((e+u)/4) (5) with hh2|hh2
    ·linarith only[bad,h0,h10,h11,h12,h16,h19,h2,h20,h21,h26,h3,h6,h9,hh1,hh2]
    ·rcases lt_or_ge (g/16) (2) with hh3|hh3
     ·linarith only[bad,h0,h12,h13,h16,h19,h2,h20,h22,h24,h27,h4,h9,hh1,hh2,hh3]
     ·linarith only[bad,h0,h10,h13,h19,h2,h20,h26,h27,h28,h6,h9,hh3]
end ProximityPrize.SubmissionBinaryLower.T60
