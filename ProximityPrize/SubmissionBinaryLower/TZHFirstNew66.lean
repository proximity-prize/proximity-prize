import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzhfirstnew66 (pol : g = 0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (ft:Frame j 0 i b v k r e w g a z u n D)
  (hj:7≤j)
  (tw:(e+u)%4≤1) (hb:128≤h) (lower:g≤0∨h≤g) (upper:g≤h∨2*h≤g)
  (hh:4*d=h) (cn:0≤c) (cg:g-h≤c)
  (yl:-((e+u)%2)≤y) (pay:g=h → g+d+2≤e+u → g+2*d≤y+e+u) :
  0≤15*k+22*r-9*e-9*w-13*g+40*i+7*b-45*v+13*D+1*c+2*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have g16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul] at ord cs
 clear gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hyp67:=pol g0
  have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h7 : 0≤r := by clear * - rn;omega
  have h8 : 0≤k+i := by clear * - ki;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤r-e := by clear * - rn er en eu;omega
  have h15 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h19 : 0≤(k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord z4;omega
  have h22 : 0≤c := by omega
  have h24 : 0≤(k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h25 : 0≤y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  have h26 : 0≤y+1 := by omega
  have h27 : 0≤g ∧ 0≤-(g) := by omega
  have h29 : 0≤r+i-w := by omega
  have h31 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by omega
  have h33 : 0≤D+(k-r+w) ∨ 0≤D-(k-r+w) := by omega
  by_contra! bad64
  have bad : 0≤-1-(15*k+22*r-9*e-9*w-13*g+40*i+7*b-45*v+13*D+1*c+2*y) := by clear * - bad64;omega
  rcases h31 with h31|h31
  ·rcases lt_or_ge k (1) with hh2|hh2
   ·rcases lt_or_ge w (-1) with hh3|hh3
    ·linarith only[bad,h0,h11,h18,h2,h22,h26,h27,h31,h7,h8,hh3]
    ·rcases lt_or_ge (k-r+w) (-1) with hh4|hh4
     ·linarith only[bad,h0,h11,h15,h18,h2,h22,h26,h27,h31,h8,hh3,hh4]
     ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh5|hh5
      ·linarith only[h19,h5,hh4,hh5]
      ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh6|hh6
       ·linarith only[h19,h24,hh5,hh6]
       ·rcases h33 with h33|h33
        ·linarith only[bad,h11,h15,h2,h22,h25,h27,h29,h31,h33,h7,h9,hh2,hh6]
        ·linarith only[bad,h0,h11,h15,h2,h22,h24,h25,h27,h31,h33,h9,hh6]
   ·linarith only[bad,h0,h11,h18,h2,h22,h26,h27,h29,h31,h7,hh2]
  ·linarith only[bad,h0,h18,h2,h22,h26,h27,h31,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h22 : 0≤c := by omega
  have h26 : 0≤g-128 := by omega
  have h29 : 0≤y+1 := by omega
  have h33 : 0≤r-g := by omega
  have h37 : 0≤2*r+i-w := by omega
  by_contra! bad64
  have bad : 0≤-1-(15*k+22*r-9*e-9*w-13*g+40*i+7*b-45*v+13*D+1*c+2*y) := by clear * - bad64;omega
  linarith only[bad,h0,h18,h2,h22,h26,h29,h33,h37,h4,h6,h9]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h3 : 0≤v := by clear * - vn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤r-e := by clear * - rn er en eu;omega
  have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by omega
  have h22 : 0≤c := by omega
  have h27 : 0≤(k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h28 : 0≤y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  have h29 : 0≤y+1 := by omega
  have h32 : 0≤-v ∨ 0≤e-1 := by omega
  have h33 : 0≤k-r+w ∧ 0≤-(k-r+w) := by omega
  have h35 : 0≤-v ∨ 0≤r-2 := by omega
  have h37 : 0≤r+i-g+D := by change g-D ≤ r+i at lg;omega
  by_contra! bad64
  have bad : 0≤-1-(15*k+22*r-9*e-9*w-13*g+40*i+7*b-45*v+13*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge ((k-r+w+e)/2) (0) with hh2|hh2
  ·linarith only[h15,h27,h33,h5,hh2]
  ·rcases h32 with h32|h32
   ·rcases lt_or_ge w (1) with hh4|hh4
    ·linarith only[bad,h0,h11,h15,h2,h22,h28,h32,h37,h9,hh2,hh4]
    ·rcases lt_or_ge i (1) with hh5|hh5
     ·linarith only[bad,h2,h22,h29,h3,h33,h37,h6,h9,hh4,hh5]
     ·linarith only[bad,h11,h2,h22,h29,h32,h33,h37,h6,h9,hh5]
   ·rcases lt_or_ge i (1) with hh5|hh5
    ·rcases lt_or_ge k (3) with hh6|hh6
     ·rcases lt_or_ge k (1) with hh7|hh7
      ·linarith only[h11,h2,h3,h32,h33,h9,hh5,hh7]
      ·rcases h35 with h35|h35
       ·linarith only[bad,h0,h2,h22,h29,h33,h35,h37,h6,hh7]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
        ·linarith only[h12,h35,h6,hh9]
        ·linarith only[bad,h12,h2,h22,h29,h32,h33,h37,h9,hh5,hh6,hh9]
     ·linarith only[bad,h0,h2,h22,h29,h33,h37,h4,h6,hh6]
    ·linarith only[bad,h11,h2,h22,h29,h33,h37,h4,h6,h9,hh5]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h3 : 0≤v := by clear * - vn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤a := by clear * - an;omega
  have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by omega
  have h16 : 0≤D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord z4;omega
  have h17 : 0≤(k-r+w)-2*((k-r+w)/2) ∧ 0≤1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h19 : 0≤(k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord z4;omega
  have h20 : 0≤h-128 := by omega
  have h21 : 0≤4*d-h ∧ 0≤-(4*d-h) := by omega
  have h22 : 0≤c := by omega
  have h23 : 0≤c+h-g := by omega
  have h25 : 0≤g-h := by omega
  have h26 : 0≤g-128 := by omega
  have h27 : 0≤(k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h28 : 0≤y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  have h29 : 0≤y+1 := by omega
  have h30 : 0≤g-2*h ∨ 0≤g+d+1-e-(k-r+w) ∨ 0≤y+(k-r+w)+e-g-2*d := by omega
  have h33 : 0≤w-2*g-a+r ∧ 0≤-(w-2*g-a+r) := by omega
  have h34 : 0≤2*r+i-4*v-w := by omega
  have h35 : 0≤4*g+4*r-2*e+5*i+2-5*w := by omega
  by_contra! bad64
  have bad : 0≤-1-(15*k+22*r-9*e-9*w-13*g+40*i+7*b-45*v+13*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge (((k-r+w+e)/2)-2*((k-r+w+e)/4)) (0) with hh0|hh0
  ·linarith only[h19,h27,hh0]
  ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (7) with hh1|hh1
   ·rcases h30 with h30|h30|h30
    ·linarith only[bad,h0,h10,h18,h2,h20,h23,h29,h30,h33,h34,h35,h6,h9]
    ·linarith only[bad,h10,h15,h18,h19,h2,h21,h22,h25,h26,h28,h3,h30,h33,h5,h9,hh0,hh1]
    ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (2) with hh3|hh3
     ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (0) with hh8|hh8
      ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (-1) with hh10|hh10
       ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (-1) with hh11|hh11
        ·linarith only[bad,h10,h15,h18,h19,h2,h21,h23,h3,h30,h33,h34,h35,h6,hh11]
        ·linarith only[bad,h0,h15,h18,h19,h2,h21,h23,h30,h34,h35,h6,hh10,hh11]
       ·linarith only[bad,h10,h15,h18,h19,h2,h21,h23,h3,h30,h33,h34,h6,hh10,hh8]
      ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (0) with hh9|hh9
       ·linarith only[h12,h6,hh8,hh9]
       ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (1) with hh10|hh10
        ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh11|hh11
         ·linarith only[h12,h17,h19,hh10,hh11,hh9]
         ·linarith only[bad,h0,h10,h12,h15,h16,h2,h21,h23,h3,h30,h33,h34,hh10,hh11,hh9]
        ·rcases lt_or_ge (i) (1) with hh11|hh11
         ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (1) with hh13|hh13
          ·rcases lt_or_ge (w-4*((k-r+w+e)/4)) (1) with hh14|hh14
           ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (1) with hh15|hh15
            ·rcases lt_or_ge (v) (1) with hh16|hh16
             ·linarith only[bad,h0,h15,h18,h2,h21,h23,h30,h6,h9,hh10,hh14,hh15,hh16]
             ·linarith only[bad,h0,h10,h12,h15,h18,h19,h2,h21,h23,h30,h33,h34,h6,hh13,hh16]
            ·linarith only[h10,h12,h33,h6,hh13,hh14,hh15]
           ·linarith only[h12,h15,h19,h2,h3,h9,hh11,hh13,hh14]
          ·linarith only[bad,h0,h10,h12,h15,h18,h2,h21,h23,h30,h33,h34,h5,h9,hh13,hh3]
         ·linarith only[bad,h15,h18,h19,h2,h21,h23,h30,h4,h6,h9,hh10,hh11,hh3]
     ·linarith only[bad,h0,h10,h15,h18,h19,h2,h21,h23,h3,h30,h33,h5,h9,hh3]
   ·rcases lt_or_ge (k-2*((k-r+w+e)/4)) (4) with hh2|hh2
    ·rcases h30 with h30|h30|h30
     ·linarith only[bad,h0,h10,h15,h18,h19,h2,h20,h23,h29,h30,h33,h6,h9,hh1,hh2]
     ·linarith only[bad,h0,h10,h15,h18,h2,h21,h22,h25,h26,h29,h3,h30,h33,h5,h9]
     ·linarith only[bad,h0,h10,h15,h18,h19,h2,h21,h23,h30,h33,h6,h9,hh1,hh2]
    ·rcases h30 with h30|h30|h30
     ·linarith only[bad,h0,h10,h15,h18,h19,h2,h20,h23,h29,h30,h33,h4,h6,h9,hh1]
     ·linarith only[bad,h0,h10,h15,h18,h19,h2,h21,h22,h25,h26,h29,h30,h33,h5,h9,hh2]
     ·linarith only[bad,h0,h10,h15,h18,h19,h2,h21,h23,h30,h33,h4,h6,h9,hh1]
end ProximityPrize.SubmissionBinaryLower.T60
