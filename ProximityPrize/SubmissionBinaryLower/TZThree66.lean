import ProximityPrize.SubmissionBinaryLower.TZH4New66

set_option Elab.async false
section Batch68TZHFirstNew66
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzhfirstnew66 (ft:Frame j 0 i b v k r e w g a z u n D)
  (hj:7≤j)
  (tw:(e+u)%4≤1) (hb:128≤h) (lower:g≤0∨h≤g) (upper:g≤h∨2*h≤g)
  (hh:4*d=h) (cn:0≤c) (cg:g-h≤c)
  (yl:-((e+u)%2)≤y) (pay:g=h → g+d+2≤e+u → g+2*d≤y+e+u) :
  0≤81*k+102*r-41*e-48*w-61*g+190*i+45*b-222*v+61*D+7*c+20*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have g16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) gd
 have g128:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ hj) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 clear gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h31 : 0≤r+i-w := by omega
  have h33 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by omega
  have h35 : 0≤D+(k-r+w) ∨ 0≤D-(k-r+w) := by clear * - zl;omega
  by_contra! bad64
  have bad : 0≤-1-(81*k+102*r-41*e-48*w-61*g+190*i+45*b-222*v+61*D+7*c+20*y) := by clear * - bad64;omega
  rcases h33 with h33|h33
  ·rcases lt_or_ge k (1) with hh2|hh2
   ·rcases lt_or_ge w (-1) with hh3|hh3
    ·linarith only[bad,h0,h11,h18,h2,h22,h26,h27,h33,h7,h8,hh3]
    ·rcases lt_or_ge (k-r+w) (-1) with hh4|hh4
     ·linarith only[bad,h0,h11,h15,h18,h2,h22,h26,h27,h33,h8,hh3,hh4]
     ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh5|hh5
      ·linarith only[h19,h5,hh4,hh5]
      ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh6|hh6
       ·linarith only[h19,h24,hh5,hh6]
       ·rcases h35 with h35|h35
        ·linarith only[bad,h11,h15,h2,h22,h25,h27,h31,h33,h35,h7,h9,hh2,hh6]
        ·linarith only[bad,h0,h11,h15,h2,h22,h24,h25,h27,h33,h35,h9,hh6]
   ·linarith only[bad,h0,h11,h18,h2,h22,h26,h27,h31,h33,h7,hh2]
  ·linarith only[bad,h0,h18,h2,h22,h26,h27,h33,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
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
  have bad : 0≤-1-(81*k+102*r-41*e-48*w-61*g+190*i+45*b-222*v+61*D+7*c+20*y) := by clear * - bad64;omega
  linarith only[bad,h0,h18,h2,h22,h26,h29,h33,h37,h4,h6,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h37 : 0≤r+i-g+D := by omega
  by_contra! bad64
  have bad : 0≤-1-(81*k+102*r-41*e-48*w-61*g+190*i+45*b-222*v+61*D+7*c+20*y) := by clear * - bad64;omega
  rcases lt_or_ge ((k-r+w+e)/2) (0) with hh2|hh2
  ·linarith only[h15,h27,h33,h5,hh2]
  ·rcases lt_or_ge k (1) with hh5|hh5
   ·rcases h35 with h35|h35
    ·rcases lt_or_ge r (1) with hh7|hh7
     ·linarith only[bad,h11,h15,h2,h22,h28,h33,h35,h37,h9,hh2,hh7]
     ·rcases lt_or_ge i (1) with hh8|hh8
      ·linarith only[h2,h3,h33,h9,hh5,hh7,hh8]
      ·rcases lt_or_ge k (0) with hh9|hh9
       ·linarith only[h2,h3,h33,h4,h9,hh7,hh9]
       ·linarith only[bad,h2,h22,h29,h33,h35,h37,h6,h9,hh8,hh9]
    ·linarith only[bad,h2,h22,h29,h33,h35,h37,h4,h6,h9,hh5]
   ·rcases h32 with h32|h32
    ·linarith only[bad,h0,h2,h22,h29,h32,h33,h37,h6,h9,hh5]
    ·rcases h35 with h35|h35
     ·linarith only[bad,h0,h2,h22,h29,h33,h35,h37,h6,h9,hh5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
      ·linarith only[h12,h35,h6,hh8]
      ·rcases lt_or_ge k (3) with hh9|hh9
       ·linarith only[bad,h12,h2,h22,h29,h32,h33,h37,h4,h9,hh8,hh9]
       ·linarith only[bad,h0,h2,h22,h29,h33,h37,h4,h6,h9,hh9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h24 : 0≤g-h ∧ 0≤h-g ∨ 0≤g-2*h := by omega
  have h25 : 0≤g-h := by omega
  have h26 : 0≤g-128 := by omega
  have h27 : 0≤(k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h29 : 0≤y+1 := by omega
  have h30 : 0≤g-2*h ∨ 0≤g+d+1-e-(k-r+w) ∨ 0≤y+(k-r+w)+e-g-2*d := by omega
  have h32 : 0≤-v ∨ 0≤e-1 := by omega
  have h34 : 0≤128-g ∨ 0≤g-128 ∧ 0≤256-g ∧ 0≤g-256 ∨ 0≤g-384 := by clear * - g128;omega
  have h35 : 0≤w-2*g-a+r ∧ 0≤-(w-2*g-a+r) := by omega
  have h36 : 0≤2*r+i-4*v-w := by omega
  have h37 : 0≤4*g+4*r-2*e+5*i+2-5*w := by omega
  by_contra! bad64
  have bad : 0≤-1-(81*k+102*r-41*e-48*w-61*g+190*i+45*b-222*v+61*D+7*c+20*y) := by clear * - bad64;omega
  rcases lt_or_ge ((k-r+w)/2) (80) with hh0|hh0
  ·linarith only[bad,h0,h10,h15,h17,h18,h2,h22,h26,h29,h3,h35,h6,h9,hh0]
  ·rcases lt_or_ge k (84) with hh1|hh1
   ·rcases h30 with h30|h30|h30
    ·linarith only[bad,h10,h18,h2,h20,h23,h29,h3,h30,h35,h4,h6,h9,hh1]
    ·rcases lt_or_ge ((r-e)/2) (45) with hh3|hh3
     ·linarith only[bad,h10,h12,h15,h16,h2,h21,h22,h25,h29,h3,h30,h35,h4,h6,h9,hh0,hh3]
     ·linarith only[bad,h10,h12,h18,h2,h22,h29,h3,h35,h4,h5,h9,hh1,hh3]
    ·linarith only[bad,h10,h15,h18,h2,h20,h21,h23,h26,h3,h30,h35,h4,h6,h9,hh1]
   ·rcases lt_or_ge (k-r+w) (161) with hh2|hh2
    ·linarith only[bad,h0,h10,h15,h16,h2,h22,h26,h29,h35,h6,h9,hh0,hh1,hh2]
    ·rcases h32 with h32|h32
     ·rcases lt_or_ge ((k-r+w)/2) (81) with hh5|hh5
      ·linarith only[bad,h0,h10,h15,h17,h18,h2,h22,h29,h32,h35,h6,h9,hh1,hh5]
      ·rcases lt_or_ge ((k-r+w+e)/4) (41) with hh6|hh6
       ·linarith only[h17,h19,h5,hh5,hh6]
       ·rcases lt_or_ge ((k-r+w+e)/2) (82) with hh7|hh7
        ·linarith only[h19,h27,hh6,hh7]
        ·rcases h30 with h30|h30|h30
         ·linarith only[bad,h0,h10,h18,h2,h20,h23,h29,h30,h35,h36,h37,h6,h9]
         ·rcases h34 with h34|h34|h34
          ·linarith only[h21,h25,h27,h30,h34,hh7]
          ·linarith only[bad,h0,h10,h15,h18,h2,h21,h22,h25,h29,h3,h30,h34,h35,h5,h9]
          ·linarith only[bad,h0,h10,h15,h18,h2,h21,h22,h25,h29,h3,h30,h34,h35,h5,h9]
         ·rcases lt_or_ge ((k-r+w)/2) (85) with hh10|hh10
          ·linarith only[bad,h0,h10,h15,h17,h18,h2,h20,h21,h23,h26,h3,h30,h35,h6,h9,hh10]
          ·rcases h24 with h24|h24
           ·rcases lt_or_ge (k-r+w) (171) with hh13|hh13
            ·linarith only[bad,h0,h10,h15,h16,h2,h20,h21,h23,h26,h3,h30,h35,h6,h9,hh10,hh13]
            ·rcases lt_or_ge r (86) with hh14|hh14
             ·linarith only[bad,h10,h15,h18,h2,h20,h21,h23,h26,h3,h30,h35,h36,h6,hh13,hh14]
             ·rcases lt_or_ge ((r-e)/2) (43) with hh15|hh15
              ·linarith only[h12,h6,hh14,hh15]
              ·rcases h34 with h34|h34|h34
               ·linarith only[bad,h0,h12,h15,h18,h2,h21,h23,h24,h30,h32,h34,h37,h9,hh14,hh15]
               ·rcases lt_or_ge ((k-r+w+e)/4) (86) with hh17|hh17
                ·linarith only[bad,h0,h10,h15,h18,h19,h2,h21,h23,h24,h3,h30,h34,h35,h36,h9,hh17]
                ·linarith only[bad,h0,h10,h15,h18,h19,h2,h21,h23,h24,h30,h34,h35,h36,h37,h6,hh17]
               ·linarith only[bad,h0,h10,h15,h18,h2,h21,h23,h24,h30,h34,h35,h36,h37,h6,h9]
           ·linarith only[bad,h0,h10,h18,h2,h20,h23,h24,h29,h35,h36,h37,h6,h9]
     ·rcases h30 with h30|h30|h30
      ·linarith only[bad,h0,h10,h18,h2,h20,h23,h29,h30,h35,h36,h37,h6,h9]
      ·rcases h34 with h34|h34|h34
       ·linarith only[h21,h25,h30,h32,h34,hh2]
       ·linarith only[bad,h0,h10,h15,h18,h2,h21,h22,h25,h29,h3,h30,h32,h34,h35,h9]
       ·linarith only[bad,h0,h10,h15,h18,h2,h21,h22,h25,h29,h3,h30,h32,h34,h35,h9]
      ·rcases lt_or_ge ((k-r+w)/2) (85) with hh5|hh5
       ·linarith only[bad,h0,h10,h15,h17,h18,h2,h20,h21,h23,h26,h3,h30,h35,h6,h9,hh5]
       ·rcases lt_or_ge r (86) with hh6|hh6
        ·linarith only[bad,h10,h15,h16,h2,h20,h21,h23,h26,h3,h30,h35,h36,h6,hh5,hh6]
        ·rcases lt_or_ge ((r-e)/2) (43) with hh7|hh7
         ·linarith only[h12,h6,hh6,hh7]
         ·rcases h34 with h34|h34|h34
          ·linarith only[bad,h0,h12,h15,h18,h2,h20,h21,h23,h30,h32,h34,h36,h37,h9,hh7]
          ·rcases h24 with h24|h24
           ·rcases lt_or_ge ((k-r+w+e)/4) (86) with hh10|hh10
            ·linarith only[bad,h0,h10,h15,h18,h19,h2,h21,h23,h24,h3,h30,h32,h34,h35,h9,hh10]
            ·linarith only[bad,h0,h10,h15,h18,h19,h2,h21,h23,h24,h30,h34,h35,h36,h37,h6,hh10]
           ·linarith only[bad,h0,h10,h18,h2,h23,h24,h29,h34,h35,h36,h37,h6,h9]
          ·rcases h24 with h24|h24
           ·linarith only[bad,h0,h10,h15,h18,h2,h21,h23,h24,h30,h34,h35,h36,h37,h6,h9]
           ·linarith only[bad,h0,h10,h18,h2,h23,h24,h29,h34,h35,h36,h37,h6,h9]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TZHFirstNew66

section Batch68TZHLastNew66
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzhlastnew66 (ft:Frame j 0 i b v k r e w g a z u n D)
  (hj:7≤j)
  (tw:(e+u)%4≤1) (hb:128≤h) (lower:g≤0∨h≤g) (upper:g≤h∨2*h≤g)
  (hh:8*d=h)
  (yl:-d-(e+u)%2≤y) (ny:u=0 → 0<n → n-d-(n+e)%2≤y)
  (zy:g=0 → (0≤e+u-z → -(e+u-z)≤y) ∧ (e+u-z<0 → e+u-z-2≤y)) :
  0≤174*k+150*r-67*e-32*w-161*g+412*i-392*v+83*D+91*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have g16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) gd
 have g128:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ hj) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul,cond_true] at ord cs
 clear gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have zy₀:=zy g0
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h8 : 0≤k+i := by clear * - ki;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤r-e := by clear * - rn er en eu;omega
  have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by omega
  have h16 : 0≤D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord z4;omega
  have h17 : 0≤(k-r+w)-2*((k-r+w)/2) ∧ 0≤1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h19 : 0≤(k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord z4;omega
  have h22 : 0≤(k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h23 : 0≤-(k-r+w)-e-1 ∨ 0≤y+(k-r+w)+e := by omega
  have h24 : 0≤(k-r+w)+e ∨ 0≤y-(k-r+w)-e+2 := by omega
  have h25 : 0≤g ∧ 0≤-(g) := by omega
  have h29 : 0≤r+i-w := by omega
  have h30 : 0≤w ∨ 0≤w+k := by clear * - zero;omega
  have h31 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by omega
  have h32 : 0≤-v ∨ 0≤w ∨ 0≤k+w-1 := by omega
  have h33 : 0≤D+(k-r+w) ∨ 0≤D-(k-r+w) := by clear * - zl;omega
  by_contra! bad64
  have bad : 0≤-1-(174*k+150*r-67*e-32*w-161*g+412*i-392*v+83*D+91*y) := by clear * - bad64;omega
  rcases h23 with h23|h23
  ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh3|hh3
   ·rcases h30 with h30|h30
    ·rcases h24 with h24|h24
     ·linarith only[h23,h24]
     ·rcases lt_or_ge ((r-e)/2) (2) with hh6|hh6
      ·linarith only[bad,h12,h15,h18,h19,h24,h25,h30,h4,h5,h8,hh3,hh6]
      ·rcases lt_or_ge ((k-r+w)/2) (-2) with hh7|hh7
       ·linarith only[bad,h15,h17,h18,h2,h24,h25,h30,h4,h5,h8,h9,hh7]
       ·linarith only[bad,h0,h12,h15,h16,h18,h2,h24,h25,h30,h5,h9,hh6,hh7]
    ·rcases h24 with h24|h24
     ·linarith only[h23,h24]
     ·rcases lt_or_ge ((r-e)/2) (2) with hh6|hh6
      ·linarith only[h12,h15,h19,h30,hh3,hh6]
      ·rcases lt_or_ge ((k-r+w+e)/4) (-1) with hh7|hh7
       ·linarith only[bad,h0,h15,h18,h19,h2,h24,h25,h30,h4,h5,h9,hh7]
       ·rcases lt_or_ge ((k-r+w+e)/2) (-2) with hh8|hh8
        ·linarith only[h19,h22,hh7,hh8]
        ·rcases lt_or_ge w (0) with hh11|hh11
         ·rcases h32 with h32|h32|h32
          ·linarith only[bad,h0,h12,h15,h18,h24,h25,h30,h32,h5,hh11,hh6]
          ·linarith only[h32,hh11]
          ·linarith only[bad,h0,h12,h15,h18,h24,h25,h32,h4,h5,hh11,hh6]
         ·rcases lt_or_ge ((k-r+w)/2) (-2) with hh12|hh12
          ·linarith only[bad,h15,h17,h18,h2,h22,h24,h25,h30,h8,h9,hh11,hh12,hh8]
          ·linarith only[bad,h0,h12,h15,h16,h18,h2,h24,h25,h5,h9,hh11,hh12,hh6]
   ·linarith only[h19,h23,hh3]
  ·rcases h31 with h31|h31
   ·rcases h33 with h33|h33
    ·rcases lt_or_ge r (1) with hh6|hh6
     ·linarith only[bad,h0,h11,h15,h23,h25,h29,h31,h33,hh6]
     ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh7|hh7
      ·linarith only[bad,h0,h11,h15,h19,h2,h23,h25,h31,h33,h9,hh6,hh7]
      ·linarith only[bad,h0,h11,h15,h18,h19,h23,h25,h29,h31,h6,hh7]
    ·linarith only[bad,h0,h11,h15,h2,h23,h25,h31,h33,h8,h9]
   ·linarith only[bad,h0,h15,h18,h2,h23,h25,h31,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h8 : 0≤k+i := by clear * - ki;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h21 : 0≤8*d-h ∧ 0≤-(8*d-h) := by omega
  have h23 : 0≤g-h := by omega
  have h24 : 0≤g-128 := by omega
  have h27 : 0≤y+d+1 := by omega
  have h30 : 0≤r-g := by omega
  have h31 : 0≤w+r-2*g ∨ 0≤r+i-2*g := by omega
  by_contra! bad64
  have bad : 0≤-1-(174*k+150*r-67*e-32*w-161*g+412*i-392*v+83*D+91*y) := by clear * - bad64;omega
  rcases h31 with h31|h31
  ·linarith only[bad,h0,h18,h2,h21,h23,h24,h27,h30,h31,h4,h6,h9]
  ·linarith only[bad,h0,h18,h2,h21,h23,h24,h27,h31,h4,h6,h8,h9]
 ·have ny₀:=ny un np
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤a := by clear * - an;omega
  have h11 : 0≤r-e := by clear * - rn er en eu;omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h21 : 0≤8*d-h ∧ 0≤-(8*d-h) := by omega
  have h23 : 0≤g-h := by omega
  have h24 : 0≤g-128 := by omega
  have h27 : 0≤y+d+1 := by omega
  have h28 : 0≤n+e-2*((n+e)/2) ∧ 0≤1-n-e+2*((n+e)/2) := by omega
  have h29 : 0≤y+d+e-2*((n+e)/2) := by omega
  have h32 : 0≤k-r+w ∧ 0≤-(k-r+w) := by omega
  have h34 : 0≤-v ∨ 0≤r-2 := by omega
  have h35 : 0≤n-a-2*g+w+r ∨ 0≤2*n-2*g+r+i := by omega
  have h36 : 0≤r+i-g+D := by omega
  by_contra! bad64
  have bad : 0≤-1-(174*k+150*r-67*e-32*w-161*g+412*i-392*v+83*D+91*y) := by clear * - bad64;omega
  rcases h35 with h35|h35
  ·linarith only[bad,h0,h10,h18,h2,h21,h23,h24,h27,h28,h29,h32,h35,h36,h6,h9]
  ·rcases h34 with h34|h34
   ·linarith only[bad,h0,h11,h2,h21,h23,h24,h28,h29,h32,h34,h35,h36,h6,h9]
   ·linarith only[bad,h0,h2,h21,h23,h24,h28,h29,h32,h34,h35,h36,h4,h6,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h3 : 0≤v := by clear * - vn;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤a := by clear * - an;omega
  have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h21 : 0≤8*d-h ∧ 0≤-(8*d-h) := by omega
  have h23 : 0≤g-h := by omega
  have h24 : 0≤g-128 := by omega
  have h27 : 0≤y+d+1 := by omega
  have h31 : 0≤128-g ∨ 0≤g-256 := by clear * - g128;omega
  have h32 : 0≤w-2*g-a+r ∧ 0≤-(w-2*g-a+r) := by omega
  have h33 : 0≤2*r+i-4*v-w := by omega
  have h34 : 0≤4*g+4*r-2*e+5*i+2-5*w := by omega
  have h35 : 0≤-v ∨ 0≤a-1 ∧ 0≤1-a := by omega
  by_contra! bad64
  have bad : 0≤-1-(174*k+150*r-67*e-32*w-161*g+412*i-392*v+83*D+91*y) := by clear * - bad64;omega
  rcases lt_or_ge k (85) with hh0|hh0
  ·linarith only[bad,h10,h18,h2,h21,h23,h24,h27,h3,h32,h33,h6,h9,hh0]
  ·rcases lt_or_ge r (86) with hh1|hh1
   ·linarith only[bad,h10,h18,h21,h23,h24,h27,h3,h32,h33,h6,hh0,hh1]
   ·rcases lt_or_ge ((r-e)/2) (43) with hh2|hh2
    ·linarith only[h12,h6,hh1,hh2]
    ·rcases h31 with h31|h31
     ·rcases h35 with h35|h35
      ·linarith only[bad,h0,h10,h12,h18,h2,h21,h23,h27,h31,h32,h35,h9,hh1,hh2]
      ·linarith only[bad,h0,h12,h18,h2,h21,h23,h27,h31,h32,h33,h35,h6,h9,hh2]
     ·linarith only[bad,h0,h10,h18,h2,h21,h23,h27,h31,h32,h33,h34,h6,h9]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TZHLastNew66

section Batch68TZ5Locator67
set_option linter.all false

section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial B6407NativePlace
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative

/-- Retain only the low terms of the locator when bounding the degree
of a derivative. The other summand can be absorbed into a square. -/
structure Split (Y₀ : E) : Prop where
 nz : Y₀ ≠ 0
 dy : ∂ Y₀ ≠ 0
 simple : ∀ l : ℕ, l < 4 → ∃ V : E, ∂ V = 0 ∧ ∂ Y₀ = V^(2^l)
 split : ∀ l : ℕ, l < 4 → ∃ P V : E, P ≠ 0 ∧ (∀ x, 0 ≤ ord x P) ∧
   spatialDegree P < 2*(2:ℤ)^l ∧ Y₀/∂ Y₀ = P + (V^2)^(2^l)

lemma nz {A:E} (d : ∂ A ≠ 0) : A ≠ 0 := by
 intro h
 apply d
 rw[h, general_derivative_zero]

lemma square_zero (A:E) : ∂ (A^2) = 0 := by
 rw[pow_two, rationalDerivative_mul, mul_comm A, CharTwo.add_self_eq_zero]

lemma add_zero (A:E) : A + A = 0 := CharTwo.add_self_eq_zero _

lemma cancel_pow (a b:E) (d:ℕ) :
 (a+b)^(2^d) = a^(2^d)+b^(2^d) :=
 add_pow_char_pow _ _ 2 d

lemma ds_shift {A V:E} (dv:∂ V=0) : ∂ (A+V)=∂ A := by
 rw[rationalDerivative_add,dv, _root_.add_zero]

lemma round16 {l:ℕ} (small:l<4) {p n a b:ℤ} (power:p=(2:ℤ)^l)
 (low:n-n%2 ≤ p*a) (hi:a-a%2 ≤ b) : n-n%16 ≤ p*b := by
 subst p
 interval_cases l <;> norm_num at * <;> omega

lemma ratio_order {A:E} (an:A≠0) (da:∂ A≠0) (x:F) :
 ord x (A/∂ A)≤ord x A%2 := by
 rw[ord_div x an da]
 have:=rational_derivative_lower_order x an da
 omega

lemma ratio_degree {A:E} (an:A≠0) (da:∂ A≠0) :
 1 ≤ spatialDegree (A/∂ A) := by
 rw[spatialDegree_div an da]
 have:=rational_derivative_spatial_degree_le A da
 omega

variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}

lemma shifted (s:Split Y₀) (A:E) (sm:l<4)
 (eq:A+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 ∃ P W:E, P≠0 ∧ (∀x,0≤ord x P) ∧ spatialDegree P<2*(2:ℤ)^l ∧
  W≠0 ∧ ∂ W=∂ U ∧ A+P=W^(2^l) := by
 obtain ⟨P,V,pn,reg,hd,de⟩:=s.split l sm
 have ds:∂ (U+V^2)=∂ U:=by rw[rationalDerivative_add,square_zero,_root_.add_zero]
 refine ⟨P,U+V^2,pn,reg,hd,nz (by rw[ds];exact du),ds,?_⟩
 rw[cancel_pow,←eq,de,←add_assoc,add_assoc (A+P),add_zero,_root_.add_zero]

lemma ratio_at_infty (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)^2) ≤ 0 := by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=spatialDegree_add_le sn
 rw[e,spatialDegree_pow wn,Nat.cast_pow,Nat.cast_ofNat] at deg
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=rational_derivative_spatial_degree_le W dw'
 rw[dw] at b
 have lo:=ratio_degree mn dm
 rw[spatialDegree_div (pow_ne_zero _ du) (pow_ne_zero _ an),spatialDegree_pow du,
   spatialDegree_pow an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm hd deg b lo
 interval_cases l <;> norm_num at * <;> omega

lemma ratio_at_point (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F) :
 -2*(ord x M%2) ≤ ord x ((∂ U)^(2^l)/(M/∂ M)^2) := by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=min_le_ord_add x an pn sn
 rw[e,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at tr
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=rational_derivative_lower_order x wn dw'
 rw[dw] at b
 have lo:=ratio_order mn dm x
 have r:=reg x
 rw[ord_div x (pow_ne_zero _ du) (pow_ne_zero _ an),ord_pow x du,
   ord_pow x an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm tr b lo r
 interval_cases l <;> norm_num at * <;> omega

variable {f:FractionRing (Polynomial F)}

lemma derivative_one : ∂ (1:E) = 0 := by
 rw[←one_pow (2:ℕ),square_zero]

lemma near_order (df:∂ f≠0) (x:F) :
 ord x (f+1)-ord x (f+1)%2 ≤ ord x (∂ f) := by
 have dz:∂ (f+1)=∂ f:=ds_shift derivative_one
 have dn:∂ (f+1)≠0:=by rw[dz];exact df
 have b:=rational_derivative_lower_order x (nz dn) dn
 rwa[dz] at b

lemma near_unit (s:Split Y₀) (df:∂ f≠0) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:15≤ord x (f+1)) :
 ord x (∂ (Y₀*f))=0 := by
 have lo:=near_order df x
 have h:=ord_add_of_lt x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[ord_mul x s.dy (nz df),ord_mul x s.nz df]
   omega)
 rw[rationalDerivative_mul,h.2,ord_mul x s.dy (nz df),uy,fu,_root_.add_zero]

/-- With a unit derivative of the product, the shifted quotient measures
the logarithmic derivative exactly, including both locator factors. -/
lemma ratio_exact (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (x:F)
 (uy:ord x (∂ Y₀)=0) (fu:ord x f=0) (pos:0<ord x Y₀+ord x (∂ f/f)) :
 ord x (∂ (Y₀*f))=0 ∧
 ord x (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀)=ord x (∂ f/f)+2*ord x Y₀ := by
 rw[ord_div x df (nz df),fu,sub_zero] at pos ⊢
 have h:=ord_add_of_lt x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[ord_mul x s.dy (nz df),ord_mul x s.nz df,uy,fu]
   omega)
 have unit:ord x (∂ (Y₀*f))=0:=by
  rw[rationalDerivative_mul,h.2,ord_mul x s.dy (nz df),uy,fu,_root_.add_zero]
 refine ⟨unit,?_⟩
 have eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=Y₀^2*∂ f/(∂ (Y₀*f)*∂ Y₀):=by
  rw[div_add_div _ _ dm s.dy]
  congr 1
  rw[rationalDerivative_mul]
  linear_combination (Y₀*f*∂ Y₀)*CharTwo.two_eq_zero (R:=E)
 rw[eq,ord_div x (mul_ne_zero (pow_ne_zero 2 s.nz) df) (mul_ne_zero dm s.dy),
   ord_mul x (pow_ne_zero 2 s.nz) df,ord_pow x s.nz,ord_mul x dm s.dy,unit,uy]
 norm_num
 omega

lemma near_D (df:∂ f≠0) (x:F) (fu:ord x f=0) :
 ord x (f+1)-ord x (f+1)%2≤ord x (∂ f/f):=by
 rw[ord_div x df (nz df),fu,sub_zero]
 exact near_order df x

/-- An odd multiple of the power is separated from any multiple of 32
by at least that power. -/
lemma ratio_round68 {g e D c b p:ℤ} (sm:l<4) (hp:p=(2:ℤ)^l) (gd:32∣g)
 (ord:p*c=D+2*e) (der:c-c%2≤b) :
 D-8≤p*b-2*e ∧ (g-2*e≤p*b-2*e ∨ 2*D-g+2*e≤p*b-2*e) := by
 subst p
 interval_cases l <;> norm_num at * <;> omega

def RatioNear68 (e D y:ℤ) : Prop :=
 ∀g:ℤ, 32∣g → D-8≤y ∧ (g-2*e≤y ∨ 2*D-g+2*e≤y)

lemma ratio_near (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) :
 RatioNear68 (ord x Y₀) (ord x (∂ f/f)) (ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f))^2)) := by
 have mn:=mul_ne_zero s.nz (nz df)
 intro g gd
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·obtain ⟨unit,ord⟩:=ratio_exact s df dm x uy fu pos
  rw[eq,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[ord_div x (pow_ne_zero _ du) (pow_ne_zero _ (div_ne_zero mn dm)),
     ord_pow x du,ord_pow x (div_ne_zero mn dm),ord_div x mn dm,unit,
     ord_mul x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  exact ratio_round68 sm rfl gd ord (rational_derivative_lower_order x (nz du) du)
 have lo:=near_D df x fu
 have bound:=ratio_at_point s mn dm sm eq du x
 rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at bound
 omega

lemma log_mod68 (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0)
 (R:E) (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=R^(16:ℕ)) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) :
 (ord x (∂ f/f)+2*ord x Y₀)%16=0 := by
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·have h:=(ratio_exact s df dm x uy fu pos).2
  have rn:R≠0:=by
   intro rz
   have z:ord x (0:E)=0:=by simp[ord]
   rw[eq,rz,zero_pow (by decide : (16:ℕ)≠0), z] at h
   omega
  rw[eq,ord_pow x rn] at h
  norm_num at h
  omega
 have lo:=near_D df x fu
 omega

lemma shifted_log (s:Split Y₀) (df:∂ f≠0) (sm:l<4)
 (eq:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (nh:15≤ord x (f+1)) :
 ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16 ≤ (2:ℤ)^l*ord x (∂ U) := by
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de:∂ (Y₀*(f+1))=(U+V)^(2^l):=by
  rw[cancel_pow,←hv,←eq,mul_add,mul_one,rationalDerivative_add]
 have dz:∂ (U+V)=∂ U:=ds_shift dv
 have dn:∂ (U+V)≠0:=by rw[dz];exact du
 have fn:∂ (f+1)≠0:=by rw[rationalDerivative_add,derivative_one,_root_.add_zero];exact df
 have nn:=nz dn
 have d0:∂ (Y₀*(f+1))≠0:=by rw[de];exact pow_ne_zero _ nn
 have h:=rational_derivative_lower_order x (mul_ne_zero s.nz (nz fn)) d0
 rw[de,ord_pow x nn,Nat.cast_pow,Nat.cast_ofNat,ord_mul x s.nz (nz fn)] at h
 have q:=rational_derivative_lower_order x nn dn
 rw[dz] at q
 exact round16 sm rfl (by omega:ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%2 ≤ (2:ℤ)^l*ord x (U+V)) q

lemma sixteenth_finite (s:Split Y₀) (A R:E) (eq:A+Y₀/∂ Y₀=R^(16:ℕ))
 (an:A≠0) (x:F) (neg:ord x A<0) : 16 ∣ ord x A := by
 obtain ⟨P,V,pn,reg,_,de⟩:=s.split 3 (by decide)
 have h:A+P=(R+V)^(2^4):=by
  rw[cancel_pow,show 2^4=(16:ℕ) by decide,←eq,de,←add_assoc,
   add_assoc (A+P),←pow_mul,show 2*2^3=(16:ℕ) by decide,add_zero,_root_.add_zero]
 have z:=ord_add_of_lt x an pn (neg.trans_le (reg x))
 have n:R+V≠0:=by
  intro hn; apply z.1
  rw[h,hn,zero_pow (by decide : 2^4≠(0:ℕ))]
 rw[←z.2,h,ord_pow x n]
 norm_num

def tariff (m:ℤ):ℤ := if 8≤m%16 then -8 else if 4≤m%16 then -4 else 0

lemma floor_log {a b t p:ℤ} (pos:0<l) (sm:l<4) (hp:p=(2:ℤ)^l) (h:t%4≤1)
 (lo:a-a%2≤b) (bd:t-p*a≤t%2) (dv:t-p*a<0 → 16 ∣ t-p*a) :
 tariff t≤p*(b-a) := by
 have alt:t-p*a=0 ∨ t-p*a=1 ∨ 16 ∣ t-p*a:=by
  by_cases n:t-p*a<0
  ·exact .inr (.inr (dv n))
  omega
 clear dv
 unfold tariff
 subst p
 interval_cases l <;> norm_num at * <;> split_ifs <;> omega

lemma log_at_point (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0)
 (R:E) (eq:M/∂ M+Y₀/∂ Y₀=R^(16:ℕ)) (sm:l<4) (de:∂ M=U^(2^l)) (du:∂ U≠0)
 (x:F) (tw:ord x M%4≤1) :
 tariff (ord x M) ≤ ord x ((∂ U/U)^(2^l)) := by
 have un:=nz du
 have b:=ratio_order mn dm x
 have d:=sixteenth_finite s _ R eq (div_ne_zero mn dm) x
 rw[ord_div x mn dm,de,ord_pow x un,Nat.cast_pow,Nat.cast_ofNat] at b d
 rw[ord_pow x (div_ne_zero du un),ord_div x du un,Nat.cast_pow,Nat.cast_ofNat]
 have pos:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at de
  apply du
  rw[←de]
  exact square_zero (rationalOdd M)
 exact floor_log pos sm rfl tw (rational_derivative_lower_order x un du) b d

lemma log_near (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (de:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (eu:ord x Y₀≤1) (uy:ord x (∂ Y₀)=0)
 (fu:ord x f=0) (nh:0<ord x (f+1))
 (lo:tariff (ord x (Y₀*f))≤ord x ((∂ U/U)^(2^l))) :
 ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16≤ord x ((∂ U/U)^(2^l)) := by
 by_cases h:ord x Y₀+ord x (f+1)<16
 ·rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at lo
  unfold tariff at lo
  split_ifs at lo <;> omega
 have q:=shifted_log s df sm de du x ey (by omega)
 have z:=near_unit s df x ey uy fu (by omega)
 rw[de,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at z
 rw[ord_pow x (div_ne_zero du (nz du)),ord_div x du (nz du),Nat.cast_pow,Nat.cast_ofNat,mul_sub,z,sub_zero]
 exact q

lemma no41 (mn:M≠0) (R:E) (de:∂ M=R^(2^4)) (x:F) : ord x M≠41 := by
 intro e
 have h:=rational_derivative_odd_order x mn (by omega)
 have rn:R≠0:=by
  intro z; apply h.1; rw[de,z,zero_pow (by decide : 2^4≠(0:ℕ))]
 rw[de,ord_pow x rn] at h
 norm_num at h
 omega

def Near (Y₀ f:E) (x:F) : Prop :=
  0≤ord x Y₀ ∧ ord x Y₀≤1 ∧ ord x (∂ Y₀)=0 ∧ ord x f=0 ∧ 0<ord x (f+1)

def First (Y₀ f T:E) : Prop :=
  (∀x:F,-2*(ord x (Y₀*f)%2)≤ord x T) ∧
  ∀x:F, Near Y₀ f x → RatioNear68 (ord x Y₀) (ord x (∂ f/f)) (ord x T)

def Second (Y₀ f T:E) : Prop :=
  (∀x:F,tariff (ord x (Y₀*f))≤ord x T) ∧
  ∀x:F, Near Y₀ f x → (ord x (∂ f/f)+2*ord x Y₀)%16=0 ∧
   ord x (f+1)+ord x Y₀-(ord x (f+1)+ord x Y₀)%16≤ord x T

/-- Three alternatives for the fifth power-of-two level. Removing the
simple locator contribution from the reciprocal logarithmic derivative
lets us distinguish the two charges without a degree loss at infinity. -/
theorem three (s:Split Y₀) (df:∂ f≠0) (tw:∀x:F,ord x (Y₀*f)%4≤1) :
 (∀x:F,ord x (Y₀*f)≠41) ∨
 ∃ T:E, spatialDegree T≤0 ∧ (First Y₀ f T ∨ Second Y₀ f T) := by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases terminal_power_or_derivative (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 ·exact Or.inl (no41 mn R dr)
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases terminal_power_or_derivative (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 ·have bound:=terminal_log_degree (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have pay:=fun x=>log_at_point s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨pay,?_⟩⟩
  ·rw[spatialDegree_pow wn]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩
  refine ⟨log_mod68 s df dm R dr x ey uy fu nh,?_⟩
  rw[add_comm (ord x (f+1))]
  exact log_near s df dm sm de dw x ey eu uy fu nh (pay x)
 refine ⟨_,ratio_at_infty s mn dm hs eq du,Or.inl ⟨ratio_at_point s mn dm hs eq du,?_⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩
 exact ratio_near s df dm hs eq du x ey uy fu nh
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
private lemma planeN5 {a:K[X]} (ha:a≠0) : planeMap a≠0 :=
 (_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr ha
theorem extN5 {a:K[X]} (ha:a≠0) : ext (planeMap a)≠0 :=
 (_root_.map_ne_zero_iff ext (ext).injective).mpr (planeN5 ha)

theorem z5dy67 : rationalDerivative (ext (A.terminalY B))=(ext (planeMap B.den))^4:=by
 have der₂ (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
 have dy₀:(alphaY (C A.eta) B.num B.den).derivative=B.den^4:=by
  simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change rationalDerivative (ext (algebraMap K[X] E (alphaY (C A.eta) B.num B.den)))=_
 rw[rationalDerivative_extend,rationalDerivative_algebraMap,dy₀,map_pow,map_pow]

private lemma ratio5 {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (an:a≠0) (bn:b≠0) (h:u*b^128=a^4*v+c^128) :
 v / b^128=(u+(c/b)^128)/a^4:=by
 have nb:=pow_ne_zero 128 bn
 rw[div_pow,div_eq_div_iff nb (pow_ne_zero 4 an),add_mul,div_mul_cancel₀ _ nb,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]

theorem z5split67 (J e:K[X]) (en:e≠0) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) :
 Z5.Split (ext (A.terminalY B)) := by
 let j₀:=ext (planeMap J)
 let e₀:=ext (planeMap e)
 let a₀:=ext (planeMap (C A.gamma))
 let y₀:=ext (A.terminalY B)
 have an:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ee:=extN5 en
 have dy:rationalDerivative y₀=e₀^128:=by
  dsimp only[y₀,e₀]
  rw[z5dy67,dPow,map_pow,map_pow,←pow_mul]
  rfl
 refine ⟨(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.terminalY_ne B),?_,?_,?_⟩
 ·rw[dy]
  exact pow_ne_zero _ ee
 ·intro l sm
  refine ⟨(e₀^(2^(6-l)))^2,Z5.square_zero _,?_⟩
  rw[dy,←pow_mul,←pow_mul,show (2:ℕ)^(6-l)*(2*2^l)=128 by interval_cases l <;> decide]
 intro l sm
 have loc:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
 rw[gPow,dPow,←pow_mul e,←pow_mul J,show (2:ℕ)^5*4=128 from rfl] at loc
 have h:=congrArg (fun p:K[X]=>ext (planeMap p)) loc
 simp only[map_mul,map_pow,map_add] at h
 have eq:y₀/rationalDerivative y₀=(ext (planeMap Ndom)+(j₀/e₀)^128)/a₀^4:=by
  rw[dy]
  apply ratio5 (a:=a₀) (b:=e₀) (c:=j₀) an ee
  dsimp only[y₀,NativeAlphaData.terminalY,j₀,a₀,e₀]
  rw[dPow]
  exact h
 obtain ⟨low,high,pos,deg,_,rep⟩:=native_locator_power_split (l+1) (by omega)
 have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
 obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(l+1)) (by positivity)
 let c:=algebraMap L[X] EL (C t)
 have hc:c^(2^(l+1))=a₀^4:=by
  change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
  rw[extend_algebraMap,Polynomial.map_C,←map_pow,←map_pow,ht,map_pow,map_pow]
 let V:=(ext (planeMap high)+(j₀/e₀)^(2^(6-l)))/c
 refine ⟨ext (planeMap low)/a₀^4,V,div_ne_zero (extN5 ln) (pow_ne_zero 4 an),?_,?_,?_⟩
 ·intro x
  rw[ord_div x (extN5 ln) (pow_ne_zero 4 an),ord_pow x an,extended_constant_order,extended_polynomial_order]
  simp
 ·rw[spatialDegree_div (extN5 ln) (pow_ne_zero 4 an),spatialDegree_pow an,
     spatialDegree_extend jK _ (planeN5 ln),spatialDegree_extend jK _ (planeN5 (C_ne_zero.mpr A.gamma_ne))]
  simp only[planeMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
  rw[pow_succ'] at deg
  exact_mod_cast deg
 ·rw[eq,rep,map_add,map_add,map_pow,map_pow,←pow_mul V,←pow_succ' (2:ℕ)]
  dsimp only[V]
  rw[div_pow _ c,hc,Z5.cancel_pow,←pow_mul (j₀/e₀),show (2:ℕ)^(6-l)*2^(l+1)=128 by interval_cases l <;> decide,
      ←add_div,add_assoc]
end
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TZ5Locator67

section Batch68TZ5Plain67
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem z5_plain67 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (hc:c=g-g%64) (cut:g=32 → e+u≠41) :
  0  ≤  34*k+58*r-24*e-21*w-34*g+117*i+1*b-112*v+34*D+1*c:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h14 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h23 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h24 : 0 ≤ r+i-w := by clear * - wi;omega
  have h25 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h26 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 iv ii;omega
  have h28 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  have h29 : 0 ≤ c := by clear * - hc gd g0;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(34*k+58*r-24*e-21*w-34*g+117*i+1*b-112*v+34*D+1*c) := by clear * - bad64;omega
  rcases h26 with h26|h26
  ·rcases h28 with h28|h28
   ·linarith only[bad,h0,h11,h14,h2,h23,h24,h26,h28,h29,h7]
   ·rcases h25 with h25|h25
    ·linarith only[bad,h0,h11,h14,h2,h23,h25,h28,h29,h8,h9]
    ·linarith only[bad,h0,h11,h14,h2,h23,h25,h26,h28,h29,h9]
  ·linarith only[bad,h0,h17,h2,h23,h26,h29,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h24 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h29 : 0 ≤ c := by clear * - hc gd ge;omega
  have h31 : 0 ≤ r-g := by clear * - gr;omega
  have h35 : 0 ≤ 2*r+i-w := by clear * - wc;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(34*k+58*r-24*e-21*w-34*g+117*i+1*b-112*v+34*D+1*c) := by clear * - bad64;omega
  linarith only[bad,h0,h17,h2,h24,h29,h31,h35,h4,h6,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h29 : 0 ≤ c := by clear * - hc gd ge;omega
  have h31 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h33 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h35 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr iv ii;omega
  have h37 : 0 ≤ r+i-g+D := by clear * - lg;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(34*k+58*r-24*e-21*w-34*g+117*i+1*b-112*v+34*D+1*c) := by clear * - bad64;omega
  rcases lt_or_ge k (1) with hh1|hh1
  ·linarith only[bad,h11,h2,h29,h33,h37,h4,h7,h9,hh1]
  ·rcases h35 with h35|h35
   ·linarith only[bad,h0,h11,h2,h29,h33,h35,h37,h6,hh1]
   ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
    ·linarith only[h12,h35,h6,hh4]
    ·linarith only[bad,h0,h12,h2,h29,h31,h37,h4,h6,h9,hh4]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h14 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h15 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h16 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h18 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h19 : 0 ≤ (2*k-w+3*i-b-4*v)-2*k+w-3*i+b+4*v ∧ 0 ≤ -((2*k-w+3*i-b-4*v)-2*k+w-3*i+b+4*v) := by omega
  have h20 : 0 ≤ (2*k-w+3*i-b-4*v) := by clear * - so;omega
  have h21 : 0 ≤ c-64*(g/64) ∧ 0 ≤ -(c-64*(g/64)) := by clear * - hc;omega
  have h23 : 0 ≤ 31-g ∨ 0 ≤ g-33 ∨ 0 ≤ 40-e-(k-r+w) ∨ 0 ≤ e+(k-r+w)-42 := by clear * - cut ord zz;omega
  have h24 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h25 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve iv ii;omega
  have h26 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by clear * - gd ge;omega
  have h29 : 0 ≤ c := by clear * - hc gd ge;omega
  have h30 : 0 ≤ c-g+32 := by clear * - hc gd;omega
  have h31 : 0 ≤ (3*r-2*g-a+i-4*v)+a+i-e-2*(((3*r-2*g-a+i-4*v)+a+i-e)/2) ∧ 0 ≤ -(3*r-2*g-a+i-4*v)-a-i+e+2*(((3*r-2*g-a+i-4*v)+a+i-e)/2) := by clear * - wm er;omega
  have h32 : 0 ≤ (2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e-2*((k-r+w+e)%2)-8*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) ∧ 0 ≤ -(2*k-w+3*i-b-4*v)-(3*r-2*g-a+i-4*v)-b-4*a+4*i-2*e+2*((k-r+w+e)%2)+8*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) := by clear * - ord zz wm so gd er tw;omega
  have h33 : 0 ≤ ((k-r+w+e)%2) ∧ 0 ≤ 1-((k-r+w+e)%2) := by omega
  have h34 : 0 ≤ D+e+((k-r+w+e)%2) := by clear * - lo ord zz en eu;omega
  have h35 : 0 ≤ D+2-((k-r+w+e)%2)-e := by clear * - lo ord zz en eu;omega
  have h36 : 0 ≤ D+((k-r+w+e)%2)-e ∨ 0 ≤ e-1 := by clear * - lo ord zz en eu;omega
  have h38 : 0 ≤ (2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b-2*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) ∧ 0 ≤ -(2*k-w+3*i-b-4*v)-(3*r-2*g-a+i-4*v)-b+2*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) := by clear * - wm;omega
  have h40 : 0 ≤ (3*r-2*g-a+i-4*v)+a+i+4*v-1 ∨ 0 ≤ g-64 := by clear * - gd ge wm wv an ii vn ii vn;omega
  have h41 : 0 ≤ (3*r-2*g-a+i-4*v)+a+i+4*v-2 ∨ 0 ≤ i-1 ∨ 0 ≤ g-64 := by clear * - gd ge wm wv an ii vn ii vn;omega
  have h42 : 0 ≤ (3*r-2*g-a+i-4*v)-3*r+2*g+a-i+4*v ∧ 0 ≤ -((3*r-2*g-a+i-4*v)-3*r+2*g+a-i+4*v) := by omega
  have h43 : 0 ≤ (3*r-2*g-a+i-4*v) := by clear * - wm wv ii vn;omega
  have h45 : 0 ≤ 2*D+2+(2*k-w+3*i-b-4*v) := by clear * - lo so;omega
  have h46 : 0 ≤ 3*r-2*g+i-a-4*v := by clear * - wm wv ii vn;omega
  have h48 : 0 ≤ 3*r-2*g+2*i := by clear * - wm wv an vn ii vn;omega
  have h49 : 0 ≤ 32-g ∨ 0 ≤ g-96 ∨ 0 ≤ g-64 ∧ 0 ≤ 64-g := by clear * - gd ge;omega
  have h51 : 0 ≤ 3*k+5*i-2*g ∨ 0 ≤ 3*r-2*g-1 := by clear * - wm so an bn vn ii;omega
  have h52 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h53 : 0 ≤ 2*r+i-4*v-w := by clear * - wv ii vn;omega
  have h54 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h55 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va iv ii;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(34*k+58*r-24*e-21*w-34*g+117*i+1*b-112*v+34*D+1*c) := by clear * - bad64;omega
  rcases h23 with h23|h23|h23|h23
  ·linarith only[h23,h24]
  ·rcases h26 with h26|h26
   ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh2|hh2
    ·rcases lt_or_ge r (43) with hh3|hh3
     ·linarith only[h10,h26,h3,h4,h46,hh3]
     ·rcases h55 with h55|h55
      ·rcases h49 with h49|h49|h49
       ·linarith only[h26,h49]
       ·rcases lt_or_ge ((k-r+w+e)/4) (32) with hh6|hh6
        ·linarith only[bad,h0,h10,h14,h18,h19,h2,h3,h30,h45,h49,h5,h52,h9,hh6]
        ·rcases lt_or_ge ((r-e)/2) (32) with hh7|hh7
         ·linarith only[h10,h12,h3,h4,h46,h49,h6,hh7]
         ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh8|hh8
          ·rcases lt_or_ge ((k-r+w)/2) (64) with hh9|hh9
           ·linarith only[h0,h10,h12,h14,h16,h18,h2,h31,h42,h52,h55,h9,hh6,hh7,hh8,hh9]
           ·rcases lt_or_ge r (65) with hh10|hh10
            ·linarith only[bad,h0,h12,h14,h15,h2,h3,h30,h48,h53,hh10,hh7,hh9]
            ·rcases h51 with h51|h51
             ·rcases lt_or_ge g (98) with hh12|hh12
              ·linarith only[h0,h10,h19,h31,h32,h33,h42,h51,h52,h55,hh10,hh12,hh2,hh8]
              ·rcases lt_or_ge (g/64) (2) with hh13|hh13
               ·linarith only[h21,h30,hh12,hh13]
               ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh16|hh16
                ·linarith only[h0,h10,h31,h43,h6,hh16]
                ·rcases lt_or_ge w (187) with hh17|hh17
                 ·linarith only[bad,h0,h19,h2,h21,h3,h31,h32,h35,h42,h45,h52,h53,h9,hh13,hh16,hh17,hh2]
                 ·rcases lt_or_ge r (94) with hh18|hh18
                  ·linarith only[bad,h19,h2,h21,h3,h31,h42,h45,h53,h54,hh13,hh16,hh17,hh18]
                  ·rcases lt_or_ge (g/32) (5) with hh19|hh19
                   ·linarith only[bad,h13,h2,h20,h30,h31,h32,h35,h43,h52,h53,h54,h9,hh17,hh18,hh19,hh2,hh8]
                   ·rcases lt_or_ge i (1) with hh20|hh20
                    ·rcases h36 with h36|h36
                     ·rcases lt_or_ge ((k-r+w+e)/4) (54) with hh22|hh22
                      ·linarith only[h10,h13,h14,h18,h31,h42,h5,h51,h52,h55,hh19,hh20,hh22,hh8]
                      ·rcases lt_or_ge (g/64) (3) with hh23|hh23
                       ·linarith only[bad,h0,h14,h18,h19,h2,h21,h3,h30,h31,h32,h35,h36,h42,h52,h53,hh16,hh2,hh22,hh23]
                       ·linarith only[bad,h0,h10,h17,h19,h2,h21,h30,h35,h36,h45,h46,h51,h53,hh23]
                     ·linarith only[bad,h10,h13,h19,h2,h30,h31,h32,h35,h36,h42,h51,h52,h55,hh16,hh19,hh2,hh20]
                    ·linarith only[bad,h13,h19,h2,h3,h30,h31,h42,h45,h53,h6,hh16,hh19,hh20]
             ·linarith only[h0,h10,h2,h20,h31,h32,h33,h42,h51,h55,hh2,hh8]
          ·linarith only[bad,h0,h14,h18,h19,h2,h3,h30,h31,h32,h33,h42,h45,h5,h52,h9,hh2,hh6,hh8]
       ·rcases lt_or_ge (g/64) (1) with hh6|hh6
        ·linarith only[h21,h26,h30,hh6]
        ·linarith only[bad,h0,h10,h19,h2,h21,h32,h35,h42,h45,h49,h52,h55,h9,hh2,hh3,hh6]
      ·rcases h49 with h49|h49|h49
       ·linarith only[h26,h49]
       ·linarith only[bad,h19,h2,h3,h30,h32,h33,h35,h43,h45,h46,h49,h53,h55,h9,hh2]
       ·linarith only[bad,h19,h2,h30,h32,h33,h43,h45,h46,h49,h5,h53,h55,h9,hh2,hh3]
    ·rcases lt_or_ge (g/64) (1) with hh3|hh3
     ·linarith only[h21,h26,h30,hh3]
     ·rcases lt_or_ge r (44) with hh4|hh4
      ·linarith only[bad,h0,h19,h2,h21,h26,h3,h32,h34,h42,h52,h54,h6,hh2,hh3,hh4]
      ·rcases h49 with h49|h49|h49
       ·linarith only[h26,h49]
       ·rcases h36 with h36|h36
        ·linarith only[bad,h0,h19,h2,h30,h32,h35,h36,h42,h45,h46,h49,h52,h54,h9,hh2]
        ·rcases lt_or_ge (3*r-2*g-a+i-4*v) (2) with hh9|hh9
         ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh10|hh10
          ·linarith only[bad,h0,h19,h2,h30,h31,h32,h33,h35,h43,h46,h49,h52,h54,h6,hh10,hh2]
          ·linarith only[bad,h0,h19,h2,h30,h31,h36,h42,h45,h49,h52,h54,hh10,hh9]
         ·linarith only[bad,h0,h19,h2,h3,h30,h32,h33,h35,h42,h45,h49,h52,h6,hh2,hh9]
       ·linarith only[bad,h0,h19,h2,h21,h32,h34,h42,h45,h46,h49,h53,h6,hh2,hh3,hh4]
   ·linarith only[h23,h26]
  ·linarith only[bad,h0,h10,h14,h19,h2,h23,h24,h29,h3,h45,h5,h52,h9]
  ·rcases h36 with h36|h36
   ·rcases h40 with h40|h40
    ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh3|hh3
     ·linarith only[h18,h23,hh3]
     ·rcases h26 with h26|h26
      ·rcases lt_or_ge ((k-r+w)/2) (42) with hh5|hh5
       ·linarith only[bad,h0,h10,h14,h16,h19,h2,h26,h3,h30,h35,h36,h45,h52,h9,hh5]
       ·rcases lt_or_ge (g/64) (1) with hh6|hh6
        ·linarith only[h21,h26,h30,hh6]
        ·rcases lt_or_ge ((r-e)/2) (22) with hh7|hh7
         ·linarith only[bad,h0,h10,h12,h2,h21,h26,h35,h36,h40,h42,h46,h53,h9,hh6,hh7]
         ·rcases h49 with h49|h49|h49
          ·linarith only[h26,h49]
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·rcases lt_or_ge r (65) with hh10|hh10
            ·linarith only[h40,h42,h49,hh10,hh9]
            ·rcases lt_or_ge (3*r-2*g-a+i-4*v) (2) with hh11|hh11
             ·rcases lt_or_ge k (65) with hh12|hh12
              ·linarith only[h2,h42,h52,h9,hh10,hh11,hh12,hh9]
              ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh13|hh13
               ·rcases h55 with h55|h55
                ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh15|hh15
                 ·linarith only[h10,h2,h20,h31,h32,h33,h40,h55,hh13,hh15,hh9]
                 ·linarith only[bad,h0,h19,h2,h30,h31,h32,h35,h36,h52,h54,h55,h6,h9,hh12,hh13,hh15]
                ·linarith only[bad,h0,h2,h30,h31,h35,h36,h43,h46,h52,h54,h55,h9,hh10,hh13]
               ·linarith only[bad,h0,h19,h2,h3,h30,h31,h35,h36,h42,h45,h54,h9,hh12,hh13]
             ·linarith only[bad,h0,h10,h19,h2,h3,h30,h35,h36,h42,h45,h52,h9,hh10,hh11]
           ·linarith only[bad,h10,h19,h2,h30,h35,h36,h40,h42,h45,h46,h49,h53,h9,hh9]
          ·linarith only[bad,h0,h12,h14,h15,h19,h2,h21,h45,h49,h5,h53,hh5,hh6,hh7]
      ·rcases h41 with h41|h41|h41
       ·rcases lt_or_ge k (22) with hh7|hh7
        ·linarith only[bad,h14,h18,h2,h29,h30,h35,h36,h41,h42,h53,h54,h9,hh3,hh7]
        ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh10|hh10
         ·linarith only[bad,h10,h14,h18,h19,h2,h26,h30,h32,h35,h36,h41,h42,h52,h53,h6,hh10,hh3]
         ·rcases h25 with h25|h25
          ·linarith only[bad,h0,h14,h18,h19,h2,h25,h26,h30,h32,h35,h36,h42,h52,h54,hh10,hh3,hh7]
          ·linarith only[bad,h0,h19,h2,h25,h29,h30,h32,h35,h36,h42,h46,h52,h54,h9,hh10]
       ·linarith only[bad,h14,h18,h2,h26,h3,h30,h35,h36,h41,h53,h54,h6,hh3]
       ·linarith only[h26,h41]
    ·rcases lt_or_ge r (43) with hh3|hh3
     ·linarith only[h10,h3,h4,h40,h46,hh3]
     ·rcases lt_or_ge (g/64) (1) with hh4|hh4
      ·linarith only[h21,h30,h40,hh4]
      ·rcases h49 with h49|h49|h49
       ·linarith only[h40,h49]
       ·rcases lt_or_ge (3*r-2*g-a+i-4*v) (2) with hh7|hh7
        ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh8|hh8
         ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (0) with hh10|hh10
          ·linarith only[bad,h10,h2,h20,h3,h30,h31,h32,h33,h35,h43,h46,h49,h53,h9,hh10,hh8]
          ·rcases lt_or_ge a (1) with hh11|hh11
           ·rcases lt_or_ge e (1) with hh12|hh12
            ·linarith only[bad,h0,h19,h2,h3,h30,h32,h36,h42,h48,h49,h52,hh10,hh11,hh12]
            ·rcases lt_or_ge (k-r+w) (128) with hh13|hh13
             ·linarith only[bad,h0,h10,h14,h2,h30,h35,h36,h42,h49,h52,h9,hh12,hh13,hh7]
             ·rcases lt_or_ge ((k-r+w)/2) (64) with hh14|hh14
              ·linarith only[h16,hh13,hh14]
              ·rcases h51 with h51|h51
               ·rcases lt_or_ge (3*r-2*g-a+i-4*v) (1) with hh16|hh16
                ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh17|hh17
                 ·linarith only[h0,h10,h31,h43,h6,hh17]
                 ·linarith only[bad,h19,h2,h3,h30,h31,h32,h36,h42,h49,h54,hh10,hh11,hh12,hh16,hh17]
                ·linarith only[bad,h0,h10,h14,h15,h2,h30,h35,h36,h42,h51,h52,h9,hh12,hh14,hh16]
               ·rcases lt_or_ge r (65) with hh16|hh16
                ·linarith only[h49,h51,hh16]
                ·rcases h55 with h55|h55
                 ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) (1) with hh18|hh18
                  ·linarith only[h0,h2,h20,h38,h42,h51,h55,hh11,hh18]
                  ·linarith only[bad,h0,h10,h19,h2,h30,h35,h36,h38,h42,h51,h52,hh12,hh16,hh18,hh7]
                 ·linarith only[h55,hh11]
           ·linarith only[bad,h0,h2,h30,h31,h35,h36,h43,h46,h49,h52,h54,h9,hh11,hh8]
         ·linarith only[bad,h0,h19,h2,h3,h30,h31,h35,h36,h42,h45,h49,h54,h9,hh8]
        ·linarith only[bad,h0,h10,h19,h2,h3,h30,h35,h36,h42,h45,h49,h52,h9,hh7]
       ·rcases h25 with h25|h25
        ·linarith only[bad,h0,h19,h2,h21,h25,h35,h36,h45,h49,h53,h9,hh3,hh4]
        ·linarith only[bad,h0,h10,h2,h21,h25,h35,h36,h46,h49,h53,h9,hh3,hh4]
   ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh2|hh2
    ·linarith only[h18,h23,hh2]
    ·rcases h26 with h26|h26
     ·rcases lt_or_ge (g/64) (1) with hh4|hh4
      ·linarith only[h21,h26,h30,hh4]
      ·rcases lt_or_ge ((k-r+w)/2) (42) with hh5|hh5
       ·linarith only[bad,h0,h10,h14,h16,h19,h2,h21,h26,h3,h45,h52,h6,h9,hh4,hh5]
       ·rcases lt_or_ge (k-r+w) (85) with hh6|hh6
        ·linarith only[bad,h0,h10,h14,h15,h2,h21,h26,h3,h52,h6,h9,hh4,hh5,hh6]
        ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh7|hh7
         ·linarith only[h18,h36,hh6,hh7]
         ·rcases h49 with h49|h49|h49
          ·linarith only[h26,h49]
          ·rcases lt_or_ge ((r-e)/2) (32) with hh12|hh12
           ·linarith only[h10,h12,h3,h4,h46,h49,h6,hh12]
           ·rcases lt_or_ge g (97) with hh13|hh13
            ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh14|hh14
             ·linarith only[h0,h10,h31,h43,h6,hh14]
             ·rcases lt_or_ge i (1) with hh15|hh15
              ·rcases lt_or_ge r (66) with hh17|hh17
               ·rcases lt_or_ge v (1) with hh18|hh18
                ·rcases lt_or_ge k (65) with hh19|hh19
                 ·linarith only[bad,h0,h12,h19,h2,h30,h36,h45,h9,hh12,hh13,hh18,hh19]
                 ·linarith only[bad,h0,h12,h2,h30,h34,h35,h36,h54,hh12,hh13,hh18,hh19]
                ·linarith only[h31,h36,h42,h49,hh14,hh15,hh17,hh18]
               ·linarith only[bad,h0,h19,h2,h30,h4,h45,h53,h6,hh13,hh17]
              ·linarith only[bad,h12,h19,h2,h30,h36,h4,h45,h53,hh12,hh13,hh15]
            ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) (2) with hh14|hh14
             ·rcases lt_or_ge ((k-r+w)/2) (64) with hh15|hh15
              ·linarith only[bad,h0,h10,h14,h16,h19,h2,h30,h38,h42,h45,h52,h6,h9,hh13,hh14,hh15]
              ·rcases lt_or_ge ((k-r+w+e)/4) (33) with hh16|hh16
               ·linarith only[bad,h0,h10,h14,h15,h18,h2,h3,h30,h36,h52,h9,hh13,hh15,hh16]
               ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh17|hh17
                ·linarith only[h0,h10,h31,h43,h6,hh17]
                ·rcases lt_or_ge w (131) with hh18|hh18
                 ·linarith only[bad,h0,h14,h17,h18,h2,h30,h31,h33,h35,h42,h53,h54,hh16,hh17,hh18]
                 ·rcases lt_or_ge (g/32) (4) with hh19|hh19
                  ·linarith only[bad,h0,h13,h19,h2,h30,h45,h53,h54,h6,hh18,hh19]
                  ·rcases lt_or_ge (g/64) (2) with hh20|hh20
                   ·linarith only[h13,h21,h30,hh19,hh20]
                   ·rcases lt_or_ge r (90) with hh21|hh21
                    ·linarith only[bad,h0,h19,h2,h21,h3,h31,h42,h45,h54,h6,hh17,hh20,hh21]
                    ·rcases lt_or_ge ((r-e)/2) (45) with hh22|hh22
                     ·linarith only[h12,h6,hh21,hh22]
                     ·rcases lt_or_ge k (91) with hh23|hh23
                      ·linarith only[bad,h0,h10,h12,h19,h2,h21,h3,h36,h45,h52,h9,hh20,hh22,hh23]
                      ·rcases lt_or_ge (g/32) (5) with hh24|hh24
                       ·linarith only[bad,h0,h12,h13,h17,h19,h2,h21,h31,h42,h45,h53,hh17,hh20,hh22,hh23,hh24]
                       ·rcases lt_or_ge D (0) with hh25|hh25
                        ·rcases lt_or_ge r (107) with hh26|hh26
                         ·linarith only[bad,h13,h19,h2,h3,h30,h31,h36,h42,h45,h53,hh17,hh24,hh26]
                         ·rcases lt_or_ge i (1) with hh27|hh27
                          ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh28|hh28
                           ·linarith only[h10,h2,h20,h31,h32,h35,h36,hh17,hh25,hh27,hh28]
                           ·rcases h55 with h55|h55
                            ·linarith only[bad,h0,h13,h17,h19,h2,h30,h32,h33,h42,h45,h52,h54,h55,h6,hh24,hh28]
                            ·linarith only[bad,h0,h17,h19,h2,h3,h30,h32,h33,h42,h52,h54,h55,h6,hh26,hh28]
                          ·linarith only[bad,h19,h2,h3,h30,h31,h42,h45,h53,h6,hh17,hh26,hh27]
                        ·linarith only[bad,h0,h13,h2,h3,h30,h31,h42,h54,h6,h9,hh17,hh24,hh25]
             ·linarith only[bad,h0,h10,h12,h19,h2,h3,h30,h33,h34,h35,h38,h42,h48,h54,hh12,hh14]
          ·linarith only[bad,h0,h14,h18,h2,h21,h33,h35,h48,h49,h53,h54,h6,hh4,hh7]
     ·rcases h40 with h40|h40
      ·rcases lt_or_ge r (22) with hh6|hh6
       ·linarith only[bad,h14,h18,h2,h24,h29,h3,h34,h35,h40,h42,h53,h6,hh2,hh6]
       ·rcases lt_or_ge ((r-e)/2) (11) with hh7|hh7
        ·linarith only[h12,h6,hh6,hh7]
        ·rcases h55 with h55|h55
         ·linarith only[bad,h0,h12,h19,h2,h26,h30,h36,h45,h54,h55,hh7]
         ·linarith only[bad,h0,h12,h14,h18,h2,h26,h30,h34,h35,h36,h52,h53,h55,hh2,hh7]
      ·linarith only[h26,h40]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TZ5Plain67

section Batch68TZ5Ratio67
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem z5_ratio67 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y)) :
  0  ≤  1016*k+656*r-256*e-288*w-708*g+2048*i+102*b-2024*v+400*D+308*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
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
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h16 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h21 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h22 : 0 ≤ y+2*((k-r+w)+e-2*((k-r+w+e)/2)) := by clear * - yl ord zd;omega
  have h23 : 0 ≤ y+2 := by clear * - yl;omega
  have h24 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h25 : 0 ≤ r+i-w := by clear * - wi;omega
  have h26 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h27 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 iv ii;omega
  have h29 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(1016*k+656*r-256*e-288*w-708*g+2048*i+102*b-2024*v+400*D+308*y) := by clear * - bad64;omega
  rcases lt_or_ge r (2) with hh0|hh0
  ·rcases lt_or_ge w (2) with hh1|hh1
   ·rcases h27 with h27|h27
    ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
     ·rcases h29 with h29|h29
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases lt_or_ge ((k-r+w)/2) (0) with hh7|hh7
        ·linarith only[bad,h0,h11,h14,h16,h2,h23,h24,h27,h29,h7,h8,hh7]
        ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh8|hh8
         ·linarith only[h16,h21,h5,hh7,hh8]
         ·rcases lt_or_ge r (1) with hh9|hh9
          ·linarith only[bad,h11,h14,h2,h22,h24,h25,h27,h29,h9,hh5,hh8,hh9]
          ·linarith only[bad,h11,h14,h2,h23,h24,h29,h3,h9,hh1,hh5,hh9]
       ·linarith only[bad,h0,h11,h17,h2,h23,h24,h25,h27,h7,hh5]
      ·rcases h26 with h26|h26
       ·rcases lt_or_ge k (0) with hh6|hh6
        ·linarith only[bad,h11,h14,h2,h23,h24,h26,h27,h29,h8,hh6]
        ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh7|hh7
         ·linarith only[h12,h14,h21,h26,hh3,hh6,hh7]
         ·rcases lt_or_ge w (1) with hh9|hh9
          ·linarith only[bad,h0,h11,h14,h2,h22,h24,h27,h29,h9,hh7,hh9]
          ·linarith only[bad,h11,h14,h2,h22,h23,h24,h29,h3,h9,hh7,hh9]
       ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh6|hh6
        ·linarith only[h12,h14,h21,h26,hh3,hh6]
        ·rcases lt_or_ge w (1) with hh7|hh7
         ·linarith only[bad,h0,h11,h14,h2,h22,h24,h27,h29,h9,hh6,hh7]
         ·linarith only[bad,h11,h14,h2,h22,h23,h24,h29,h3,h9,hh6,hh7]
     ·linarith only[h12,h5,hh0,hh3]
    ·linarith only[h27,hh0]
   ·linarith only[bad,h11,h17,h2,h23,h24,h25,h3,h6,h9,hh1]
  ·rcases h26 with h26|h26
   ·linarith only[bad,h0,h17,h2,h23,h24,h26,h6,h8,h9,hh0]
   ·rcases lt_or_ge ((r-e)/2) (1) with hh2|hh2
    ·linarith only[h12,h6,hh0,hh2]
    ·linarith only[bad,h0,h12,h17,h2,h23,h24,h26,h4,h9,hh0,hh2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h23 : 0 ≤ y+2 := by clear * - yl;omega
  have h24 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h29 : 0 ≤ r-g := by clear * - gr;omega
  have h30 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(1016*k+656*r-256*e-288*w-708*g+2048*i+102*b-2024*v+400*D+308*y) := by clear * - bad64;omega
  rcases h30 with h30|h30
  ·linarith only[bad,h0,h17,h2,h23,h24,h29,h3,h30,h6,h9]
  ·linarith only[bad,h0,h17,h2,h23,h24,h30,h4,h6,h8,h9]
 ·have near:=ny un np (by omega)
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h23 : 0 ≤ y+2 := by clear * - yl;omega
  have h24 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h25 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve iv ii;omega
  have h29 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h32 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h34 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr iv ii;omega
  have h35 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
  have h36 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h37 : 0 ≤ D+1-n := by clear * - near;omega
  have h38 : 0 ≤ r+i-2 ∨ 0 ≤ D-g+0 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
  have h39 : 0 ≤ r+i-6 ∨ 0 ≤ D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
  have h49 : 0 ≤ y-g+2*r+2*i-2*e ∨ 0 ≤ y-g+2*e := by clear * - near lg;omega
  have h52 : 0 ≤ y-g+2*e ∨ 0 ≤ y-g+r+i+2-2*e ∨ 0 ≤ y-g+r+w+1-2*e := by clear * - near np nv0 an np;omega
  have h53 : 0 ≤ y-D+8 := by clear * - near;omega
  have h54 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h56 : 0 ≤ y-2*D+g-2*e ∨ 0 ≤ D-g+2*e := by clear * - near;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(1016*k+656*r-256*e-288*w-708*g+2048*i+102*b-2024*v+400*D+308*y) := by clear * - bad64;omega
  rcases h49 with h49|h49
  ·rcases h38 with h38|h38
   ·rcases h35 with h35|h35
    ·linarith only[bad,h0,h2,h23,h24,h29,h3,h35,h37,h53,h6,h9]
    ·rcases lt_or_ge k (1) with hh5|hh5
     ·rcases lt_or_ge i (1) with hh6|hh6
      ·linarith only[h2,h3,h32,h38,h9,hh5,hh6]
      ·rcases lt_or_ge k (0) with hh7|hh7
       ·linarith only[h2,h3,h32,h38,h4,h9,hh7]
       ·rcases h54 with h54|h54
        ·linarith only[bad,h2,h32,h35,h37,h4,h49,h54,h6,hh6,hh7]
        ·linarith only[bad,h2,h29,h35,h37,h4,h5,h54,h9,hh6,hh7]
     ·rcases h25 with h25|h25
      ·rcases h56 with h56|h56
       ·rcases h39 with h39|h39
        ·linarith only[bad,h2,h25,h32,h35,h37,h39,h5,h56,h9,hh5]
        ·linarith only[bad,h0,h2,h25,h32,h39,h49,h5,h56,hh5]
       ·linarith only[bad,h0,h2,h25,h29,h49,h56,h6,h9,hh5]
      ·rcases h39 with h39|h39
       ·rcases h52 with h52|h52|h52
        ·linarith only[bad,h0,h2,h32,h35,h37,h39,h4,h52,h6,h9]
        ·linarith only[bad,h0,h2,h25,h32,h35,h37,h39,h4,h52,h9]
        ·linarith only[bad,h0,h2,h25,h29,h3,h35,h37,h39,h52,h9]
       ·rcases lt_or_ge v (1) with hh11|hh11
        ·linarith only[bad,h0,h2,h25,h29,h39,h49,h9,hh11,hh5]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh12|hh12
         ·linarith only[h12,h38,h4,h6,hh11,hh12]
         ·rcases h52 with h52|h52|h52
          ·linarith only[bad,h0,h12,h2,h32,h39,h4,h52,h6,h9,hh12]
          ·linarith only[bad,h0,h12,h2,h25,h32,h39,h4,h52,h9,hh12]
          ·linarith only[bad,h0,h12,h2,h25,h29,h39,h52,h9,hh11,hh12]
   ·rcases h25 with h25|h25
    ·linarith only[bad,h2,h25,h32,h36,h38,h49,h5,h7,h9]
    ·linarith only[bad,h0,h11,h2,h25,h32,h38,h4,h49,h9]
  ·rcases h38 with h38|h38
   ·rcases lt_or_ge w (2) with hh5|hh5
    ·rcases h34 with h34|h34
     ·linarith only[bad,h0,h2,h32,h34,h36,h38,h49,h6,hh5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
      ·linarith only[h12,h34,h6,hh8]
      ·linarith only[bad,h0,h12,h2,h32,h36,h4,h49,h6,h9,hh8]
    ·linarith only[bad,h2,h29,h3,h36,h4,h49,h6,h9,hh5]
   ·rcases h34 with h34|h34
    ·rcases lt_or_ge w (1) with hh5|hh5
     ·linarith only[bad,h0,h11,h2,h32,h34,h38,h49,h9,hh5]
     ·linarith only[bad,h11,h2,h29,h3,h38,h49,h6,h9,hh5]
    ·linarith only[bad,h0,h2,h32,h34,h38,h4,h49,h6,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h19 : 0 ≤ (2*k-w+3*i-b-4*v)-2*k+w-3*i+b+4*v ∧ 0 ≤ -((2*k-w+3*i-b-4*v)-2*k+w-3*i+b+4*v) := by omega
  have h23 : 0 ≤ y+2 := by clear * - yl;omega
  have h24 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h33 : 0 ≤ D+2-((k-r+w+e)%2)-e := by clear * - lo ord zz en eu;omega
  have h39 : 0 ≤ (3*r-2*g-a+i-4*v)+a+i+4*v-2 ∨ 0 ≤ i-1 ∨ 0 ≤ g-64 := by clear * - gd ge wm wv an ii vn ii vn;omega
  have h40 : 0 ≤ y+2*((k-r+w+e)%2) := by clear * - yl ord zz;omega
  have h41 : 0 ≤ (3*r-2*g-a+i-4*v)-3*r+2*g+a-i+4*v ∧ 0 ≤ -((3*r-2*g-a+i-4*v)-3*r+2*g+a-i+4*v) := by omega
  have h44 : 0 ≤ 2*D+2+(2*k-w+3*i-b-4*v) := by clear * - lo so;omega
  have h45 : 0 ≤ 3*r-2*g+i-a-4*v := by clear * - wm wv ii vn;omega
  have h47 : 0 ≤ 3*r-2*g+2*i := by clear * - wm wv an vn ii vn;omega
  have h51 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(1016*k+656*r-256*e-288*w-708*g+2048*i+102*b-2024*v+400*D+308*y) := by clear * - bad64;omega
  rcases h39 with h39|h39|h39
  ·linarith only[bad,h0,h10,h19,h2,h23,h24,h3,h33,h39,h40,h41,h44,h51,h9]
  ·linarith only[bad,h10,h19,h2,h23,h24,h3,h33,h39,h40,h44,h45,h51,h9]
  ·linarith only[bad,h0,h10,h19,h2,h23,h3,h33,h39,h40,h44,h47,h51,h9]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TZ5Ratio67

section Batch68TZ5Log67
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem z5_log67 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl:(if 8 ≤ (e+u)%16 then (-8:ℤ) else if 4 ≤ (e+u)%16 then -4 else 0) ≤ y)
 (ny:u=0 → 0<n → 0<g → (D+2*e)%16=0 ∧ n+e-(n+e)%16 ≤ y) :
  0  ≤  590*k+1060*r-470*e-240*w-744*g+2048*i+73*b-2048*v+590*D+154*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h18 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h21 : 0 ≤ (k-r+w)+e-16*((k-r+w+e)/16) ∧ 0 ≤ 15-(k-r+w)-e+16*((k-r+w+e)/16) := by omega
  have h22 : 0 ≤ y+8 := by clear * - yl;split_ifs at yl <;> omega
  have h23 : 0 ≤ y+4 ∨ 0 ≤ e+(k-r+w)-16*((k-r+w+e)/16)-8 := by clear * - yl ord zd;split_ifs at yl <;> omega
  have h24 : 0 ≤ y ∨ 0 ≤ e+(k-r+w)-16*((k-r+w+e)/16)-4 := by clear * - yl ord zd;split_ifs at yl <;> omega
  have h25 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h26 : 0 ≤ r+i-w := by clear * - wi;omega
  have h27 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h28 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 iv ii;omega
  have h29 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by clear * - z3 iv ii;omega
  have h30 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(590*k+1060*r-470*e-240*w-744*g+2048*i+73*b-2048*v+590*D+154*y) := by clear * - bad64;omega
  rcases h23 with h23|h23
  ·rcases h24 with h24|h24
   ·rcases h27 with h27|h27
    ·rcases h28 with h28|h28
     ·rcases h30 with h30|h30
      ·linarith only[bad,h0,h11,h14,h2,h24,h25,h26,h28,h30,h7]
      ·linarith only[bad,h0,h11,h14,h2,h24,h25,h27,h30,h8,h9]
     ·linarith only[bad,h0,h17,h2,h24,h25,h27,h28,h4,h6,h9]
    ·rcases h28 with h28|h28
     ·rcases h30 with h30|h30
      ·linarith only[bad,h0,h11,h14,h2,h24,h25,h26,h28,h30,h7]
      ·linarith only[bad,h0,h11,h14,h2,h24,h25,h27,h28,h30,h9]
     ·linarith only[bad,h0,h17,h2,h24,h25,h27,h28,h4,h6,h9]
   ·rcases lt_or_ge i (1) with hh3|hh3
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·rcases h27 with h27|h27
      ·rcases lt_or_ge ((k-r+w+e)/16) (0) with hh6|hh6
       ·linarith only[h12,h14,h21,h27,h8,hh3,hh4,hh6]
       ·rcases h28 with h28|h28
        ·linarith only[bad,h0,h11,h14,h17,h2,h23,h24,h25,h26,h28,h6,hh6]
        ·linarith only[h12,h28,h6,hh4]
      ·rcases lt_or_ge ((k-r+w+e)/16) (0) with hh6|hh6
       ·linarith only[h12,h14,h21,h27,hh4,hh6]
       ·rcases h28 with h28|h28
        ·linarith only[bad,h0,h11,h14,h17,h2,h23,h24,h25,h26,h28,h6,hh6]
        ·linarith only[h12,h28,h6,hh4]
     ·rcases h29 with h29|h29|h29
      ·linarith only[bad,h0,h12,h17,h2,h23,h25,h29,h5,h8,h9,hh4]
      ·linarith only[bad,h0,h12,h17,h2,h23,h25,h29,h4,h5,h9,hh4]
      ·linarith only[bad,h0,h12,h17,h2,h23,h25,h29,h4,h5,h9,hh4]
    ·linarith only[bad,h11,h17,h2,h23,h25,h4,h7,h8,h9,hh3]
  ·rcases h27 with h27|h27
   ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh3|hh3
    ·linarith only[bad,h14,h17,h18,h2,h22,h25,h27,h4,h5,h8,h9,hh3]
    ·rcases lt_or_ge ((k-r+w+e)/16) (0) with hh6|hh6
     ·linarith only[h18,h21,hh3,hh6]
     ·linarith only[bad,h0,h11,h14,h17,h2,h22,h23,h25,h26,h4,h6,hh6]
   ·rcases h28 with h28|h28
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·rcases lt_or_ge ((k-r+w+e)/16) (0) with hh5|hh5
      ·linarith only[h12,h14,h21,h27,hh4,hh5]
      ·linarith only[bad,h0,h11,h14,h17,h2,h22,h23,h25,h26,h28,h6,hh5]
     ·linarith only[bad,h0,h12,h17,h2,h22,h25,h27,h28,h5,h9,hh4]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[h12,h28,h6,hh4]
     ·rcases h30 with h30|h30
      ·linarith only[bad,h0,h12,h14,h2,h22,h25,h28,h30,h4,hh4]
      ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh7|hh7
       ·linarith only[bad,h0,h14,h17,h18,h2,h22,h25,h27,h4,h5,h9,hh7]
       ·linarith only[bad,h0,h12,h14,h18,h2,h22,h25,h30,h4,h9,hh4,hh7]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h22 : 0 ≤ y+8 := by clear * - yl;split_ifs at yl <;> omega
  have h25 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h30 : 0 ≤ r-g := by clear * - gr;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(590*k+1060*r-470*e-240*w-744*g+2048*i+73*b-2048*v+590*D+154*y) := by clear * - bad64;omega
  linarith only[bad,h0,h17,h2,h22,h25,h30,h4,h6,h8,h9]
 ·have near:=ny un np (by omega)
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h25 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h26 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve iv ii;omega
  have h31 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h32 : 0 ≤ n+r+i-g := by clear * - nv0 an kn ki rn ii np;omega
  have h33 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h35 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr iv ii;omega
  have h36 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
  have h37 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h41 : 0 ≤ D-g+2*e ∨ 0 ≤ g-D-2*e-16 := by clear * - near gd;omega
  have h42 : 0 ≤ y-g ∨ 0 ≤ g-e-n-1 := by clear * - near gd;omega
  have h44 : 0 ≤ y-n-e+15 := by clear * - near;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(590*k+1060*r-470*e-240*w-744*g+2048*i+73*b-2048*v+590*D+154*y) := by clear * - bad64;omega
  rcases h41 with h41|h41
  ·rcases h36 with h36|h36
   ·linarith only[bad,h0,h11,h2,h25,h31,h36,h37,h4,h44,h6,h9]
   ·rcases h42 with h42|h42
    ·rcases h26 with h26|h26
     ·linarith only[bad,h0,h11,h2,h26,h33,h37,h42,h7,h9]
     ·rcases h35 with h35|h35
      ·linarith only[bad,h0,h11,h2,h26,h33,h35,h37,h42,h9]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·linarith only[h12,h35,h6,hh7]
       ·linarith only[bad,h0,h12,h2,h33,h4,h41,h42,h6,h9,hh7]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
     ·linarith only[h12,h3,h36,h4,h42,h5,hh6]
     ·rcases lt_or_ge w (3) with hh7|hh7
      ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
       ·rcases lt_or_ge k (1) with hh10|hh10
        ·linarith only[bad,h12,h2,h3,h33,h36,h41,h44,h9,hh10,hh6,hh7]
        ·rcases h26 with h26|h26
         ·linarith only[bad,h0,h12,h2,h26,h33,h36,h41,h42,h44,hh10,hh9]
         ·linarith only[bad,h12,h2,h26,h33,h36,h4,h41,h42,h44,hh7,hh9]
       ·linarith only[bad,h0,h12,h2,h33,h36,h4,h41,h44,h6,h9,hh9]
      ·linarith only[bad,h2,h31,h36,h4,h41,h42,h44,h6,h9,hh7]
  ·linarith only[bad,h0,h2,h32,h33,h37,h4,h41,h44,h5,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h18 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h19 : 0 ≤ (2*k-w+3*i-b-4*v)-2*k+w-3*i+b+4*v ∧ 0 ≤ -((2*k-w+3*i-b-4*v)-2*k+w-3*i+b+4*v) := by omega
  have h22 : 0 ≤ y+8 := by clear * - yl;split_ifs at yl <;> omega
  have h25 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h26 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve iv ii;omega
  have h27 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by clear * - gd ge;omega
  have h31 : 0 ≤ (2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e-2*((k-r+w+e)%2)-8*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) ∧ 0 ≤ -(2*k-w+3*i-b-4*v)-(3*r-2*g-a+i-4*v)-b-4*a+4*i-2*e+2*((k-r+w+e)%2)+8*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) := by clear * - ord zz wm so gd er tw;omega
  have h32 : 0 ≤ ((k-r+w+e)%2) ∧ 0 ≤ 1-((k-r+w+e)%2) := by omega
  have h33 : 0 ≤ D+e+((k-r+w+e)%2) := by clear * - lo ord zz en eu;omega
  have h34 : 0 ≤ D+2-((k-r+w+e)%2)-e := by clear * - lo ord zz en eu;omega
  have h39 : 0 ≤ (3*r-2*g-a+i-4*v)+a+i+4*v-1 ∨ 0 ≤ g-64 := by clear * - gd ge wm wv an ii vn ii vn;omega
  have h41 : 0 ≤ (3*r-2*g-a+i-4*v)-3*r+2*g+a-i+4*v ∧ 0 ≤ -((3*r-2*g-a+i-4*v)-3*r+2*g+a-i+4*v) := by omega
  have h42 : 0 ≤ (3*r-2*g-a+i-4*v) := by clear * - wm wv ii vn;omega
  have h44 : 0 ≤ 2*D+2+(2*k-w+3*i-b-4*v) := by clear * - lo so;omega
  have h45 : 0 ≤ 3*r-2*g+i-a-4*v := by clear * - wm wv ii vn;omega
  have h47 : 0 ≤ 3*r-2*g+2*i := by clear * - wm wv an vn ii vn;omega
  have h49 : 0 ≤ g-64 ∨ 0 ≤ r-22+2*i := by clear * - gd ge wm wv an ii vn;omega
  have h51 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h52 : 0 ≤ 2*r+i-4*v-w := by clear * - wv ii vn;omega
  have h54 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va iv ii;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(590*k+1060*r-470*e-240*w-744*g+2048*i+73*b-2048*v+590*D+154*y) := by clear * - bad64;omega
  rcases h39 with h39|h39
  ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (0) with hh1|hh1
   ·linarith only[bad,h10,h19,h2,h22,h25,h31,h32,h34,h39,h42,h44,h45,h51,h9,hh1]
   ·rcases h49 with h49|h49
    ·linarith only[bad,h0,h10,h19,h2,h22,h39,h41,h44,h45,h49,h51,h6]
    ·rcases lt_or_ge r (22) with hh6|hh6
     ·linarith only[bad,h19,h2,h22,h25,h3,h31,h32,h34,h39,h41,h45,h51,h6,hh1,hh6]
     ·rcases h27 with h27|h27
      ·linarith only[bad,h0,h10,h19,h2,h22,h27,h39,h41,h44,h45,h51,h6]
      ·rcases h26 with h26|h26
       ·rcases lt_or_ge ((r-e)/2) (11) with hh9|hh9
        ·linarith only[h12,h6,hh6,hh9]
        ·linarith only[bad,h0,h10,h12,h19,h2,h22,h26,h27,h44,h49,h51,hh9]
       ·rcases lt_or_ge ((r-e)/2) (11) with hh9|hh9
        ·linarith only[h12,h6,hh6,hh9]
        ·rcases h54 with h54|h54
         ·linarith only[bad,h0,h10,h12,h19,h2,h22,h26,h27,h44,h51,h54,hh9]
         ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh11|hh11
          ·linarith only[bad,h0,h14,h18,h19,h2,h22,h25,h4,h44,h51,h54,h6,h9,hh11]
          ·linarith only[bad,h0,h12,h14,h18,h2,h22,h27,h32,h33,h34,h51,h52,h54,hh11,hh9]
  ·linarith only[bad,h0,h10,h19,h2,h22,h39,h44,h45,h47,h51,h6]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TZ5Log67

section Batch68TZH6New66
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzh6new66 (ft:Frame 6 0 i b v k r e w g a z u n D)
  (tw:(e+u)%4≤1) (hc:c=g-g%128) :
  0≤19*k+33*r-14*e-12*w-19*g+71*i-4*b-63*v+19*D+1*c:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h7 : 0≤r := by clear * - rn;omega
  have h8 : 0≤k+i := by clear * - ki;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤r-e := by clear * - rn er en eu;omega
  have h15 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h20 : 0≤c-128*(g/128) ∧ 0≤-(c-128*(g/128)) := by omega
  have h21 : 0≤g-128*(g/128) ∧ 0≤127+128*(g/128)-g := by omega
  have h22 : 0≤g ∧ 0≤-(g) := by omega
  have h26 : 0≤r+i-w := by omega
  have h27 : 0≤w ∨ 0≤w+k := by clear * - zero;omega
  have h28 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by omega
  have h30 : 0≤D+(k-r+w) ∨ 0≤D-(k-r+w) := by clear * - zl;omega
  by_contra! bad64
  have bad : 0≤-1-(19*k+33*r-14*e-12*w-19*g+71*i-4*b-63*v+19*D+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (g/128) (0) with hh1|hh1
  ·linarith only[h21,h22,hh1]
  ·rcases h28 with h28|h28
   ·rcases h30 with h30|h30
    ·linarith only[bad,h0,h1,h11,h15,h20,h22,h26,h28,h30,h7,hh1]
    ·rcases h27 with h27|h27
     ·linarith only[bad,h0,h11,h15,h2,h20,h22,h27,h30,h8,h9,hh1]
     ·linarith only[bad,h0,h11,h15,h2,h20,h22,h27,h28,h30,h9,hh1]
   ·linarith only[bad,h0,h18,h2,h20,h22,h28,h4,h6,h9,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h20 : 0≤c-128*(g/128) ∧ 0≤-(c-128*(g/128)) := by omega
  have h21 : 0≤g-128*(g/128) ∧ 0≤127+128*(g/128)-g := by omega
  have h22 : 0≤g-64 := by omega
  have h24 : 0≤r-g := by omega
  have h28 : 0≤2*r+i-w := by omega
  by_contra! bad64
  have bad : 0≤-1-(19*k+33*r-14*e-12*w-19*g+71*i-4*b-63*v+19*D+1*c) := by clear * - bad64;omega
  linarith only[bad,h0,h18,h2,h20,h21,h22,h24,h28,h4,h6,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h7 : 0≤r := by clear * - rn;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤r-e := by clear * - rn er en eu;omega
  have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h20 : 0≤c-128*(g/128) ∧ 0≤-(c-128*(g/128)) := by omega
  have h21 : 0≤g-128*(g/128) ∧ 0≤127+128*(g/128)-g := by omega
  have h22 : 0≤g-64 := by omega
  have h24 : 0≤k-r+w ∧ 0≤-(k-r+w) := by omega
  have h26 : 0≤-v ∨ 0≤r-2 := by omega
  have h28 : 0≤r+i-g+D := by omega
  by_contra! bad64
  have bad : 0≤-1-(19*k+33*r-14*e-12*w-19*g+71*i-4*b-63*v+19*D+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (g/128) (0) with hh1|hh1
  ·linarith only[h21,h22,hh1]
  ·rcases lt_or_ge k (1) with hh3|hh3
   ·linarith only[bad,h0,h11,h2,h20,h24,h28,h7,h9,hh1,hh3]
   ·rcases h26 with h26|h26
    ·linarith only[bad,h0,h1,h11,h20,h24,h26,h28,h6,hh1,hh3]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
     ·linarith only[h12,h26,h6,hh6]
     ·linarith only[bad,h0,h12,h2,h20,h24,h28,h4,h6,h9,hh1,hh6]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h3 : 0≤v := by clear * - vn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤a := by clear * - an;omega
  have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0≤g-64*(g/64) ∧ 0≤-(g-64*(g/64)) := by clear * - gd;omega
  have h15 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by omega
  have h16 : 0≤D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h17 : 0≤(k-r+w)-2*((k-r+w)/2) ∧ 0≤1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h19 : 0≤(k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h20 : 0≤c-128*(g/128) ∧ 0≤-(c-128*(g/128)) := by omega
  have h21 : 0≤g-128*(g/128) ∧ 0≤127+128*(g/128)-g := by omega
  have h22 : 0≤g-64 := by omega
  have h23 : 0≤-v ∨ 0≤e-1 := by omega
  have h24 : 0≤w-2*g-a+r ∧ 0≤-(w-2*g-a+r) := by omega
  have h25 : 0≤2*r+i-4*v-w := by omega
  have h26 : 0≤4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0≤-v ∨ 0≤a-1 ∧ 0≤1-a := by omega
  by_contra! bad64
  have bad : 0≤-1-(19*k+33*r-14*e-12*w-19*g+71*i-4*b-63*v+19*D+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (g/128) (0) with hh1|hh1
  ·linarith only[h21,h22,hh1]
  ·rcases lt_or_ge w (84) with hh2|hh2
   ·linarith only[bad,h0,h10,h18,h2,h20,h22,h24,h4,h6,h9,hh1,hh2]
   ·rcases lt_or_ge ((k-r+w)/2) (41) with hh3|hh3
    ·linarith only[bad,h0,h10,h15,h17,h18,h2,h20,h24,h3,h6,h9,hh1,hh2,hh3]
    ·rcases lt_or_ge ((k-r+w+e)/4) (21) with hh4|hh4
     ·linarith only[bad,h0,h10,h15,h16,h19,h2,h20,h24,h3,h5,h9,hh1,hh2,hh3,hh4]
     ·rcases lt_or_ge ((k-r+w)/2) (42) with hh5|hh5
      ·rcases lt_or_ge r (44) with hh6|hh6
       ·linarith only[bad,h10,h15,h17,h18,h2,h20,h22,h24,h3,h6,h9,hh1,hh5,hh6]
       ·rcases lt_or_ge ((r-e)/2) (22) with hh7|hh7
        ·linarith only[h12,h6,hh6,hh7]
        ·rcases h27 with h27|h27
         ·linarith only[bad,h0,h10,h12,h15,h17,h18,h19,h2,h20,h24,h27,h9,hh1,hh4,hh5,hh7]
         ·linarith only[bad,h0,h12,h15,h17,h18,h2,h20,h24,h27,h6,h9,hh1,hh2,hh5,hh7]
      ·rcases lt_or_ge k (43) with hh6|hh6
       ·rcases lt_or_ge r (43) with hh7|hh7
        ·linarith only[h10,h22,h24,h25,h3,h4,hh7]
        ·rcases lt_or_ge i (1) with hh8|hh8
         ·linarith only[h10,h15,h17,h2,h22,h24,h3,h9,hh5,hh6,hh8]
         ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh9|hh9
          ·rcases lt_or_ge ((r-e)/2) (22) with hh10|hh10
           ·linarith only[bad,h10,h12,h15,h16,h19,h2,h20,h24,h4,h9,hh1,hh10,hh5,hh7,hh8,hh9]
           ·linarith only[bad,h10,h12,h15,h18,h19,h2,h20,h24,h5,h9,hh1,hh10,hh6,hh8,hh9]
          ·linarith only[h15,h19,h2,h25,h3,h4,h6,h9,hh6,hh9]
       ·rcases lt_or_ge (k-r+w) (85) with hh7|hh7
        ·rcases h27 with h27|h27
         ·linarith only[bad,h0,h1,h10,h15,h16,h20,h22,h24,h27,h6,hh1,hh5,hh6,hh7]
         ·linarith only[bad,h0,h15,h16,h2,h20,h22,h24,h27,h6,h9,hh1,hh5,hh6,hh7]
        ·rcases lt_or_ge ((r-e)/2) (22) with hh8|hh8
         ·rcases lt_or_ge r (43) with hh9|hh9
          ·linarith only[h10,h22,h24,h25,h3,h4,hh9]
          ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh10|hh10
           ·linarith only[h12,h19,hh10,hh7,hh8,hh9]
           ·rcases lt_or_ge (g/64) (2) with hh11|hh11
            ·rcases lt_or_ge i (1) with hh12|hh12
             ·rcases h27 with h27|h27
              ·rcases lt_or_ge w (86) with hh14|hh14
               ·linarith only[bad,h0,h1,h10,h15,h18,h19,h20,h24,h27,h6,hh1,hh10,hh14,hh9]
               ·linarith only[h12,h13,h26,h6,hh11,hh12,hh14,hh8]
              ·linarith only[h12,h22,h24,h26,h27,h6,hh12,hh8]
             ·linarith only[bad,h1,h13,h15,h18,h19,h20,h25,h6,hh1,hh10,hh11,hh12,hh6,hh9]
            ·linarith only[h10,h12,h13,h24,h26,h3,h4,h6,hh11,hh8]
         ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh9|hh9
          ·rcases lt_or_ge (g/64) (2) with hh10|hh10
           ·rcases h23 with h23|h23
            ·linarith only[bad,h0,h12,h13,h15,h18,h19,h2,h20,h23,h5,h9,hh1,hh10,hh8,hh9]
            ·linarith only[h19,h23,hh7,hh9]
           ·linarith only[bad,h0,h10,h13,h15,h18,h19,h2,h20,h21,h24,h3,h5,h9,hh10,hh9]
          ·rcases lt_or_ge (g/64) (2) with hh10|hh10
           ·linarith only[bad,h0,h12,h13,h15,h18,h19,h2,h20,h25,h26,h9,hh1,hh10,hh8,hh9]
           ·rcases lt_or_ge (g/128) (1) with hh14|hh14
            ·linarith only[h13,h21,hh10,hh14]
            ·linarith only[bad,h0,h10,h18,h2,h20,h21,h24,h25,h26,h6,h9,hh14]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TZH6New66

section Batch68TZThree66
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 28000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frz3low67 (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D)) :
  0 ≤ 5*k+3*r-3*e-2*w-3*g+14*i-4*b-9*v+2*(2*D)+2*(g-g%16)+4*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by omega
  have h16 : 0 ≤ D+(u-z/2)-2*((u-z/2)/2) := by omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h21 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((5)*k+(3)*r+(-3)*e+(-2)*w+(-3)*g+(14)*i+(-4)*b+(-9)*v+(2)*(2*D)+(2)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[h11,h6,h7,hh1]
  ·rcases lt_or_ge (g/16) (0) with hh2|hh2
   ·linarith only[h13,h19,hh2]
   ·rcases lt_or_ge k (3) with hh4|hh4
    ·rcases h21 with h21|h21
     ·rcases h24 with h24|h24
      ·rcases h22 with h22|h22
       ·linarith only[bad,h0,h1,h11,h19,h20,h22,h24,h6,h9,hh1,hh2]
       ·linarith only[bad,h0,h1,h19,h22,h24,h6,h9,hh2,hh4]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
        ·linarith only[bad,h1,h11,h15,h19,h21,h24,h6,h8,h9,hh2,hh7,hh8]
        ·linarith only[bad,h0,h1,h11,h15,h19,h21,h24,h8,h9,hh1,hh2,hh8]
       ·linarith only[bad,h0,h1,h11,h18,h19,h21,h8,h9,hh2,hh7]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·rcases h22 with h22|h22
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh8|hh8
        ·linarith only[h11,h15,h17,h21,h6,hh6,hh8]
        ·linarith only[bad,h0,h1,h11,h15,h16,h19,h20,h22,h6,h9,hh1,hh2,hh8]
       ·linarith only[h11,h22,h6,hh6]
      ·linarith only[bad,h0,h1,h11,h18,h19,h21,h8,h9,hh2,hh6]
    ·linarith only[bad,h0,h1,h11,h18,h19,h20,h4,h6,hh1,hh2,hh4]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((5)*k+(3)*r+(1)*e+(-2)*w+(-3)*g+(14)*i+(-4)*b+(-9)*v+(2)*(2*D)+(2)*(16*(g/16))) := by clear * - bad64;omega
  rcases h25 with h25|h25
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·linarith only[bad,h0,h1,h20,h21,h24,h25,h3,h5,h9,hh1]
  ·linarith only[bad,h0,h1,h14,h20,h21,h25,h4,h5,h8,h9]
 ·have hn : g=8 → 4≤2*D ∧ (4≤n → 12≤2*D) := hf un np zz
  rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h22 : 0 ≤ g-9 ∨ 0 ≤ 3-n ∨ 0 ≤ 2*D-12 := by omega
  have h23 : 0 ≤ g-8 := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h26 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h30 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h31 : 0 ≤ r+i-g+2*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((5)*k+(3)*r+(1)*e+(-2)*w+(-3)*g+(14)*i+(-4)*b+(-9)*v+(2)*(2*D)+(2)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh1|hh1
  ·linarith only[h14,h23,hh1]
  ·rcases h30 with h30|h30
   ·rcases h22 with h22|h22|h22
    ·rcases lt_or_ge (g/8) (2) with hh4|hh4
     ·linarith only[h13,h22,hh4]
     ·rcases lt_or_ge (g/16) (1) with hh6|hh6
      ·linarith only[h13,h14,hh4,hh6]
      ·linarith only[bad,h0,h1,h14,h26,h31,h5,h7,h8,h9,hh6]
    ·linarith only[bad,h0,h1,h10,h22,h23,h26,h3,h30,h31,h5,h9,hh1]
    ·rcases lt_or_ge g (9) with hh4|hh4
     ·linarith only[bad,h0,h1,h22,h26,h5,h7,h8,h9,hh1,hh4]
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·linarith only[h13,hh4,hh5]
      ·rcases lt_or_ge (g/16) (1) with hh6|hh6
       ·linarith only[h13,h14,hh5,hh6]
       ·linarith only[bad,h0,h1,h14,h26,h31,h5,h7,h8,h9,hh6]
   ·rcases h22 with h22|h22|h22
    ·rcases lt_or_ge (g/8) (2) with hh4|hh4
     ·linarith only[h13,h22,hh4]
     ·rcases lt_or_ge (g/16) (1) with hh6|hh6
      ·linarith only[h13,h14,hh4,hh6]
      ·linarith only[bad,h0,h1,h14,h26,h31,h5,h7,h8,h9,hh6]
    ·rcases lt_or_ge D (2) with hh4|hh4
     ·linarith only[bad,h0,h1,h23,h26,h3,h31,h5,h9,hh1,hh4]
     ·rcases lt_or_ge w (3) with hh5|hh5
      ·rcases h25 with h25|h25
       ·linarith only[bad,h0,h1,h22,h23,h25,h26,h30,h31,h5,hh1,hh5]
       ·rcases lt_or_ge ((r-e)/2) (2) with hh7|hh7
        ·linarith only[bad,h1,h12,h22,h23,h26,h30,h31,h4,h6,hh1,hh5,hh7]
        ·linarith only[bad,h0,h1,h12,h22,h25,h26,h30,h9,hh1,hh4,hh5,hh7]
      ·rcases lt_or_ge k (2) with hh6|hh6
       ·linarith only[bad,h2,h22,h26,h3,h30,h5,h9,hh1,hh4,hh5,hh6]
       ·linarith only[bad,h0,h1,h22,h26,h30,h5,h9,hh1,hh4,hh5,hh6]
    ·rcases lt_or_ge g (9) with hh4|hh4
     ·linarith only[bad,h0,h1,h22,h26,h5,h7,h8,h9,hh1,hh4]
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·linarith only[h13,hh4,hh5]
      ·rcases lt_or_ge (g/16) (1) with hh6|hh6
       ·linarith only[h13,h14,hh5,hh6]
       ·linarith only[bad,h0,h1,h14,h26,h31,h5,h7,h8,h9,hh6]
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
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((5)*k+(3)*r+(1)*e+(-2)*w+(-3)*g+(14)*i+(-4)*b+(-9)*v+(2)*(2*D)+(2)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h14,h21,hh0]
  ·rcases lt_or_ge k (7) with hh1|hh1
   ·rcases lt_or_ge (u/2) (3) with hh2|hh2
    ·rcases lt_or_ge ((r-e)/2) (3) with hh3|hh3
     ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh2,hh3]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases lt_or_ge k (6) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·rcases lt_or_ge w (9) with hh7|hh7
         ·linarith only[bad,h0,h1,h10,h20,h21,h24,h3,h5,h9,hh0,hh7]
         ·rcases lt_or_ge u (5) with hh8|hh8
          ·rcases lt_or_ge k (5) with hh9|hh9
           ·linarith only[h2,h3,h9,hh6,hh7,hh9]
           ·rcases lt_or_ge (u/2) (2) with hh10|hh10
            ·linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h5,h9,hh0,hh10,hh4,hh7,hh9]
            ·linarith only[bad,h0,h1,h10,h11,h17,h18,h21,h24,h5,h9,hh0,hh10,hh8,hh9]
          ·linarith only[h12,h17,h2,h22,h3,h5,h9,hh3,hh5,hh6,hh8]
        ·linarith only[bad,h1,h10,h12,h13,h20,h24,h3,h5,h9,hh0,hh3,hh4,hh6]
       ·rcases h23 with h23|h23
        ·linarith only[bad,h0,h1,h10,h11,h13,h17,h19,h20,h23,h24,h5,hh0,hh2,hh4,hh5]
        ·linarith only[bad,h0,h1,h10,h12,h13,h20,h23,h24,h9,hh0,hh3,hh4,hh5]
      ·linarith only[bad,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h5,h9,hh1,hh2,hh4]
    ·rcases lt_or_ge (g/8) (2) with hh3|hh3
     ·linarith only[bad,h1,h13,h17,h18,h19,h22,h25,h26,h3,h5,hh0,hh1,hh2,hh3]
     ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h5,h9,hh1,hh3]
   ·rcases lt_or_ge r (6) with hh2|hh2
    ·linarith only[bad,h1,h10,h20,h21,h24,h25,h3,h5,hh0,hh1,hh2]
    ·rcases lt_or_ge u (7) with hh3|hh3
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases h23 with h23|h23
       ·linarith only[bad,h0,h1,h11,h13,h17,h20,h23,h5,hh0,hh1,hh2,hh3,hh4]
       ·linarith only[bad,h0,h1,h13,h20,h23,h25,h4,h9,hh0,hh1,hh4]
      ·linarith only[bad,h0,h1,h10,h11,h13,h14,h17,h20,h24,h3,h5,h9,hh3,hh4]
     ·rcases lt_or_ge g (10) with hh4|hh4
      ·linarith only[bad,h0,h1,h17,h20,h22,h25,h26,h5,h9,hh0,hh3,hh4]
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·linarith only[h13,hh4,hh5]
       ·rcases lt_or_ge r (14) with hh6|hh6
        ·rcases lt_or_ge (g/16) (1) with hh7|hh7
         ·linarith only[h13,h14,hh5,hh7]
         ·linarith only[bad,h0,h1,h10,h20,h24,h26,h3,h5,h9,hh6,hh7]
        ·linarith only[bad,h0,h1,h10,h14,h20,h24,h3,h5,h9,hh6]

theorem frz3high67 (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤a) (src:g=0 → e=1 → i+v=0) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D))
  (yn:0≤y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) :
  0 ≤ 110*k+28*r-59*e-47*w-30*g+276*i-97*b-157*v+20*(2*D)+12*(a-a%2)+15*(g-g%16)+23*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have hpol:=pol g0
  have pol0 : 0 ≤ -w ∨ 0 ≤ i-1 ∨ 0 ≤ a-2 := by omega
  have source68 : 0 ≤ -e ∨ 0 ≤ -i-v := by have t68:=src g0;clear * - t68 eu;omega
  have h23 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h26 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  have h27 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((110)*k+(28)*r+(-59)*e+(-47)*w+(-30)*g+(276)*i+(-97)*b+(-157)*v+(20)*(2*D)+(12)*(2*(a/2))+(15)*(16*(g/16))) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h23 with h23|h23
     ·rcases h26 with h26|h26
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h19,h20,h26,h7,h8,h9,hh0,hh1,hh5]
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·linarith only[bad,h0,h1,h15,h17,h19,h23,h26,h6,h8,h9,hh0,hh1,hh6]
        ·rcases pol0 with pol0|pol0|pol0
         ·linarith only[bad,h0,h1,h11,h15,h17,h19,h26,h9,hh0,hh1,hh2,hh5,hh6,pol0]
         ·linarith only[bad,h1,h11,h19,h20,h26,h3,h6,h9,hh0,hh1,hh2,pol0]
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·linarith only[h14,hh8,pol0]
          ·rcases lt_or_ge k (1) with hh9|hh9
           ·linarith only[bad,h1,h11,h15,h17,h19,h26,h3,h9,hh1,hh2,hh5,hh6,hh8,hh9]
           ·rcases source68 with source68|source68
            ·linarith only[hh5,source68]
            ·linarith only[bad,h0,h1,h19,h20,h26,h6,h9,hh1,hh8,hh9,source68]
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases source68 with source68|source68
        ·linarith only[bad,h0,h1,h19,h20,h23,h26,h8,h9,hh0,hh1,source68]
        ·rcases lt_or_ge (u-z/2) (0) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·linarith only[h11,h15,h23,h3,h6,h8,hh7,hh8,source68]
          ·rcases lt_or_ge (u-z/2) (-1) with hh9|hh9
           ·linarith only[bad,h0,h1,h15,h18,h19,h23,h6,h8,h9,hh0,hh1,hh9]
           ·linarith only[bad,h0,h1,h11,h15,h18,h19,h3,h9,hh0,hh1,hh5,hh8,hh9]
         ·linarith only[bad,h0,h1,h11,h15,h19,h26,h3,h9,hh0,hh1,hh2,hh5,hh7]
       ·linarith only[bad,h0,h1,h11,h19,h23,h26,h6,h9,hh0,hh1,hh2,hh5]
     ·rcases h26 with h26|h26
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·linarith only[bad,h0,h1,h19,h20,h26,h7,h8,h9,hh0,hh1,hh5]
       ·rcases source68 with source68|source68
        ·linarith only[hh5,source68]
        ·rcases lt_or_ge D (0) with hh7|hh7
         ·linarith only[bad,h0,h1,h19,h20,h26,h6,h9,hh0,hh1,hh7,source68]
         ·rcases lt_or_ge k (1) with hh8|hh8
          ·rcases lt_or_ge (u-z/2) (0) with hh9|hh9
           ·linarith only[bad,h0,h1,h15,h19,h23,h26,h6,h8,h9,hh0,hh1,hh9]
           ·linarith only[h11,h15,h2,h3,h9,hh2,hh5,hh8,hh9,source68]
          ·linarith only[bad,h0,h1,h19,h20,h6,h9,hh0,hh1,hh7,hh8,source68]
      ·rcases h27 with h27|h27|h27
       ·linarith only[bad,h0,h1,h11,h19,h20,h26,h27,h6,h9,hh0,hh1,hh2]
       ·rcases lt_or_ge (u-z/2) (0) with hh6|hh6
        ·rcases lt_or_ge r (4) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·linarith only[h11,h15,h23,h6,hh6,hh8]
          ·rcases lt_or_ge w (1) with hh9|hh9
           ·rcases lt_or_ge (u-z/2) (-1) with hh10|hh10
            ·linarith only[h15,h23,hh10,hh7]
            ·linarith only[bad,h0,h1,h11,h15,h18,h19,h8,h9,hh0,hh1,hh10,hh8,hh9]
           ·linarith only[bad,h1,h15,h19,h26,h3,h6,h9,hh0,hh1,hh6,hh7,hh9]
         ·linarith only[bad,h0,h1,h18,h19,h3,h6,h8,h9,hh0,hh1,hh7]
        ·linarith only[h15,h27,hh6]
       ·rcases lt_or_ge k (1) with hh6|hh6
        ·rcases lt_or_ge e (1) with hh7|hh7
         ·linarith only[bad,h0,h1,h19,h23,h26,h7,h8,h9,hh0,hh1,hh7]
         ·rcases source68 with source68|source68
          ·linarith only[hh7,source68]
          ·rcases lt_or_ge (u-z/2) (0) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
            ·linarith only[h11,h15,h23,h6,hh10,hh9]
            ·linarith only[bad,h0,h1,h11,h19,h27,h3,h6,h8,h9,hh0,hh1,hh10]
           ·linarith only[h11,h15,h2,h3,h9,hh2,hh6,hh7,hh9,source68]
        ·linarith only[bad,h0,h1,h11,h19,h26,h27,h6,h9,hh0,hh1,hh2,hh6]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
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
  have h21 : 0 ≤ g-8 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h29 : 0 ≤ y := by omega
  have h30 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((110)*k+(28)*r+(-59)*e+(-47)*w+(-30)*g+(276)*i+(-97)*b+(-157)*v+(20)*(2*D)+(12)*(2*(a/2))+(15)*(16*(g/16))+(23)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases h25 with h25|h25
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·linarith only[h14,h21,hh2]
    ·rcases lt_or_ge w (6) with hh3|hh3
     ·linarith only[bad,h0,h1,h20,h21,h25,h29,h3,h6,h9,hh0,hh2,hh3]
     ·rcases lt_or_ge u (0) with hh4|hh4
      ·linarith only[bad,h0,h1,h11,h17,h20,h25,h29,h3,h6,h9,hh0,hh2,hh3,hh4]
      ·rcases lt_or_ge (u/2) (0) with hh5|hh5
       ·linarith only[h19,hh4,hh5]
       ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
        ·linarith only[h12,h21,h24,h6,hh6]
        ·rcases lt_or_ge e (1) with hh7|hh7
         ·linarith only[bad,h0,h1,h12,h20,h24,h25,h29,h3,h9,hh0,hh2,hh6,hh7]
         ·rcases lt_or_ge u (1) with hh8|hh8
          ·linarith only[bad,h0,h1,h11,h17,h18,h21,h25,h29,h3,h6,h9,hh0,hh2,hh5,hh8]
          ·rcases lt_or_ge k (4) with hh9|hh9
           ·linarith only[bad,h1,h12,h17,h20,h22,h25,h29,h3,h6,h9,hh0,hh2,hh6,hh8,hh9]
           ·rcases h30 with h30|h30|h30|h30|h30
            ·linarith only[h30,hh7]
            ·rcases lt_or_ge w (8) with hh11|hh11
             ·rcases lt_or_ge v (1) with hh12|hh12
              ·linarith only[bad,h0,h1,h12,h20,h25,h29,h6,hh0,hh11,hh12,hh2,hh6,hh9]
              ·linarith only[bad,h0,h1,h12,h20,h25,h29,h6,h9,hh0,hh11,hh12,hh2,hh6]
             ·rcases lt_or_ge u (2) with hh12|hh12
              ·rcases lt_or_ge (g/8) (2) with hh13|hh13
               ·linarith only[bad,h0,h1,h11,h13,h17,h20,h29,h6,h9,hh0,hh11,hh12,hh13,hh2,hh9]
               ·linarith only[bad,h0,h1,h11,h13,h14,h17,h20,h25,h29,h3,h6,h9,hh0,hh12,hh13]
              ·rcases lt_or_ge (u/2) (1) with hh13|hh13
               ·linarith only[h19,hh12,hh13]
               ·rcases lt_or_ge (g/8) (2) with hh14|hh14
                ·rcases h27 with h27|h27
                 ·linarith only[bad,h0,h1,h12,h13,h17,h18,h22,h27,h29,h3,h6,h9,hh0,hh13,hh14,hh2,hh6]
                 ·linarith only[bad,h0,h1,h12,h13,h17,h18,h22,h27,h29,h30,h9,hh0,hh12,hh13,hh14,hh2,hh6,hh7]
                ·linarith only[bad,h0,h1,h13,h14,h20,h24,h25,h29,h3,h6,h9,hh0,hh14]
            ·linarith only[bad,h1,h20,h24,h25,h29,h3,h30,h6,h9,hh0,hh2,hh9]
            ·linarith only[bad,h0,h1,h12,h20,h24,h25,h29,h30,h6,h9,hh0,hh2,hh6]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[bad,h0,h1,h12,h13,h20,h3,h30,h6,h9,hh0,hh11,hh2,hh6,hh9]
             ·linarith only[bad,h0,h1,h13,h14,h20,h24,h25,h3,h30,h6,h9,hh0,hh11]
   ·linarith only[bad,h0,h1,h14,h20,h21,h25,h29,h3,h6,h8,h9,hh0]
 ·have hn : g=8 → 4≤2*D ∧ (4≤n → 12≤2*D) := hf un np zz
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h21 : 0 ≤ g-9 ∨ 0 ≤ 2*D-4 := by omega
  have h22 : 0 ≤ g-9 ∨ 0 ≤ 3-n ∨ 0 ≤ 2*D-12 := by omega
  have h23 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h26 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h27 : 0 ≤ u ∧ 0 ≤ -(u) := by omega
  have h30 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h31 : 0 ≤ r+i-g+2*D := by omega
  have h32 : 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((110)*k+(28)*r+(-59)*e+(-47)*w+(-30)*g+(276)*i+(-97)*b+(-157)*v+(20)*(2*D)+(12)*(2*(a/2))+(15)*(16*(g/16))+(23)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (u/2) (0) with hh1|hh1
   ·linarith only[h19,h27,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·linarith only[h14,h23,hh2]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·linarith only[h12,h6,h7,hh3]
     ·rcases h30 with h30|h30
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases h22 with h22|h22|h22
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[h13,h22,hh7]
         ·rcases lt_or_ge (g/16) (1) with hh8|hh8
          ·linarith only[h13,h14,hh7,hh8]
          ·rcases lt_or_ge i (1) with hh10|hh10
           ·rcases lt_or_ge (g/8) (4) with hh11|hh11
            ·linarith only[bad,h12,h13,h2,h26,h3,h31,h32,h9,hh0,hh10,hh11,hh3,hh5,hh8]
            ·rcases lt_or_ge (g/16) (2) with hh12|hh12
             ·linarith only[h13,h14,hh11,hh12]
             ·linarith only[bad,h12,h14,h2,h26,h3,h31,h32,h9,hh0,hh10,hh12,hh3,hh5]
           ·rcases lt_or_ge (g/8) (4) with hh11|hh11
            ·linarith only[bad,h1,h12,h13,h26,h3,h31,h32,h6,h9,hh0,hh10,hh11,hh3,hh8]
            ·rcases lt_or_ge k (0) with hh12|hh12
             ·linarith only[bad,h12,h13,h14,h2,h26,h3,h31,h32,h4,h9,hh0,hh11,hh12,hh3]
             ·rcases lt_or_ge (g/16) (2) with hh13|hh13
              ·linarith only[h13,h14,hh11,hh13]
              ·linarith only[bad,h1,h14,h26,h31,h32,h4,h6,h9,hh0,hh10,hh12,hh13]
        ·linarith only[h10,h2,h22,h23,h26,h3,h30,h4,h9,hh5]
        ·rcases lt_or_ge g (9) with hh7|hh7
         ·linarith only[bad,h0,h1,h12,h22,h26,h3,h32,h9,hh0,hh2,hh3,hh5,hh7]
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·linarith only[h13,hh7,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·rcases lt_or_ge i (1) with hh11|hh11
            ·rcases lt_or_ge (g/8) (4) with hh12|hh12
             ·linarith only[bad,h12,h13,h2,h26,h3,h31,h32,h9,hh0,hh11,hh12,hh3,hh5,hh9]
             ·rcases lt_or_ge (g/16) (2) with hh13|hh13
              ·linarith only[h13,h14,hh12,hh13]
              ·linarith only[bad,h12,h14,h2,h26,h3,h31,h32,h9,hh0,hh11,hh13,hh3,hh5]
            ·rcases lt_or_ge (g/8) (4) with hh12|hh12
             ·linarith only[bad,h1,h12,h13,h26,h3,h31,h32,h6,h9,hh0,hh11,hh12,hh3,hh9]
             ·rcases lt_or_ge k (0) with hh13|hh13
              ·linarith only[bad,h12,h13,h14,h2,h26,h3,h31,h32,h4,h9,hh0,hh12,hh13,hh3]
              ·rcases lt_or_ge (g/16) (2) with hh14|hh14
               ·linarith only[h13,h14,hh12,hh14]
               ·linarith only[bad,h1,h14,h26,h31,h32,h4,h6,h9,hh0,hh11,hh13,hh14]
       ·rcases lt_or_ge D (4) with hh6|hh6
        ·rcases h22 with h22|h22|h22
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·linarith only[h13,h22,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·linarith only[bad,h0,h1,h13,h26,h3,h31,h32,h6,h9,hh0,hh6,hh8,hh9]
         ·rcases lt_or_ge ((r-e)/2) (3) with hh8|hh8
          ·linarith only[h10,h12,h22,h23,h26,h30,h6,hh5,hh8]
          ·rcases lt_or_ge r (7) with hh9|hh9
           ·linarith only[bad,h0,h1,h10,h12,h22,h26,h3,h30,h31,h32,h9,hh0,hh2,hh8,hh9]
           ·rcases h21 with h21|h21
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[h13,h21,hh11]
             ·linarith only[bad,h0,h1,h10,h13,h14,h22,h3,h30,h31,h32,h6,h9,hh0,hh11]
            ·rcases lt_or_ge k (3) with hh11|hh11
             ·linarith only[bad,h1,h10,h21,h22,h26,h3,h30,h32,h6,h9,hh0,hh11,hh2,hh9]
             ·linarith only[bad,h0,h1,h10,h21,h22,h26,h3,h30,h32,h6,h9,hh0,hh11,hh2]
         ·linarith only[h22,hh6]
        ·rcases h22 with h22|h22|h22
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[h13,h22,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·linarith only[h13,h14,hh10,hh9]
           ·rcases lt_or_ge (g/8) (4) with hh11|hh11
            ·rcases lt_or_ge g (23) with hh13|hh13
             ·linarith only[bad,h0,h1,h12,h26,h31,h32,h6,h9,hh0,hh10,hh13,hh3,hh5]
             ·rcases lt_or_ge (g/8) (3) with hh14|hh14
              ·linarith only[h13,hh13,hh14]
              ·rcases lt_or_ge D (12) with hh15|hh15
               ·rcases lt_or_ge k (2) with hh16|hh16
                ·rcases lt_or_ge r (4) with hh17|hh17
                 ·rcases lt_or_ge D (11) with hh19|hh19
                  ·linarith only[bad,h1,h13,h26,h31,h32,h6,h9,hh0,hh10,hh14,hh17,hh19,hh5]
                  ·rcases lt_or_ge ((r-e)/2) (1) with hh20|hh20
                   ·linarith only[bad,h1,h12,h13,h26,h31,h32,h4,h6,hh0,hh10,hh14,hh15,hh20,hh5]
                   ·linarith only[bad,h0,h1,h12,h13,h3,h32,h6,h9,hh0,hh10,hh11,hh19,hh20,hh5]
                 ·linarith only[bad,h1,h13,h26,h3,h31,h32,h6,h9,hh0,hh10,hh11,hh16,hh17]
                ·linarith only[bad,h0,h1,h13,h26,h31,h32,h6,h9,hh0,hh10,hh11,hh15,hh16]
               ·linarith only[bad,h0,h1,h12,h13,h26,h32,h6,h9,hh0,hh10,hh11,hh15,hh3,hh5]
            ·rcases lt_or_ge (g/16) (2) with hh12|hh12
             ·linarith only[h13,h14,hh11,hh12]
             ·rcases lt_or_ge g (47) with hh15|hh15
              ·linarith only[bad,h0,h1,h12,h26,h31,h32,h6,h9,hh0,hh12,hh15,hh3,hh5]
              ·rcases lt_or_ge (g/8) (6) with hh16|hh16
               ·linarith only[h13,hh15,hh16]
               ·rcases lt_or_ge (g/16) (3) with hh17|hh17
                ·linarith only[h13,h14,hh16,hh17]
                ·linarith only[bad,h0,h1,h12,h14,h26,h31,h32,h6,h9,hh0,hh17,hh3,hh5]
         ·linarith only[bad,h0,h1,h10,h22,h23,h26,h3,h30,h32,h6,h9,hh0,hh2,hh6]
         ·rcases lt_or_ge g (9) with hh9|hh9
          ·linarith only[bad,h0,h1,h12,h22,h26,h32,h6,h9,hh0,hh2,hh3,hh5,hh9]
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·linarith only[h13,hh10,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh11|hh11
            ·linarith only[h13,h14,hh10,hh11]
            ·rcases lt_or_ge (g/8) (4) with hh12|hh12
             ·rcases lt_or_ge g (23) with hh14|hh14
              ·linarith only[bad,h0,h1,h12,h26,h31,h32,h6,h9,hh0,hh11,hh14,hh3,hh5]
              ·rcases lt_or_ge (g/8) (3) with hh15|hh15
               ·linarith only[h13,hh14,hh15]
               ·rcases lt_or_ge D (12) with hh16|hh16
                ·rcases lt_or_ge k (2) with hh17|hh17
                 ·rcases lt_or_ge r (4) with hh18|hh18
                  ·rcases lt_or_ge D (11) with hh20|hh20
                   ·linarith only[bad,h1,h13,h26,h31,h32,h6,h9,hh0,hh11,hh15,hh18,hh20,hh5]
                   ·rcases lt_or_ge ((r-e)/2) (1) with hh21|hh21
                    ·linarith only[bad,h1,h12,h13,h26,h31,h32,h4,h6,hh0,hh11,hh15,hh16,hh21,hh5]
                    ·linarith only[bad,h0,h1,h12,h13,h3,h32,h6,h9,hh0,hh11,hh12,hh20,hh21,hh5]
                  ·linarith only[bad,h1,h13,h26,h3,h31,h32,h6,h9,hh0,hh11,hh12,hh17,hh18]
                 ·linarith only[bad,h0,h1,h13,h26,h31,h32,h6,h9,hh0,hh11,hh12,hh16,hh17]
                ·linarith only[bad,h0,h1,h12,h13,h26,h32,h6,h9,hh0,hh11,hh12,hh16,hh3,hh5]
             ·rcases lt_or_ge (g/16) (2) with hh13|hh13
              ·linarith only[h13,h14,hh12,hh13]
              ·rcases lt_or_ge g (47) with hh16|hh16
               ·linarith only[bad,h0,h1,h12,h26,h31,h32,h6,h9,hh0,hh13,hh16,hh3,hh5]
               ·rcases lt_or_ge (g/8) (6) with hh17|hh17
                ·linarith only[h13,hh16,hh17]
                ·rcases lt_or_ge (g/16) (3) with hh18|hh18
                 ·linarith only[h13,h14,hh17,hh18]
                 ·linarith only[bad,h0,h1,h12,h14,h26,h31,h32,h6,h9,hh0,hh18,hh3,hh5]
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases lt_or_ge n (4) with hh6|hh6
        ·linarith only[bad,h23,h26,h3,h30,h31,h32,h4,h6,h9,hh0,hh2,hh5,hh6]
        ·rcases h22 with h22|h22|h22
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·linarith only[h13,h22,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·rcases lt_or_ge (g/8) (4) with hh11|hh11
             ·linarith only[bad,h12,h13,h2,h26,h3,h31,h32,h9,hh0,hh10,hh11,hh3,hh5,hh9]
             ·rcases lt_or_ge (g/16) (2) with hh12|hh12
              ·linarith only[h13,h14,hh11,hh12]
              ·linarith only[bad,h12,h14,h2,h26,h3,h31,h32,h9,hh0,hh10,hh12,hh3,hh5]
            ·rcases lt_or_ge (g/8) (4) with hh11|hh11
             ·linarith only[bad,h1,h12,h13,h26,h3,h31,h32,h6,h9,hh0,hh10,hh11,hh3,hh9]
             ·rcases lt_or_ge (g/16) (2) with hh13|hh13
              ·linarith only[h13,h14,hh11,hh13]
              ·linarith only[bad,h1,h12,h14,h26,h3,h31,h32,h6,h9,hh0,hh10,hh13,hh3]
         ·linarith only[h22,hh6]
         ·rcases lt_or_ge g (9) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h22,h26,h3,h32,h9,hh0,hh2,hh3,hh5,hh8]
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·linarith only[h13,hh8,hh9]
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·linarith only[h13,h14,hh10,hh9]
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·rcases lt_or_ge (g/8) (4) with hh12|hh12
              ·linarith only[bad,h12,h13,h2,h26,h3,h31,h32,h9,hh0,hh10,hh11,hh12,hh3,hh5]
              ·rcases lt_or_ge (g/16) (2) with hh13|hh13
               ·linarith only[h13,h14,hh12,hh13]
               ·linarith only[bad,h12,h14,h2,h26,h3,h31,h32,h9,hh0,hh11,hh13,hh3,hh5]
             ·rcases lt_or_ge (g/8) (4) with hh12|hh12
              ·linarith only[bad,h1,h12,h13,h26,h3,h31,h32,h6,h9,hh0,hh10,hh11,hh12,hh3]
              ·rcases lt_or_ge (g/16) (2) with hh14|hh14
               ·linarith only[h13,h14,hh12,hh14]
               ·linarith only[bad,h1,h12,h14,h26,h3,h31,h32,h6,h9,hh0,hh11,hh14,hh3]
       ·rcases lt_or_ge D (4) with hh6|hh6
        ·rcases h22 with h22|h22|h22
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·linarith only[h13,h22,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·linarith only[bad,h0,h1,h13,h26,h3,h31,h32,h6,h9,hh0,hh6,hh8,hh9]
         ·rcases lt_or_ge ((r-e)/2) (2) with hh8|hh8
          ·linarith only[bad,h1,h12,h22,h23,h26,h30,h31,h32,h4,h6,hh0,hh2,hh5,hh8]
          ·rcases lt_or_ge k (2) with hh9|hh9
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·linarith only[h12,h2,h26,h3,h5,h9,hh10,hh8,hh9]
            ·rcases lt_or_ge r (6) with hh12|hh12
             ·rcases h21 with h21|h21
              ·rcases lt_or_ge (g/8) (2) with hh15|hh15
               ·linarith only[h13,h21,hh15]
               ·linarith only[h13,h22,h3,h30,h4,hh12,hh15]
              ·rcases lt_or_ge (g/8) (2) with hh15|hh15
               ·linarith only[bad,h1,h12,h13,h21,h3,h32,h6,h9,hh0,hh10,hh15,hh2,hh5,hh8]
               ·linarith only[h13,h22,h3,h30,h4,hh12,hh15]
             ·linarith only[bad,h22,h26,h3,h30,h31,h32,h4,h6,h9,hh0,hh12,hh2,hh9]
           ·rcases lt_or_ge r (5) with hh10|hh10
            ·linarith only[bad,h0,h1,h12,h22,h26,h30,h31,h32,h9,hh0,hh10,hh2,hh8,hh9]
            ·rcases h21 with h21|h21
             ·rcases lt_or_ge (g/8) (2) with hh12|hh12
              ·linarith only[h13,h21,hh12]
              ·linarith only[bad,h0,h1,h13,h14,h17,h18,h22,h24,h27,h3,h30,h32,h6,h9,hh0,hh1,hh12]
             ·rcases lt_or_ge v (1) with hh12|hh12
              ·rcases lt_or_ge r (6) with hh14|hh14
               ·rcases lt_or_ge g (9) with hh15|hh15
                ·linarith only[bad,h0,h1,h21,h26,h32,h6,hh0,hh12,hh14,hh15,hh2,hh9]
                ·linarith only[bad,h1,h21,h22,h26,h30,h32,h6,hh0,hh12,hh14,hh15,hh2,hh9]
               ·rcases lt_or_ge ((r-e)/2) (3) with hh15|hh15
                ·linarith only[h12,h6,hh14,hh15]
                ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                 ·linarith only[bad,h0,h1,h12,h13,h21,h26,h3,h32,h6,h9,hh0,hh15,hh16,hh2]
                 ·linarith only[bad,h0,h1,h13,h14,h21,h22,h26,h3,h30,h32,h6,h9,hh0,hh16]
              ·rcases lt_or_ge g (9) with hh13|hh13
               ·linarith only[bad,h0,h1,h21,h26,h32,h6,h9,hh0,hh10,hh12,hh13,hh2]
               ·linarith only[bad,h0,h1,h21,h22,h26,h30,h32,h6,h9,hh0,hh12,hh13,hh2]
         ·linarith only[h22,hh6]
        ·rcases lt_or_ge n (4) with hh8|hh8
         ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
          ·linarith only[bad,h1,h12,h23,h26,h30,h32,h6,h9,hh0,hh2,hh5,hh6,hh8,hh9]
          ·linarith only[bad,h0,h1,h12,h26,h3,h30,h32,h6,h9,hh0,hh2,hh6,hh8,hh9]
         ·rcases h22 with h22|h22|h22
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·linarith only[h13,h22,hh10]
           ·rcases lt_or_ge (g/16) (1) with hh11|hh11
            ·linarith only[h13,h14,hh10,hh11]
            ·rcases lt_or_ge (g/8) (4) with hh13|hh13
             ·rcases lt_or_ge g (23) with hh15|hh15
              ·linarith only[bad,h0,h1,h12,h26,h31,h32,h6,h9,hh0,hh11,hh15,hh3,hh5]
              ·rcases lt_or_ge (g/8) (3) with hh16|hh16
               ·linarith only[h13,hh15,hh16]
               ·rcases lt_or_ge D (12) with hh17|hh17
                ·rcases lt_or_ge k (2) with hh18|hh18
                 ·rcases lt_or_ge r (4) with hh19|hh19
                  ·rcases lt_or_ge D (11) with hh20|hh20
                   ·linarith only[bad,h1,h13,h26,h31,h32,h6,h9,hh0,hh11,hh16,hh19,hh20,hh5]
                   ·rcases lt_or_ge ((r-e)/2) (1) with hh21|hh21
                    ·linarith only[bad,h1,h12,h13,h26,h31,h32,h4,h6,hh0,hh11,hh16,hh17,hh21,hh5]
                    ·linarith only[bad,h0,h1,h12,h13,h3,h32,h6,h9,hh0,hh11,hh13,hh20,hh21,hh5]
                  ·linarith only[bad,h1,h13,h26,h3,h31,h32,h6,h9,hh0,hh11,hh13,hh18,hh19]
                 ·linarith only[bad,h0,h1,h13,h26,h31,h32,h6,h9,hh0,hh11,hh13,hh17,hh18]
                ·linarith only[bad,h0,h1,h12,h13,h26,h32,h6,h9,hh0,hh11,hh13,hh17,hh3,hh5]
             ·rcases lt_or_ge (g/16) (2) with hh14|hh14
              ·linarith only[h13,h14,hh13,hh14]
              ·rcases lt_or_ge g (47) with hh17|hh17
               ·linarith only[bad,h0,h1,h12,h26,h31,h32,h6,h9,hh0,hh14,hh17,hh3,hh5]
               ·rcases lt_or_ge (g/8) (6) with hh18|hh18
                ·linarith only[h13,hh17,hh18]
                ·rcases lt_or_ge (g/16) (3) with hh19|hh19
                 ·linarith only[h13,h14,hh18,hh19]
                 ·linarith only[bad,h0,h1,h12,h14,h26,h31,h32,h6,h9,hh0,hh19,hh3,hh5]
          ·linarith only[h22,hh8]
          ·rcases lt_or_ge g (9) with hh10|hh10
           ·linarith only[bad,h0,h1,h12,h22,h26,h32,h6,h9,hh0,hh10,hh2,hh3,hh5]
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·linarith only[h13,hh10,hh11]
            ·rcases lt_or_ge (g/16) (1) with hh12|hh12
             ·linarith only[h13,h14,hh11,hh12]
             ·rcases lt_or_ge (g/8) (4) with hh14|hh14
              ·rcases lt_or_ge g (23) with hh16|hh16
               ·linarith only[bad,h0,h1,h12,h26,h31,h32,h6,h9,hh0,hh12,hh16,hh3,hh5]
               ·rcases lt_or_ge (g/8) (3) with hh17|hh17
                ·linarith only[h13,hh16,hh17]
                ·rcases lt_or_ge D (12) with hh18|hh18
                 ·rcases lt_or_ge k (2) with hh19|hh19
                  ·rcases lt_or_ge r (4) with hh20|hh20
                   ·rcases lt_or_ge D (11) with hh21|hh21
                    ·linarith only[bad,h1,h13,h26,h31,h32,h6,h9,hh0,hh12,hh17,hh20,hh21,hh5]
                    ·rcases lt_or_ge ((r-e)/2) (1) with hh22|hh22
                     ·linarith only[bad,h1,h12,h13,h26,h31,h32,h4,h6,hh0,hh12,hh17,hh18,hh22,hh5]
                     ·linarith only[bad,h0,h1,h12,h13,h3,h32,h6,h9,hh0,hh12,hh14,hh21,hh22,hh5]
                   ·linarith only[bad,h1,h13,h26,h3,h31,h32,h6,h9,hh0,hh12,hh14,hh19,hh20]
                  ·linarith only[bad,h0,h1,h13,h26,h31,h32,h6,h9,hh0,hh12,hh14,hh18,hh19]
                 ·linarith only[bad,h0,h1,h12,h13,h26,h32,h6,h9,hh0,hh12,hh14,hh18,hh3,hh5]
              ·rcases lt_or_ge (g/16) (2) with hh15|hh15
               ·linarith only[h13,h14,hh14,hh15]
               ·rcases lt_or_ge g (47) with hh18|hh18
                ·linarith only[bad,h0,h1,h12,h26,h31,h32,h6,h9,hh0,hh15,hh18,hh3,hh5]
                ·rcases lt_or_ge (g/8) (6) with hh19|hh19
                 ·linarith only[h13,hh18,hh19]
                 ·rcases lt_or_ge (g/16) (3) with hh20|hh20
                  ·linarith only[h13,h14,hh19,hh20]
                  ·linarith only[bad,h0,h1,h12,h14,h26,h31,h32,h6,h9,hh0,hh20,hh3,hh5]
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
  have h21 : 0 ≤ g-8 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  have h28 : 0 ≤ y := by omega
  have h29 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((110)*k+(28)*r+(-59)*e+(-47)*w+(-30)*g+(276)*i+(-97)*b+(-157)*v+(20)*(2*D)+(12)*(2*(a/2))+(15)*(16*(g/16))+(23)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge u (6) with hh2|hh2
    ·rcases lt_or_ge r (6) with hh3|hh3
     ·linarith only[bad,h10,h11,h17,h20,h21,h24,h28,h3,h4,h6,h9,hh0,hh1,hh2,hh3]
     ·rcases lt_or_ge k (6) with hh4|hh4
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·linarith only[h12,h6,hh3,hh6]
        ·rcases lt_or_ge u (5) with hh7|hh7
         ·rcases lt_or_ge r (7) with hh8|hh8
          ·linarith only[bad,h1,h10,h11,h12,h17,h20,h21,h24,h28,h3,h9,hh0,hh1,hh6,hh7,hh8]
          ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
           ·rcases lt_or_ge (u/2) (2) with hh10|hh10
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·linarith only[h10,h11,h12,h17,h19,h2,h21,h24,h3,h6,h9,hh10,hh11,hh9]
             ·rcases lt_or_ge k (4) with hh12|hh12
              ·linarith only[bad,h10,h12,h20,h21,h24,h28,h3,h4,h6,h9,hh0,hh1,hh12,hh9]
              ·linarith only[bad,h1,h11,h12,h13,h17,h19,h20,h28,h4,h6,hh0,hh1,hh10,hh11,hh12,hh5,hh9]
            ·rcases h29 with h29|h29|h29|h29|h29
             ·linarith only[h12,h29,hh8,hh9]
             ·linarith only[h13,h17,h19,h22,h24,h29,hh10,hh4,hh5,hh8]
             ·linarith only[bad,h1,h13,h17,h18,h22,h28,h29,h3,h6,h9,hh0,hh1,hh10,hh5,hh7,hh8]
             ·linarith only[h10,h17,h19,h2,h21,h22,h24,h29,h4,h9,hh10,hh4]
             ·linarith only[bad,h0,h1,h13,h17,h18,h22,h29,h3,h6,h9,hh0,hh1,hh10,hh5,hh7,hh8]
           ·rcases lt_or_ge r (9) with hh10|hh10
            ·linarith only[bad,h0,h1,h10,h12,h13,h20,h24,h28,h3,h9,hh0,hh1,hh10,hh5,hh9]
            ·rcases lt_or_ge k (5) with hh11|hh11
             ·rcases lt_or_ge k (4) with hh13|hh13
              ·rcases lt_or_ge ((r-e)/2) (5) with hh14|hh14
               ·linarith only[bad,h1,h10,h12,h20,h21,h24,h28,h3,h6,h9,hh0,hh1,hh13,hh14]
               ·linarith only[bad,h0,h1,h10,h12,h13,h20,h24,h28,h3,h6,h9,hh0,hh1,hh14,hh5]
              ·rcases h29 with h29|h29|h29|h29|h29
               ·linarith only[bad,h0,h1,h13,h20,h28,h29,h3,h9,hh0,hh1,hh10,hh13,hh5]
               ·rcases h27 with h27|h27
                ·linarith only[bad,h0,h1,h13,h20,h24,h27,h28,h29,h6,hh0,hh1,hh10,hh13,hh5]
                ·linarith only[h27,h29]
               ·linarith only[bad,h1,h13,h15,h20,h24,h28,h29,h6,h9,hh0,hh1,hh10,hh13,hh5]
               ·linarith only[bad,h0,h1,h10,h20,h21,h24,h28,h29,h6,h9,hh0,hh1,hh11]
               ·linarith only[bad,h0,h1,h13,h20,h29,h3,h6,h9,hh0,hh1,hh10,hh13,hh5]
             ·linarith only[bad,h0,h1,h13,h15,h20,h24,h28,h6,h9,hh0,hh1,hh10,hh11,hh5]
         ·linarith only[bad,h1,h12,h13,h17,h20,h22,h28,h3,h9,hh0,hh1,hh3,hh4,hh5,hh6,hh7]
       ·linarith only[bad,h0,h1,h10,h13,h14,h20,h24,h28,h3,h6,h9,hh0,hh4,hh5]
      ·rcases lt_or_ge ((r-e)/2) (3) with hh5|hh5
       ·linarith only[h12,h6,hh3,hh5]
       ·rcases lt_or_ge r (7) with hh6|hh6
        ·linarith only[bad,h0,h1,h10,h11,h12,h17,h20,h24,h28,h9,hh0,hh1,hh2,hh4,hh5,hh6]
        ·rcases lt_or_ge a (2) with hh7|hh7
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·linarith only[bad,h0,h1,h13,h15,h20,h24,h28,h6,hh1,hh10,hh4,hh6,hh7,hh9]
           ·rcases h27 with h27|h27
            ·linarith only[h27,hh10]
            ·linarith only[bad,h0,h1,h11,h17,h20,h24,h25,h27,h28,h6,h9,hh0,hh1,hh10,hh2]
          ·rcases lt_or_ge k (9) with hh10|hh10
           ·linarith only[bad,h0,h1,h10,h13,h14,h20,h24,h28,h3,h6,h9,hh0,hh10,hh9]
           ·linarith only[bad,h0,h1,h10,h11,h13,h14,h17,h20,h24,h28,h6,h9,hh0,hh10,hh2,hh9]
         ·rcases h27 with h27|h27
          ·rcases h29 with h29|h29|h29|h29|h29
           ·linarith only[bad,h0,h1,h11,h15,h17,h20,h24,h28,h29,h3,h9,hh1,hh2,hh4,hh7]
           ·linarith only[h29,hh7]
           ·linarith only[bad,h1,h11,h15,h17,h20,h24,h28,h29,h3,h6,h9,hh1,hh2,hh4,hh7]
           ·linarith only[h27,h29]
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·linarith only[bad,h0,h1,h11,h13,h15,h17,h20,h24,h27,h29,h6,hh1,hh10,hh2,hh4,hh7]
            ·linarith only[bad,h0,h1,h11,h13,h14,h15,h17,h20,h24,h29,h3,h6,h9,hh10,hh2,hh7]
          ·linarith only[h27,hh7]
    ·rcases lt_or_ge (u/2) (3) with hh3|hh3
     ·linarith only[h19,hh2,hh3]
     ·rcases lt_or_ge w (12) with hh4|hh4
      ·linarith only[bad,h0,h1,h10,h17,h18,h22,h24,h25,h26,h28,h6,hh0,hh1,hh2,hh3,hh4]
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·linarith only[bad,h0,h1,h13,h15,h17,h18,h22,h24,h26,h28,h6,h9,hh1,hh2,hh3,hh4,hh6]
       ·rcases lt_or_ge (g/16) (1) with hh7|hh7
        ·linarith only[h13,h14,hh6,hh7]
        ·linarith only[bad,h0,h1,h10,h14,h20,h24,h26,h28,h3,h6,h9,hh0,hh7]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TZThree66

section Batch68TLocalLong64
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem claimone0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-12*v+5*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h17 : 0 ≤ d+2 := by omega
 have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h20 : 0 ≤ r+i-w := by omega
 have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h24 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by omega
 have h25 : 0 ≤ w+2*k+3*i-e := by omega
 have h26 : 0 ≤ w+2*k+3*i-3*v := by omega
 have h27 : 0 ≤ r-e := by omega
 have h28 : 0 ≤ r-2*v := by omega
 have h31 : 0 ≤ k+w+i-v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-12)*v+(5)*d) := by clear * - bad65;omega
 rcases h24 with h24|h24
 ·rcases h22 with h22|h22
  ·linarith only[bad,h0,h19,h20,h22,h24,h27,h28]
  ·linarith only[bad,h0,h19,h22,h24,h28,h6]
 ·rcases h22 with h22|h22
  ·linarith only[bad,h19,h22,h24,h25,h31,h8]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
   ·linarith only[h11,h22,h6,hh3]
   ·linarith only[bad,h0,h11,h17,h19,h2,h24,h26,h6,h9,hh3]
private theorem claimone1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-12*v+5*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h17 : 0 ≤ d+2 := by omega
 have h19 : 0 ≤ g-16 := by omega
 have h21 : 0 ≤ r-g := by omega
 have h22 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-12)*v+(5)*d) := by clear * - bad65;omega
 rcases h22 with h22|h22
 ·linarith only[bad,h0,h17,h19,h2,h21,h22,h4,h6,h9]
 ·linarith only[bad,h0,h17,h19,h2,h22,h4,h6,h8,h9]
private theorem claimone2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-12*v+5*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h21 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h23 : 0 ≤ r+i-g+d := by omega
 have h24 : 0 ≤ d+r+2*i-g-e := by omega
 have h26 : 0 ≤ k+i-3*v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-12)*v+(5)*d) := by clear * - bad65;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[h11,h6,h7,hh0]
 ·linarith only[bad,h11,h2,h21,h23,h24,h26,h4,h9,hh0]
private theorem claimone3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-12*v+5*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ -(g-16*(g/16)) := by omega
 have h14 : 0 ≤ k-r+w-2*((k-r+w)/2) ∧ 0 ≤ -(k-r+w-2*((k-r+w)/2)) := by omega
 have h17 : 0 ≤ d+2 := by omega
 have h18 : 0 ≤ d ∨ 0 ≤ k-r+w-4*((k-r+w)/4)-2 ∧ 0 ≤ 2-k+r-w+4*((k-r+w)/4) := by omega
 have h19 : 0 ≤ g-16 := by omega
 have h21 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h22 : 0 ≤ 2*r+i-4*v-w := by omega
 have h23 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ -e := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-12)*v+(5)*d) := by clear * - bad65;omega
 rcases h18 with h18|h18
 ·linarith only[bad,h0,h10,h18,h19,h2,h21,h22,h23,h6,h9]
 ·rcases lt_or_ge r (11) with hh1|hh1
  ·linarith only[h10,h19,h21,h22,h3,h4,hh1]
  ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
   ·rcases lt_or_ge ((k-r+w)/4) (5) with hh3|hh3
    ·linarith only[bad,h10,h11,h17,h18,h19,h2,h21,h3,h6,h9,hh2,hh3]
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge (g/16) (2) with hh5|hh5
      ·linarith only[bad,h10,h11,h13,h17,h18,h21,h25,h3,h6,hh2,hh3,hh5]
      ·linarith only[h10,h11,h13,h21,h23,h3,h4,h6,hh2,hh5]
     ·linarith only[h11,h25,hh1,hh2]
   ·rcases lt_or_ge k (11) with hh3|hh3
    ·linarith only[bad,h0,h10,h11,h17,h2,h21,h3,h6,h9,hh2,hh3]
    ·rcases lt_or_ge ((k-r+w)/2) (11) with hh4|hh4
     ·rcases h24 with h24|h24
      ·rcases lt_or_ge ((k-r+w)/4) (5) with hh6|hh6
       ·linarith only[bad,h0,h10,h17,h18,h2,h21,h24,h6,h9,hh3,hh6]
       ·linarith only[h14,h18,hh4,hh6]
      ·linarith only[bad,h0,h11,h14,h17,h2,h21,h24,h4,h6,h9,hh2,hh4]
     ·rcases lt_or_ge (g/16) (2) with hh5|hh5
      ·linarith only[bad,h0,h11,h13,h14,h17,h2,h22,h5,h9,hh2,hh4,hh5]
      ·rcases lt_or_ge r (22) with hh6|hh6
       ·linarith only[bad,h10,h13,h17,h2,h21,h22,h3,h6,h9,hh5,hh6]
       ·rcases lt_or_ge ((r-e)/2) (11) with hh7|hh7
        ·linarith only[h11,h6,hh6,hh7]
        ·rcases h25 with h25|h25
         ·linarith only[bad,h0,h10,h11,h17,h2,h21,h25,h3,h6,h9,hh7]
         ·linarith only[bad,h0,h10,h17,h2,h21,h22,h25,h3,h9,hh6]
theorem frllone65 (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:l=1) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-12*v+5*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.1 h
 have par:2∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (by rw[h,pow_one]) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact claimone0 st an dv16 te par dp g0 wi zero z3 zl
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact claimone1 st an dv16 te par dp ge ve gr far fd wf wc
 ·exact claimone2 st an dv16 te par dp ge ve kn vr lg
 exact claimone3 st an dv16 te par dp ge ve wm wv va wp
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLocalLong64
