import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzhlastnew66 (pol : g = 0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (ft:Frame j 0 i b v k r e w g a z u n D)
  (hj:7≤j)
  (tw:(e+u)%4≤1) (hb:128≤h) (lower:g≤0∨h≤g) (upper:g≤h∨2*h≤g)
  (hh:8*d=h)
  (yl:-d-(e+u)%2≤y) (ny:u=0 → 0<n → n-d-(n+e)%2≤y)
  (zy:g=0 → (0≤e+u-z → -(e+u-z)≤y) ∧ (e+u-z<0 → e+u-z-2≤y)) :
  0≤36*k+38*r-17*e-10*w-34*g+62*i-6*b-90*v+21*D+15*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have g16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul] at ord cs
 clear gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hyp67:=pol g0
  have zy₀:=zy g0
  have h0 : 0≤ i := by clear * - ii;omega
  have h1 : 0≤ i-b := by clear * - bi;omega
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
  have h23 : 0≤-(k-r+w)-e-1 ∨ 0≤y+(k-r+w)+e := by omega
  have h24 : 0≤(k-r+w)+e ∨ 0≤y-(k-r+w)-e+2 := by omega
  have h25 : 0≤g ∧ 0≤-(g) := by omega
  have h27 : 0≤r+i-w := by omega
  have h28 : 0≤w ∨ 0≤w+k := by omega
  have h29 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by omega
  have h30 : 0≤-v ∨ 0≤w ∨ 0≤k+w-1 := by omega
  have h31 : 0≤D+(k-r+w) ∨ 0≤D-(k-r+w) := by omega
  by_contra! bad64
  have bad : 0≤-1-(36*k+38*r-17*e-10*w-34*g+62*i-6*b-90*v+21*D+15*y) := by clear * - bad64;omega
  rcases h31 with h31|h31
  ·rcases h23 with h23|h23
   ·rcases h24 with h24|h24
    ·linarith only[h23,h24]
    ·rcases h29 with h29|h29
     ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh5|hh5
      ·linarith only[bad,h0,h1,h15,h19,h24,h25,h29,h31,h5,h7,h8,hh5]
      ·linarith only[h19,h23,hh5]
     ·linarith only[bad,h0,h15,h2,h23,h24,h25,h29,h31,h4,h6,h9]
   ·rcases h29 with h29|h29
    ·rcases lt_or_ge r (1) with hh6|hh6
     ·linarith only[bad,h0,h1,h11,h15,h23,h25,h27,h29,h31,hh6]
     ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh7|hh7
      ·linarith only[bad,h0,h11,h15,h19,h2,h23,h25,h29,h31,h9,hh6,hh7]
      ·linarith only[bad,h0,h1,h11,h15,h18,h19,h23,h25,h27,h29,h6,hh7]
    ·linarith only[bad,h0,h1,h15,h23,h25,h29,h31,h4,h6]
  ·rcases h23 with h23|h23
   ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh4|hh4
    ·rcases h28 with h28|h28
     ·rcases h24 with h24|h24
      ·linarith only[h23,h24]
      ·rcases lt_or_ge r (3) with hh7|hh7
       ·linarith only[bad,h15,h18,h19,h24,h25,h28,h4,h5,h8,h9,hh4,hh7]
       ·linarith only[bad,h15,h18,h2,h24,h25,h28,h4,h6,h8,h9,hh7]
     ·rcases h24 with h24|h24
      ·linarith only[h23,h24]
      ·rcases h30 with h30|h30|h30
       ·linarith only[bad,h0,h15,h18,h19,h2,h24,h25,h28,h30,h5,h9,hh4]
       ·linarith only[bad,h15,h18,h19,h2,h24,h25,h28,h30,h4,h5,h9,hh4]
       ·linarith only[bad,h0,h15,h18,h19,h2,h24,h25,h30,h4,h5,h9,hh4]
    ·linarith only[h19,h23,hh4]
   ·rcases h29 with h29|h29
    ·linarith only[bad,h0,h1,h11,h15,h23,h25,h29,h31,h8,h9]
    ·linarith only[bad,h0,h15,h18,h2,h23,h25,h29,h31,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0≤ i := by clear * - ii;omega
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
  by_contra! bad64
  have bad : 0≤-1-(36*k+38*r-17*e-10*w-34*g+62*i-6*b-90*v+21*D+15*y) := by clear * - bad64;omega
  linarith only[bad,h0,h18,h2,h21,h23,h24,h27,h30,h4,h6,h8,h9]
 ·have ny₀:=ny un np
  have h0 : 0≤ i := by clear * - ii;omega
  have h1 : 0≤ i-b := by clear * - bi;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h3 : 0≤v := by clear * - vn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h7 : 0≤r := by clear * - rn;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤a := by clear * - an;omega
  have h11 : 0≤r-e := by clear * - rn er en eu;omega
  have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0≤g-16*(g/16) ∧ 0≤-(g-16*(g/16)) := by clear * - g16;omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h20 : 0≤h-128 := by omega
  have h21 : 0≤8*d-h ∧ 0≤-(8*d-h) := by omega
  have h22 : 0≤g-h ∧ 0≤h-g ∨ 0≤g-2*h := by omega
  have h23 : 0≤g-h := by omega
  have h24 : 0≤g-128 := by omega
  have h28 : 0≤n+e-2*((n+e)/2) ∧ 0≤1-n-e+2*((n+e)/2) := by omega
  have h29 : 0≤y+d+e-2*((n+e)/2) := by omega
  have h31 : 0≤-v ∨ 0≤e-1 := by omega
  have h32 : 0≤k-r+w ∧ 0≤-(k-r+w) := by omega
  have h34 : 0≤-v ∨ 0≤r-2 := by omega
  have h35 : 0≤n-a-2*g+w+r ∨ 0≤2*n-2*g+r+i := by omega
  have h36 : 0≤r+i-g+D := by change g-D ≤ r+i at lg;omega
  by_contra! bad64
  have bad : 0≤-1-(36*k+38*r-17*e-10*w-34*g+62*i-6*b-90*v+21*D+15*y) := by clear * - bad64;omega
  rcases h35 with h35|h35
  ·linarith only[bad,h10,h18,h2,h21,h23,h24,h28,h29,h3,h32,h35,h36,h4,h6,h9]
  ·rcases lt_or_ge ((n+e)/2) (64) with hh5|hh5
   ·linarith only[bad,h0,h2,h21,h23,h24,h28,h29,h32,h35,h36,h4,h5,h9,hh5]
   ·rcases lt_or_ge D (127) with hh6|hh6
    ·linarith only[bad,h0,h2,h21,h23,h24,h29,h32,h36,h4,h6,h9,hh5,hh6]
    ·rcases h22 with h22|h22
     ·rcases lt_or_ge g (129) with hh8|hh8
      ·rcases h34 with h34|h34
       ·linarith only[bad,h11,h2,h21,h23,h29,h32,h34,h36,h6,h9,hh5,hh6,hh8]
       ·linarith only[bad,h0,h2,h21,h23,h29,h32,h34,h4,h6,h9,hh5,hh6,hh8]
      ·rcases lt_or_ge (g/16) (9) with hh9|hh9
       ·linarith only[h13,hh8,hh9]
       ·rcases lt_or_ge ((n+e)/2) (72) with hh10|hh10
        ·linarith only[bad,h0,h13,h2,h21,h23,h28,h29,h32,h35,h36,h4,h5,h9,hh10,hh9]
        ·rcases h31 with h31|h31
         ·rcases lt_or_ge g (145) with hh12|hh12
          ·linarith only[bad,h11,h2,h21,h23,h29,h31,h32,h36,h4,h6,h9,hh10,hh12]
          ·rcases lt_or_ge (g/16) (10) with hh15|hh15
           ·linarith only[h13,hh12,hh15]
           ·rcases lt_or_ge ((n+e)/2) (80) with hh16|hh16
            ·linarith only[bad,h13,h2,h21,h23,h28,h29,h31,h32,h35,h36,h4,h5,h9,hh15,hh16]
            ·rcases lt_or_ge g (161) with hh17|hh17
             ·linarith only[bad,h11,h2,h21,h23,h29,h31,h32,h36,h4,h6,h9,hh16,hh17]
             ·rcases lt_or_ge d (21) with hh18|hh18
              ·linarith only[h21,h22,hh17,hh18]
              ·rcases lt_or_ge (g/16) (11) with hh19|hh19
               ·linarith only[h13,h21,h23,hh18,hh19]
               ·rcases lt_or_ge ((n+e)/2) (88) with hh20|hh20
                ·linarith only[bad,h13,h2,h21,h23,h28,h29,h31,h32,h35,h36,h4,h5,h9,hh19,hh20]
                ·rcases lt_or_ge h (177) with hh21|hh21
                 ·linarith only[bad,h11,h2,h21,h22,h29,h31,h32,h36,h4,h6,h9,hh20,hh21]
                 ·rcases lt_or_ge d (23) with hh22|hh22
                  ·linarith only[h21,hh21,hh22]
                  ·rcases lt_or_ge (g/16) (12) with hh23|hh23
                   ·linarith only[h13,h21,h23,hh22,hh23]
                   ·rcases lt_or_ge ((n+e)/2) (96) with hh24|hh24
                    ·linarith only[bad,h13,h2,h21,h23,h28,h29,h31,h32,h35,h36,h4,h5,h9,hh23,hh24]
                    ·rcases lt_or_ge g (193) with hh25|hh25
                     ·linarith only[bad,h11,h2,h21,h23,h29,h31,h32,h36,h4,h6,h9,hh24,hh25]
                     ·rcases lt_or_ge w (2) with hh26|hh26
                      ·rcases lt_or_ge (g/16) (13) with hh27|hh27
                       ·linarith only[h13,hh25,hh27]
                       ·rcases lt_or_ge n (208) with hh28|hh28
                        ·linarith only[bad,h11,h13,h21,h23,h28,h29,h31,h32,h35,h36,h4,h9,hh26,hh27,hh28]
                        ·rcases lt_or_ge d (27) with hh29|hh29
                         ·linarith only[bad,h11,h2,h21,h22,h28,h29,h31,h32,h36,h4,h7,h9,hh28,hh29]
                         ·linarith only[bad,h11,h2,h21,h23,h28,h29,h31,h32,h35,h36,h4,h9,hh26,hh29]
                      ·linarith only[bad,h2,h21,h23,h28,h29,h3,h32,h35,h36,h4,h6,h9,hh24,hh26]
         ·rcases lt_or_ge D (143) with hh12|hh12
          ·linarith only[bad,h0,h13,h2,h21,h23,h29,h32,h36,h4,h6,h9,hh10,hh12,hh9]
          ·rcases lt_or_ge y (125) with hh13|hh13
           ·linarith only[bad,h0,h2,h21,h23,h28,h29,h32,h35,h4,h6,h9,hh10,hh12,hh13]
           ·rcases h34 with h34|h34
            ·rcases lt_or_ge g (145) with hh15|hh15
             ·linarith only[bad,h11,h2,h31,h32,h34,h36,h9,hh12,hh13,hh15]
             ·rcases lt_or_ge (g/16) (10) with hh16|hh16
              ·linarith only[h13,hh15,hh16]
              ·rcases lt_or_ge k (0) with hh17|hh17
               ·linarith only[h11,h2,h3,h31,h32,h4,h9,hh17]
               ·rcases lt_or_ge i (1) with hh18|hh18
                ·linarith only[bad,h11,h13,h2,h21,h23,h28,h29,h32,h34,h35,h36,h6,h9,hh16,hh18]
                ·linarith only[bad,h1,h13,h21,h23,h28,h29,h32,h34,h35,h36,h6,h9,hh16,hh17,hh18]
            ·rcases lt_or_ge ((r-e)/2) (1) with hh15|hh15
             ·linarith only[h12,h34,h6,hh15]
             ·linarith only[bad,h0,h12,h2,h21,h23,h28,h29,h32,h35,h36,h4,h6,h9,hh12,hh15]
     ·linarith only[bad,h0,h11,h2,h20,h21,h22,h28,h29,h32,h35,h36,h4,h6,h9]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h1 : 0≤ i-b := by clear * - bi;omega
  have h2 : 0≤b := by clear * - bn;omega
  have h3 : 0≤v := by clear * - vn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤a := by clear * - an;omega
  have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0≤g-16*(g/16) ∧ 0≤-(g-16*(g/16)) := by clear * - g16;omega
  have h15 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by omega
  have h16 : 0≤D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord z4;omega
  have h17 : 0≤(k-r+w)-2*((k-r+w)/2) ∧ 0≤1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h19 : 0≤(k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord z4;omega
  have h20 : 0≤h-128 := by omega
  have h21 : 0≤8*d-h ∧ 0≤-(8*d-h) := by omega
  have h22 : 0≤g-h ∧ 0≤h-g ∨ 0≤g-2*h := by omega
  have h23 : 0≤g-h := by omega
  have h24 : 0≤g-128 := by omega
  have h25 : 0≤(k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h26 : 0≤y+d+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  have h27 : 0≤y+d+1 := by omega
  have h30 : 0≤w-2*g-a+r ∧ 0≤-(w-2*g-a+r) := by omega
  have h31 : 0≤2*r+i-4*v-w := by omega
  have h32 : 0≤4*g+4*r-2*e+5*i+2-5*w := by omega
  by_contra! bad64
  have bad : 0≤-1-(36*k+38*r-17*e-10*w-34*g+62*i-6*b-90*v+21*D+15*y) := by clear * - bad64;omega
  rcases lt_or_ge (((k-r+w+e)/2)-2*((k-r+w+e)/4)) (0) with hh0|hh0
  ·linarith only[h19,h25,hh0]
  ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (3) with hh1|hh1
   ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (3) with hh3|hh3
    ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (2) with hh4|hh4
     ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (1) with hh5|hh5
      ·rcases lt_or_ge (w-4*((k-r+w+e)/4)) (2) with hh6|hh6
       ·rcases lt_or_ge ((k-r+w+e)/4) (43) with hh8|hh8
        ·linarith only[h10,h24,h30,hh4,hh6,hh8]
        ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (0) with hh9|hh9
         ·linarith only[bad,h1,h10,h15,h18,h19,h21,h23,h26,h3,h30,h31,h4,h6,hh0,hh8,hh9]
         ·rcases lt_or_ge (g/16) (9) with hh10|hh10
          ·linarith only[bad,h0,h13,h15,h18,h2,h21,h23,h26,h31,h32,h6,h9,hh0,hh10,hh8,hh9]
          ·rcases h22 with h22|h22
           ·rcases lt_or_ge ((k-r+w+e)/4) (48) with hh12|hh12
            ·linarith only[h10,h13,h30,hh10,hh12,hh4,hh6]
            ·rcases lt_or_ge d (19) with hh13|hh13
             ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (0) with hh14|hh14
              ·linarith only[h12,h6,hh14,hh9]
              ·rcases lt_or_ge (i) (1) with hh15|hh15
               ·rcases lt_or_ge ((k-r+w)-4*((k-r+w+e)/4)) (1) with hh16|hh16
                ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh17|hh17
                 ·rcases lt_or_ge (v) (1) with hh18|hh18
                  ·linarith only[bad,h0,h12,h15,h17,h18,h19,h2,h21,h22,h26,h9,hh0,hh12,hh13,hh14,hh17,hh18]
                  ·linarith only[bad,h1,h10,h15,h18,h19,h21,h23,h26,h30,h31,h6,hh0,hh12,hh15,hh18,hh4]
                 ·linarith only[bad,h0,h12,h15,h16,h2,h21,h22,h26,h27,h31,h9,hh0,hh12,hh13,hh14,hh16,hh17]
                ·linarith only[bad,h1,h10,h12,h15,h18,h19,h27,h3,h30,h31,hh12,hh13,hh15,hh16,hh5]
               ·linarith only[bad,h12,h15,h18,h2,h21,h22,h26,h31,h4,h9,hh0,hh12,hh13,hh14,hh15,hh6]
             ·rcases lt_or_ge (g/16) (10) with hh14|hh14
              ·linarith only[h13,h21,h23,hh13,hh14]
              ·rcases lt_or_ge (k-2*((k-r+w+e)/4)) (0) with hh15|hh15
               ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (0) with hh16|hh16
                ·linarith only[h12,h6,hh16,hh9]
                ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (1) with hh17|hh17
                 ·linarith only[bad,h12,h13,h15,h18,h2,h21,h23,h26,h3,h31,h9,hh0,hh14,hh15,hh16,hh17,hh9]
                 ·linarith only[bad,h10,h12,h13,h15,h18,h2,h21,h23,h26,h30,h4,h9,hh0,hh14,hh15,hh16,hh17,hh6]
               ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh16|hh16
                ·rcases lt_or_ge (v) (1) with hh17|hh17
                 ·linarith only[bad,h0,h10,h13,h15,h17,h18,h2,h21,h23,h26,h30,h6,h9,hh0,hh14,hh15,hh16,hh17]
                 ·linarith only[bad,h1,h10,h13,h15,h18,h19,h21,h23,h26,h30,h31,h4,h6,hh0,hh14,hh17,hh4]
                ·rcases lt_or_ge ((k-r+w)-4*((k-r+w+e)/4)) (1) with hh17|hh17
                 ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (0) with hh18|hh18
                  ·linarith only[h12,h6,hh18,hh9]
                  ·rcases lt_or_ge (v) (1) with hh19|hh19
                   ·linarith only[bad,h10,h12,h13,h15,h16,h19,h2,h21,h23,h27,h30,h9,hh14,hh15,hh16,hh17,hh18,hh19]
                   ·linarith only[bad,h1,h10,h13,h15,h16,h17,h21,h23,h27,h30,h31,h4,h6,hh14,hh16,hh19,hh4]
                 ·linarith only[bad,h1,h10,h12,h13,h15,h18,h19,h21,h23,h27,h3,h30,h31,hh14,hh17,hh5,hh6]
           ·linarith only[bad,h10,h18,h2,h20,h21,h22,h27,h30,h31,h32,h6,h9,hh6,hh9]
       ·linarith only[h12,h15,h19,h2,h3,h4,h9,hh5,hh6]
      ·linarith only[h12,h5,hh4,hh5]
     ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (1) with hh5|hh5
      ·linarith only[h12,h6,hh4,hh5]
      ·rcases lt_or_ge (v) (1) with hh6|hh6
       ·linarith only[bad,h10,h12,h15,h18,h19,h2,h21,h23,h24,h27,h30,h9,hh1,hh4,hh5,hh6]
       ·linarith only[bad,h10,h12,h15,h18,h2,h21,h23,h24,h26,h30,h31,h4,h9,hh0,hh3,hh5,hh6]
    ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh4|hh4
     ·linarith only[bad,h0,h10,h15,h17,h18,h2,h21,h23,h24,h26,h30,h4,h6,h9,hh0,hh3,hh4]
     ·linarith only[bad,h0,h10,h16,h18,h19,h2,h21,h23,h24,h27,h30,h4,h9,hh1,hh3,hh4]
   ·linarith only[bad,h10,h15,h18,h19,h2,h21,h23,h24,h27,h3,h30,h4,h6,h9,hh1]
end ProximityPrize.SubmissionBinaryLower.T60
