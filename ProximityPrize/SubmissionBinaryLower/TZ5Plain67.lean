import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem z5_plain67 (ft:Frame 5 0 i b v k r e w g a z u n D)
  (tw:(e+u)%4≤1) (hc:c=g-g%64)
  (yl:-((e+u)%2)≤y) (rise:g=32 → 34≤e+u → 48≤y+e+u) :
  0≤ 5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h4 : 0≤ 1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤ 1-e := by clear * - eu;omega
  have h7 : 0≤ r := by clear * - rn;omega
  have h8 : 0≤ k+i := by clear * - ki;omega
  have h9 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0≤ (k-r+w)-k+r-w ∧ 0≤ -((k-r+w)-k+r-w) := by omega
  have h17 : 0≤ (k-r+w)-2*((k-r+w)/2) ∧ 0≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0≤ D+1 := by clear * - lo;omega
  have h19 : 0≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h20 : 0≤ c-64*(g/64) ∧ 0≤ -(c-64*(g/64)) := by omega
  have h21 : 0≤ g-64*(g/64) ∧ 0≤ 63+64*(g/64)-g := by omega
  have h22 : 0≤ g ∧ 0≤ -(g) := by omega
  have h23 : 0≤ r+i-w := by omega
  have h25 : 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w := by omega
  have h27 : 0≤ D+(k-r+w) ∨ 0≤ D-(k-r+w) := by omega
  have h28 : 0≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h29 : 0≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  by_contra! bad64
  have bad : 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/64) (0) with hh2|hh2
  ·linarith only[h21,h22,hh2]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
   ·rcases h27 with h27|h27
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge ((k-r+w)/2) (0) with hh6|hh6
      ·linarith only[bad,h0,h11,h15,h17,h20,h22,h25,h27,h28,h29,h8,hh2,hh6]
      ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh7|hh7
       ·linarith only[h17,h28,h5,hh6,hh7]
       ·rcases lt_or_ge k (1) with hh8|hh8
        ·linarith only[bad,h11,h15,h2,h20,h22,h23,h25,h27,h29,h9,hh2,hh7,hh8]
        ·linarith only[bad,h0,h11,h18,h20,h22,h23,h25,h28,h29,hh2,hh8]
     ·linarith only[h12,h25,h6,hh3]
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge y (0) with hh6|hh6
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·rcases lt_or_ge w (-1) with hh8|hh8
        ·linarith only[bad,h0,h11,h18,h20,h22,h25,h28,h29,h7,h8,hh2,hh8]
        ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh9|hh9
         ·linarith only[h12,h15,h19,h8,hh3,hh7,hh8,hh9]
         ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh10|hh10
          ·linarith only[h19,h28,hh10,hh9]
          ·linarith only[bad,h0,h11,h15,h2,h20,h22,h25,h27,h29,h9,hh10,hh2,hh6]
       ·linarith only[bad,h11,h15,h20,h22,h25,h27,h28,h29,h8,hh2,hh7]
      ·linarith only[bad,h0,h11,h15,h20,h22,h25,h27,h8,hh2,hh6]
     ·linarith only[h12,h25,h6,hh3]
   ·linarith only[bad,h0,h12,h18,h2,h20,h22,h23,h28,h29,h4,h5,h9,hh2,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h4 : 0≤ 1-i-v := by clear * - iv;omega
  have h6 : 0≤ 1-e := by clear * - eu;omega
  have h9 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h18 : 0≤ D+1 := by clear * - lo;omega
  have h20 : 0≤ c-64*(g/64) ∧ 0≤ -(c-64*(g/64)) := by omega
  have h21 : 0≤ g-64*(g/64) ∧ 0≤ 63+64*(g/64)-g := by omega
  have h22 : 0≤ g-32 := by omega
  have h24 : 0≤ r-g := by omega
  have h28 : 0≤ 2*r+i-w := by omega
  have h29 : 0≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h30 : 0≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  by_contra! bad64
  have bad : 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/64) (0) with hh0|hh0
  ·linarith only[h21,h22,hh0]
  ·linarith only[bad,h0,h18,h2,h20,h22,h24,h28,h29,h30,h4,h6,h9,hh0]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h3 : 0≤ v := by clear * - vn;omega
  have h4 : 0≤ 1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤ 1-e := by clear * - eu;omega
  have h9 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0≤ (k-r+w)-k+r-w ∧ 0≤ -((k-r+w)-k+r-w) := by omega
  have h20 : 0≤ c-64*(g/64) ∧ 0≤ -(c-64*(g/64)) := by omega
  have h21 : 0≤ g-64*(g/64) ∧ 0≤ 63+64*(g/64)-g := by omega
  have h22 : 0≤ g-32 := by omega
  have h24 : 0≤ k-r+w ∧ 0≤ -(k-r+w) := by omega
  have h26 : 0≤ -v ∨ 0≤ r-2 := by omega
  have h28 : 0≤ r+i-g+D := by omega
  have h29 : 0≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h30 : 0≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  by_contra! bad64
  have bad : 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/64) (0) with hh1|hh1
  ·linarith only[h21,h22,hh1]
  ·rcases lt_or_ge w (2) with hh4|hh4
   ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
    ·rcases lt_or_ge k (1) with hh7|hh7
     ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh9|hh9
      ·linarith only[h15,h24,h29,h5,hh9]
      ·rcases lt_or_ge i (1) with hh10|hh10
       ·linarith only[bad,h11,h15,h2,h20,h28,h3,h30,h9,hh1,hh10,hh7,hh9]
       ·linarith only[bad,h11,h15,h2,h20,h28,h30,h4,h9,hh1,hh10,hh4,hh9]
     ·rcases h26 with h26|h26
      ·linarith only[bad,h0,h12,h20,h24,h26,h28,h29,h30,h6,hh1,hh5,hh7]
      ·linarith only[h12,h26,h6,hh5]
    ·linarith only[bad,h0,h12,h2,h20,h24,h28,h29,h30,h4,h6,h9,hh1,hh5]
   ·linarith only[bad,h2,h20,h24,h28,h29,h3,h30,h4,h6,h9,hh1,hh4]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h3 : 0≤ v := by clear * - vn;omega
  have h4 : 0≤ 1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤ 1-e := by clear * - eu;omega
  have h9 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤ a := by clear * - an;omega
  have h12 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0≤ g-32*(g/32) ∧ 0≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h15 : 0≤ (k-r+w)-k+r-w ∧ 0≤ -((k-r+w)-k+r-w) := by omega
  have h16 : 0≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h17 : 0≤ (k-r+w)-2*((k-r+w)/2) ∧ 0≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0≤ D+1 := by clear * - lo;omega
  have h19 : 0≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h20 : 0≤ c-64*(g/64) ∧ 0≤ -(c-64*(g/64)) := by omega
  have h21 : 0≤ g-64*(g/64) ∧ 0≤ 63+64*(g/64)-g := by omega
  have h22 : 0≤ g-32 := by omega
  have h23 : 0≤ -v ∨ 0≤ e-1 := by omega
  have h24 : 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
  have h25 : 0≤ 2*r+i-4*v-w := by omega
  have h26 : 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by omega
  have h28 : 0≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h29 : 0≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  have h30 : 0≤ g-64 ∨ 0≤ 33-e-(k-r+w) ∨ 0≤ y+(k-r+w)+e-48 := by omega
  by_contra! bad64
  have bad : 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/64) (0) with hh1|hh1
  ·linarith only[h21,h22,hh1]
  ·rcases lt_or_ge ((k-r+w+e)/2) (18) with hh2|hh2
   ·linarith only[bad,h0,h10,h15,h18,h2,h20,h22,h24,h28,h29,h3,h5,h9,hh1,hh2]
   ·rcases lt_or_ge (k-r+w) (36) with hh3|hh3
    ·linarith only[bad,h0,h10,h15,h18,h2,h20,h22,h24,h29,h3,h6,h9,hh1,hh2,hh3]
    ·rcases lt_or_ge ((k-r+w)/2) (18) with hh4|hh4
     ·linarith only[h17,hh3,hh4]
     ·rcases lt_or_ge (k-r+w) (37) with hh6|hh6
      ·linarith only[bad,h0,h10,h15,h16,h2,h20,h22,h24,h28,h29,h3,h6,h9,hh1,hh4,hh6]
      ·rcases h23 with h23|h23
       ·rcases h30 with h30|h30|h30
        ·rcases lt_or_ge (g/64) (1) with hh12|hh12
         ·linarith only[h21,h30,hh12]
         ·linarith only[bad,h0,h10,h18,h2,h20,h21,h24,h25,h26,h28,h29,h6,h9,hh12]
        ·linarith only[h30,h5,hh6]
        ·rcases lt_or_ge (k-r+w) (42) with hh10|hh10
         ·linarith only[bad,h0,h10,h15,h18,h2,h20,h22,h24,h3,h30,h6,h9,hh1,hh10]
         ·rcases lt_or_ge ((k-r+w)/2) (24) with hh11|hh11
          ·rcases lt_or_ge ((k-r+w)/2) (21) with hh12|hh12
           ·linarith only[h17,hh10,hh12]
           ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh13|hh13
            ·linarith only[h19,h5,hh10,hh13]
            ·rcases lt_or_ge ((k-r+w+e)/2) (22) with hh14|hh14
             ·linarith only[h19,h28,hh13,hh14]
             ·rcases lt_or_ge r (22) with hh16|hh16
              ·linarith only[bad,h10,h15,h16,h20,h22,h24,h25,h3,h30,h6,hh1,hh12,hh16]
              ·rcases lt_or_ge ((r-e)/2) (11) with hh17|hh17
               ·linarith only[h12,h6,hh16,hh17]
               ·rcases lt_or_ge (g/32) (2) with hh18|hh18
                ·linarith only[bad,h0,h12,h13,h15,h18,h2,h20,h23,h26,h28,h30,h9,hh1,hh14,hh17,hh18]
                ·linarith only[bad,h0,h10,h13,h15,h17,h18,h2,h20,h21,h24,h28,h29,h3,h6,h9,hh11,hh18]
          ·rcases lt_or_ge (g/32) (2) with hh13|hh13
           ·linarith only[bad,h0,h13,h15,h16,h20,h25,h26,h30,h6,hh1,hh11,hh13]
           ·rcases lt_or_ge (g/64) (1) with hh16|hh16
            ·linarith only[h13,h21,hh13,hh16]
            ·linarith only[bad,h0,h10,h18,h2,h20,h21,h24,h25,h26,h28,h29,h6,h9,hh16]
       ·rcases h30 with h30|h30|h30
        ·rcases lt_or_ge (g/64) (1) with hh13|hh13
         ·linarith only[h21,h30,hh13]
         ·linarith only[bad,h0,h10,h18,h2,h20,h21,h24,h25,h26,h28,h29,h6,h9,hh13]
        ·linarith only[h23,h30,hh6]
        ·rcases lt_or_ge k (22) with hh10|hh10
         ·rcases lt_or_ge i (1) with hh11|hh11
          ·linarith only[bad,h10,h15,h18,h2,h20,h22,h24,h3,h30,h6,h9,hh1,hh10,hh11]
          ·rcases lt_or_ge (k-r+w) (42) with hh12|hh12
           ·linarith only[bad,h10,h15,h18,h2,h20,h22,h24,h3,h30,h6,h9,hh1,hh11,hh12]
           ·rcases lt_or_ge ((k-r+w)/2) (21) with hh13|hh13
            ·linarith only[h17,hh12,hh13]
            ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh14|hh14
             ·linarith only[h19,h23,hh12,hh14]
             ·rcases lt_or_ge ((k-r+w+e)/2) (22) with hh15|hh15
              ·linarith only[h19,h28,hh14,hh15]
              ·rcases lt_or_ge k (21) with hh16|hh16
               ·linarith only[h15,h2,h25,h28,h3,h4,h6,h9,hh15,hh16]
               ·rcases lt_or_ge r (22) with hh17|hh17
                ·linarith only[bad,h10,h15,h18,h20,h24,h25,h3,h30,h6,hh1,hh11,hh16,hh17]
                ·rcases lt_or_ge ((r-e)/2) (11) with hh18|hh18
                 ·linarith only[h12,h6,hh17,hh18]
                 ·rcases lt_or_ge (g/32) (2) with hh19|hh19
                  ·linarith only[bad,h12,h13,h15,h18,h2,h20,h23,h3,h30,h4,h9,hh1,hh10,hh18,hh19]
                  ·linarith only[bad,h10,h13,h15,h16,h2,h20,h21,h24,h3,h30,h4,h6,h9,hh10,hh13,hh19]
         ·rcases lt_or_ge r (22) with hh11|hh11
          ·linarith only[bad,h10,h15,h18,h20,h22,h24,h25,h3,h30,h6,hh1,hh10,hh11]
          ·rcases lt_or_ge ((r-e)/2) (11) with hh12|hh12
           ·linarith only[h12,h6,hh11,hh12]
           ·rcases lt_or_ge ((k-r+w)/2) (21) with hh13|hh13
            ·linarith only[bad,h0,h10,h12,h15,h17,h18,h2,h20,h24,h30,h6,h9,hh1,hh10,hh12,hh13]
            ·rcases lt_or_ge (k-r+w) (43) with hh14|hh14
             ·linarith only[bad,h0,h10,h12,h15,h16,h2,h20,h24,h30,h6,h9,hh1,hh10,hh12,hh13,hh14]
             ·rcases lt_or_ge g (34) with hh16|hh16
              ·rcases lt_or_ge (g/32) (2) with hh17|hh17
               ·rcases h27 with h27|h27
                ·linarith only[bad,h0,h12,h13,h15,h18,h2,h20,h23,h26,h27,h30,h9,hh1,hh12,hh17]
                ·linarith only[bad,h0,h12,h13,h15,h18,h20,h23,h24,h25,h27,h30,hh1,hh12,hh14,hh17]
               ·linarith only[h13,hh16,hh17]
              ·rcases lt_or_ge (g/32) (2) with hh17|hh17
               ·linarith only[h13,hh16,hh17]
               ·rcases lt_or_ge (g/64) (1) with hh21|hh21
                ·linarith only[h13,h21,hh17,hh21]
                ·linarith only[bad,h0,h10,h18,h2,h20,h21,h24,h25,h26,h28,h29,h6,h9,hh21]
end ProximityPrize.SubmissionBinaryLower.T60
