import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzh6new66 (pol : g = 0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (ft:Frame 6 0 i b v k r e w g a z u n D)
  (tw:(e+u)%4≤1) (hc:c=g-g%128) :
  0≤17*k+30*r-13*e-11*w-17*g+66*i-17*b-56*v+17*D+1*(a-a%2)+1*c:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hyp67:=pol g0
  have h0 : 0≤ i := by clear * - ii;omega
  have h1 : 0≤ i-b := by clear * - bi;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h7 : 0≤r := by clear * - rn;omega
  have h8 : 0≤k+i := by clear * - ki;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤a := by clear * - an;omega
  have h11 : 0≤r-e := by clear * - rn er en eu;omega
  have h14 : 0≤a-2*(a/2) ∧ 0≤1+2*(a/2)-a := by omega
  have h15 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h20 : 0≤c-128*(g/128) ∧ 0≤-(c-128*(g/128)) := by omega
  have h21 : 0≤g-128*(g/128) ∧ 0≤127+128*(g/128)-g := by omega
  have h22 : 0≤g ∧ 0≤-(g) := by omega
  have h24 : 0≤r+i-w := by omega
  have h25 : 0≤w ∨ 0≤w+k := by omega
  have h26 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by omega
  have h28 : 0≤D+(k-r+w) ∨ 0≤D-(k-r+w) := by omega
  by_contra! bad64
  have bad : 0≤-1-(17*k+30*r-13*e-11*w-17*g+66*i-17*b-56*v+17*D+1*(2*(a/2))+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/128) (0) with hh1|hh1
   ·linarith only[h21,h22,hh1]
   ·rcases h26 with h26|h26
    ·rcases h28 with h28|h28
     ·linarith only[bad,h0,h1,h11,h15,h20,h22,h24,h26,h28,h7,hh0,hh1]
     ·rcases h25 with h25|h25
      ·linarith only[bad,h0,h1,h11,h15,h20,h22,h25,h28,h8,h9,hh0,hh1]
      ·linarith only[bad,h0,h1,h11,h15,h20,h22,h25,h26,h28,h9,hh0,hh1]
    ·linarith only[bad,h0,h1,h18,h20,h22,h26,h4,h6,h9,hh0,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h1 : 0≤ i-b := by clear * - bi;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤a := by clear * - an;omega
  have h14 : 0≤a-2*(a/2) ∧ 0≤1+2*(a/2)-a := by omega
  have h18 : 0≤D+1 := by clear * - lo;omega
  have h20 : 0≤c-128*(g/128) ∧ 0≤-(c-128*(g/128)) := by omega
  have h21 : 0≤g-128*(g/128) ∧ 0≤127+128*(g/128)-g := by omega
  have h22 : 0≤g-64 := by omega
  have h24 : 0≤r-g := by omega
  have h28 : 0≤2*r+i-w := by omega
  by_contra! bad64
  have bad : 0≤-1-(17*k+30*r-13*e-11*w-17*g+66*i-17*b-56*v+17*D+1*(2*(a/2))+1*c) := by clear * - bad64;omega
  linarith only[bad,h0,h1,h10,h14,h18,h20,h21,h22,h24,h28,h4,h6,h9]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h1 : 0≤ i-b := by clear * - bi;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h7 : 0≤r := by clear * - rn;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤a := by clear * - an;omega
  have h11 : 0≤r-e := by clear * - rn er en eu;omega
  have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0≤a-2*(a/2) ∧ 0≤1+2*(a/2)-a := by omega
  have h20 : 0≤c-128*(g/128) ∧ 0≤-(c-128*(g/128)) := by omega
  have h21 : 0≤g-128*(g/128) ∧ 0≤127+128*(g/128)-g := by omega
  have h22 : 0≤g-64 := by omega
  have h24 : 0≤k-r+w ∧ 0≤-(k-r+w) := by omega
  have h26 : 0≤-v ∨ 0≤r-2 := by omega
  have h28 : 0≤r+i-g+D := by omega
  by_contra! bad64
  have bad : 0≤-1-(17*k+30*r-13*e-11*w-17*g+66*i-17*b-56*v+17*D+1*(2*(a/2))+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/128) (0) with hh1|hh1
   ·linarith only[h21,h22,hh1]
   ·rcases lt_or_ge k (1) with hh3|hh3
    ·linarith only[bad,h0,h1,h11,h20,h24,h28,h7,h9,hh0,hh1,hh3]
    ·rcases h26 with h26|h26
     ·linarith only[bad,h0,h1,h11,h20,h24,h26,h28,h6,hh0,hh1,hh3]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[h12,h26,h6,hh6]
      ·linarith only[bad,h0,h1,h12,h20,h24,h28,h4,h6,h9,hh0,hh1,hh6]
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
  have h13 : 0≤g-64*(g/64) ∧ 0≤-(g-64*(g/64)) := by clear * - gd;omega
  have h14 : 0≤a-2*(a/2) ∧ 0≤1+2*(a/2)-a := by omega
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
  have bad : 0≤-1-(17*k+30*r-13*e-11*w-17*g+66*i-17*b-56*v+17*D+1*(2*(a/2))+1*c) := by clear * - bad64;omega
  rcases lt_or_ge (k-2*((k-r+w+e)/4)) (3) with hh2|hh2
  ·rcases lt_or_ge (k-2*((k-r+w+e)/4)) (2) with hh3|hh3
   ·rcases lt_or_ge (v) (1) with hh4|hh4
    ·rcases lt_or_ge (a/2) (0) with hh6|hh6
     ·linarith only[h10,h14,hh6]
     ·rcases lt_or_ge (g/128) (0) with hh7|hh7
      ·linarith only[h21,h22,hh7]
      ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (2) with hh8|hh8
       ·rcases lt_or_ge (k-2*((k-r+w+e)/4)) (1) with hh9|hh9
        ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (2) with hh10|hh10
         ·rcases lt_or_ge ((k-r+w)/2) (42) with hh11|hh11
          ·linarith only[bad,h10,h15,h17,h18,h19,h2,h20,h22,h24,h3,h6,h9,hh10,hh11,hh6,hh7]
          ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (1) with hh12|hh12
           ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (1) with hh13|hh13
            ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh14|hh14
             ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (0) with hh15|hh15
              ·rcases lt_or_ge (r-e) (42) with hh16|hh16
               ·linarith only[h10,h22,h24,h25,h3,h4,h6,hh16]
               ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (-1) with hh17|hh17
                ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (-1) with hh18|hh18
                 ·linarith only[h12,h15,h19,h25,h3,h4,h6,hh18,hh9]
                 ·rcases lt_or_ge (i) (1) with hh19|hh19
                  ·linarith only[h12,h15,h19,h26,h6,hh17,hh18,hh19,hh9]
                  ·rcases lt_or_ge (k-2*((k-r+w+e)/4)) (0) with hh20|hh20
                   ·linarith only[h12,h15,h19,h26,h3,h4,h6,hh17,hh18,hh20]
                   ·linarith only[bad,h1,h12,h15,h17,h18,h19,h20,h21,hh14,hh17,hh18,hh19,hh20,hh4,hh6,hh7]
                ·rcases lt_or_ge (g/64) (2) with hh18|hh18
                 ·linarith only[h12,h13,hh15,hh16,hh17,hh18]
                 ·rcases lt_or_ge (g/128) (1) with hh19|hh19
                  ·linarith only[h13,h21,hh18,hh19]
                  ·linarith only[bad,h1,h10,h12,h15,h18,h19,h20,h21,h24,h25,h26,h6,h9,hh15,hh19,hh6]
              ·linarith only[h12,h17,h19,hh13,hh14,hh15]
             ·rcases lt_or_ge r (43) with hh15|hh15
              ·linarith only[h10,h22,h24,h25,h3,h4,hh15]
              ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh16|hh16
               ·linarith only[hh13,hh15,hh16]
               ·rcases lt_or_ge g (66) with hh17|hh17
                ·linarith only[bad,h1,h15,h16,h17,h20,h25,h26,h3,h6,hh14,hh16,hh17,hh6,hh7,hh9]
                ·rcases lt_or_ge (g/64) (2) with hh18|hh18
                 ·linarith only[h13,hh17,hh18]
                 ·rcases lt_or_ge (g/128) (1) with hh20|hh20
                  ·linarith only[h13,h21,hh18,hh20]
                  ·linarith only[bad,h1,h10,h15,h16,h18,h19,h20,h21,h24,h25,h26,h9,hh14,hh20,hh6,hh9]
            ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (0) with hh14|hh14
             ·rcases lt_or_ge (r-e) (44) with hh15|hh15
              ·linarith only[h22,h6,hh13,hh14,hh15]
              ·rcases lt_or_ge (g/64) (2) with hh16|hh16
               ·linarith only[bad,h1,h12,h13,h14,h15,h18,h19,h20,h24,h26,hh10,hh12,hh15,hh16,hh4,hh7,hh9]
               ·rcases lt_or_ge (g/128) (1) with hh18|hh18
                ·linarith only[h13,h21,hh16,hh18]
                ·linarith only[bad,h0,h1,h14,h18,h20,h21,h24,h6,h9,hh13,hh14,hh18,hh4,hh9]
             ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (1) with hh15|hh15
              ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh16|hh16
               ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh17|hh17
                ·linarith only[hh11,hh16,hh17]
                ·rcases lt_or_ge (g/64) (2) with hh18|hh18
                 ·linarith only[h13,hh14,hh17,hh18]
                 ·rcases lt_or_ge (r-e) (86) with hh19|hh19
                  ·linarith only[h13,h6,hh13,hh15,hh18,hh19]
                  ·rcases lt_or_ge (g/64) (3) with hh20|hh20
                   ·linarith only[h12,h13,hh12,hh14,hh19,hh20]
                   ·linarith only[bad,h0,h1,h13,h18,h20,h21,h6,h9,hh13,hh15,hh20,hh4,hh6,hh9]
               ·rcases lt_or_ge (i) (1) with hh17|hh17
                ·linarith only[h15,h17,h2,h3,h9,hh13,hh16,hh17,hh9]
                ·linarith only[bad,h1,h12,h14,h15,h16,h19,h20,h21,h24,h9,hh12,hh13,hh15,hh16,hh17,hh4,hh7]
              ·rcases lt_or_ge (i) (1) with hh16|hh16
               ·linarith only[h10,h2,h24,h3,h9,hh10,hh15,hh16,hh9]
               ·rcases lt_or_ge (a-2*(a/2)) (1) with hh17|hh17
                ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (2) with hh18|hh18
                 ·rcases lt_or_ge (k-2*((k-r+w+e)/4)) (0) with hh19|hh19
                  ·rcases lt_or_ge (g/64) (2) with hh20|hh20
                   ·linarith only[bad,h13,h15,h16,h2,h20,h24,h3,h4,h6,h9,hh11,hh13,hh15,hh17,hh19,hh20,hh7]
                   ·rcases lt_or_ge r (86) with hh21|hh21
                    ·linarith only[h13,hh13,hh18,hh20,hh21]
                    ·rcases lt_or_ge ((k-r+w+e)/4) (43) with hh22|hh22
                     ·linarith only[hh10,hh21,hh22]
                     ·rcases lt_or_ge (g/64) (3) with hh23|hh23
                      ·linarith only[h13,hh15,hh22,hh23]
                      ·linarith only[bad,h10,h13,h18,h20,h21,h24,h3,h6,h9,hh13,hh16,hh18,hh19,hh23,hh6]
                  ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh20|hh20
                   ·linarith only[h10,h15,h17,h24,hh10,hh15,hh19,hh20]
                   ·rcases lt_or_ge (g/64) (2) with hh22|hh22
                    ·linarith only[bad,h1,h12,h13,h15,h16,h19,h20,h24,hh12,hh13,hh16,hh17,hh18,hh19,hh20,hh22,hh4,hh7]
                    ·rcases lt_or_ge k (85) with hh23|hh23
                     ·linarith only[h13,hh18,hh19,hh22,hh23]
                     ·rcases lt_or_ge ((k-r+w+e)/4) (43) with hh24|hh24
                      ·linarith only[hh23,hh24,hh9]
                      ·rcases lt_or_ge (g/64) (3) with hh25|hh25
                       ·linarith only[h13,hh15,hh24,hh25]
                       ·linarith only[bad,h1,h12,h13,h15,h16,h19,h20,h21,h24,h9,hh12,hh13,hh16,hh17,hh18,hh20,hh25,hh4]
                 ·linarith only[h10,h12,h15,h19,h2,h24,h3,h4,h9,hh10,hh12,hh18]
                ·linarith only[h12,h15,h19,h2,h24,h3,h4,h9,hh10,hh12,hh15,hh17,hh6]
           ·linarith only[h12,h5,hh10,hh12]
         ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (1) with hh11|hh11
          ·linarith only[h12,h6,hh10,hh11]
          ·rcases lt_or_ge (i) (1) with hh12|hh12
           ·linarith only[h12,h15,h19,h2,h3,h9,hh11,hh12,hh9]
           ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (3) with hh13|hh13
            ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh14|hh14
             ·linarith only[bad,h1,h12,h15,h17,h18,h19,h20,h21,h9,hh11,hh12,hh13,hh14,hh4,hh6,hh7]
             ·linarith only[bad,h12,h15,h16,h18,h20,h21,h3,h9,hh10,hh11,hh12,hh13,hh14,hh6,hh7,hh9]
            ·linarith only[bad,h10,h12,h15,h18,h19,h20,h21,h24,h3,h9,hh11,hh12,hh13,hh6,hh7,hh9]
        ·rcases lt_or_ge r (43) with hh10|hh10
         ·linarith only[bad,h1,h10,h15,h18,h19,h20,h22,h24,h25,h3,h5,hh10,hh6,hh7,hh9]
         ·rcases lt_or_ge ((k-r+w+e)/4) (21) with hh12|hh12
          ·linarith only[h10,h12,h15,h19,h22,h24,h6,hh12,hh8,hh9]
          ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (1) with hh13|hh13
           ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (1) with hh14|hh14
            ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (1) with hh15|hh15
             ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh17|hh17
              ·linarith only[hh10,hh15,hh17]
              ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (-1) with hh18|hh18
               ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (-1) with hh19|hh19
                ·linarith only[bad,h1,h10,h12,h15,h18,h19,h20,h21,h24,h25,h3,h6,hh19,hh3,hh6,hh7]
                ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (-1) with hh20|hh20
                 ·linarith only[bad,h1,h10,h12,h15,h18,h19,h20,h21,h24,h25,h3,hh19,hh20,hh3,hh6,hh7]
                 ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh21|hh21
                  ·rcases lt_or_ge (g/64) (2) with hh22|hh22
                   ·linarith only[bad,h0,h1,h13,h15,h17,h18,h20,h6,hh18,hh20,hh21,hh22,hh4,hh6,hh7,hh9]
                   ·rcases lt_or_ge (g/128) (1) with hh24|hh24
                    ·linarith only[h13,h21,hh22,hh24]
                    ·linarith only[bad,h0,h1,h10,h18,h20,h21,h24,h25,h6,hh18,hh24,hh4,hh6,hh9]
                  ·linarith only[bad,h0,h1,h15,h16,h17,h20,h21,h26,hh18,hh20,hh21,hh3,hh4,hh6,hh7]
               ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (0) with hh19|hh19
                ·linarith only[h10,h12,h15,h19,h24,h6,hh18,hh19,hh9]
                ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh20|hh20
                 ·linarith only[h12,h17,h19,hh15,hh19,hh20]
                 ·rcases lt_or_ge (i) (1) with hh21|hh21
                  ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (0) with hh22|hh22
                   ·rcases lt_or_ge ((k-r+w)-4*((k-r+w+e)/4)) (1) with hh23|hh23
                    ·linarith only[bad,h0,h1,h12,h15,h16,h20,h21,h5,hh19,hh20,hh22,hh23,hh4,hh6,hh7,hh9]
                    ·linarith only[h12,h15,h26,h5,hh19,hh21,hh22,hh23,hh3]
                   ·rcases lt_or_ge (g/64) (2) with hh23|hh23
                    ·linarith only[h13,hh17,hh22,hh23]
                    ·rcases lt_or_ge ((k-r+w+e)/4) (43) with hh24|hh24
                     ·linarith only[h13,hh14,hh23,hh24]
                     ·rcases lt_or_ge (g/64) (3) with hh25|hh25
                      ·linarith only[h13,hh22,hh24,hh25]
                      ·linarith only[bad,h0,h1,h10,h13,h15,h16,h18,h19,h20,h21,h24,h25,hh14,hh20,hh25,hh6,hh9]
                  ·linarith only[bad,h1,h10,h12,h15,h18,h19,h20,h21,h24,h5,hh19,hh21,hh4,hh6,hh7,hh9]
             ·rcases lt_or_ge (r-e) (43) with hh16|hh16
              ·linarith only[h22,h6,hh14,hh15,hh16]
              ·rcases lt_or_ge ((r-e)/2) (22) with hh17|hh17
               ·linarith only[h12,hh16,hh17]
               ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh18|hh18
                ·rcases lt_or_ge (g/64) (2) with hh20|hh20
                 ·linarith only[bad,h0,h1,h12,h13,h15,h17,h18,h20,hh13,hh15,hh17,hh18,hh20,hh4,hh6,hh7,hh9]
                 ·rcases lt_or_ge k (87) with hh21|hh21
                  ·linarith only[h13,hh14,hh20,hh21,hh9]
                  ·rcases lt_or_ge (g/64) (3) with hh22|hh22
                   ·linarith only[bad,h0,h1,h13,h14,h15,h17,h18,h20,h21,h24,h6,hh15,hh18,hh21,hh22,hh3,hh4]
                   ·linarith only[bad,h0,h1,h13,h15,h17,h18,h20,h21,h6,hh14,hh15,hh18,hh22,hh4,hh6,hh9]
                ·rcases lt_or_ge (g/64) (2) with hh19|hh19
                 ·linarith only[bad,h0,h1,h12,h13,h14,h15,h16,h19,h20,h24,hh13,hh15,hh17,hh18,hh19,hh4,hh7,hh9]
                 ·rcases lt_or_ge (r-e) (86) with hh20|hh20
                  ·linarith only[h13,h6,hh14,hh15,hh19,hh20]
                  ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (0) with hh21|hh21
                   ·linarith only[bad,h0,h1,h14,h15,h16,h20,h21,h24,h26,h6,hh15,hh18,hh20,hh21,hh4]
                   ·rcases lt_or_ge (g/64) (3) with hh22|hh22
                    ·linarith only[h12,h13,hh13,hh20,hh21,hh22]
                    ·linarith only[bad,h0,h1,h12,h13,h14,h15,h16,h19,h20,h21,h24,hh13,hh14,hh15,hh18,hh22,hh4,hh9]
            ·linarith only[h10,h12,h15,h19,h24,h6,hh13,hh14,hh9]
           ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (2) with hh15|hh15
            ·rcases lt_or_ge (g/64) (2) with hh16|hh16
             ·linarith only[bad,h0,h1,h12,h13,h14,h18,h20,h24,h5,h9,hh13,hh15,hh16,hh3,hh4,hh7]
             ·rcases lt_or_ge k (86) with hh17|hh17
              ·linarith only[h13,hh15,hh16,hh17,hh9]
              ·rcases lt_or_ge ((r-e)/2) (44) with hh18|hh18
               ·linarith only[hh13,hh17,hh18,hh3]
               ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (1) with hh19|hh19
                ·linarith only[bad,h0,h1,h12,h14,h18,h20,h21,h24,h5,h9,hh13,hh18,hh19,hh3,hh4]
                ·rcases lt_or_ge (g/64) (3) with hh22|hh22
                 ·linarith only[h13,hh18,hh19,hh22,hh8]
                 ·linarith only[bad,h0,h1,h12,h13,h14,h18,h20,h21,h24,h5,h9,hh13,hh15,hh22,hh3,hh4]
            ·rcases lt_or_ge (g/64) (2) with hh16|hh16
             ·linarith only[h13,hh12,hh15,hh16]
             ·rcases lt_or_ge (g/128) (1) with hh19|hh19
              ·linarith only[h13,h21,hh16,hh19]
              ·linarith only[bad,h0,h1,h10,h12,h15,h18,h19,h20,h21,h24,h5,h9,hh13,hh15,hh19,hh6]
       ·linarith only[bad,h10,h12,h15,h18,h19,h2,h20,h21,h24,h3,h5,h9,hh3,hh6,hh7,hh8]
    ·linarith only[h15,h19,h2,h25,h4,h6,h9,hh3,hh4]
   ·rcases h23 with h23|h23
    ·rcases lt_or_ge (a/2) (0) with hh5|hh5
     ·linarith only[h10,h14,hh5]
     ·rcases lt_or_ge (g/128) (0) with hh6|hh6
      ·linarith only[h21,h22,hh6]
      ·rcases lt_or_ge ((k-r+w+e)/4) (36) with hh7|hh7
       ·linarith only[bad,h0,h1,h10,h15,h18,h19,h20,h23,h24,h25,h5,hh3,hh5,hh6,hh7]
       ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh8|hh8
        ·linarith only[bad,h0,h1,h10,h15,h17,h18,h20,h21,h23,h24,h25,h6,hh3,hh5,hh6,hh8]
        ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (-1) with hh9|hh9
         ·linarith only[bad,h1,h10,h15,h16,h19,h20,h21,h24,h25,h26,h3,hh3,hh5,hh6,hh8,hh9]
         ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (-1) with hh10|hh10
          ·linarith only[bad,h0,h1,h15,h16,h18,h19,h20,h21,h25,hh10,hh3,hh5,hh6,hh8,hh9]
          ·rcases lt_or_ge (g/64) (2) with hh12|hh12
           ·linarith only[h13,hh10,hh12,hh7]
           ·rcases lt_or_ge (g/128) (1) with hh14|hh14
            ·linarith only[h13,h21,hh12,hh14]
            ·linarith only[bad,h0,h1,h10,h15,h18,h19,h20,h21,h23,h24,h25,h5,hh14,hh3,hh5]
    ·rcases lt_or_ge (a/2) (0) with hh5|hh5
     ·linarith only[h10,h14,hh5]
     ·rcases lt_or_ge (g/128) (0) with hh6|hh6
      ·linarith only[h21,h22,hh6]
      ·rcases lt_or_ge ((r-e)/2) (22) with hh7|hh7
       ·linarith only[bad,h0,h1,h10,h12,h15,h18,h19,h20,h22,h24,h25,h6,hh3,hh5,hh6,hh7]
       ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (4) with hh8|hh8
        ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (2) with hh9|hh9
         ·rcases h27 with h27|h27
          ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh11|hh11
           ·linarith only[bad,h0,h1,h10,h15,h17,h18,h20,h21,h24,h25,h27,h6,hh11,hh3,hh5,hh6]
           ·linarith only[bad,h0,h1,h10,h15,h16,h19,h20,h21,h23,h24,h25,h27,hh11,hh3,hh5,hh6]
          ·rcases lt_or_ge (r-2*((k-r+w+e)/4)) (3) with hh12|hh12
           ·rcases lt_or_ge (((r-e)/2)-((k-r+w+e)/4)) (1) with hh13|hh13
            ·rcases lt_or_ge (g-3*((k-r+w+e)/4)) (0) with hh14|hh14
             ·rcases lt_or_ge (g/64) (2) with hh16|hh16
              ·linarith only[h12,h13,h15,h19,h23,h24,h27,hh13,hh16,hh2,hh7]
              ·rcases lt_or_ge (g/128) (1) with hh18|hh18
               ·linarith only[h13,h21,hh16,hh18]
               ·linarith only[bad,h0,h1,h14,h15,h18,h19,h20,h21,h24,h25,h27,h6,hh14,hh18,hh3]
             ·linarith only[h12,h15,h19,h24,h27,h6,hh13,hh14,hh3]
            ·linarith only[h12,h23,hh12,hh13]
           ·rcases lt_or_ge (g/64) (2) with hh13|hh13
            ·linarith only[bad,h0,h1,h13,h14,h18,h20,h24,h27,h6,h9,hh12,hh13,hh2,hh6,hh9]
            ·rcases lt_or_ge (r-e) (87) with hh14|hh14
             ·linarith only[h13,h6,hh12,hh13,hh14,hh9]
             ·rcases lt_or_ge ((r-e)/2) (44) with hh15|hh15
              ·linarith only[h12,hh14,hh15]
              ·rcases lt_or_ge (g/64) (3) with hh16|hh16
               ·linarith only[h12,h13,h15,h19,h23,h24,h27,hh15,hh16,hh2,hh8]
               ·linarith only[bad,h0,h1,h13,h14,h18,h20,h21,h24,h27,h6,h9,hh12,hh16,hh2,hh9]
         ·rcases lt_or_ge (v) (1) with hh10|hh10
          ·linarith only[bad,h0,h1,h10,h15,h18,h19,h20,h21,h23,h24,hh10,hh3,hh5,hh6,hh9]
          ·linarith only[h10,h2,h24,h4,h9,hh10,hh2,hh8,hh9]
        ·rcases lt_or_ge (v) (1) with hh9|hh9
         ·linarith only[bad,h0,h1,h10,h15,h18,h19,h20,h21,h23,h24,hh3,hh5,hh6,hh8,hh9]
         ·linarith only[h15,h19,h2,h4,h6,h9,hh2,hh8,hh9]
  ·rcases lt_or_ge (a/2) (0) with hh3|hh3
   ·linarith only[h10,h14,hh3]
   ·rcases lt_or_ge (g/128) (0) with hh4|hh4
    ·linarith only[h21,h22,hh4]
    ·rcases h23 with h23|h23
     ·linarith only[bad,h0,h1,h10,h15,h18,h19,h20,h21,h23,h24,h25,h5,hh2,hh3,hh4]
     ·rcases lt_or_ge (((k-r+w)/2)-2*((k-r+w+e)/4)) (0) with hh6|hh6
      ·linarith only[bad,h0,h1,h10,h15,h17,h18,h20,h21,h24,h25,h4,h6,hh2,hh3,hh4,hh6]
      ·linarith only[bad,h0,h1,h10,h15,h16,h19,h20,h21,h23,h24,h25,h4,hh2,hh3,hh4,hh6]
end ProximityPrize.SubmissionBinaryLower.T60
