import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
structure Once71 (b k r w g a M:ℤ):Prop where
  get:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤M
theorem frthin369 {i b v k r e w g a z u n D:ℤ} {M:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mpos:0≤M) (spot:Once71 b k r w g a M) :
  0 ≤ 137*k+60*r-15*e-97*w-21*g+276*i-24*b-394*v+21*(4*D)+3*(a-a%2)+29*(g-g%16)+48*y+30*M:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ 4*(u-z/4)-k+r-w ∧ 0 ≤ -(4*(u-z/4)-k+r-w) := by omega
  have h20 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h21 : 0 ≤ r+i-w := by omega
  have h22 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h25 : 0 ≤ 4*D+k-r+w ∨ 0 ≤ 4*D-k+r-w := by omega
  have h26 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ D := by omega
  have h27 : 0 ≤ y := yn
  have mn71 : 0 ≤ M := mpos
  by_contra! bad64
  have bad : 0 ≤ -1-((137)*k+(60)*r+(-15)*e+(-97)*w+(-21)*g+(276)*i+(-24)*b+(-394)*v+(21)*(4*D)+(3)*(2*(a/2))+(29)*(16*(g/16))+(48)*y+30*M) := by clear * - bad64 yn mpos;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h13,h20,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h25 with h25|h25
     ·rcases h23 with h23|h23
      ·linarith only[bad,h0,h11,h2,h20,h21,h23,h25,h27,h7,h9,hh0,hh1,hh2,mn71]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[h11,h23,h6,hh5]
       ·linarith only[bad,h0,h11,h2,h20,h23,h25,h27,h4,h9,hh0,hh1,hh5,mn71]
     ·rcases h23 with h23|h23
      ·linarith only[bad,h0,h11,h2,h20,h23,h25,h27,h7,h8,h9,hh0,hh1,hh2,mn71]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[h11,h23,h6,hh5]
       ·rcases h26 with h26|h26|h26
        ·linarith only[bad,h0,h1,h11,h20,h23,h25,h26,h27,h4,hh0,hh1,hh5,mn71]
        ·rcases lt_or_ge (u-z/4) (0) with hh7|hh7
         ·rcases h22 with h22|h22
          ·linarith only[bad,h11,h15,h2,h20,h22,h25,h27,h4,h6,h9,hh0,hh1,hh5,hh7,mn71]
          ·linarith only[bad,h0,h15,h2,h20,h22,h25,h27,h4,h6,h9,hh0,hh1,hh7,mn71]
         ·linarith only[h15,h26,hh7]
        ·linarith only[bad,h0,h11,h2,h20,h23,h25,h26,h27,h4,h9,hh0,hh1,hh5,mn71]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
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
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h22 : 0 ≤ g-8 := by omega
  have h23 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have thin69 : 0 ≤ g-16 ∨ 0 ≤ 7-r ∨ 0 ≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have h27 : 0 ≤ r-g := by omega
  have h28 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h30 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h31 : 0 ≤ 2*r+i-w := by omega
  have h32 : 0 ≤ y := yn
  have h33 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  have mn71 : 0 ≤ M := mpos
  by_contra! bad64
  have bad : 0 ≤ -1-((137)*k+(60)*r+(-15)*e+(-97)*w+(-21)*g+(276)*i+(-24)*b+(-394)*v+(21)*(4*D)+(3)*(2*(a/2))+(29)*(16*(g/16))+(48)*y+30*M) := by clear * - bad64 yn mpos;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases h30 with h30|h30
    ·rcases h28 with h28|h28
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[h12,h22,h27,h6,hh4]
      ·rcases lt_or_ge w (7) with hh5|hh5
       ·linarith only[bad,h0,h2,h20,h22,h28,h32,h4,h6,h9,hh0,hh1,hh5,mn71]
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·rcases lt_or_ge u (1) with hh7|hh7
         ·linarith only[bad,h0,h11,h17,h2,h20,h28,h32,h4,h6,h9,hh0,hh1,hh5,hh7,mn71]
         ·rcases lt_or_ge w (8) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h17,h20,h22,h23,h28,h32,h4,hh0,hh1,hh4,hh7,hh8,mn71]
          ·rcases h24 with h24|h24
           ·rcases lt_or_ge k (5) with hh10|hh10
            ·linarith only[bad,h12,h2,h20,h24,h28,h30,h32,h9,hh0,hh1,hh10,hh4,hh8,mn71]
            ·linarith only[bad,h0,h2,h20,h24,h28,h30,h32,h6,h9,hh0,hh1,hh10,mn71]
           ·rcases lt_or_ge ((r-e)/2) (5) with hh10|hh10
            ·rcases lt_or_ge k (8) with hh11|hh11
             ·rcases lt_or_ge (g/8) (2) with hh12|hh12
              ·rcases lt_or_ge k (5) with hh13|hh13
               ·linarith only[h12,h17,h2,h23,h24,h3,h9,hh13,hh4,hh6,hh7]
               ·rcases lt_or_ge v (1) with hh14|hh14
                ·linarith only[bad,h0,h1,h12,h13,h20,h30,h32,h6,hh0,hh1,hh10,hh12,hh13,hh14,mn71]
                ·rcases lt_or_ge u (2) with hh15|hh15
                 ·linarith only[h11,h12,h17,h2,h6,h9,hh10,hh14,hh15,hh6,hh8]
                 ·linarith only[h17,h23,h30,hh11,hh15,hh6]
              ·linarith only[h12,h13,h27,h6,hh10,hh12]
             ·linarith only[bad,h0,h1,h12,h20,h28,h30,h32,h4,h6,hh0,hh1,hh10,hh11,mn71]
            ·rcases lt_or_ge w (9) with hh11|hh11
             ·linarith only[bad,h0,h1,h12,h17,h20,h23,h24,h28,h32,h4,hh0,hh1,hh10,hh11,hh7,mn71]
             ·rcases lt_or_ge u (2) with hh12|hh12
              ·linarith only[bad,h0,h11,h17,h2,h20,h28,h32,h4,h6,h9,hh0,hh1,hh11,hh12,mn71]
              ·rcases lt_or_ge (u/2) (1) with hh13|hh13
               ·linarith only[h19,hh12,hh13]
               ·rcases lt_or_ge (g/8) (2) with hh14|hh14
                ·linarith only[bad,h0,h13,h17,h18,h2,h23,h30,h32,h4,h6,h9,hh0,hh1,hh12,hh13,hh14,mn71]
                ·linarith only[bad,h0,h13,h14,h17,h18,h2,h23,h28,h30,h32,h4,h6,h9,hh0,hh13,hh14,mn71]
        ·linarith only[bad,h12,h2,h20,h27,h30,h32,h4,h6,h9,hh0,hh1,hh4,hh6,mn71]
     ·linarith only[bad,h0,h2,h20,h22,h28,h30,h32,h4,h6,h9,hh0,hh1,mn71]
    ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
     ·linarith only[h12,h22,h27,h6,hh4]
     ·rcases three68 with three68|three68
      ·rcases lt_or_ge w (9) with hh6|hh6
       ·linarith only[bad,h0,h12,h2,h20,h22,h27,h32,h9,hh0,hh1,hh4,hh6,mn71,three68]
       ·rcases lt_or_ge k (5) with hh7|hh7
        ·linarith only[bad,h12,h2,h20,h27,h3,h32,h9,hh0,hh1,hh4,hh6,hh7,mn71,node69]
        ·rcases lt_or_ge w (10) with hh8|hh8
         ·linarith only[bad,h0,h1,h12,h15,h20,h22,h27,h30,h32,hh1,hh4,hh7,hh8,mn71,three68]
         ·rcases lt_or_ge u (2) with hh9|hh9
          ·linarith only[bad,h10,h11,h17,h2,h20,h30,h32,h6,h9,hh0,hh1,hh7,hh8,hh9,mn71,three68]
          ·rcases lt_or_ge (u/2) (1) with hh10|hh10
           ·linarith only[h19,hh10,hh9]
           ·rcases lt_or_ge a (3) with hh11|hh11
            ·linarith only[bad,h0,h15,h17,h18,h2,h23,h27,h30,h32,h6,h9,hh1,hh10,hh11,mn71,three68]
            ·rcases lt_or_ge k (6) with hh12|hh12
             ·linarith only[bad,h12,h15,h17,h18,h2,h23,h27,h3,h30,h32,h4,h9,hh1,hh10,hh12,hh4,mn71,node69]
             ·rcases lt_or_ge u (3) with hh13|hh13
              ·linarith only[bad,h0,h11,h15,h17,h18,h2,h30,h32,h6,h9,hh1,hh10,hh11,hh12,hh13,mn71,three68]
              ·rcases thin69 with thin69|thin69|thin69
               ·rcases lt_or_ge (g/16) (1) with hh18|hh18
                ·linarith only[h14,hh18,thin69]
                ·rcases lt_or_ge (a/2) (12) with hh19|hh19
                 ·linarith only[bad,h0,h15,h2,h20,h27,h30,h31,h32,h6,h9,hh18,hh19,mn71,three68]
                 ·rcases lt_or_ge k (25) with hh20|hh20
                  ·linarith only[bad,h0,h2,h20,h27,h31,h32,h6,h9,hh18,hh19,hh20,mn71,three68]
                  ·rcases lt_or_ge w (50) with hh21|hh21
                   ·linarith only[bad,h0,h1,h20,h27,h31,h32,h6,hh18,hh19,hh20,hh21,mn71,three68]
                   ·rcases lt_or_ge (g/8) (4) with hh22|hh22
                    ·linarith only[bad,h0,h13,h15,h2,h20,h30,h31,h32,h6,h9,hh18,hh21,hh22,mn71,three68]
                    ·rcases lt_or_ge (g/16) (2) with hh23|hh23
                     ·linarith only[h13,h14,hh22,hh23]
                     ·linarith only[bad,h0,h14,h15,h2,h20,h27,h30,h31,h32,h6,h9,hh23,mn71,three68]
               ·linarith only[h22,h27,thin69]
               ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                ·linarith only[bad,h0,h13,h15,h17,h2,h20,h23,h30,h32,h6,h9,hh1,hh13,hh16,mn71,thin69,three68]
                ·rcases h33 with h33|h33|h33|h33|h33
                 ·linarith only[bad,h0,h13,h14,h15,h2,h20,h27,h30,h32,h33,h9,hh16,mn71,thin69,three68]
                 ·linarith only[h33,hh11]
                 ·linarith only[bad,h13,h14,h15,h2,h20,h27,h30,h32,h33,h6,h9,hh16,mn71,thin69,three68]
                 ·linarith only[h33,three68]
                 ·linarith only[bad,h0,h13,h14,h15,h2,h20,h27,h30,h33,h6,h9,hh16,mn71,thin69,three68]
      ·rcases lt_or_ge i (1) with hh6|hh6
       ·rcases h24 with h24|h24
        ·rcases lt_or_ge u (2) with hh8|hh8
         ·linarith only[bad,h0,h11,h12,h15,h17,h2,h20,h22,h24,h30,h32,h9,hh1,hh4,hh8,mn71,three68]
         ·linarith only[bad,h0,h15,h17,h2,h20,h23,h24,h27,h30,h32,h6,h9,hh1,hh8,mn71,three68]
        ·rcases lt_or_ge k (7) with hh8|hh8
         ·rcases lt_or_ge u (2) with hh9|hh9
          ·rcases h33 with h33|h33|h33|h33|h33
           ·linarith only[h24,h33]
           ·linarith only[h33,three68]
           ·linarith only[h33,hh6]
           ·rcases lt_or_ge ((r-e)/2) (5) with hh11|hh11
            ·linarith only[h11,h12,h17,h2,h22,h30,h33,h6,h9,hh11,hh6,hh9,three68]
            ·linarith only[bad,h12,h2,h20,h24,h30,h32,h33,h9,hh0,hh1,hh11,hh6,hh8,mn71,three68]
           ·linarith only[bad,h0,h11,h15,h17,h2,h20,h22,h30,h33,h4,h6,h9,hh1,hh9,mn71,three68]
          ·linarith only[h17,h23,h27,h30,hh8,hh9,three68]
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[bad,h0,h1,h12,h13,h15,h20,h24,h30,h32,h4,hh1,hh4,hh8,hh9,mn71,three68]
          ·rcases lt_or_ge ((r-e)/2) (8) with hh10|hh10
           ·linarith only[h12,h13,h27,h6,hh10,hh9]
           ·rcases lt_or_ge (g/8) (3) with hh11|hh11
            ·linarith only[bad,h0,h12,h13,h14,h15,h2,h20,h24,h30,h32,h4,h9,hh10,hh11,mn71,three68]
            ·linarith only[bad,h0,h13,h14,h15,h2,h20,h27,h30,h32,h4,h6,h9,hh11,mn71,three68]
       ·linarith only[bad,h12,h15,h2,h20,h27,h30,h32,h4,h6,h9,hh1,hh4,hh6,mn71,three68]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h22 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h27 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h30 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h31 : 0 ≤ 4*n-a-2*g+w+r ∨ 0 ≤ 8*n-2*g+r+i := by omega
  have h32 : 0 ≤ D-2*(n/2) := by omega
  have h33 : 0 ≤ n-2*(n/2) ∧ 0 ≤ 1-n+2*(n/2) := by omega
  have h34 : 0 ≤ y := yn
  have mn71 : 0 ≤ M := mpos
  by_contra! bad64
  have bad : 0 ≤ -1-((137)*k+(60)*r+(-15)*e+(-97)*w+(-21)*g+(276)*i+(-24)*b+(-394)*v+(21)*(4*D)+(3)*(2*(a/2))+(29)*(16*(g/16))+(48)*y+30*M) := by clear * - bad64 yn mpos;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases h31 with h31|h31
    ·linarith only[bad,h0,h10,h2,h22,h27,h31,h32,h33,h34,h4,h6,h7,h9,hh0,hh1,mn71]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·linarith only[h12,h6,h7,hh3]
     ·rcases lt_or_ge (n/2) (1) with hh5|hh5
      ·linarith only[bad,h0,h2,h22,h27,h31,h32,h33,h34,h4,h6,h9,hh0,hh1,hh5,mn71]
      ·rcases lt_or_ge g (9) with hh6|hh6
       ·rcases h24 with h24|h24
        ·linarith only[bad,h0,h12,h2,h24,h27,h32,h34,h7,h9,hh0,hh1,hh3,hh5,hh6,mn71]
        ·rcases h30 with h30|h30
         ·linarith only[bad,h0,h12,h2,h24,h27,h30,h32,h34,h9,hh0,hh1,hh3,hh5,hh6,mn71]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·linarith only[h12,h30,h6,hh9]
          ·linarith only[bad,h0,h12,h2,h24,h27,h32,h34,h4,h9,hh0,hh1,hh5,hh6,hh9,mn71]
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·linarith only[h13,hh6,hh7]
        ·rcases lt_or_ge (n/2) (2) with hh8|hh8
         ·linarith only[bad,h0,h13,h14,h2,h27,h31,h32,h33,h34,h4,h6,h9,hh0,hh7,hh8,mn71]
         ·rcases h30 with h30|h30
          ·linarith only[bad,h0,h12,h13,h14,h2,h27,h30,h32,h34,h7,h9,hh0,hh3,hh7,hh8,mn71]
          ·linarith only[bad,h0,h13,h14,h2,h27,h30,h32,h34,h4,h6,h9,hh0,hh7,hh8,mn71]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h22 : 0 ≤ g-8 := by omega
  have h23 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have thin69 : 0 ≤ g-16 ∨ 0 ≤ 7-r ∨ 0 ≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have h27 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h28 : 0 ≤ 2*r+i-4*v-w := by omega
  have h29 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h31 : 0 ≤ y := yn
  have h32 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  have mn71 : 0 ≤ M := mpos
  have spot71 : 0 ≤ -b ∨ 0 ≤ b-2 ∨ 0 ≤ 5-k ∨ 0 ≤ k-7 ∨ 0 ≤ 6-r ∨ 0 ≤ r-8 ∨ 0 ≤ 12-w ∨ 0 ≤ w-14 ∨ 0 ≤ 7-g ∨ 0 ≤ g-9 ∨ 0 ≤ 3-a ∨ 0 ≤ a-5 ∨ 0 ≤ M-1 := by have sh:=spot.get;clear * - sh;omega
  by_contra! bad64
  have bad : 0 ≤ -1-((137)*k+(60)*r+(-15)*e+(-97)*w+(-21)*g+(276)*i+(-24)*b+(-394)*v+(21)*(4*D)+(3)*(2*(a/2))+(29)*(16*(g/16))+(48)*y+30*M) := by clear * - bad64 yn mpos;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
    ·rcases lt_or_ge u (3) with hh3|hh3
     ·linarith only[h10,h11,h12,h17,h2,h22,h27,h3,h4,h6,h9,hh2,hh3]
     ·linarith only[bad,h1,h10,h12,h17,h20,h22,h23,h27,h28,h3,h31,h6,hh0,hh1,hh2,hh3,mn71]
    ·rcases lt_or_ge r (8) with hh3|hh3
     ·rcases lt_or_ge u (2) with hh4|hh4
      ·linarith only[h10,h11,h17,h2,h22,h27,h3,h4,h9,hh3,hh4]
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·linarith only[h19,hh4,hh5]
       ·rcases lt_or_ge w (10) with hh6|hh6
        ·rcases three68 with three68|three68
         ·linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h23,h27,h31,hh0,hh1,hh2,hh4,hh5,hh6,mn71,three68]
         ·linarith only[h22,h27,hh3,hh6,three68]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·rcases three68 with three68|three68
          ·rcases lt_or_ge u (3) with hh9|hh9
           ·rcases lt_or_ge r (7) with hh10|hh10
            ·linarith only[h11,h12,h17,h2,h3,h9,hh10,hh2,hh6,hh9,node69]
            ·rcases h32 with h32|h32|h32|h32|h32
             ·rcases lt_or_ge ((r-e)/2) (4) with hh12|hh12
              ·linarith only[h12,h32,hh10,hh12]
              ·linarith only[h12,h5,hh12,hh3]
             ·linarith only[h13,h27,h32,hh10,hh6,hh7]
             ·rcases lt_or_ge (a/2) (1) with hh12|hh12
              ·linarith only[bad,h13,h15,h17,h18,h23,h27,h31,h32,h6,h9,hh1,hh10,hh12,hh4,hh5,hh7,mn71,three68]
              ·linarith only[bad,h11,h15,h17,h18,h2,h27,h31,h32,h6,h9,hh1,hh10,hh12,hh5,hh9,mn71,three68]
             ·linarith only[h32,three68]
             ·linarith only[bad,h0,h11,h13,h17,h18,h2,h32,h6,h9,hh0,hh1,hh10,hh5,hh7,hh9,mn71,three68]
           ·rcases lt_or_ge w (12) with hh10|hh10
            ·linarith only[bad,h0,h1,h12,h13,h17,h20,h23,h31,h5,hh0,hh1,hh10,hh2,hh7,hh9,mn71,three68]
            ·rcases lt_or_ge r (7) with hh11|hh11
             ·linarith only[h12,h13,h29,hh10,hh11,hh2,hh7,node69]
             ·rcases lt_or_ge ((r-e)/2) (4) with hh12|hh12
              ·rcases h32 with h32|h32|h32|h32|h32
               ·linarith only[h12,h32,hh11,hh12]
               ·linarith only[h13,h27,h32,hh10,hh11,hh7]
               ·rcases spot71 with spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71|spot71
                ·rcases lt_or_ge (a/2) (2) with hh15|hh15
                 ·linarith only[bad,h13,h15,h17,h20,h23,h27,h31,h32,h6,hh1,hh11,hh15,hh7,hh9,mn71,spot71,three68]
                 ·linarith only[bad,h15,h17,h20,h23,h27,h29,h31,h32,hh1,hh15,hh3,hh9,mn71,node69,spot71,three68]
                ·linarith only[h1,h3,h4,spot71]
                ·linarith only[h13,h17,h23,h29,h3,h4,hh11,hh7,hh9,node69,spot71]
                ·linarith only[bad,h1,h13,h15,h20,h27,h29,h31,h32,hh1,hh3,hh7,mn71,node69,spot71,three68]
                ·linarith only[hh11,spot71]
                ·linarith only[hh3,spot71]
                ·linarith only[bad,h1,h13,h15,h17,h20,h23,h27,h31,h32,h6,hh1,hh11,hh7,hh9,mn71,spot71,three68]
                ·linarith only[h13,h29,h3,h4,hh3,hh7,node69,spot71]
                ·linarith only[h22,spot71]
                ·linarith only[h13,hh7,spot71]
                ·linarith only[bad,h1,h13,h15,h17,h20,h23,h27,h31,h32,h6,hh1,hh11,hh7,hh9,mn71,spot71,three68]
                ·linarith only[h22,h27,h29,h3,h4,hh3,node69,spot71]
                ·linarith only[bad,h1,h13,h15,h17,h20,h23,h27,h29,h31,h32,hh1,hh11,hh7,hh9,node69,spot71,three68]
               ·linarith only[h32,three68]
               ·linarith only[bad,h0,h1,h12,h13,h15,h17,h20,h23,h27,h29,h32,hh1,hh11,hh12,hh7,hh9,mn71,three68]
              ·linarith only[h12,h5,hh12,hh3]
          ·rcases lt_or_ge k (5) with hh9|hh9
           ·linarith only[h12,h13,h17,h2,h23,h27,h3,h9,hh2,hh4,hh7,hh9,node69,three68]
           ·rcases h32 with h32|h32|h32|h32|h32
            ·rcases lt_or_ge ((r-e)/2) (4) with hh11|hh11
             ·rcases lt_or_ge u (3) with hh12|hh12
              ·linarith only[h11,h12,h17,h22,h27,h32,hh11,hh12,hh9,three68]
              ·rcases h24 with h24|h24
               ·linarith only[bad,h0,h1,h12,h13,h15,h17,h20,h23,h24,h27,h31,h5,hh1,hh12,hh2,hh7,mn71,three68]
               ·linarith only[h24,h32]
             ·linarith only[h12,h5,hh11,hh3]
            ·linarith only[h32,three68]
            ·linarith only[bad,h1,h12,h13,h15,h17,h18,h23,h27,h31,h32,h4,hh1,hh2,hh5,hh7,hh9,mn71,node69,three68]
            ·rcases lt_or_ge u (3) with hh11|hh11
             ·linarith only[h11,h17,h2,h32,h4,h9,hh11,hh3,hh6]
             ·linarith only[bad,h0,h1,h15,h17,h20,h23,h27,h28,h31,h32,h6,hh1,hh11,hh3,mn71,three68]
            ·rcases lt_or_ge r (7) with hh11|hh11
             ·rcases lt_or_ge u (3) with hh12|hh12
              ·linarith only[h11,h17,h22,h27,hh11,hh12,hh9,three68]
              ·rcases h24 with h24|h24
               ·linarith only[bad,h0,h1,h12,h13,h15,h17,h20,h23,h24,h27,h32,h5,hh1,hh12,hh2,hh7,mn71,three68]
               ·linarith only[h12,h24,hh11,hh2]
             ·rcases lt_or_ge u (3) with hh12|hh12
              ·rcases lt_or_ge i (1) with hh13|hh13
               ·linarith only[bad,h11,h15,h17,h18,h2,h27,h32,h6,h9,hh1,hh12,hh13,hh3,hh5,hh6,mn71,three68]
               ·linarith only[bad,h1,h11,h15,h17,h18,h27,h32,h4,h6,hh1,hh12,hh13,hh3,hh5,hh9,mn71,three68]
              ·linarith only[bad,h0,h1,h13,h15,h17,h20,h23,h27,h28,h32,h6,hh1,hh11,hh12,hh7,mn71,three68]
         ·linarith only[h10,h13,h27,h29,h3,h4,hh3,hh7,node69]
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[h12,h6,hh3,hh4]
      ·rcases lt_or_ge w (7) with hh5|hh5
       ·linarith only[bad,h0,h10,h2,h20,h22,h27,h31,h4,h6,h9,hh0,hh1,hh5,mn71]
       ·rcases lt_or_ge u (1) with hh6|hh6
        ·linarith only[bad,h0,h10,h11,h17,h2,h20,h27,h31,h4,h6,h9,hh0,hh1,hh5,hh6,mn71]
        ·rcases three68 with three68|three68
         ·rcases lt_or_ge w (9) with hh8|hh8
          ·linarith only[bad,h0,h10,h12,h2,h20,h27,h31,h9,hh0,hh1,hh3,hh4,hh8,mn71,three68]
          ·rcases lt_or_ge u (2) with hh9|hh9
           ·linarith only[bad,h10,h11,h12,h17,h2,h20,h27,h31,h6,h9,hh0,hh1,hh4,hh8,hh9,mn71,three68]
           ·rcases lt_or_ge (u/2) (1) with hh10|hh10
            ·linarith only[h19,hh10,hh9]
            ·rcases lt_or_ge k (6) with hh12|hh12
             ·rcases lt_or_ge (g/8) (2) with hh13|hh13
              ·linarith only[bad,h12,h13,h15,h17,h18,h2,h23,h27,h3,h31,h9,hh1,hh10,hh12,hh13,hh4,mn71,node69]
              ·linarith only[bad,h10,h13,h14,h17,h18,h2,h23,h27,h3,h31,h4,h6,h9,hh0,hh10,hh12,hh13,mn71]
             ·rcases lt_or_ge u (3) with hh13|hh13
              ·linarith only[bad,h0,h10,h11,h17,h18,h2,h27,h31,h6,h9,hh0,hh1,hh10,hh12,hh13,mn71,three68]
              ·rcases thin69 with thin69|thin69|thin69
               ·rcases lt_or_ge (g/16) (1) with hh15|hh15
                ·linarith only[h14,hh15,thin69]
                ·rcases lt_or_ge w (26) with hh16|hh16
                 ·linarith only[bad,h0,h10,h2,h20,h27,h28,h31,h6,h9,hh0,hh15,hh16,mn71,three68]
                 ·rcases lt_or_ge g (20) with hh17|hh17
                  ·linarith only[bad,h0,h2,h20,h28,h29,h31,h9,hh0,hh15,hh16,hh17,mn71,three68]
                  ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                   ·linarith only[h13,hh17,hh18]
                   ·rcases lt_or_ge r (16) with hh19|hh19
                    ·linarith only[h10,h13,h27,h28,h3,h4,hh18,hh19]
                    ·rcases lt_or_ge ((r-e)/2) (8) with hh20|hh20
                     ·linarith only[h12,h6,hh19,hh20]
                     ·rcases lt_or_ge u (8) with hh22|hh22
                      ·linarith only[bad,h0,h10,h11,h13,h17,h2,h20,h27,h31,h6,h9,hh0,hh15,hh18,hh22,mn71,three68]
                      ·rcases lt_or_ge (u/2) (4) with hh23|hh23
                       ·linarith only[h19,hh22,hh23]
                       ·rcases lt_or_ge w (33) with hh24|hh24
                        ·linarith only[bad,h0,h10,h12,h17,h18,h2,h23,h27,h28,h31,h9,hh0,hh15,hh20,hh23,hh24,mn71,three68]
                        ·rcases lt_or_ge (g/8) (4) with hh25|hh25
                         ·linarith only[bad,h13,h15,h17,h18,h2,h23,h27,h29,h31,h5,h9,hh15,hh23,hh24,hh25,mn71,node69,three68]
                         ·rcases lt_or_ge (g/16) (2) with hh27|hh27
                          ·linarith only[h13,h14,hh25,hh27]
                          ·rcases lt_or_ge g (44) with hh28|hh28
                           ·linarith only[bad,h0,h10,h2,h20,h27,h28,h31,h6,h9,hh0,hh27,hh28,mn71,three68]
                           ·rcases lt_or_ge (g/8) (6) with hh29|hh29
                            ·linarith only[h13,hh28,hh29]
                            ·rcases lt_or_ge (g/16) (3) with hh31|hh31
                             ·linarith only[h13,h14,hh29,hh31]
                             ·linarith only[bad,h0,h10,h14,h2,h20,h27,h28,h31,h6,h9,hh0,hh31,mn71,three68]
               ·linarith only[hh3,thin69]
               ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                ·linarith only[bad,h0,h13,h15,h17,h2,h20,h23,h27,h31,h6,h9,hh1,hh13,hh16,mn71,thin69,three68]
                ·rcases lt_or_ge (g/16) (1) with hh17|hh17
                 ·linarith only[h13,h14,hh16,hh17]
                 ·linarith only[bad,h0,h10,h13,h2,h20,h27,h31,h6,h9,hh0,hh16,hh17,mn71,thin69,three68]
         ·rcases lt_or_ge k (5) with hh8|hh8
          ·rcases lt_or_ge u (2) with hh9|hh9
           ·linarith only[bad,h11,h12,h15,h17,h2,h20,h22,h27,h31,h9,hh1,hh4,hh8,hh9,mn71,node69,three68]
           ·linarith only[h12,h17,h2,h23,h3,h4,h9,hh4,hh8,hh9,node69]
          ·rcases lt_or_ge w (8) with hh9|hh9
           ·linarith only[bad,h0,h1,h15,h17,h20,h22,h23,h27,h31,h4,h6,hh1,hh6,hh9,mn71,three68]
           ·rcases h24 with h24|h24
            ·rcases lt_or_ge w (10) with hh11|hh11
             ·linarith only[bad,h0,h1,h12,h15,h20,h24,h27,h31,hh1,hh11,hh3,hh4,hh8,mn71,three68]
             ·rcases lt_or_ge g (9) with hh12|hh12
              ·linarith only[h27,hh11,hh12,hh3,three68]
              ·rcases lt_or_ge (g/8) (2) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge (g/16) (1) with hh14|hh14
                ·linarith only[h13,h14,hh13,hh14]
                ·rcases lt_or_ge w (28) with hh15|hh15
                 ·linarith only[bad,h0,h15,h2,h20,h24,h27,h28,h29,h31,h9,hh14,hh15,mn71,three68]
                 ·rcases lt_or_ge g (21) with hh16|hh16
                  ·linarith only[h27,h29,h3,h4,hh15,hh16,node69,three68]
                  ·rcases lt_or_ge (g/8) (3) with hh17|hh17
                   ·linarith only[h13,hh16,hh17]
                   ·rcases lt_or_ge w (32) with hh18|hh18
                    ·linarith only[bad,h0,h13,h2,h20,h24,h27,h31,h6,h9,hh0,hh14,hh17,hh18,mn71,three68]
                    ·rcases lt_or_ge ((r-e)/2) (8) with hh19|hh19
                     ·linarith only[h12,h13,h27,h29,h3,h4,h6,hh17,hh19,three68]
                     ·rcases lt_or_ge r (17) with hh20|hh20
                      ·linarith only[h12,h13,h27,h29,hh17,hh19,hh20,node69,three68]
                      ·rcases lt_or_ge k (16) with hh21|hh21
                       ·linarith only[bad,h15,h2,h20,h27,h3,h31,h4,h6,h9,hh14,hh20,hh21,mn71,three68]
                       ·rcases lt_or_ge u (8) with hh22|hh22
                        ·linarith only[bad,h11,h15,h17,h2,h20,h24,h27,h31,h6,h9,hh14,hh18,hh21,hh22,mn71,three68]
                        ·rcases lt_or_ge (u/2) (4) with hh23|hh23
                         ·linarith only[h19,hh22,hh23]
                         ·rcases lt_or_ge g (25) with hh24|hh24
                          ·linarith only[bad,h0,h1,h15,h17,h18,h23,h24,h27,h31,h6,hh14,hh20,hh22,hh23,hh24,mn71,three68]
                          ·rcases lt_or_ge (g/8) (4) with hh26|hh26
                           ·linarith only[h13,hh24,hh26]
                           ·rcases lt_or_ge (g/16) (2) with hh28|hh28
                            ·linarith only[h13,h14,hh26,hh28]
                            ·rcases lt_or_ge g (45) with hh29|hh29
                             ·linarith only[bad,h0,h15,h2,h20,h24,h27,h28,h29,h31,h9,hh28,hh29,mn71,three68]
                             ·rcases lt_or_ge (g/8) (6) with hh30|hh30
                              ·linarith only[h13,hh29,hh30]
                              ·rcases lt_or_ge (g/16) (3) with hh31|hh31
                               ·linarith only[h13,h14,hh30,hh31]
                               ·linarith only[bad,h0,h14,h15,h2,h20,h24,h27,h28,h29,h31,h9,hh31,mn71,three68]
            ·rcases lt_or_ge v (1) with hh11|hh11
             ·rcases lt_or_ge w (10) with hh12|hh12
              ·linarith only[bad,h0,h1,h12,h15,h20,h24,h27,h31,hh1,hh11,hh12,hh4,hh8,mn71,three68]
              ·rcases lt_or_ge (g/8) (2) with hh13|hh13
               ·linarith only[h12,h13,h24,h27,hh12,hh13,hh4,three68]
               ·rcases lt_or_ge (g/16) (1) with hh14|hh14
                ·linarith only[h13,h14,hh13,hh14]
                ·rcases lt_or_ge w (28) with hh15|hh15
                 ·linarith only[bad,h0,h15,h2,h20,h24,h27,h29,h31,h9,hh11,hh14,hh15,mn71,three68]
                 ·rcases lt_or_ge g (21) with hh16|hh16
                  ·linarith only[h27,h29,h3,h4,hh15,hh16,node69,three68]
                  ·rcases lt_or_ge (g/8) (3) with hh17|hh17
                   ·linarith only[h13,hh16,hh17]
                   ·rcases lt_or_ge w (32) with hh18|hh18
                    ·linarith only[bad,h0,h13,h2,h20,h27,h31,h6,h9,hh0,hh11,hh14,hh17,hh18,mn71,three68]
                    ·rcases lt_or_ge u (8) with hh19|hh19
                     ·linarith only[bad,h11,h15,h17,h2,h20,h27,h31,h4,h6,h9,hh11,hh14,hh18,hh19,mn71,three68]
                     ·rcases lt_or_ge (u/2) (4) with hh20|hh20
                      ·linarith only[h19,hh19,hh20]
                      ·rcases lt_or_ge r (17) with hh21|hh21
                       ·linarith only[bad,h15,h17,h18,h2,h23,h24,h27,h28,h29,h31,h9,hh11,hh14,hh20,hh21,mn71,three68]
                       ·rcases lt_or_ge g (25) with hh22|hh22
                        ·linarith only[bad,h0,h1,h15,h17,h18,h23,h27,h31,h6,hh11,hh14,hh19,hh20,hh21,hh22,mn71,three68]
                        ·rcases lt_or_ge (g/8) (4) with hh24|hh24
                         ·linarith only[h13,hh22,hh24]
                         ·rcases lt_or_ge (g/16) (2) with hh25|hh25
                          ·linarith only[h13,h14,hh24,hh25]
                          ·rcases h32 with h32|h32|h32|h32|h32
                           ·linarith only[h24,h32]
                           ·linarith only[h32,three68]
                           ·rcases lt_or_ge k (30) with hh27|hh27
                            ·linarith only[bad,h15,h2,h20,h27,h28,h29,h31,h4,h6,h9,hh25,hh27,mn71,three68]
                            ·rcases lt_or_ge (u/2) (8) with hh28|hh28
                             ·linarith only[bad,h11,h14,h15,h17,h19,h2,h20,h27,h31,h32,h6,h9,hh11,hh27,hh28,mn71,three68]
                             ·linarith only[bad,h14,h15,h17,h18,h2,h20,h23,h27,h28,h29,h31,h32,h6,h9,hh0,hh28,mn71]
                           ·linarith only[h32,hh11]
                           ·linarith only[bad,h0,h14,h15,h2,h20,h24,h27,h29,h32,h9,hh11,hh25,mn71,three68]
             ·rcases lt_or_ge g (9) with hh12|hh12
              ·rcases lt_or_ge u (2) with hh13|hh13
               ·linarith only[h11,h17,h2,h27,h4,h9,hh11,hh12,hh13,hh9,three68]
               ·linarith only[bad,h0,h1,h12,h15,h17,h20,h23,h24,h27,h31,h4,hh1,hh12,hh13,hh4,mn71,three68]
              ·rcases lt_or_ge (g/8) (2) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge (g/16) (1) with hh16|hh16
                ·linarith only[h13,h14,hh13,hh16]
                ·rcases lt_or_ge k (15) with hh17|hh17
                 ·linarith only[bad,h0,h2,h20,h27,h28,h31,h6,h9,hh0,hh11,hh16,hh17,mn71,three68]
                 ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                  ·linarith only[bad,h0,h1,h13,h15,h20,h27,h28,h31,h4,h6,hh16,hh17,hh18,mn71,three68]
                  ·rcases lt_or_ge ((r-e)/2) (9) with hh19|hh19
                   ·linarith only[h12,h13,h27,h28,h4,h6,hh11,hh18,hh19,three68]
                   ·rcases lt_or_ge k (18) with hh20|hh20
                    ·linarith only[bad,h12,h15,h2,h20,h24,h27,h31,h4,h9,hh11,hh16,hh19,hh20,mn71,three68]
                    ·rcases lt_or_ge w (32) with hh21|hh21
                     ·linarith only[bad,h0,h1,h12,h15,h20,h24,h27,h31,h4,hh16,hh19,hh20,hh21,mn71,three68]
                     ·rcases lt_or_ge (g/8) (4) with hh22|hh22
                      ·linarith only[h12,h13,h24,h27,hh19,hh21,hh22,three68]
                      ·rcases lt_or_ge (g/16) (2) with hh23|hh23
                       ·linarith only[h13,h14,hh22,hh23]
                       ·rcases lt_or_ge w (58) with hh24|hh24
                        ·linarith only[bad,h0,h15,h2,h20,h27,h28,h31,h4,h6,h9,hh23,hh24,mn71,three68]
                        ·rcases lt_or_ge (g/8) (6) with hh25|hh25
                         ·linarith only[h13,h27,h28,h4,hh11,hh24,hh25,three68]
                         ·rcases lt_or_ge ((r-e)/2) (17) with hh26|hh26
                          ·linarith only[h12,h13,h27,h28,h4,h6,hh11,hh25,hh26,three68]
                          ·rcases lt_or_ge (g/8) (7) with hh27|hh27
                           ·linarith only[bad,h0,h12,h13,h14,h15,h2,h20,h24,h27,h31,h4,h9,hh26,hh27,mn71,three68]
                           ·linarith only[bad,h0,h13,h14,h15,h2,h20,h27,h28,h31,h4,h6,h9,hh27,mn71,three68]
end ProximityPrize.SubmissionBinaryLower.T60
