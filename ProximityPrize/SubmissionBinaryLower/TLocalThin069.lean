import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frthin069 {i b v k r e w g a z u n D:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) :
  0 ≤ 384*k+198*r-51*e-252*w-92*g+737*i+9*b-694*v+92*(4*D)+52*(a-a%2)+60*(g-g%16)+1*y:=by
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
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ 4*(u-z/4)-k+r-w ∧ 0 ≤ -(4*(u-z/4)-k+r-w) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h20 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h21 : 0 ≤ r+i-w := by omega
  have h22 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h25 : 0 ≤ 4*D+k-r+w ∨ 0 ≤ 4*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((384)*k+(198)*r+(-51)*e+(-252)*w+(-92)*g+(737)*i+(9)*b+(-694)*v+(92)*(4*D)+(52)*(2*(a/2))+(60)*(16*(g/16))) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h13,h20,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases lt_or_ge (u-z/4) (1) with hh3|hh3
     ·rcases h25 with h25|h25
      ·linarith only[bad,h0,h11,h15,h2,h20,h21,h25,h7,h9,hh0,hh1,hh2,hh3]
      ·rcases h22 with h22|h22
       ·linarith only[bad,h0,h11,h2,h20,h21,h22,h25,h8,h9,hh0,hh1,hh2]
       ·linarith only[bad,h0,h11,h2,h20,h21,h22,h25,h8,h9,hh0,hh1,hh2]
     ·linarith only[bad,h0,h15,h18,h2,h20,h21,h4,h6,h9,hh0,hh1,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h22 : 0 ≤ g-8 := by omega
  have h23 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have thin69 : 0 ≤ g-16 ∨ 0 ≤ 7-r ∨ 0 ≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have h27 : 0 ≤ r-g := by omega
  have h28 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h30 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h31 : 0 ≤ 2*r+i-w := by omega
  have h32 : 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((384)*k+(198)*r+(-51)*e+(-252)*w+(-92)*g+(737)*i+(9)*b+(-694)*v+(92)*(4*D)+(52)*(2*(a/2))+(60)*(16*(g/16))+(1)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases h30 with h30|h30
    ·rcases h28 with h28|h28
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[h12,h22,h27,h6,hh4]
      ·rcases lt_or_ge k (5) with hh5|hh5
       ·linarith only[bad,h0,h12,h2,h20,h28,h3,h30,h32,h9,hh0,hh1,hh4,hh5]
       ·linarith only[bad,h0,h12,h2,h20,h28,h30,h32,h6,h9,hh0,hh1,hh4,hh5]
     ·linarith only[bad,h2,h20,h22,h28,h3,h30,h32,h6,h9,hh0,hh1,node69]
    ·rcases thin69 with thin69|thin69|thin69
     ·linarith only[bad,h0,h14,h15,h2,h20,h27,h3,h30,h31,h32,h6,h9,thin69]
     ·linarith only[h22,h27,thin69]
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[h12,h22,h27,h6,hh4]
      ·rcases lt_or_ge w (9) with hh5|hh5
       ·linarith only[bad,h0,h12,h2,h20,h22,h27,h3,h32,h9,hh0,hh1,hh4,hh5]
       ·rcases lt_or_ge k (5) with hh6|hh6
        ·linarith only[bad,h12,h2,h20,h27,h3,h32,h9,hh0,hh1,hh4,hh5,hh6,node69]
        ·rcases lt_or_ge u (2) with hh7|hh7
         ·linarith only[bad,h0,h10,h11,h17,h2,h20,h30,h32,h6,h9,hh0,hh1,hh5,hh6,hh7]
         ·rcases lt_or_ge (u/2) (1) with hh8|hh8
          ·linarith only[h19,hh7,hh8]
          ·rcases three68 with three68|three68
           ·linarith only[bad,h0,h15,h17,h18,h2,h23,h27,h30,h32,h6,h9,hh1,hh8,thin69,three68]
           ·linarith only[bad,h0,h15,h17,h18,h2,h23,h27,h30,h32,h4,h6,h9,hh1,hh8,three68]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h22 : 0 ≤ g-8 := by omega
  have h27 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h31 : 0 ≤ 4*n-a-2*g+w+r ∨ 0 ≤ 8*n-2*g+r+i := by omega
  have h32 : 0 ≤ D-2*(n/2) := by omega
  have h33 : 0 ≤ n-2*(n/2) ∧ 0 ≤ 1-n+2*(n/2) := by omega
  have h34 : 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((384)*k+(198)*r+(-51)*e+(-252)*w+(-92)*g+(737)*i+(9)*b+(-694)*v+(92)*(4*D)+(52)*(2*(a/2))+(60)*(16*(g/16))+(1)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases h31 with h31|h31
    ·linarith only[bad,h0,h10,h2,h22,h27,h3,h31,h32,h33,h34,h6,h8,h9,hh0,hh1]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·linarith only[h12,h6,h7,hh3]
     ·rcases lt_or_ge (n/2) (1) with hh5|hh5
      ·linarith only[bad,h2,h22,h27,h3,h31,h32,h33,h34,h4,h6,h9,hh0,hh1,hh5]
      ·rcases lt_or_ge g (9) with hh6|hh6
       ·linarith only[bad,h0,h12,h2,h27,h32,h34,h7,h8,h9,hh0,hh1,hh3,hh5,hh6]
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·linarith only[h13,hh6,hh7]
        ·rcases lt_or_ge (n/2) (2) with hh8|hh8
         ·linarith only[bad,h13,h14,h2,h27,h3,h31,h32,h33,h34,h4,h6,h9,hh0,hh7,hh8]
         ·rcases lt_or_ge (g/8) (3) with hh9|hh9
          ·linarith only[bad,h0,h12,h13,h14,h2,h27,h32,h34,h7,h8,h9,hh0,hh3,hh8,hh9]
          ·linarith only[bad,h0,h12,h13,h14,h2,h27,h31,h32,h33,h34,h7,h8,h9,hh0,hh3,hh9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h31 : 0 ≤ y := by omega
  have h32 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((384)*k+(198)*r+(-51)*e+(-252)*w+(-92)*g+(737)*i+(9)*b+(-694)*v+(92)*(4*D)+(52)*(2*(a/2))+(60)*(16*(g/16))+(1)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
    ·rcases lt_or_ge u (3) with hh3|hh3
     ·linarith only[h10,h11,h12,h17,h2,h22,h27,h3,h4,h6,h9,hh2,hh3]
     ·linarith only[bad,h10,h12,h17,h2,h20,h22,h23,h27,h28,h3,h31,h6,hh0,hh1,hh2,hh3]
    ·rcases lt_or_ge r (8) with hh3|hh3
     ·rcases three68 with three68|three68
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·rcases lt_or_ge (u/2) (1) with hh7|hh7
        ·linarith only[h10,h11,h17,h19,h2,h22,h27,h3,h4,h9,hh3,hh7]
        ·rcases lt_or_ge w (10) with hh8|hh8
         ·linarith only[bad,h0,h10,h12,h17,h18,h19,h2,h22,h23,h27,h31,hh0,hh1,hh2,hh7,hh8,three68]
         ·rcases lt_or_ge u (3) with hh9|hh9
          ·rcases h32 with h32|h32|h32|h32|h32
           ·linarith only[bad,h11,h13,h17,h18,h2,h3,h31,h32,h9,hh0,hh1,hh6,hh7,hh8,hh9,node69]
           ·linarith only[h11,h12,h13,h17,h2,h27,h3,h32,h9,hh2,hh6,hh8,hh9,node69]
           ·linarith only[bad,h11,h12,h13,h15,h17,h18,h2,h27,h3,h31,h32,h9,hh1,hh2,hh6,hh7,hh9,node69]
           ·linarith only[h32,three68]
           ·rcases lt_or_ge k (5) with hh11|hh11
            ·linarith only[bad,h12,h13,h15,h17,h18,h2,h23,h27,h3,h32,h9,hh0,hh1,hh11,hh2,hh6,hh7,node69]
            ·linarith only[bad,h0,h11,h12,h13,h17,h18,h2,h32,h9,hh0,hh1,hh11,hh2,hh6,hh7,hh8,hh9]
          ·rcases lt_or_ge w (12) with hh10|hh10
           ·linarith only[bad,h0,h12,h13,h17,h2,h20,h23,h31,h5,hh0,hh1,hh10,hh2,hh6,hh9,three68]
           ·rcases lt_or_ge r (7) with hh11|hh11
            ·linarith only[h12,h13,h29,hh10,hh11,hh2,hh6,node69]
            ·rcases lt_or_ge ((r-e)/2) (4) with hh12|hh12
             ·rcases h32 with h32|h32|h32|h32|h32
              ·linarith only[h12,h32,hh11,hh12]
              ·linarith only[h13,h27,h32,hh10,hh11,hh6]
              ·linarith only[bad,h13,h15,h17,h2,h20,h23,h27,h29,h31,h32,hh1,hh11,hh6,hh9,node69,three68]
              ·linarith only[h32,three68]
              ·linarith only[bad,h0,h12,h13,h15,h17,h2,h20,h23,h27,h29,h32,hh1,hh11,hh12,hh6,hh9,three68]
             ·linarith only[h12,h5,hh12,hh3]
       ·linarith only[h10,h13,h27,h29,h3,h4,hh3,hh6,node69]
      ·rcases lt_or_ge (u/2) (1) with hh6|hh6
       ·linarith only[h11,h17,h19,h2,h22,h27,h3,h4,h9,hh3,hh6,three68]
       ·rcases lt_or_ge u (4) with hh7|hh7
        ·rcases h24 with h24|h24
         ·rcases lt_or_ge (g/8) (2) with hh10|hh10
          ·rcases h32 with h32|h32|h32|h32|h32
           ·rcases lt_or_ge u (3) with hh12|hh12
            ·linarith only[bad,h0,h11,h17,h18,h2,h22,h27,h3,h31,h32,h9,hh0,hh1,hh12,hh6,three68]
            ·linarith only[bad,h0,h12,h13,h15,h17,h2,h20,h23,h24,h27,h31,h5,hh1,hh10,hh12,hh2,three68]
           ·linarith only[h32,three68]
           ·linarith only[bad,h12,h13,h15,h17,h18,h2,h23,h24,h27,h31,h32,h9,hh1,hh10,hh2,hh6,node69,three68]
           ·linarith only[h24,h32]
           ·rcases lt_or_ge u (3) with hh12|hh12
            ·linarith only[bad,h0,h11,h12,h17,h18,h2,h22,h27,h3,h32,h9,hh0,hh1,hh12,hh2,hh6,three68]
            ·linarith only[bad,h0,h12,h13,h15,h17,h2,h20,h23,h24,h27,h32,h5,hh1,hh10,hh12,hh2,three68]
          ·linarith only[h11,h13,h17,h2,h27,h3,h4,h9,hh10,hh3,hh7,three68]
         ·rcases h32 with h32|h32|h32|h32|h32
          ·linarith only[h24,h32]
          ·linarith only[h32,three68]
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·linarith only[bad,h12,h13,h15,h17,h18,h2,h23,h24,h27,h31,h32,h4,h9,hh1,hh11,hh2,hh6,three68]
           ·linarith only[h11,h13,h17,h2,h27,h3,h4,h9,hh11,hh3,hh7,three68]
          ·rcases lt_or_ge u (3) with hh11|hh11
           ·linarith only[h11,h17,h2,h22,h27,h32,h4,h9,hh11,hh3,three68]
           ·linarith only[bad,h0,h17,h2,h20,h23,h27,h28,h31,h32,h6,hh0,hh1,hh11,hh3,three68]
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·rcases lt_or_ge u (3) with hh12|hh12
            ·linarith only[bad,h0,h11,h12,h17,h18,h2,h24,h27,h3,h32,h9,hh0,hh1,hh12,hh2,hh6,three68]
            ·linarith only[bad,h0,h12,h13,h15,h17,h2,h20,h23,h24,h27,h28,h32,hh1,hh11,hh12,hh2,three68]
           ·linarith only[h11,h13,h17,h2,h27,h3,h4,h9,hh11,hh3,hh7,three68]
        ·linarith only[bad,h17,h2,h20,h23,h27,h28,h29,h31,h5,hh0,hh1,hh3,hh7,node69,three68]
     ·rcases lt_or_ge w (9) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
       ·linarith only[h12,h6,hh3,hh5]
       ·linarith only[bad,h0,h10,h12,h2,h20,h27,h3,h31,h9,hh0,hh1,hh3,hh4,hh5]
      ·rcases lt_or_ge u (2) with hh5|hh5
       ·linarith only[bad,h10,h11,h17,h2,h20,h27,h3,h31,h6,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge (u/2) (1) with hh6|hh6
        ·linarith only[h19,hh5,hh6]
        ·rcases lt_or_ge u (3) with hh7|hh7
         ·linarith only[bad,h0,h10,h11,h17,h18,h2,h27,h3,h31,h6,h9,hh0,hh1,hh3,hh6,hh7]
         ·rcases thin69 with thin69|thin69|thin69
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·linarith only[h14,hh9,thin69]
           ·rcases lt_or_ge r (11) with hh10|hh10
            ·linarith only[h10,h27,h28,h3,h4,hh10,thin69]
            ·rcases lt_or_ge w (21) with hh11|hh11
             ·linarith only[bad,h0,h10,h2,h20,h27,h3,h31,h6,h9,hh0,hh11,hh9,thin69]
             ·rcases lt_or_ge u (6) with hh12|hh12
              ·linarith only[bad,h10,h11,h17,h2,h20,h27,h3,h31,h6,h9,hh0,hh10,hh11,hh12,hh9]
              ·rcases lt_or_ge (u/2) (3) with hh13|hh13
               ·linarith only[h19,hh12,hh13]
               ·rcases lt_or_ge w (26) with hh14|hh14
                ·linarith only[bad,h0,h10,h17,h18,h2,h23,h27,h28,h29,h3,h31,h9,hh0,hh13,hh14,hh9]
                ·rcases lt_or_ge u (7) with hh15|hh15
                 ·linarith only[bad,h10,h11,h17,h18,h2,h27,h3,h31,h4,h6,h9,hh0,hh13,hh14,hh15,hh9]
                 ·rcases lt_or_ge w (28) with hh16|hh16
                  ·linarith only[bad,h0,h10,h17,h2,h20,h23,h27,h28,h29,h3,h31,hh0,hh15,hh16,hh9]
                  ·rcases lt_or_ge (g/8) (3) with hh17|hh17
                   ·linarith only[bad,h13,h15,h17,h2,h20,h23,h27,h29,h31,h4,h9,hh15,hh16,hh17,hh9,node69]
                   ·rcases lt_or_ge w (31) with hh18|hh18
                    ·linarith only[bad,h0,h10,h13,h17,h2,h20,h23,h27,h31,h6,h9,hh0,hh15,hh17,hh18,hh9]
                    ·rcases lt_or_ge u (8) with hh19|hh19
                     ·linarith only[bad,h10,h11,h17,h2,h20,h27,h3,h31,h4,h6,h9,hh0,hh18,hh19,hh9]
                     ·rcases lt_or_ge (u/2) (4) with hh20|hh20
                      ·linarith only[h19,hh19,hh20]
                      ·rcases lt_or_ge w (33) with hh21|hh21
                       ·rcases lt_or_ge ((r-e)/2) (8) with hh22|hh22
                        ·linarith only[bad,h10,h12,h17,h18,h2,h23,h27,h28,h29,h3,h31,h6,hh0,hh19,hh20,hh22,hh9]
                        ·linarith only[bad,h0,h10,h12,h17,h18,h2,h23,h27,h28,h3,h31,h9,hh0,hh20,hh21,hh22,hh9]
                       ·rcases lt_or_ge u (9) with hh22|hh22
                        ·linarith only[bad,h10,h11,h17,h18,h2,h27,h28,h3,h31,h6,h9,hh0,hh20,hh21,hh22,hh9]
                        ·rcases lt_or_ge (g/8) (4) with hh24|hh24
                         ·linarith only[bad,h0,h13,h15,h17,h2,h20,h23,h27,h28,h29,h31,h5,h9,hh22,hh24,hh9]
                         ·rcases lt_or_ge (g/16) (2) with hh25|hh25
                          ·linarith only[h13,h14,hh24,hh25]
                          ·rcases lt_or_ge g (38) with hh26|hh26
                           ·linarith only[bad,h0,h10,h2,h20,h27,h28,h29,h3,h31,h9,hh0,hh25,hh26]
                           ·rcases lt_or_ge (g/8) (5) with hh28|hh28
                            ·linarith only[h13,hh26,hh28]
                            ·rcases lt_or_ge r (27) with hh29|hh29
                             ·linarith only[h10,h13,h27,h28,h3,h4,hh28,hh29]
                             ·rcases lt_or_ge w (53) with hh30|hh30
                              ·linarith only[bad,h0,h10,h13,h2,h20,h27,h3,h31,h6,h9,hh0,hh25,hh28,hh30]
                              ·rcases lt_or_ge u (14) with hh31|hh31
                               ·linarith only[bad,h10,h11,h17,h2,h20,h27,h3,h31,h6,h9,hh0,hh25,hh29,hh30,hh31]
                               ·rcases lt_or_ge (u/2) (7) with hh32|hh32
                                ·linarith only[h19,hh31,hh32]
                                ·rcases lt_or_ge w (58) with hh33|hh33
                                 ·linarith only[bad,h0,h10,h17,h18,h2,h23,h27,h28,h29,h3,h31,h9,hh0,hh25,hh32,hh33]
                                 ·rcases lt_or_ge u (15) with hh34|hh34
                                  ·linarith only[bad,h10,h11,h17,h18,h2,h27,h3,h31,h4,h6,h9,hh0,hh25,hh32,hh33,hh34]
                                  ·rcases lt_or_ge w (60) with hh35|hh35
                                   ·linarith only[bad,h0,h10,h17,h2,h20,h23,h27,h28,h29,h3,h31,hh0,hh25,hh34,hh35]
                                   ·rcases lt_or_ge (g/8) (6) with hh36|hh36
                                    ·linarith only[bad,h13,h15,h17,h2,h20,h23,h27,h29,h31,h4,h9,hh25,hh34,hh35,hh36,node69]
                                    ·rcases lt_or_ge (g/16) (3) with hh40|hh40
                                     ·linarith only[h13,h14,hh36,hh40]
                                     ·rcases lt_or_ge g (62) with hh41|hh41
                                      ·linarith only[bad,h0,h10,h2,h20,h27,h28,h29,h3,h31,h9,hh0,hh40,hh41]
                                      ·rcases lt_or_ge w (83) with hh42|hh42
                                       ·linarith only[bad,h0,h10,h2,h20,h27,h3,h31,h6,h9,hh0,hh40,hh41,hh42]
                                       ·rcases lt_or_ge g (63) with hh43|hh43
                                        ·linarith only[bad,h2,h20,h28,h29,h3,h31,h6,h9,hh0,hh40,hh42,hh43]
                                        ·rcases lt_or_ge (g/8) (8) with hh44|hh44
                                         ·linarith only[h13,hh43,hh44]
                                         ·rcases lt_or_ge u (22) with hh45|hh45
                                          ·linarith only[bad,h0,h10,h11,h13,h14,h17,h2,h20,h27,h3,h31,h6,h9,hh0,hh44,hh45]
                                          ·linarith only[bad,h0,h10,h14,h17,h2,h20,h23,h27,h28,h29,h3,h31,h9,hh0,hh45]
          ·linarith only[hh3,thin69]
          ·rcases three68 with three68|three68
           ·rcases lt_or_ge r (11) with hh10|hh10
            ·linarith only[bad,h0,h10,h17,h2,h20,h23,h27,h31,h6,hh0,hh1,hh10,hh7,thin69,three68]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[bad,h0,h13,h15,h2,h20,h27,h3,h31,h6,h9,hh1,hh10,hh11,thin69]
             ·rcases lt_or_ge (g/16) (1) with hh12|hh12
              ·linarith only[h13,h14,hh11,hh12]
              ·linarith only[bad,h0,h10,h13,h2,h20,h27,h3,h31,h6,h9,hh0,hh11,hh12,thin69]
           ·rcases lt_or_ge g (10) with hh10|hh10
            ·linarith only[bad,h0,h15,h17,h2,h20,h23,h27,h31,h4,h6,hh1,hh10,hh3,hh7,three68]
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge u (4) with hh12|hh12
              ·linarith only[bad,h0,h11,h13,h14,h17,h2,h20,h27,h3,h31,h6,h9,hh0,hh11,hh12,three68]
              ·linarith only[bad,h0,h14,h17,h2,h20,h23,h27,h31,h4,h6,h9,hh0,hh12,thin69,three68]
end ProximityPrize.SubmissionBinaryLower.T60
