import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frthin169 {i b v k r e w g a z u n D:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) :
  0 ≤ 10*k+3*r-1*e-8*w+18*i+1*b+3*v+9*(a-a%2)+3*(g-g%16)+10*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have kcut72 : 0 ≤ 2*k-w-4*v+3*i-b+r+i-w+b-e := by clear * - so wi er bi bn iv eu ii en vn;omega
  have h21 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h28 : 0 ≤ y := yn
  by_contra! bad64
  have bad : 0 ≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h13,h21,hh1]
   ·linarith only[bad,h2,h28,h3,h5,h9,hh0,hh1,kcut72]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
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
  have ktwo72 : 0 ≤ w-r-i-1 ∨ 0 ≤ 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
  have h23 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h28 : 0 ≤ r-g := by omega
  have h31 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h33 : 0 ≤ y := yn
  have h34 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h23,hh1]
   ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
    ·linarith only[h12,h23,h28,h6,hh2]
    ·rcases h31 with h31|h31
     ·rcases ktwo72 with ktwo72|ktwo72
      ·linarith only[h31,ktwo72]
      ·linarith only[bad,h2,h3,h33,h5,h9,hh0,hh1,ktwo72]
     ·rcases ktwo72 with ktwo72|ktwo72
      ·rcases lt_or_ge u (2) with hh5|hh5
       ·linarith only[h11,h17,h2,h23,h28,h3,h9,hh5,ktwo72]
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·linarith only[bad,h0,h12,h13,h15,h17,h2,h24,h28,h3,h31,h33,h9,hh1,hh2,hh5,hh7]
        ·rcases h34 with h34|h34|h34|h34|h34
         ·linarith only[bad,h0,h13,h14,h15,h2,h28,h3,h31,h33,h34,h9,hh0,hh7]
         ·linarith only[h0,h28,h31,h34,ktwo72]
         ·linarith only[bad,h13,h14,h15,h2,h28,h3,h31,h33,h34,h6,h9,hh7,ktwo72]
         ·linarith only[bad,h0,h13,h14,h15,h2,h28,h31,h33,h34,h6,h9,hh0,hh7]
         ·linarith only[bad,h0,h13,h14,h15,h2,h28,h3,h31,h34,h6,h9,hh0,hh7]
      ·linarith only[bad,h2,h3,h33,h5,h9,hh0,hh1,ktwo72]
 ·have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have ktwo72 : 0 ≤ w-r-i-1 ∨ 0 ≤ 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
  have h23 : 0 ≤ g-8 := by omega
  have h28 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h35 : 0 ≤ y := yn
  by_contra! bad64
  have bad : 0 ≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
  rcases ktwo72 with ktwo72|ktwo72
  ·linarith only[h28,h8,ktwo72]
  ·rcases lt_or_ge (a/2) (0) with hh1|hh1
   ·linarith only[h10,h15,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·linarith only[h14,h23,hh2]
    ·linarith only[bad,h2,h3,h35,h5,h9,hh1,hh2,ktwo72]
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
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have ktwo72 : 0 ≤ w-r-i-1 ∨ 0 ≤ 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
  have h23 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have node69 : 0 ≤ e-i := by clear * - ii69 ge;omega
  have h28 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h29 : 0 ≤ 2*r+i-4*v-w := by omega
  have h30 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h32 : 0 ≤ y := yn
  have h33 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h23,hh1]
   ·rcases ktwo72 with ktwo72|ktwo72
    ·rcases lt_or_ge w (9) with hh3|hh3
     ·linarith only[h0,h10,h23,h28,hh3,ktwo72]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·linarith only[h11,h17,h19,h2,h3,h4,h9,hh3,hh4,ktwo72]
      ·rcases lt_or_ge w (10) with hh5|hh5
       ·linarith only[bad,h0,h10,h17,h19,h2,h23,h24,h28,h3,h32,h6,hh0,hh1,hh4,hh5]
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·rcases lt_or_ge u (3) with hh7|hh7
         ·linarith only[h10,h11,h12,h17,h2,h23,h28,h3,h4,h6,h9,hh6,hh7]
         ·linarith only[bad,h12,h17,h2,h24,h29,h3,h32,h6,hh0,hh1,hh6,hh7]
        ·rcases lt_or_ge k (5) with hh7|hh7
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·linarith only[h12,h13,h15,h17,h19,h2,h24,h28,h3,h9,hh4,hh6,hh7,hh8,hh9,node69]
           ·linarith only[bad,h12,h2,h3,h32,h4,h9,hh1,hh6,hh7,hh9,node69]
          ·linarith only[h10,h13,h2,h28,h3,h4,h9,hh7,hh8,ktwo72]
         ·rcases lt_or_ge u (3) with hh8|hh8
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·rcases h33 with h33|h33|h33|h33|h33
            ·rcases lt_or_ge ((r-e)/2) (4) with hh11|hh11
             ·linarith only[h11,h12,h17,h33,hh11,hh5,hh7,hh8]
             ·linarith only[bad,h0,h12,h13,h15,h17,h19,h2,h24,h28,h3,h32,h5,h9,hh1,hh11,hh4,hh9]
            ·linarith only[h11,h13,h17,h28,h33,hh5,hh7,hh8,hh9]
            ·linarith only[bad,h11,h13,h15,h17,h2,h28,h3,h32,h33,h6,hh0,hh1,hh7,hh8,hh9]
            ·linarith only[bad,h11,h17,h2,h32,h33,h4,h6,h9,hh0,hh1,hh5,hh8]
            ·linarith only[bad,h11,h12,h17,h2,h3,h33,h9,hh0,hh1,hh6,hh8]
           ·linarith only[h10,h11,h13,h17,h2,h28,h3,h4,h9,hh8,hh9,ktwo72]
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·rcases lt_or_ge k (7) with hh11|hh11
             ·linarith only[bad,h12,h13,h15,h17,h2,h24,h28,h3,h30,h32,hh1,hh10,hh11,hh6,hh8,node69]
             ·linarith only[bad,h0,h11,h12,h13,h15,h17,h19,h2,h28,h3,h32,hh0,hh1,hh10,hh11,hh6,hh9]
            ·rcases lt_or_ge (g/16) (1) with hh11|hh11
             ·linarith only[h13,h14,hh10,hh11]
             ·linarith only[bad,h10,h11,h13,h17,h19,h2,h28,h3,h32,h4,h6,h9,hh0,hh10,hh11,hh9]
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·linarith only[bad,h0,h13,h15,h17,h19,h2,h24,h28,h3,h30,h32,h5,hh0,hh1,hh10,hh9]
            ·rcases lt_or_ge (g/16) (1) with hh11|hh11
             ·linarith only[h13,h14,hh10,hh11]
             ·rcases lt_or_ge g (25) with hh12|hh12
              ·rcases lt_or_ge ((r-e)/2) (8) with hh13|hh13
               ·linarith only[bad,h12,h2,h29,h3,h32,h6,h9,hh0,hh11,hh13]
               ·rcases lt_or_ge r (17) with hh14|hh14
                ·linarith only[bad,h12,h2,h29,h3,h32,h9,hh0,hh11,hh13,hh14]
                ·linarith only[bad,h0,h15,h2,h28,h3,h32,h6,h9,hh0,hh11,hh12,hh14]
              ·rcases lt_or_ge (g/8) (4) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge (g/16) (2) with hh15|hh15
                ·linarith only[h13,h14,hh13,hh15]
                ·linarith only[bad,h14,h2,h29,h3,h30,h32,h9,hh0,hh15]
    ·linarith only[bad,h2,h3,h32,h5,h9,hh0,hh1,ktwo72]
end ProximityPrize.SubmissionBinaryLower.T60
