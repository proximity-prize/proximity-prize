import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fre8hi63 {i b v k r e w g a z u n D:ℤ} (ft:EFrame false 3 2 i b v k r e w g a z u n D) :
  0 ≤ 2*k+2*r-4*e-1*w-1*g+5*i-5*v+1*(4*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0 ≤ 4*(u-z/4)-k+r-w ∧ 0 ≤ -(4*(u-z/4)-k+r-w) := by omega
  have h16 : 0 ≤ D+(u-z/4)-2*((u-z/4)/2) := by omega
  have h17 : 0 ≤ (u-z/4)-2*((u-z/4)/2) ∧ 0 ≤ 1-(u-z/4)+2*((u-z/4)/2) := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h21 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by omega
  have h24 : 0 ≤ 4*D+k-r+w ∨ 0 ≤ 4*D-k+r-w := by omega
  by_contra! bad63
  have bad : 0 ≤ -1-((2)*k+(2)*r+(-4)*e+(-1)*w+(-1)*g+(5)*i+(-5)*v+(1)*(4*D)) := by clear * - bad63;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[h11,h6,h7,hh1]
  ·rcases h24 with h24|h24
   ·rcases lt_or_ge D (1) with hh3|hh3
    ·rcases h22 with h22|h22
     ·rcases lt_or_ge w (1) with hh6|hh6
      ·linarith only[bad,h0,h11,h19,h22,h24,hh1,hh3,hh6]
      ·rcases lt_or_ge D (0) with hh7|hh7
       ·linarith only[bad,h0,h19,h20,h22,h24,h6,hh6,hh7]
       ·rcases lt_or_ge i (1) with hh9|hh9
        ·rcases lt_or_ge k (1) with hh10|hh10
         ·linarith only[h2,h3,h9,hh10,hh6,hh9]
         ·rcases lt_or_ge (u-z/4) (1) with hh11|hh11
          ·linarith only[bad,h0,h15,h19,h22,h6,hh10,hh11,hh6,hh7]
          ·linarith only[bad,h0,h15,h19,h20,h22,h6,hh11,hh6,hh7]
        ·linarith only[bad,h11,h19,h2,h22,h6,h9,hh1,hh7,hh9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·linarith only[h11,h22,h6,hh6]
      ·linarith only[bad,h0,h11,h19,h2,h22,h24,h4,h6,h9,hh6]
    ·linarith only[bad,h0,h11,h19,h2,h4,h6,h9,hh1,hh3]
   ·rcases lt_or_ge ((u-z/4)/2) (0) with hh4|hh4
    ·rcases h21 with h21|h21
     ·linarith only[bad,h15,h17,h19,h2,h21,h24,h4,h6,h8,h9,hh4]
     ·rcases h23 with h23|h23|h23
      ·linarith only[bad,h0,h15,h17,h19,h2,h21,h23,h24,h6,h9,hh4]
      ·linarith only[bad,h0,h15,h17,h19,h2,h21,h23,h24,h6,h9,hh4]
      ·linarith only[bad,h0,h15,h17,h19,h2,h23,h24,h4,h6,h9,hh4]
    ·rcases lt_or_ge k (1) with hh5|hh5
     ·rcases lt_or_ge i (1) with hh6|hh6
      ·linarith only[bad,h11,h15,h16,h17,h19,h2,h3,h9,hh1,hh4,hh5,hh6]
      ·linarith only[bad,h11,h15,h16,h19,h2,h24,h4,h6,h9,hh1,hh4,hh6]
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h11,h19,h22,h24,h6,hh1,hh5]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·linarith only[h11,h22,h6,hh7]
       ·linarith only[bad,h0,h11,h15,h16,h19,h2,h24,h4,h6,h9,hh4,hh7]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ r-g := by omega
  by_contra! bad63
  have bad : 0 ≤ -1-((2)*k+(2)*r+(-4)*e+(-1)*w+(-1)*g+(5)*i+(-5)*v+(1)*(4*D)) := by clear * - bad63;omega
  rcases lt_or_ge ((r-e)/2) (4) with hh0|hh0
  ·linarith only[h12,h21,h24,h6,hh0]
  ·linarith only[bad,h0,h12,h2,h20,h24,h4,h6,h9,hh0]
 ·have hx : g%8=0 := by omega
  have kh : 0 ≤ D := by omega
  have ge8:8≤g:=by omega
  have alt : 2*g-8*D≤r+i+8∨2*g-4*D≤w+r+4 := by omega
  by_cases hr6:6≤r
  ·by_cases vv:v=1 <;> by_cases ee:e=1 <;> omega
  have hn : g≤4*n := by omega
  have gd0 : g≤4*D := by omega
  clear * - ii bi bn vn iv en eu er rn ki so gd0 kn vr ve
  by_cases hvv:v=1<;>by_cases hee:e=1<;>by_cases hii:i=1<;>by_cases rr:r≤1<;>omega
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad63
  have bad : 0 ≤ -1-((2)*k+(2)*r+(-4)*e+(-1)*w+(-1)*g+(5)*i+(-5)*v+(1)*(4*D)) := by clear * - bad63;omega
  rcases lt_or_ge (u/2) (1) with hh1|hh1
  ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh1]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases lt_or_ge (g/8) (2) with hh3|hh3
    ·rcases lt_or_ge r (6) with hh4|hh4
     ·linarith only[h10,h21,h24,h25,h3,hh2,hh4]
     ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
      ·linarith only[h12,h6,hh4,hh6]
      ·rcases lt_or_ge D (0) with hh7|hh7
       ·rcases h27 with h27|h27
        ·linarith only[bad,h0,h12,h13,h17,h18,h22,h26,h27,h6,hh1,hh3,hh6,hh7]
        ·linarith only[bad,h0,h12,h13,h17,h18,h22,h24,h25,h27,h6,hh1,hh3,hh6,hh7]
       ·linarith only[bad,h0,h10,h12,h13,h2,h24,h25,h6,h9,hh3,hh6,hh7]
    ·rcases lt_or_ge k (11) with hh6|hh6
     ·linarith only[bad,h10,h13,h2,h20,h24,h3,h6,h9,hh2,hh3,hh6]
     ·rcases h27 with h27|h27
      ·rcases lt_or_ge u (6) with hh9|hh9
       ·linarith only[bad,h0,h10,h11,h17,h20,h24,h27,h6,hh6,hh9]
       ·rcases lt_or_ge (u/2) (3) with hh10|hh10
        ·linarith only[h19,hh10,hh9]
        ·rcases lt_or_ge ((r-e)/2) (7) with hh11|hh11
         ·linarith only[bad,h0,h10,h12,h17,h18,h2,h22,h24,h25,h26,h6,h9,hh10,hh11]
         ·linarith only[bad,h0,h10,h12,h2,h20,h24,h25,h26,h6,h9,hh11]
      ·rcases lt_or_ge ((r-e)/2) (6) with hh9|hh9
       ·linarith only[h12,h13,h24,h26,h27,h6,hh2,hh3,hh9]
       ·linarith only[bad,h0,h12,h2,h20,h24,h25,h26,h27,h6,h9,hh9]
   ·rcases lt_or_ge D (0) with hh3|hh3
    ·rcases lt_or_ge (g/8) (2) with hh4|hh4
     ·linarith only[bad,h13,h17,h18,h22,h25,h26,h3,h6,hh1,hh2,hh3,hh4]
     ·rcases lt_or_ge u (6) with hh5|hh5
      ·linarith only[bad,h10,h11,h13,h17,h2,h20,h24,h3,h6,h9,hh2,hh4,hh5]
      ·linarith only[bad,h10,h17,h2,h20,h22,h24,h25,h3,h6,h9,hh2,hh5]
    ·linarith only[bad,h10,h2,h21,h24,h25,h3,h6,h9,hh2,hh3]
end ProximityPrize.SubmissionBinaryLower.T60
