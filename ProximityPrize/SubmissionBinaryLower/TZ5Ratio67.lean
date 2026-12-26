import ProximityPrize.SubmissionBinaryLower.TZH4New66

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
