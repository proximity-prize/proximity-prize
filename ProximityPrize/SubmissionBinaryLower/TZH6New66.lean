import ProximityPrize.SubmissionBinaryLower.TMiddle69

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 44000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzh6new66 (mid:Middle69 i v k r e w g a) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
  (ft:Frame 6 0 i b v k r e w g a z u n D)
  (tw:(e+u)%4≤1) (hc:c=g-g%128) :
  0≤44*k+75*r-31*e-27*w-44*g+157*i-5*b-144*v+44*D+1*c:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mt,mz,ml⟩:=mid
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have pl:=pol g0
  have sc:=src g0
  have sm0:=mz g0
  have st3:=mt g0
  have h0 : 0≤ i := by clear * - ii;omega
  have h1 : 0≤ i-b := by clear * - bi;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h7 : 0≤ r := by clear * - rn;omega
  have h8 : 0≤ k+i := by clear * - ki;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤ r-e := by clear * - er rn en eu;omega
  have h16 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by omega
  have h28 : 0≤ g ∧ 0≤-(g) := by omega
  have h29 : 0≤ r+i-w := by omega
  have h30 : 0≤ w ∨ 0≤ w+k := by omega
  have h31 : 0≤-v ∨ 0≤ r-2 ∧ 0≤-w := by omega
  have h33 : 0≤ D+(k-r+w) ∨ 0≤ D-(k-r+w) := by omega
  have h35 : 0≤ c := by clear * - hc gd g0;omega
  have h38 : 0≤ D+2-(k-r+w)-2*e+4*((k-r+w+e)/4) := by clear * - tw ord zd lo eu en;omega
  have h39 : 0≤ D+(k-r+w)+e-4*((k-r+w+e)/4)+e := by clear * - tw ord zd lo eu en;omega
  by_contra! bad69
  have bad : 0≤-1-(44*k+75*r-31*e-27*w-44*g+157*i-5*b-144*v+44*D+1*c) := by clear * - bad69;omega
  rcases h33 with h33|h33
  ·rcases h31 with h31|h31
   ·linarith only[bad,h0,h1,h11,h16,h28,h29,h31,h33,h35,h7]
   ·linarith only[bad,h0,h1,h16,h28,h31,h33,h35,h4,h6]
  ·rcases h30 with h30|h30
   ·linarith only[bad,h0,h11,h16,h2,h28,h30,h33,h35,h8,h9]
   ·rcases h31 with h31|h31
    ·linarith only[bad,h0,h11,h16,h2,h28,h30,h31,h33,h35,h9]
    ·linarith only[bad,h0,h16,h2,h28,h31,h33,h35,h38,h39,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h25 : 0≤ g-64 := by omega
  have h27 : 0≤ r-g := by omega
  have h31 : 0≤2*r+i-w := by omega
  have h33 : 0≤ c := by clear * - hc gd ge;omega
  have h36 : 0≤ e-v := by omega
  have h39 : 0≤ D+2-(k-r+w)-2*e+4*((k-r+w+e)/4) := by clear * - tw ord zd lo eu en;omega
  have h40 : 0≤ D+(k-r+w)+e-4*((k-r+w+e)/4)+e := by clear * - tw ord zd lo eu en;omega
  by_contra! bad69
  have bad : 0≤-1-(44*k+75*r-31*e-27*w-44*g+157*i-5*b-144*v+44*D+1*c) := by clear * - bad69;omega
  linarith only[bad,h0,h2,h25,h27,h31,h33,h36,h39,h40,h6,h9]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤ r-e := by clear * - er rn en eu;omega
  have h27 : 0≤ k-r+w ∧ 0≤-(k-r+w) := by omega
  have h29 : 0≤-v ∨ 0≤ r-2 := by omega
  have h31 : 0≤ r+i-g+D := by omega
  have h33 : 0≤ c := by clear * - hc gd ge;omega
  have h38 : 0≤ k+i-3*v := by clear * - kn iv ii bi vn ve vr rn er en eu so bn;omega
  have h48 : 0≤ k+i-e := by clear * - kn iv ii bi vn ve vr rn er en eu so bn;omega
  by_contra! bad69
  have bad : 0≤-1-(44*k+75*r-31*e-27*w-44*g+157*i-5*b-144*v+44*D+1*c) := by clear * - bad69;omega
  rcases h29 with h29|h29
  ·linarith only[bad,h0,h11,h27,h29,h31,h33,h38,h48,h9]
  ·linarith only[bad,h0,h2,h27,h29,h31,h33,h38,h6,h9]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h1 : 0≤ i-b := by clear * - bi;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h3 : 0≤ v := by clear * - vn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0≤ r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0≤ g-64*(g/64) ∧ 0≤-(g-64*(g/64)) := by clear * - gd;omega
  have h16 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by omega
  have h19 : 0≤ D+1 := by omega
  have h20 : 0≤(k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤1-(k-r+w)-e+4*((k-r+w+e)/4) := by omega
  have h21 : 0≤ c-128*(g/128) ∧ 0≤-(c-128*(g/128)) := by omega
  have h25 : 0≤ g-64 := by omega
  have h26 : 0≤-v ∨ 0≤ e-1 := by omega
  have h27 : 0≤ w-2*g-a+r ∧ 0≤-(w-2*g-a+r) := by omega
  have h28 : 0≤2*r+i-4*v-w := by omega
  have h29 : 0≤4*g+4*r-2*e+5*i+2-5*w := by omega
  have h30 : 0≤-v ∨ 0≤ a-1 ∧ 0≤1-a := by omega
  have h32 : 0≤ c := by clear * - hc gd ge;omega
  have h33 : 0≤ c-g+64 := by clear * - hc gd ge;omega
  have h34 : 0≤ g-64 ∧ 0≤64-g ∨ 0≤ g-128 := by omega
  have h35 : 0≤ e-v := by omega
  have h37 : 0≤ r+w-2*g := by omega
  have h38 : 0≤3*r+i-2*g-a-4*v := by omega
  have h39 : 0≤3*r+2*i-2*g-e := by clear * - er wm eu en gd so ii bn vn wv an;omega
  have h40 : 0≤2*k+4*i+a-w-4*v-e := by clear * - er wm eu en gd so ii bn vn wv an;omega
  have h41 : 0≤2*k-w+4*i-4*v+e+a := by clear * - er wm eu en gd so ii bn vn wv an;omega
  have h43 : 0≤ D+2-(k-r+w)-2*e+4*((k-r+w+e)/4) := by clear * - tw ord zd lo eu en;omega
  have h44 : 0≤ D+(k-r+w)+e-4*((k-r+w+e)/4)+e := by clear * - tw ord zd lo eu en;omega
  by_contra! bad69
  have bad : 0≤-1-(44*k+75*r-31*e-27*w-44*g+157*i-5*b-144*v+44*D+1*c) := by clear * - bad69;omega
  rcases lt_or_ge (3*((k-r+w+e)/4)-g) (1) with hh0|hh0
  ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-1) with hh1|hh1
   ·rcases lt_or_ge (i) (1) with hh2|hh2
    ·rcases lt_or_ge (2*r-w+i-4*v) (4) with hh3|hh3
     ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-2) with hh4|hh4
      ·linarith only[h16,h2,h20,h27,h35,h37,h40,h9,hh2,hh3,hh4]
      ·rcases lt_or_ge ((k-r+w+e)/4) (21) with hh5|hh5
       ·linarith only[h25,hh4,hh5]
       ·rcases h34 with h34|h34
        ·linarith only[h34,hh1,hh5]
        ·rcases lt_or_ge (g/128) (1) with hh7|hh7
         ·linarith only[h21,h33,h34,hh7]
         ·linarith only[bad,h1,h16,h19,h21,h27,h3,h33,h37,h40,h41,h43,hh1,hh7]
     ·linarith only[bad,h0,h1,h16,h19,h27,h3,h32,h33,h37,h40,h43,hh1,hh3]
    ·linarith only[bad,h16,h19,h2,h20,h3,h32,h33,h37,h5,h9,hh1,hh2]
   ·rcases lt_or_ge (e) (1) with hh2|hh2
    ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh4|hh4
     ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh5|hh5
      ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh6|hh6
       ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh7|hh7
        ·linarith only[bad,h16,h2,h32,h33,h35,h37,h44,h9,hh2,hh4,hh6,hh7]
        ·rcases lt_or_ge (i) (1) with hh8|hh8
         ·linarith only[h16,h2,h20,h27,h35,h37,h40,h9,hh4,hh6,hh8]
         ·rcases lt_or_ge (a) (1) with hh9|hh9
          ·rcases lt_or_ge b (1) with hh10|hh10
           ·linarith only[h16,h27,h28,h3,hh1,hh10,hh2,hh5,hh7,hh8,hh9]
           ·linarith only[h16,h20,h35,h37,h4,h5,h9,hh10,hh4,hh6]
          ·linarith only[bad,h16,h2,h20,h27,h32,h33,h35,h43,h5,h9,hh4,hh6,hh9]
       ·rcases lt_or_ge (i) (1) with hh7|hh7
        ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh8|hh8
         ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh9|hh9
          ·linarith only[h25,hh6,hh9]
          ·rcases h34 with h34|h34
           ·linarith only[h34,hh0,hh9]
           ·rcases lt_or_ge (g/128) (1) with hh11|hh11
            ·linarith only[h21,h33,h34,hh11]
            ·linarith only[bad,h0,h16,h2,h21,h33,h38,h39,h40,h44,h9,hh0,hh11,hh2,hh8]
         ·linarith only[h1,h16,h29,h35,hh2,hh4,hh5,hh6,hh7,hh8]
        ·linarith only[bad,h16,h19,h28,h29,h3,h32,h33,h44,h9,hh2,hh6,hh7]
      ·rcases lt_or_ge (i) (1) with hh6|hh6
       ·rcases lt_or_ge r (43) with hh7|hh7
        ·linarith only[h25,h39,h5,hh6,hh7]
        ·rcases h34 with h34|h34
         ·linarith only[h16,h2,h20,h34,h35,hh0,hh2,hh4,hh5,hh7]
         ·rcases lt_or_ge (g/128) (1) with hh10|hh10
          ·linarith only[h21,h33,h34,hh10]
          ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh11|hh11
           ·linarith only[h16,h2,h20,h35,h37,hh11,hh2,hh4,hh5,hh6]
           ·rcases lt_or_ge (a) (1) with hh12|hh12
            ·linarith only[bad,h0,h1,h16,h21,h27,h28,h33,h39,h44,hh10,hh11,hh12,hh2]
            ·linarith only[bad,h16,h2,h20,h21,h27,h33,h35,h43,hh0,hh10,hh12,hh4,hh5,hh6]
       ·linarith only[bad,h19,h2,h28,h3,h32,h33,h37,hh2,hh5,hh6]
     ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh6|hh6
      ·rcases lt_or_ge (2*r-w+i-4*v) (2) with hh7|hh7
       ·rcases lt_or_ge (i) (1) with hh8|hh8
        ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh10|hh10
         ·linarith only[h16,h27,h35,h37,h40,h41,hh10,hh6,hh7,hh8]
         ·linarith only[bad,h0,h16,h2,h3,h32,h33,h44,h9,hh10,hh2,hh4,hh6]
        ·linarith only[bad,h2,h3,h32,h33,h37,h44,h9,hh2,hh4,hh6,hh8]
       ·linarith only[bad,h0,h16,h2,h3,h32,h33,h44,h9,hh1,hh2,hh6,hh7]
      ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (2) with hh7|hh7
       ·rcases lt_or_ge (2*r-w+i-4*v) (2) with hh8|hh8
        ·rcases lt_or_ge (i) (1) with hh9|hh9
         ·rcases lt_or_ge (a) (2) with hh10|hh10
          ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh11|hh11
           ·rcases lt_or_ge ((r-e)/2) (22) with hh12|hh12
            ·linarith only[h12,h25,h3,h37,hh12,hh2,hh4,hh9]
            ·rcases h34 with h34|h34
             ·linarith only[h0,h12,h27,h34,h35,hh10,hh12,hh2,hh8]
             ·rcases lt_or_ge (a) (1) with hh14|hh14
              ·rcases lt_or_ge (g/128) (1) with hh15|hh15
               ·linarith only[h21,h33,h34,hh15]
               ·linarith only[bad,h0,h1,h16,h21,h27,h3,h33,h43,hh1,hh14,hh15,hh2,hh4,hh6]
              ·linarith only[h16,h2,h20,h27,h35,h9,hh11,hh14,hh2,hh8,hh9]
           ·linarith only[h0,h1,h16,h27,h3,hh10,hh11,hh2,hh4,hh6,hh7]
          ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh11|hh11
           ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh12|hh12
            ·linarith only[h16,h2,h20,h27,h35,h9,hh10,hh12,hh2,hh8,hh9]
            ·linarith only[bad,h1,h16,h29,h32,h33,h35,h44,hh11,hh12,hh2,hh4,hh6]
           ·linarith only[bad,h0,h16,h19,h2,h27,h3,h32,h33,h43,hh0,hh10,hh11,hh4]
         ·linarith only[bad,h16,h19,h2,h3,h32,h33,h44,h9,hh1,hh2,hh4,hh9]
        ·linarith only[bad,h0,h16,h19,h2,h3,h32,h33,h44,h9,hh1,hh2,hh8]
       ·rcases lt_or_ge (2*r-w+i-4*v) (2) with hh8|hh8
        ·rcases lt_or_ge (i) (1) with hh9|hh9
         ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh10|hh10
          ·linarith only[h16,h2,h20,h35,h37,hh10,hh2,hh7,hh8,hh9]
          ·linarith only[bad,h0,h16,h19,h2,h3,h32,h33,hh10,hh2,hh4,hh6,hh7]
         ·linarith only[bad,h19,h2,h3,h32,h33,h37,hh2,hh4,hh7,hh9]
        ·linarith only[bad,h0,h16,h19,h2,h3,h32,h33,h44,hh1,hh2,hh7,hh8]
    ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh3|hh3
     ·rcases lt_or_ge (i) (1) with hh4|hh4
      ·rcases lt_or_ge (2*r-w+i-4*v) (4) with hh5|hh5
       ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh6|hh6
        ·rcases h30 with h30|h30
         ·linarith only[h16,h27,h30,h37,h40,hh2,hh3,hh4,hh5,hh6]
         ·linarith only[bad,h1,h16,h19,h27,h30,h32,h33,h40,h43,h9,hh2,hh3,hh5]
        ·linarith only[bad,h1,h16,h27,h3,h32,h33,h37,h40,h43,hh2,hh3,hh6]
       ·linarith only[bad,h0,h1,h19,h27,h3,h32,h33,h40,h6,h9,hh5]
      ·linarith only[bad,h16,h19,h27,h3,h32,h33,h37,h40,h43,h9,hh2,hh3,hh4]
     ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh4|hh4
      ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh5|hh5
       ·linarith only[h16,h27,h35,h37,h4,h40,hh0,hh2,hh4,hh5]
       ·rcases lt_or_ge (i) (1) with hh6|hh6
        ·rcases h30 with h30|h30
         ·linarith only[h16,h20,h27,h30,h39,h40,hh0,hh2,hh4,hh6]
         ·rcases lt_or_ge (v) (1) with hh8|hh8
          ·linarith only[h27,h29,h30,hh2,hh4,hh6,hh8]
          ·linarith only[bad,h0,h1,h16,h27,h28,h30,h32,h33,h43,h6,hh3,hh5,hh8]
        ·linarith only[bad,h16,h2,h28,h3,h32,h33,h43,h6,h9,hh3,hh5,hh6]
      ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh5|hh5
       ·linarith only[h25,hh3,hh5]
       ·rcases h34 with h34|h34
        ·linarith only[h34,hh0,hh5]
        ·rcases lt_or_ge (i) (1) with hh7|hh7
         ·rcases lt_or_ge (2*r-w+i-4*v) (2) with hh8|hh8
          ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh9|hh9
           ·rcases h30 with h30|h30
            ·linarith only[h16,h27,h30,h37,h40,hh0,hh2,hh7,hh8,hh9]
            ·rcases lt_or_ge (v) (1) with hh11|hh11
             ·linarith only[h16,h27,h30,h40,hh0,hh11,hh2,hh7,hh8,hh9]
             ·linarith only[bad,h0,h1,h16,h19,h20,h27,h30,h33,h34,h6,hh11,hh3,hh4]
           ·linarith only[bad,h0,h16,h2,h3,h33,h34,h43,h6,h9,hh3,hh4,hh9]
          ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (2) with hh9|hh9
           ·rcases lt_or_ge (a) (1) with hh10|hh10
            ·linarith only[h0,h1,h16,h20,h27,h3,h6,hh10,hh3,hh8,hh9]
            ·rcases lt_or_ge (g/128) (1) with hh11|hh11
             ·linarith only[h21,h33,h34,hh11]
             ·linarith only[bad,h0,h1,h16,h19,h21,h27,h3,h33,h40,h43,hh0,hh10,hh11,hh8]
           ·linarith only[bad,h0,h16,h19,h2,h3,h33,h34,h37,h43,hh0,hh2,hh9]
         ·linarith only[bad,h16,h19,h2,h20,h3,h33,h34,h6,h9,hh3,hh4,hh7]
  ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh1|hh1
   ·linarith only[h25,hh0,hh1]
   ·rcases h34 with h34|h34
    ·rcases h26 with h26|h26
     ·rcases lt_or_ge (e) (1) with hh4|hh4
      ·linarith only[bad,h0,h1,h16,h28,h29,h33,h34,h39,h44,hh1,hh4]
      ·rcases lt_or_ge (i) (1) with hh6|hh6
       ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh7|hh7
        ·linarith only[h26,h29,h39,hh4,hh6,hh7]
        ·linarith only[bad,h0,h1,h16,h19,h20,h29,h3,h33,h34,h6,hh1,hh7]
       ·linarith only[bad,h1,h16,h28,h29,h3,h33,h34,h44,h6,hh1,hh6]
     ·rcases h30 with h30|h30
      ·rcases lt_or_ge (i) (1) with hh6|hh6
       ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh7|hh7
        ·linarith only[h26,h29,h30,h39,hh6,hh7]
        ·linarith only[bad,h0,h1,h16,h19,h20,h29,h3,h33,h34,h6,hh1,hh7]
       ·linarith only[bad,h1,h16,h28,h29,h3,h33,h34,h44,h6,hh1,hh6]
      ·rcases lt_or_ge (v) (1) with hh5|hh5
       ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (4) with hh6|hh6
        ·rcases lt_or_ge (i) (1) with hh7|hh7
         ·linarith only[h1,h16,h20,h27,h29,h30,h34,h6,hh1,hh5,hh6,hh7]
         ·linarith only[bad,h1,h16,h19,h20,h28,h29,h30,h33,h34,h38,h6,hh1,hh7]
        ·linarith only[bad,h0,h19,h2,h27,h29,h30,h32,h33,h6,hh5,hh6]
       ·linarith only[bad,h0,h1,h16,h27,h28,h30,h33,h34,h44,h6,hh1,hh5]
    ·rcases lt_or_ge (i) (1) with hh3|hh3
     ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (3) with hh4|hh4
      ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh5|hh5
       ·rcases lt_or_ge (e) (1) with hh6|hh6
        ·linarith only[bad,h0,h1,h16,h28,h29,h3,h33,h34,h44,hh0,hh6]
        ·rcases lt_or_ge (v) (1) with hh7|hh7
         ·linarith only[h29,h39,hh3,hh5,hh6,hh7]
         ·linarith only[bad,h0,h16,h19,h2,h20,h28,h33,h34,h6,h9,hh0,hh7]
       ·rcases lt_or_ge (a) (1) with hh6|hh6
        ·linarith only[h1,h16,h20,h27,h39,h6,hh0,hh3,hh4,hh5,hh6]
        ·rcases lt_or_ge (2*r-w+i-4*v) (2) with hh7|hh7
         ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (2) with hh8|hh8
          ·rcases lt_or_ge (g/128) (1) with hh10|hh10
           ·linarith only[h21,h33,h34,hh10]
           ·rcases h30 with h30|h30
            ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh12|hh12
             ·linarith only[h1,h16,h20,h29,h30,h6,hh0,hh12,hh3,hh7]
             ·rcases lt_or_ge (g/64) (3) with hh13|hh13
              ·linarith only[bad,h0,h13,h19,h2,h21,h27,h29,h6,hh10,hh12,hh13,hh5,hh6]
              ·rcases lt_or_ge ((k-r+w+e)/4) (65) with hh15|hh15
               ·linarith only[h13,hh0,hh13,hh15]
               ·rcases lt_or_ge (g/64) (4) with hh16|hh16
                ·linarith only[h13,hh15,hh16,hh8]
                ·linarith only[bad,h0,h13,h16,h19,h2,h27,h3,h33,h43,hh12,hh16,hh5,hh6,hh8]
            ·rcases lt_or_ge g (187) with hh12|hh12
             ·linarith only[bad,h0,h1,h16,h19,h20,h21,h27,h3,h30,h6,hh0,hh10,hh12,hh5]
             ·rcases lt_or_ge (g/64) (3) with hh14|hh14
              ·linarith only[h13,hh12,hh14]
              ·rcases lt_or_ge ((k-r+w+e)/4) (65) with hh15|hh15
               ·linarith only[h13,hh0,hh14,hh15]
               ·rcases lt_or_ge (g/64) (4) with hh16|hh16
                ·linarith only[h13,hh15,hh16,hh8]
                ·linarith only[bad,h0,h1,h13,h16,h27,h3,h30,h33,h44,h6,hh0,hh16,hh5]
          ·linarith only[bad,h0,h1,h16,h19,h20,h29,h33,h34,h6,hh4,hh5,hh8]
         ·linarith only[bad,h0,h16,h19,h2,h20,h3,h33,h34,h6,h9,hh0,hh7]
      ·rcases lt_or_ge (2*r-w+i-4*v) (2) with hh5|hh5
       ·rcases lt_or_ge (e) (1) with hh6|hh6
        ·linarith only[bad,h0,h1,h16,h28,h29,h3,h33,h34,h44,hh0,hh6]
        ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (2) with hh7|hh7
         ·linarith only[bad,h0,h16,h19,h2,h33,h34,h37,h43,hh4,hh5,hh6,hh7]
         ·rcases h30 with h30|h30
          ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (4) with hh9|hh9
           ·linarith only[bad,h1,h16,h19,h20,h29,h30,h33,h34,h6,hh3,hh7,hh9]
           ·linarith only[bad,h0,h19,h2,h29,h30,h33,h34,h39,h6,hh9]
          ·linarith only[bad,h0,h19,h2,h27,h29,h30,h33,h34,h38,h6,hh4]
       ·linarith only[bad,h0,h16,h19,h2,h20,h3,h33,h34,h6,hh0,hh4,hh5]
     ·linarith only[bad,h16,h19,h28,h29,h3,h33,h34,h44,h6,h9,hh0,hh3]
end ProximityPrize.SubmissionBinaryLower.T60
