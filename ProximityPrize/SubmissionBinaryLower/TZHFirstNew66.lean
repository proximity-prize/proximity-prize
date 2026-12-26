import ProximityPrize.SubmissionBinaryLower.TMiddle69

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 44000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzhfirstnew66 (mid:Middle69 i v k r e w g a) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
  (ft:Frame j 0 i b v k r e w g a z u n D)
  (hj:7≤ j)
  (tw:(e+u)%4≤1) (hb:128≤ h) (lower:g≤0∨h≤ g) (upper:g≤ h∨2*h≤ g)
  (hh:4*d=h) (cn:0≤ c) (cg:g-h≤ c)
  (yl:-((e+u)%2)≤ y) (pay:g=h → g+d+2≤ e+u → g+2*d≤ y+e+u) :
  0≤107*k+131*r-52*e-63*w-79*g+280*i+25*b-288*v+79*D+9*c+28*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mt,mz,ml⟩:=mid
 have gd128:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ hj) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,one_mul] at ord cs
 clear gd zd
 have gd:=gd128
 have zd:=z4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have pl:=pol g0
  have sc:=src g0
  have sm0:=mz g0
  have st3:=mt g0
  have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h7 : 0≤ r := by clear * - rn;omega
  have h8 : 0≤ k+i := by clear * - ki;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤ a := by clear * - an;omega
  have h11 : 0≤ r-e := by clear * - er rn en eu;omega
  have h16 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0≤(k-r+w)-2*((k-r+w)/2) ∧ 0≤1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0≤ D+1 := by clear * - lo;omega
  have h23 : 0≤ c := by clear * - cn;omega
  have h25 : 0≤(k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h26 : 0≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h27 : 0≤ y+1 := by clear * - yl;omega
  have h30 : 0≤ r-2 ∨ 0≤-r ∨ 0≤-w ∨ 0≤ w-2 := by
   by_contra! hbad
   exact sm0 (by omega) (by omega)
  have h31 : 0≤-v ∨ 0≤ k+2*w-1 ∧ 0≤1-k-2*w ∨ 0≤2*k-2-r+2*w := by clear * - st3 iv ii;omega
  have h32 : 0≤ k-a-2*g+2*w ∨ 0≤2*k-r+2*w := by clear * - ms;omega
  have h33 : 0≤ g ∧ 0≤-(g) := by clear * - g0;omega
  have h34 : 0≤ r+i-w := by clear * - wi;omega
  have h36 : 0≤-v ∨ 0≤ r-2 ∧ 0≤-w := by omega
  have h38 : 0≤ D+(k-r+w) ∨ 0≤ D-(k-r+w) := by clear * - zl;omega
  by_contra! bad69
  have bad : 0≤-1-(107*k+131*r-52*e-63*w-79*g+280*i+25*b-288*v+79*D+9*c+28*y) := by clear * - bad69;omega
  rcases h38 with h38|h38
  ·rcases lt_or_ge ((k-r+w)/2) (0) with hh1|hh1
   ·rcases h31 with h31|h31|h31
    ·linarith only[bad,h0,h11,h16,h18,h2,h23,h27,h31,h33,h38,h7,h8,hh1]
    ·linarith only[bad,h0,h11,h16,h18,h2,h23,h27,h31,h33,h38,h6,h9,hh1]
    ·linarith only[bad,h0,h16,h18,h2,h23,h27,h31,h33,h38,h4,h6,h9,hh1]
   ·rcases h36 with h36|h36
    ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh3|hh3
     ·linarith only[h18,h25,h5,hh1,hh3]
     ·rcases h30 with h30|h30|h30|h30
      ·linarith only[bad,h0,h19,h2,h23,h27,h30,h33,h34,h36,h6,h9]
      ·linarith only[bad,h0,h11,h16,h2,h23,h26,h30,h33,h34,h36,h38,hh3]
      ·linarith only[bad,h0,h11,h16,h2,h23,h26,h30,h33,h34,h36,h38,hh3]
      ·linarith only[bad,h16,h19,h2,h23,h27,h30,h33,h34,h36,h38,h6,h9]
    ·linarith only[bad,h0,h16,h2,h23,h27,h33,h36,h38,h4,h6,h9]
  ·rcases lt_or_ge ((k-r+w)/2) (0) with hh1|hh1
   ·rcases h32 with h32|h32
    ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh3|hh3
     ·linarith only[bad,h0,h10,h16,h2,h23,h25,h27,h32,h33,h38,h8,h9,hh3]
     ·linarith only[bad,h0,h10,h11,h16,h18,h2,h23,h26,h32,h33,h38,h6,h9,hh1,hh3]
    ·linarith only[bad,h0,h16,h18,h2,h23,h27,h32,h33,h38,h4,h6,h9,hh1]
   ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh2|hh2
    ·linarith only[h18,h25,h5,hh1,hh2]
    ·rcases h36 with h36|h36
     ·linarith only[bad,h0,h11,h16,h17,h2,h23,h26,h33,h36,h38,h7,h9,hh1,hh2]
     ·linarith only[bad,h0,h16,h17,h2,h23,h27,h33,h36,h38,h4,h6,h9,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h20 : 0≤(k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - ord tw zd;omega
  have h23 : 0≤ c := by clear * - cn;omega
  have h27 : 0≤ g-128 := by clear * - ge lower hb;omega
  have h30 : 0≤ y+1 := by clear * - yl;omega
  have h36 : 0≤ r-g := by clear * - gr;omega
  have h40 : 0≤2*r+i-w := by clear * - wc;omega
  have h42 : 0≤ e-v := by clear * - iv ii ve eu en;omega
  have h45 : 0≤ D+2-(k-r+w)-2*e+4*((k-r+w+e)/4) := by clear * - tw ord zd lo eu en;omega
  by_contra! bad69
  have bad : 0≤-1-(107*k+131*r-52*e-63*w-79*g+280*i+25*b-288*v+79*D+9*c+28*y) := by clear * - bad69;omega
  linarith only[bad,h0,h2,h20,h23,h27,h30,h36,h40,h42,h45,h6,h9]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h16 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by clear * - ii;omega
  have h23 : 0≤ c := by clear * - cn;omega
  have h28 : 0≤(k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0≤ y+1 := by clear * - yl;omega
  have h36 : 0≤ k-r+w ∧ 0≤-(k-r+w) := by clear * - kn;omega
  have h40 : 0≤ r+i-g+D := by change g-D≤r+i at lg;clear * - lg;omega
  have h44 : 0≤ k+i-3*v := by clear * - kn iv ii bi vn ve vr rn er en eu so bn;omega
  have h56 : 0≤ k+i-e := by clear * - kn iv ii bi vn ve vr rn er en eu so bn;omega
  by_contra! bad69
  have bad : 0≤-1-(107*k+131*r-52*e-63*w-79*g+280*i+25*b-288*v+79*D+9*c+28*y) := by clear * - bad69;omega
  rcases lt_or_ge ((k-r+w+e)/2) (0) with hh1|hh1
  ·linarith only[h16,h28,h36,h5,hh1]
  ·rcases lt_or_ge (v) (1) with hh2|hh2
   ·linarith only[bad,h0,h16,h2,h23,h29,h36,h40,h44,h56,h9,hh1,hh2]
   ·linarith only[bad,h0,h2,h23,h30,h36,h40,h44,h6,h9,hh2]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h1 : 0≤ i-b := by clear * - bi;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h3 : 0≤ v := by clear * - vn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤ a := by clear * - an;omega
  have h13 : 0≤ g-128*(g/128) ∧ 0≤-(g-128*(g/128)) := by clear * - gd;omega
  have h16 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0≤ D+1 := by clear * - lo;omega
  have h20 : 0≤(k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - ord tw zd;omega
  have h21 : 0≤ h-128 := by clear * - hb;omega
  have h22 : 0≤4*d-h ∧ 0≤-(4*d-h) := by omega
  have h23 : 0≤ c := by clear * - cn;omega
  have h24 : 0≤ c+h-g := by clear * - cg;omega
  have h25 : 0≤ g-h ∧ 0≤ h-g ∨ 0≤ g-2*h := by clear * - ge lower upper;omega
  have h26 : 0≤ g-h := by clear * - ge lower hb;omega
  have h27 : 0≤ g-128 := by clear * - ge lower hb;omega
  have h30 : 0≤ y+1 := by clear * - yl;omega
  have h31 : 0≤ g-2*h ∨ 0≤ g+d+1-e-(k-r+w) ∨ 0≤ y+(k-r+w)+e-g-2*d := by clear * - pay ge lower upper ord zz;omega
  have h36 : 0≤ w-2*g-a+r ∧ 0≤-(w-2*g-a+r) := by omega
  have h37 : 0≤2*r+i-4*v-w := by clear * - wv;omega
  have h38 : 0≤4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h39 : 0≤-v ∨ 0≤ a-1 ∧ 0≤1-a := by omega
  have h41 : 0≤ e-v := by clear * - iv ii ve eu en;omega
  have h43 : 0≤ r+w-2*g := by clear * - wm an;omega
  have h44 : 0≤3*r+i-2*g-a-4*v := by clear * - wm wv;omega
  have h45 : 0≤3*r+2*i-2*g-e := by clear * - er wm eu en gd so ii bn vn wv an;omega
  have h46 : 0≤2*k+4*i+a-w-4*v-e := by clear * - er wm eu en gd so ii bn vn wv an;omega
  have h47 : 0≤2*k-w+4*i-4*v+e+a := by clear * - er wm eu en gd so ii bn vn wv an;omega
  have h49 : 0≤ D+2-(k-r+w)-2*e+4*((k-r+w+e)/4) := by clear * - tw ord zd lo eu en;omega
  have h50 : 0≤ D+(k-r+w)+e-4*((k-r+w+e)/4)+e := by clear * - tw ord zd lo eu en;omega
  have h51 : 0≤4*d-128 := by clear * - hh hb;omega
  by_contra! bad69
  have bad : 0≤-1-(107*k+131*r-52*e-63*w-79*g+280*i+25*b-288*v+79*D+9*c+28*y) := by clear * - bad69;omega
  rcases h31 with h31|h31|h31
  ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh1|hh1
   ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh2|hh2
    ·rcases lt_or_ge (i) (1) with hh3|hh3
     ·linarith only[h16,h2,h20,h36,h41,h43,h46,h9,hh1,hh2,hh3]
     ·linarith only[bad,h16,h19,h2,h21,h24,h3,h30,h31,h37,h43,h49,h9,hh1,hh3]
    ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-1) with hh3|hh3
     ·linarith only[bad,h16,h19,h2,h20,h21,h24,h3,h30,h31,h36,h43,h47,h49,h9,hh3]
     ·rcases lt_or_ge (e) (1) with hh4|hh4
      ·linarith only[bad,h0,h16,h19,h2,h21,h24,h3,h30,h31,h50,h9,hh2,hh3,hh4]
      ·linarith only[bad,h16,h19,h2,h21,h24,h3,h30,h31,h36,h43,h46,h49,h9,hh1,hh4]
   ·rcases lt_or_ge (e) (1) with hh2|hh2
    ·linarith only[bad,h0,h16,h2,h21,h24,h3,h30,h31,h37,h38,h50,h9,hh1,hh2]
    ·rcases lt_or_ge (2*r-w+i-4*v) (2) with hh3|hh3
     ·rcases lt_or_ge (i) (1) with hh4|hh4
      ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (1) with hh5|hh5
       ·linarith only[bad,h16,h2,h21,h24,h3,h30,h31,h36,h46,h49,h9,hh2,hh3,hh4,hh5]
       ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh6|hh6
        ·rcases lt_or_ge (v) (1) with hh7|hh7
         ·linarith only[h1,h16,h20,h38,h6,hh3,hh4,hh5,hh6,hh7]
         ·linarith only[bad,h0,h16,h19,h2,h21,h24,h30,h31,h37,h50,h6,h9,hh5,hh7]
        ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh7|hh7
         ·rcases h39 with h39|h39
          ·linarith only[h38,h39,h45,hh2,hh4,hh7]
          ·rcases lt_or_ge (v) (1) with hh9|hh9
           ·linarith only[h36,h38,h39,hh2,hh4,hh7,hh9]
           ·linarith only[bad,h0,h19,h2,h21,h24,h30,h31,h37,h39,h44,h6,hh6,hh9]
         ·linarith only[bad,h0,h16,h2,h20,h21,h24,h3,h30,h31,h49,h6,hh5,hh6,hh7]
      ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh5|hh5
       ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh6|hh6
        ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (1) with hh7|hh7
         ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh8|hh8
          ·linarith only[h16,h36,h4,h43,h46,hh2,hh4,hh5,hh7,hh8]
          ·linarith only[bad,h16,h2,h21,h24,h30,h31,h37,h38,h45,h49,h9,hh1,hh4,hh8]
         ·linarith only[bad,h16,h2,h20,h21,h24,h30,h31,h37,h38,h50,h6,hh4,hh6,hh7]
        ·linarith only[bad,h19,h2,h21,h24,h30,h31,h37,h43,h45,h6,hh4,hh6]
       ·linarith only[bad,h16,h19,h2,h20,h21,h24,h3,h30,h31,h6,h9,hh1,hh4,hh5]
     ·linarith only[bad,h0,h19,h2,h21,h24,h3,h30,h31,h36,h46,h6,h9,hh3]
  ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (2) with hh1|hh1
   ·rcases lt_or_ge (2*r-w+i-4*v) (12) with hh2|hh2
    ·rcases lt_or_ge (i) (1) with hh3|hh3
     ·linarith only[h16,h22,h26,h27,h31,h36,h41,h43,h46,h47,hh2,hh3]
     ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-8) with hh5|hh5
      ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh2,hh5]
      ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh6|hh6
       ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-7) with hh8|hh8
        ·linarith only[h16,h2,h4,h41,h43,h5,h9,hh2,hh6,hh8]
        ·linarith only[h20,h22,h26,h27,h31,hh8]
       ·rcases lt_or_ge k (83) with hh8|hh8
        ·linarith only[h2,h27,h3,h4,h43,h9,hh2,hh8]
        ·linarith only[h16,h22,h26,h31,h4,h41,h43,hh2,hh3,hh5,hh6,hh8]
    ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-8) with hh3|hh3
     ·rcases lt_or_ge (2*r-w+i-4*v) (14) with hh4|hh4
      ·rcases lt_or_ge (i) (1) with hh5|hh5
       ·linarith only[h16,h20,h36,h41,h43,h46,h47,hh3,hh4,hh5]
       ·rcases lt_or_ge (e) (1) with hh6|hh6
        ·rcases lt_or_ge (2*r-w+i-4*v) (13) with hh7|hh7
         ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh3,hh7]
         ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-9) with hh8|hh8
          ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh4,hh8]
          ·rcases lt_or_ge (a) (1) with hh9|hh9
           ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh10|hh10
            ·linarith only[h16,h2,h4,h41,h43,h5,h9,hh10,hh3,hh4]
            ·linarith only[bad,h16,h19,h2,h22,h23,h26,h3,h30,h31,h36,hh10,hh5,hh6,hh7,hh8,hh9]
           ·linarith only[h16,h2,h20,h36,h4,h41,h5,h9,hh3,hh4,hh9]
        ·linarith only[h16,h20,h36,h4,h43,h46,hh3,hh4,hh5,hh6]
      ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-9) with hh5|hh5
       ·rcases lt_or_ge (2*r-w+i-4*v) (15) with hh6|hh6
        ·rcases lt_or_ge (g/128) (2) with hh7|hh7
         ·linarith only[bad,h13,h16,h19,h2,h20,h23,h30,h41,h43,h5,h9,hh5,hh6,hh7]
         ·linarith only[h13,h16,h2,h22,h26,h31,h4,h41,h43,h5,h9,hh6,hh7]
        ·rcases lt_or_ge (e) (1) with hh7|hh7
         ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-10) with hh8|hh8
          ·rcases lt_or_ge (2*r-w+i-4*v) (17) with hh9|hh9
           ·rcases lt_or_ge (i) (1) with hh10|hh10
            ·linarith only[h16,h20,h36,h41,h43,h46,h47,hh10,hh8,hh9]
            ·rcases lt_or_ge (2*r-w+i-4*v) (16) with hh11|hh11
             ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh11,hh8]
             ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-11) with hh12|hh12
              ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh12,hh9]
              ·rcases lt_or_ge (a) (1) with hh13|hh13
               ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh14|hh14
                ·linarith only[h16,h2,h4,h41,h43,h5,h9,hh14,hh8,hh9]
                ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh15|hh15
                 ·linarith only[bad,h16,h22,h23,h26,h3,h30,h31,h36,h50,hh10,hh11,hh12,hh13,hh14,hh15,hh7]
                 ·linarith only[bad,h16,h19,h2,h20,h22,h23,h26,h30,h31,h43,h50,hh10,hh15,hh8,hh9]
               ·linarith only[h16,h2,h20,h36,h4,h41,h5,h9,hh13,hh8,hh9]
           ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-11) with hh10|hh10
            ·rcases lt_or_ge r (120) with hh11|hh11
             ·linarith only[bad,h16,h2,h23,h3,h30,h36,h43,h47,h49,h5,h50,h9,hh10,hh11]
             ·rcases lt_or_ge (2*r-w+i-4*v) (19) with hh12|hh12
              ·rcases lt_or_ge (i) (1) with hh13|hh13
               ·rcases lt_or_ge (g/128) (2) with hh14|hh14
                ·linarith only[bad,h0,h13,h16,h2,h23,h30,h41,h49,h50,h9,hh10,hh11,hh14,hh7]
                ·linarith only[h13,h16,h2,h22,h26,h31,h36,h41,h43,h46,h9,hh12,hh13,hh14]
               ·rcases lt_or_ge (2*r-w+i-4*v) (18) with hh14|hh14
                ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh10,hh14]
                ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-12) with hh15|hh15
                 ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh12,hh15]
                 ·rcases lt_or_ge (a) (1) with hh16|hh16
                  ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh17|hh17
                   ·linarith only[bad,h16,h2,h22,h23,h26,h30,h31,h4,h41,h43,h50,h9,hh10,hh12,hh17]
                   ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h50,hh13,hh14,hh15,hh16,hh17,hh7]
                  ·linarith only[bad,h16,h19,h2,h22,h23,h26,h3,h30,h31,h36,h9,hh13,hh14,hh16]
              ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-12) with hh13|hh13
               ·rcases lt_or_ge (2*r-w+i-4*v) (20) with hh14|hh14
                ·rcases lt_or_ge (i) (1) with hh15|hh15
                 ·linarith only[h16,h20,h36,h41,h43,h46,h47,hh13,hh14,hh15]
                 ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-13) with hh16|hh16
                  ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh14,hh16]
                  ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh18|hh18
                   ·linarith only[h16,h2,h4,h41,h43,h5,h9,hh13,hh14,hh18]
                   ·rcases lt_or_ge (g/128) (2) with hh20|hh20
                    ·linarith only[bad,h13,h19,h2,h23,h30,h43,h9,hh11,hh12,hh15,hh20,hh7]
                    ·linarith only[h13,h22,h26,h31,hh16,hh18,hh20]
                ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-13) with hh15|hh15
                 ·rcases lt_or_ge (2*r-w+i-4*v) (22) with hh16|hh16
                  ·rcases lt_or_ge (i) (1) with hh17|hh17
                   ·linarith only[h16,h20,h36,h41,h43,h46,h47,hh15,hh16,hh17]
                   ·rcases lt_or_ge (2*r-w+i-4*v) (21) with hh18|hh18
                    ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh15,hh18]
                    ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-14) with hh19|hh19
                     ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh16,hh19]
                     ·rcases lt_or_ge (a) (1) with hh20|hh20
                      ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh21|hh21
                       ·linarith only[bad,h16,h2,h22,h23,h26,h30,h31,h4,h41,h43,h50,h9,hh15,hh16,hh21]
                       ·linarith only[bad,h16,h19,h2,h22,h23,h26,h3,h30,h31,h36,hh17,hh18,hh19,hh20,hh21,hh7]
                      ·linarith only[bad,h16,h19,h2,h20,h22,h23,h26,h3,h30,h31,h36,h50,h9,hh15,hh17,hh20]
                  ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-14) with hh17|hh17
                   ·rcases lt_or_ge (2*r-w+i-4*v) (23) with hh18|hh18
                    ·rcases lt_or_ge (g/128) (2) with hh19|hh19
                     ·linarith only[bad,h13,h16,h2,h23,h3,h30,h36,h46,h47,h49,h50,h9,hh16,hh17,hh19]
                     ·linarith only[h13,h16,h2,h22,h26,h31,h4,h41,h43,h5,h9,hh18,hh19]
                    ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-15) with hh19|hh19
                     ·rcases lt_or_ge (2*r-w+i-4*v) (25) with hh20|hh20
                      ·rcases lt_or_ge (i) (1) with hh21|hh21
                       ·linarith only[h16,h20,h36,h41,h43,h46,h47,hh19,hh20,hh21]
                       ·rcases lt_or_ge (2*r-w+i-4*v) (24) with hh22|hh22
                        ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh19,hh22]
                        ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-16) with hh23|hh23
                         ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh20,hh23]
                         ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh24|hh24
                          ·linarith only[bad,h16,h2,h22,h23,h26,h30,h31,h4,h41,h43,h50,h9,hh19,hh20,hh24]
                          ·rcases lt_or_ge (a) (1) with hh25|hh25
                           ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h50,hh21,hh22,hh23,hh24,hh25,hh7]
                           ·linarith only[bad,h16,h2,h20,h22,h23,h26,h30,h31,h36,h49,h50,h9,hh19,hh20,hh21,hh25]
                      ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-16) with hh21|hh21
                       ·rcases lt_or_ge g (257) with hh22|hh22
                        ·linarith only[bad,h16,h2,h20,h23,h3,h30,h36,h43,h47,h49,h50,h9,hh21,hh22]
                        ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh24|hh24
                         ·rcases lt_or_ge (2*r-w+i-4*v) (27) with hh25|hh25
                          ·rcases lt_or_ge (i) (1) with hh26|hh26
                           ·rcases lt_or_ge (g/128) (3) with hh27|hh27
                            ·linarith only[h13,hh22,hh27]
                            ·linarith only[h13,h16,h2,h22,h26,h31,h36,h41,h43,h46,h9,hh25,hh26,hh27]
                           ·rcases lt_or_ge (2*r-w+i-4*v) (26) with hh27|hh27
                            ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh21,hh27]
                            ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-17) with hh28|hh28
                             ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh25,hh28]
                             ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h43,h50,h9,hh26,hh27,hh28,hh7]
                          ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-17) with hh26|hh26
                           ·rcases lt_or_ge (2*r-w+i-4*v) (28) with hh27|hh27
                            ·rcases lt_or_ge (i) (1) with hh28|hh28
                             ·linarith only[h16,h20,h36,h41,h43,h46,h47,hh26,hh27,hh28]
                             ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-18) with hh29|hh29
                              ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh27,hh29]
                              ·rcases lt_or_ge (a) (1) with hh30|hh30
                               ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh31|hh31
                                ·linarith only[bad,h16,h2,h22,h23,h26,h30,h31,h4,h41,h43,h50,h9,hh26,hh27,hh31]
                                ·linarith only[bad,h16,h22,h23,h26,h3,h30,h31,h36,h49,hh24,hh25,hh28,hh29,hh30,hh31,hh7]
                               ·linarith only[bad,h16,h19,h2,h20,h22,h23,h26,h30,h31,h36,h50,h9,hh26,hh27,hh28,hh30]
                            ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-18) with hh28|hh28
                             ·rcases lt_or_ge (2*r-w+i-4*v) (30) with hh29|hh29
                              ·rcases lt_or_ge (i) (1) with hh30|hh30
                               ·linarith only[h16,h20,h36,h41,h43,h46,h47,hh28,hh29,hh30]
                               ·rcases lt_or_ge (2*r-w+i-4*v) (29) with hh31|hh31
                                ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh28,hh31]
                                ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-19) with hh32|hh32
                                 ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh29,hh32]
                                 ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h43,h50,h9,hh30,hh31,hh32,hh7]
                              ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-19) with hh30|hh30
                               ·rcases lt_or_ge (2*r-w+i-4*v) (31) with hh31|hh31
                                ·rcases lt_or_ge (g/128) (3) with hh32|hh32
                                 ·linarith only[bad,h13,h16,h2,h23,h3,h30,h36,h43,h47,h49,h50,h9,hh29,hh30,hh32]
                                 ·linarith only[h13,h16,h2,h22,h26,h31,h4,h41,h43,h5,h9,hh31,hh32]
                                ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-20) with hh32|hh32
                                 ·rcases lt_or_ge (2*r-w+i-4*v) (33) with hh33|hh33
                                  ·rcases lt_or_ge (i) (1) with hh34|hh34
                                   ·linarith only[h16,h20,h36,h41,h43,h46,h47,hh32,hh33,hh34]
                                   ·rcases lt_or_ge (2*r-w+i-4*v) (32) with hh35|hh35
                                    ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh32,hh35]
                                    ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-21) with hh36|hh36
                                     ·linarith only[h16,h2,h20,h4,h41,h43,h5,h9,hh33,hh36]
                                     ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h43,h50,h9,hh34,hh35,hh36,hh7]
                                  ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-21) with hh34|hh34
                                   ·rcases lt_or_ge (g/128) (3) with hh35|hh35
                                    ·linarith only[bad,h13,h16,h19,h2,h23,h3,h30,h36,h46,h47,h49,h9,hh33,hh34,hh35]
                                    ·rcases lt_or_ge (2*r-w+i-4*v) (38) with hh36|hh36
                                     ·rcases lt_or_ge (i) (1) with hh37|hh37
                                      ·linarith only[h13,h16,h2,h22,h26,h31,h36,h41,h43,h46,h9,hh35,hh36,hh37]
                                      ·linarith only[bad,h13,h16,h2,h22,h23,h26,h3,h30,h31,h43,h49,h5,h50,h9,hh35,hh37]
                                     ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-24) with hh37|hh37
                                      ·rcases lt_or_ge (2*r-w+i-4*v) (39) with hh38|hh38
                                       ·linarith only[bad,h16,h2,h20,h22,h23,h26,h30,h31,h41,h43,h49,h50,h9,hh37,hh38]
                                       ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-25) with hh39|hh39
                                        ·rcases lt_or_ge (2*r-w+i-4*v) (41) with hh40|hh40
                                         ·linarith only[bad,h16,h19,h2,h20,h22,h23,h26,h30,h31,h41,h43,h50,h9,hh39,hh40]
                                         ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-26) with hh41|hh41
                                          ·rcases lt_or_ge (g/128) (4) with hh42|hh42
                                           ·linarith only[bad,h13,h16,h19,h2,h23,h3,h30,h36,h43,h47,h49,h9,hh40,hh41,hh42]
                                           ·linarith only[bad,h13,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h47,h49,h50,h9,hh42]
                                          ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h36,h46,h50,h9,hh40,hh41,hh7]
                                        ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh40|hh40
                                         ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h50,h9,hh37,hh40,hh7]
                                         ·rcases lt_or_ge (a) (1) with hh41|hh41
                                          ·linarith only[h0,h1,h16,h3,h36,hh24,hh38,hh39,hh40,hh41,hh7]
                                          ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h36,h49,h50,h9,hh37,hh41]
                                      ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h36,h46,h50,h9,hh36,hh37,hh7]
                                   ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh35|hh35
                                    ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h50,h9,hh32,hh35,hh7]
                                    ·linarith only[bad,h0,h16,h19,h2,h22,h23,h26,h3,h30,h31,h9,hh33,hh34,hh35,hh7]
                                 ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh33|hh33
                                  ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h50,h9,hh30,hh33,hh7]
                                  ·rcases lt_or_ge (a) (1) with hh34|hh34
                                   ·linarith only[h0,h1,h16,h3,h36,hh24,hh31,hh32,hh33,hh34,hh7]
                                   ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h36,h49,h5,h50,h9,hh30,hh34]
                               ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh31|hh31
                                ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h50,h9,hh28,hh31,hh7]
                                ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h49,h9,hh29,hh30,hh31,hh7]
                             ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh29|hh29
                              ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h50,h9,hh26,hh29,hh7]
                              ·rcases lt_or_ge (a) (1) with hh30|hh30
                               ·linarith only[h0,h1,h16,h3,h36,hh24,hh27,hh28,hh29,hh30,hh7]
                               ·linarith only[bad,h0,h16,h19,h2,h20,h22,h23,h26,h3,h30,h31,h36,h50,h9,hh26,hh30]
                           ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h36,h46,h50,h9,hh25,hh26,hh7]
                         ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h43,h49,h50,hh21,hh24]
                       ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh22|hh22
                        ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h50,h9,hh19,hh22,hh7]
                        ·rcases lt_or_ge (a) (1) with hh23|hh23
                         ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h36,h50,hh20,hh21,hh22,hh23,hh7]
                         ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h36,h49,h50,h9,hh19,hh23]
                     ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh20|hh20
                      ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h50,h9,hh17,hh20,hh7]
                      ·rcases lt_or_ge (a) (1) with hh21|hh21
                       ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh22|hh22
                        ·linarith only[h0,h1,h16,h3,h36,hh18,hh19,hh20,hh21,hh22,hh7]
                        ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h43,h49,h50,hh17,hh22]
                       ·rcases lt_or_ge (2*r-w+i-4*v) (24) with hh22|hh22
                        ·linarith only[bad,h16,h2,h20,h22,h23,h26,h30,h31,h36,h41,h49,h50,h9,hh17,hh21,hh22]
                        ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h49,h9,hh19,hh20,hh22,hh7]
                   ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh18|hh18
                    ·rcases lt_or_ge (i) (1) with hh19|hh19
                     ·rcases lt_or_ge (2*r-w+i-4*v) (23) with hh20|hh20
                      ·linarith only[h16,h36,h41,h43,h46,h47,hh15,hh18,hh19,hh20]
                      ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h50,h9,hh17,hh20,hh7]
                     ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h43,h50,h9,hh16,hh17,hh19,hh7]
                    ·rcases lt_or_ge (g/128) (2) with hh19|hh19
                     ·linarith only[bad,h0,h13,h16,h2,h23,h3,h30,h36,h46,h49,h50,h9,hh15,hh16,hh19]
                     ·linarith only[h13,h22,h26,h31,hh17,hh18,hh19]
                 ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh16|hh16
                  ·rcases lt_or_ge (2*r-w+i-4*v) (21) with hh17|hh17
                   ·linarith only[bad,h16,h2,h22,h23,h26,h30,h31,h41,h43,h50,h9,hh13,hh16,hh17,hh7]
                   ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h50,h9,hh15,hh17,hh7]
                  ·rcases lt_or_ge (a) (1) with hh17|hh17
                   ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh18|hh18
                    ·linarith only[h0,h1,h16,h3,h36,hh14,hh15,hh16,hh17,hh18,hh7]
                    ·rcases lt_or_ge (2*r-w+i-4*v) (21) with hh19|hh19
                     ·linarith only[bad,h16,h2,h20,h22,h23,h26,h30,h31,h41,h43,h49,h50,hh13,hh18,hh19]
                     ·linarith only[h0,h1,h16,h3,h36,hh1,hh15,hh16,hh17,hh19,hh7]
                   ·rcases lt_or_ge (2*r-w+i-4*v) (21) with hh18|hh18
                    ·linarith only[bad,h16,h19,h2,h20,h22,h23,h26,h30,h31,h36,h41,h5,h9,hh13,hh17,hh18]
                    ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h50,h9,hh15,hh16,hh18,hh7]
               ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh14|hh14
                ·rcases lt_or_ge (i) (1) with hh15|hh15
                 ·rcases lt_or_ge (2*r-w+i-4*v) (20) with hh16|hh16
                  ·linarith only[h16,h36,h41,h43,h46,h47,hh10,hh14,hh15,hh16]
                  ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h50,h9,hh13,hh16,hh7]
                 ·linarith only[bad,h16,h2,h20,h22,h23,h26,h3,h30,h31,h50,h9,hh12,hh13,hh15,hh7]
                ·rcases lt_or_ge (a) (2) with hh15|hh15
                 ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h36,h50,hh12,hh13,hh14,hh15,hh7]
                 ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h36,h49,h50,h9,hh10,hh15]
            ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh11|hh11
             ·rcases lt_or_ge (2*r-w+i-4*v) (18) with hh12|hh12
              ·linarith only[bad,h16,h2,h22,h23,h26,h30,h31,h41,h43,h50,h9,hh11,hh12,hh7,hh8]
              ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h50,h9,hh10,hh12,hh7]
             ·rcases lt_or_ge (a) (1) with hh12|hh12
              ·rcases lt_or_ge (g/128) (2) with hh13|hh13
               ·linarith only[bad,h0,h13,h2,h23,h3,h30,h36,h46,h47,h49,h50,hh12,hh13,hh9]
               ·linarith only[h13,h22,h26,h31,hh10,hh11,hh13]
              ·rcases lt_or_ge (2*r-w+i-4*v) (18) with hh13|hh13
               ·rcases lt_or_ge (i) (1) with hh14|hh14
                ·linarith only[h16,h2,h20,h36,h41,h9,hh12,hh13,hh14,hh7,hh8]
                ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h50,h9,hh10,hh11,hh14,hh7,hh9]
               ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h50,h9,hh10,hh11,hh13,hh7]
          ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh9|hh9
           ·rcases lt_or_ge (g/128) (2) with hh10|hh10
            ·linarith only[bad,h13,h16,h2,h23,h3,h30,h36,h43,h46,h50,h9,hh10,hh5,hh7,hh9]
            ·linarith only[h13,h20,h22,h26,h31,hh10,hh8]
           ·rcases lt_or_ge (a) (1) with hh10|hh10
            ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh11|hh11
             ·linarith only[h0,h1,h16,h3,h36,hh10,hh11,hh6,hh7,hh8,hh9]
             ·rcases lt_or_ge (2*r-w+i-4*v) (16) with hh12|hh12
              ·rcases lt_or_ge (i) (1) with hh13|hh13
               ·linarith only[h16,h2,h20,h41,h43,hh11,hh12,hh13,hh5,hh7]
               ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h49,hh11,hh13,hh6,hh7,hh8,hh9]
              ·linarith only[h0,h1,h16,h3,h36,hh1,hh10,hh12,hh7,hh8,hh9]
            ·rcases lt_or_ge (2*r-w+i-4*v) (16) with hh11|hh11
             ·rcases lt_or_ge (i) (1) with hh12|hh12
              ·linarith only[h16,h2,h20,h36,h41,h9,hh10,hh11,hh12,hh5,hh7]
              ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h50,h9,hh12,hh6,hh7,hh8,hh9]
             ·linarith only[bad,h0,h16,h19,h2,h22,h23,h26,h3,h30,h31,h9,hh11,hh7,hh8,hh9]
         ·rcases lt_or_ge (2*r-w+i-4*v) (17) with hh8|hh8
          ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh9|hh9
           ·linarith only[bad,h16,h19,h2,h22,h23,h26,h30,h31,h36,h4,h43,h46,hh5,hh7,hh8,hh9]
           ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h49,h9,hh5,hh7,hh9]
          ·rcases lt_or_ge (g/128) (2) with hh9|hh9
           ·linarith only[bad,h13,h16,h19,h2,h23,h3,h30,h36,h46,h49,h9,hh5,hh7,hh8,hh9]
           ·rcases lt_or_ge (i) (1) with hh10|hh10
            ·linarith only[bad,h13,h16,h19,h2,h22,h23,h26,h3,h30,h31,h36,h46,h9,hh10,hh7,hh9]
            ·rcases lt_or_ge (2*r-w+i-4*v) (26) with hh11|hh11
             ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-15) with hh12|hh12
              ·linarith only[bad,h16,h2,h22,h23,h26,h30,h31,h36,h4,h43,h46,h49,h9,hh11,hh12,hh7]
              ·linarith only[h13,h20,h22,h26,h31,hh12,hh9]
             ·rcases lt_or_ge (g/128) (3) with hh12|hh12
              ·linarith only[bad,h13,h2,h23,h3,h30,h36,h46,h49,h50,h6,h9,hh10,hh11,hh12]
              ·linarith only[bad,h13,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h49,h50,h9,hh12,hh7]
       ·rcases lt_or_ge (e) (1) with hh6|hh6
        ·rcases lt_or_ge (g/128) (2) with hh7|hh7
         ·linarith only[bad,h0,h13,h16,h19,h2,h23,h3,h30,h50,h9,hh4,hh5,hh6,hh7]
         ·linarith only[h13,h20,h22,h26,h31,hh5,hh7]
        ·rcases lt_or_ge (2*r-w+i-4*v) (15) with hh7|hh7
         ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh8|hh8
          ·linarith only[h16,h36,h4,h41,h43,h46,hh3,hh6,hh7,hh8]
          ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h46,h49,h9,hh4,hh5,hh6,hh8]
         ·rcases lt_or_ge (i) (1) with hh8|hh8
          ·rcases lt_or_ge (2*r-w+i-4*v) (17) with hh9|hh9
           ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh10|hh10
            ·rcases lt_or_ge (v) (1) with hh11|hh11
             ·linarith only[h16,h36,h43,h46,hh10,hh11,hh3,hh6,hh8,hh9]
             ·linarith only[bad,h0,h19,h2,h20,h22,h23,h26,h30,h31,h36,h46,h6,h9,hh11,hh5,hh7]
            ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h46,h49,h9,hh10,hh6,hh7,hh8]
           ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h50,h6,h9,hh5,hh9]
          ·rcases lt_or_ge (a) (1) with hh9|hh9
           ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh10|hh10
            ·rcases lt_or_ge b (1) with hh11|hh11
             ·linarith only[h16,h20,h3,h36,h6,hh10,hh11,hh5,hh7,hh8,hh9]
             ·linarith only[bad,h16,h19,h22,h23,h26,h3,h30,h31,h43,h49,h9,hh11,hh3,hh6,hh8]
            ·linarith only[bad,h16,h19,h2,h22,h23,h26,h3,h30,h31,h43,h49,hh10,hh3,hh6,hh8]
           ·linarith only[bad,h16,h19,h2,h22,h23,h26,h3,h30,h31,h36,h49,h9,hh3,hh6,hh8,hh9]
     ·rcases lt_or_ge (e) (1) with hh4|hh4
      ·rcases lt_or_ge (i) (1) with hh5|hh5
       ·rcases lt_or_ge (2*r-w+i-4*v) (13) with hh6|hh6
        ·rcases lt_or_ge (a) (1) with hh7|hh7
         ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh8|hh8
          ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh9|hh9
           ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-7) with hh10|hh10
            ·linarith only[h16,h36,h41,h43,h46,h47,hh10,hh5,hh6,hh9]
            ·linarith only[h20,h22,h26,h27,h31,hh10]
           ·linarith only[h0,h1,h16,h3,h36,hh2,hh3,hh4,hh7,hh8,hh9]
          ·linarith only[h16,h2,h22,h26,h27,h31,h41,h43,hh4,hh5,hh6,hh8]
         ·linarith only[h16,h2,h22,h26,h27,h31,h36,h41,h9,hh4,hh5,hh6,hh7]
        ·rcases lt_or_ge (a) (2) with hh7|hh7
         ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh8|hh8
          ·rcases lt_or_ge (a) (1) with hh9|hh9
           ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh10|hh10
            ·linarith only[h0,h1,h16,h20,h3,h36,hh10,hh3,hh4,hh6,hh9]
            ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h43,h50,hh10,hh4,hh6,hh8]
           ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h36,h50,h9,hh4,hh6,hh8,hh9]
          ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h36,h50,hh3,hh4,hh6,hh7,hh8]
         ·linarith only[bad,h0,h16,h19,h2,h22,h23,h26,h27,h3,h30,h31,h36,h5,h9,hh7]
       ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h43,h50,h9,hh2,hh3,hh4,hh5]
      ·rcases lt_or_ge (2*r-w+i-4*v) (15) with hh5|hh5
       ·rcases lt_or_ge (i) (1) with hh6|hh6
        ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-7) with hh7|hh7
         ·rcases h39 with h39|h39
          ·linarith only[bad,h16,h2,h22,h23,h26,h30,h31,h36,h39,h43,h46,h49,hh4,hh5,hh6,hh7]
          ·rcases lt_or_ge (v) (1) with hh9|hh9
           ·linarith only[bad,h16,h2,h22,h23,h26,h30,h31,h36,h39,h46,h49,hh4,hh5,hh6,hh7,hh9]
           ·linarith only[bad,h16,h19,h2,h22,h23,h26,h30,h31,h36,h46,h49,h9,hh4,hh6,hh7,hh9]
         ·linarith only[h20,h22,h26,h27,h31,hh7]
        ·rcases lt_or_ge (2*r-w+i-4*v) (14) with hh7|hh7
         ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-7) with hh8|hh8
          ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh9|hh9
           ·linarith only[h16,h36,h4,h43,h46,hh4,hh6,hh7,hh8,hh9]
           ·linarith only[bad,h16,h2,h22,h23,h26,h3,h30,h31,h36,h43,h46,h49,h9,hh2,hh4,hh9]
          ·linarith only[h20,h22,h26,h27,h31,hh8]
         ·linarith only[bad,h16,h2,h20,h22,h23,h26,h3,h30,h31,h50,h6,h9,hh3,hh6,hh7]
       ·rcases lt_or_ge (a) (2) with hh6|hh6
        ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh7|hh7
         ·linarith only[h0,h1,h16,h20,h3,h36,h6,hh3,hh5,hh6,hh7]
         ·linarith only[bad,h0,h16,h2,h20,h22,h23,h26,h3,h30,h31,h50,h6,hh3,hh5,hh7]
        ·linarith only[bad,h0,h16,h2,h22,h23,h26,h3,h30,h31,h36,h49,h50,h9,hh5,hh6]
   ·linarith only[bad,h0,h16,h19,h2,h22,h23,h26,h27,h3,h30,h31,h43,h5,hh1]
  ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (0) with hh1|hh1
   ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh2|hh2
    ·rcases h25 with h25|h25
     ·linarith only[bad,h16,h19,h2,h20,h22,h24,h25,h31,h41,h43,h5,h51,h9,hh1,hh2]
     ·rcases lt_or_ge (i) (1) with hh4|hh4
      ·linarith only[h16,h2,h20,h36,h41,h43,h46,h9,hh1,hh2,hh4]
      ·linarith only[bad,h10,h16,h19,h2,h21,h24,h25,h3,h30,h43,h44,h49,h9,hh1,hh4]
    ·rcases h25 with h25|h25
     ·linarith only[bad,h0,h16,h19,h2,h22,h24,h25,h3,h31,h36,h46,h49,h51,h9,hh1,hh2]
     ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (-1) with hh4|hh4
      ·linarith only[bad,h16,h19,h2,h21,h24,h25,h3,h30,h36,h43,h47,h49,h5,h9,hh4]
      ·rcases lt_or_ge (e) (1) with hh5|hh5
       ·linarith only[bad,h0,h16,h19,h2,h21,h24,h25,h3,h30,h50,h9,hh2,hh4,hh5]
       ·linarith only[bad,h16,h19,h2,h21,h24,h25,h3,h30,h36,h43,h46,h49,h9,hh1,hh5]
   ·rcases lt_or_ge (e) (1) with hh2|hh2
    ·rcases h25 with h25|h25
     ·linarith only[bad,h0,h16,h2,h22,h24,h25,h3,h31,h37,h38,h50,h51,hh1,hh2]
     ·linarith only[bad,h0,h16,h2,h21,h24,h25,h3,h30,h37,h38,h50,h9,hh1,hh2]
    ·rcases lt_or_ge (2*r-w+i-4*v) (2) with hh3|hh3
     ·rcases lt_or_ge (3*((k-r+w+e)/4)-g) (1) with hh4|hh4
      ·rcases h25 with h25|h25
       ·linarith only[bad,h16,h2,h22,h24,h25,h3,h31,h36,h43,h45,h46,h49,h51,h9,hh2,hh4]
       ·rcases lt_or_ge (i) (1) with hh6|hh6
        ·linarith only[bad,h16,h2,h21,h24,h25,h3,h30,h36,h46,h49,h9,hh2,hh3,hh4,hh6]
        ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh7|hh7
         ·rcases lt_or_ge ((k-r+w)+e-4*((k-r+w+e)/4)) (1) with hh8|hh8
          ·linarith only[h16,h36,h4,h43,h46,hh2,hh4,hh6,hh7,hh8]
          ·linarith only[bad,h16,h2,h21,h24,h25,h30,h37,h38,h45,h49,h9,hh1,hh6,hh8]
         ·linarith only[bad,h16,h19,h2,h21,h24,h25,h3,h30,h50,h6,h9,hh1,hh6,hh7]
      ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (2) with hh5|hh5
       ·rcases lt_or_ge (2*r-w+i-4*v) (1) with hh6|hh6
        ·rcases h39 with h39|h39
         ·rcases lt_or_ge (i) (1) with hh8|hh8
          ·linarith only[h38,h39,h45,hh2,hh6,hh8]
          ·rcases h25 with h25|h25
           ·linarith only[bad,h16,h19,h2,h20,h22,h24,h25,h3,h31,h37,h38,h51,h6,hh4,hh8]
           ·linarith only[bad,h16,h19,h2,h20,h21,h24,h25,h3,h30,h37,h38,h6,hh4,hh8]
         ·rcases lt_or_ge (v) (1) with hh8|hh8
          ·rcases h25 with h25|h25
           ·linarith only[bad,h16,h2,h22,h24,h25,h31,h36,h38,h39,h50,h51,h6,hh4,hh6,hh8]
           ·linarith only[bad,h16,h2,h20,h21,h24,h25,h30,h36,h38,h39,h50,h6,hh4,hh6,hh8]
          ·linarith only[h0,h1,h16,h20,h36,h37,h39,h6,hh4,hh5,hh8]
        ·rcases lt_or_ge (2*k-w+3*i-4*v-b) (1) with hh7|hh7
         ·rcases h39 with h39|h39
          ·rcases h25 with h25|h25
           ·linarith only[bad,h1,h16,h19,h20,h22,h24,h25,h31,h38,h39,h51,h6,hh4,hh6,hh7]
           ·linarith only[bad,h1,h16,h19,h20,h21,h24,h25,h30,h38,h39,h6,hh4,hh6,hh7]
          ·linarith only[h1,h16,h20,h3,h36,h38,h39,h6,hh4,hh6,hh7]
         ·rcases h25 with h25|h25
          ·linarith only[bad,h0,h16,h19,h2,h22,h24,h25,h3,h31,h50,h51,h6,hh4,hh6,hh7]
          ·linarith only[bad,h0,h16,h19,h2,h21,h24,h25,h3,h30,h50,h6,hh4,hh6,hh7]
       ·rcases h39 with h39|h39
        ·rcases h25 with h25|h25
         ·linarith only[bad,h0,h16,h19,h2,h22,h24,h25,h31,h38,h39,h45,h51,h6,hh5]
         ·linarith only[bad,h0,h19,h2,h21,h24,h25,h30,h38,h39,h45,h6,hh5]
        ·rcases h25 with h25|h25
         ·linarith only[bad,h0,h16,h19,h2,h22,h24,h25,h31,h36,h38,h39,h44,h51,h6,hh5]
         ·linarith only[bad,h0,h19,h2,h21,h24,h25,h30,h36,h38,h39,h44,h6,hh5]
     ·rcases h25 with h25|h25
      ·linarith only[bad,h0,h16,h19,h2,h20,h22,h24,h25,h3,h31,h36,h46,h49,h51,h9,hh3]
      ·linarith only[bad,h0,h19,h2,h20,h21,h24,h25,h3,h30,h36,h46,h49,h9,hh3]
end ProximityPrize.SubmissionBinaryLower.T60
