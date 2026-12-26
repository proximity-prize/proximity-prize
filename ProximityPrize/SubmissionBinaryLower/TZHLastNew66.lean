import ProximityPrize.SubmissionBinaryLower.TMiddle69

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 44000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem frzhlastnew66 (mid:Middle69 i v k r e w g a) (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0)
  (ft:Frame j 0 i b v k r e w g a z u n D)
  (hj:7≤ j)
  (tw:(e+u)%4≤1) (hb:128≤ h) (lower:g≤0∨h≤ g) (upper:g≤ h∨2*h≤ g)
  (hh:8*d=h)
  (yl:-d-(e+u)%2≤ y) (ny:u=0 → 0<n → n-d-(n+e)%2≤ y)
  (zy:g=0 → (0≤ e+u-z → -(e+u-z)≤ y) ∧ (e+u-z<0 → e+u-z-2≤ y)) :
  0≤63*k+56*r-25*e-12*w-59*g+113*i+39*b-169*v+31*D+32*y:=by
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
  have yz:=zy g0
  have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h3 : 0≤ v := by clear * - vn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h8 : 0≤ k+i := by clear * - ki;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤ a := by clear * - an;omega
  have h11 : 0≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0≤ r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0≤ D+1 := by clear * - lo;omega
  have h20 : 0≤(k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - ord tw zd;omega
  have h24 : 0≤-(k-r+w)-e-1 ∨ 0≤ y+(k-r+w)+e := by omega
  have h25 : 0≤(k-r+w)+e ∨ 0≤ y-(k-r+w)-e+2 := by clear * - yz ord;omega
  have h27 : 0≤-e ∨ 0≤-i-v := by clear * - sc eu;omega
  have h28 : 0≤ r-2 ∨ 0≤-r ∨ 0≤-w ∨ 0≤ w-2 := by
   by_contra! hbad
   exact sm0 (by omega) (by omega)
  have h29 : 0≤-v ∨ 0≤ k+2*w-1 ∧ 0≤1-k-2*w ∨ 0≤2*k-2-r+2*w := by clear * - st3 iv ii;omega
  have h30 : 0≤ k-a-2*g+2*w ∨ 0≤2*k-r+2*w := by clear * - ms;omega
  have h31 : 0≤ g ∧ 0≤-(g) := by clear * - g0;omega
  have h32 : 0≤ r+i-w := by clear * - wi;omega
  have h34 : 0≤-v ∨ 0≤ r-2 ∧ 0≤-w := by omega
  have h36 : 0≤ D+(k-r+w) ∨ 0≤ D-(k-r+w) := by clear * - zl;omega
  have h39 : 0≤ D+2-(k-r+w)-2*e+4*((k-r+w+e)/4) := by clear * - tw ord zd lo eu en;omega
  have h40 : 0≤ D+(k-r+w)+e-4*((k-r+w+e)/4)+e := by clear * - tw ord zd lo eu en;omega
  by_contra! bad69
  have bad : 0≤-1-(63*k+56*r-25*e-12*w-59*g+113*i+39*b-169*v+31*D+32*y) := by clear * - bad69;omega
  rcases h24 with h24|h24
  ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh1|hh1
   ·rcases h30 with h30|h30
    ·rcases h25 with h25|h25
     ·linarith only[h24,h25]
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[h10,h12,h16,h20,h3,h30,h31,h4,h8,hh1,hh4]
      ·rcases h29 with h29|h29|h29
       ·linarith only[bad,h0,h10,h12,h16,h2,h20,h25,h29,h30,h31,h40,h9,hh4]
       ·linarith only[bad,h0,h16,h19,h2,h20,h25,h29,h31,h4,h5,h9,hh1]
       ·linarith only[bad,h0,h16,h2,h20,h25,h29,h31,h4,h40,h5,h9,hh1]
    ·rcases h25 with h25|h25
     ·linarith only[h24,h25]
     ·linarith only[bad,h0,h16,h2,h20,h25,h30,h31,h4,h40,h5,h9,hh1]
   ·linarith only[h20,h24,hh1]
  ·rcases h34 with h34|h34
   ·rcases h36 with h36|h36
    ·rcases h28 with h28|h28|h28|h28
     ·linarith only[bad,h0,h16,h2,h24,h28,h31,h32,h34,h39,h40,h6,h9]
     ·linarith only[bad,h0,h11,h16,h2,h24,h28,h31,h32,h34,h36]
     ·linarith only[bad,h0,h11,h16,h2,h24,h28,h31,h32,h34,h36]
     ·linarith only[bad,h11,h16,h2,h24,h28,h31,h32,h34,h36,h6]
    ·linarith only[bad,h0,h11,h16,h2,h24,h31,h34,h36,h8,h9]
   ·rcases h27 with h27|h27
    ·linarith only[bad,h0,h16,h19,h2,h24,h27,h31,h34,h4,h9]
    ·linarith only[bad,h0,h16,h2,h24,h27,h31,h34,h39,h40,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h8 : 0≤ k+i := by clear * - ki;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h22 : 0≤8*d-h ∧ 0≤-(8*d-h) := by omega
  have h24 : 0≤ g-h := by clear * - ge lower hb;omega
  have h25 : 0≤ g-128 := by clear * - ge lower hb;omega
  have h28 : 0≤ y+d+1 := by clear * - yl;omega
  have h33 : 0≤ r-g := by clear * - gr;omega
  have h34 : 0≤ w+r-2*g ∨ 0≤ r+i-2*g := by omega
  have h39 : 0≤ e-v := by clear * - iv ii ve eu en;omega
  have h42 : 0≤ D+2-(k-r+w)-2*e+4*((k-r+w+e)/4) := by clear * - tw ord zd lo eu en;omega
  have h43 : 0≤ D+(k-r+w)+e-4*((k-r+w+e)/4)+e := by clear * - tw ord zd lo eu en;omega
  by_contra! bad69
  have bad : 0≤-1-(63*k+56*r-25*e-12*w-59*g+113*i+39*b-169*v+31*D+32*y) := by clear * - bad69;omega
  rcases h34 with h34|h34
  ·linarith only[bad,h0,h2,h22,h24,h25,h28,h33,h34,h4,h42,h43,h6,h9]
  ·linarith only[bad,h2,h22,h24,h25,h28,h34,h39,h4,h42,h43,h6,h8,h9]
 ·have ny₀:=ny un np
  have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h3 : 0≤ v := by clear * - vn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤ a := by clear * - an;omega
  have h12 : 0≤ r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h21 : 0≤ h-128 := by clear * - hb;omega
  have h22 : 0≤8*d-h ∧ 0≤-(8*d-h) := by omega
  have h23 : 0≤ g-h ∧ 0≤ h-g ∨ 0≤ g-2*h := by clear * - ge lower upper;omega
  have h24 : 0≤ g-h := by clear * - ge lower hb;omega
  have h25 : 0≤ g-128 := by clear * - ge lower hb;omega
  have h29 : 0≤ n+e-2*((n+e)/2) ∧ 0≤1-n-e+2*((n+e)/2) := by clear * - ii;omega
  have h30 : 0≤ y+d+e-2*((n+e)/2) := by clear * - ny₀;omega
  have h35 : 0≤ k-r+w ∧ 0≤-(k-r+w) := by clear * - kn;omega
  have h38 : 0≤ n-a-2*g+w+r ∨ 0≤2*n-2*g+r+i := by clear * - nv0;omega
  have h39 : 0≤ r+i-g+D := by change g-D≤r+i at lg;clear * - lg;omega
  have h41 : 0≤ r-3*v := by clear * - kn iv ii bi vn ve vr rn er en eu so bn;omega
  have h42 : 0≤3*k-r+3*i-b-4*v := by clear * - kn so;omega
  have h43 : 0≤ k+i-3*v := by clear * - kn iv ii bi vn ve vr rn er en eu so bn;omega
  have h45 : 0≤ D := by clear * - lo un;omega
  have h46 : 0≤3*r-3*w-4*v+3*i-b+r := by clear * - kn so rn;omega
  have h48 : 0≤ e-v := by clear * - iv ii ve eu en;omega
  have h55 : 0≤ y+d+1-n := by clear * - ny₀;omega
  have h56 : 0≤ k+i-e := by clear * - kn iv ii bi vn ve vr rn er en eu so bn;omega
  by_contra! bad69
  have bad : 0≤-1-(63*k+56*r-25*e-12*w-59*g+113*i+39*b-169*v+31*D+32*y) := by clear * - bad69;omega
  rcases h38 with h38|h38
  ·linarith only[bad,h0,h10,h2,h22,h24,h25,h35,h38,h39,h4,h45,h55,h6,h9]
  ·rcases lt_or_ge (e) (1) with hh1|hh1
   ·rcases lt_or_ge (r) (2) with hh2|hh2
    ·rcases lt_or_ge (((n+e)/2)-4*d) (0) with hh3|hh3
     ·rcases lt_or_ge (k) (0) with hh4|hh4
      ·linarith only[h2,h22,h24,h29,h3,h38,h4,h42,h5,hh3,hh4]
      ·linarith only[bad,h2,h22,h24,h29,h35,h38,h39,h48,h55,hh1,hh2,hh3,hh4]
     ·rcases h23 with h23|h23
      ·linarith only[bad,h0,h2,h22,h23,h30,h39,h41,h43,h46,h56,hh1,hh3]
      ·linarith only[bad,h2,h21,h22,h23,h38,h39,h4,h43,h46,h55,h56,h9,hh1]
    ·linarith only[bad,h2,h22,h24,h38,h39,h4,h42,h48,h55,h9,hh1,hh2]
   ·rcases lt_or_ge (v) (1) with hh2|hh2
    ·linarith only[bad,h2,h22,h24,h35,h38,h39,h4,h55,h56,h9,hh1,hh2]
    ·rcases lt_or_ge (r) (6) with hh3|hh3
     ·rcases lt_or_ge (n-g) (-1) with hh4|hh4
      ·rcases lt_or_ge (D-g) (-3) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (2) with hh10|hh10
        ·linarith only[h12,h39,h4,h6,hh10,hh2,hh5]
        ·rcases lt_or_ge (n-g) (-2) with hh11|hh11
         ·linarith only[h38,h4,hh11,hh2,hh3]
         ·linarith only[bad,h0,h12,h2,h22,h24,h35,h39,h43,h55,h6,h9,hh10,hh11]
       ·linarith only[bad,h2,h22,h24,h35,h38,h4,h43,h55,h6,hh2,hh4,hh5]
      ·linarith only[bad,h0,h2,h22,h24,h35,h39,h41,h43,h55,h6,hh2,hh4]
     ·linarith only[bad,h0,h2,h22,h24,h38,h39,h4,h42,h55,h6,h9,hh3]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h3 : 0≤ v := by clear * - vn;omega
  have h4 : 0≤1-i-v := by clear * - iv;omega
  have h6 : 0≤1-e := by clear * - eu;omega
  have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤ a := by clear * - an;omega
  have h12 : 0≤ r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0≤ g-128*(g/128) ∧ 0≤-(g-128*(g/128)) := by clear * - gd;omega
  have h16 : 0≤(k-r+w)-k+r-w ∧ 0≤-((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0≤ D+1 := by clear * - lo;omega
  have h20 : 0≤(k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - ord tw zd;omega
  have h22 : 0≤8*d-h ∧ 0≤-(8*d-h) := by omega
  have h24 : 0≤ g-h := by clear * - ge lower hb;omega
  have h25 : 0≤ g-128 := by clear * - ge lower hb;omega
  have h28 : 0≤ y+d+1 := by clear * - yl;omega
  have h32 : 0≤-v ∨ 0≤ e-1 := by clear * - iv ii ve eu en;omega
  have h33 : 0≤ w-2*g-a+r ∧ 0≤-(w-2*g-a+r) := by omega
  have h34 : 0≤2*r+i-4*v-w := by clear * - wv;omega
  have h35 : 0≤4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h36 : 0≤-v ∨ 0≤ a-1 ∧ 0≤1-a := by omega
  have h38 : 0≤ e-v := by clear * - iv ii ve eu en;omega
  have h40 : 0≤ r+w-2*g := by clear * - wm an;omega
  have h41 : 0≤3*r+i-2*g-a-4*v := by clear * - wm wv;omega
  have h42 : 0≤3*r+2*i-2*g-e := by clear * - er wm eu en gd so ii bn vn wv an;omega
  have h43 : 0≤2*k+4*i+a-w-4*v-e := by clear * - er wm eu en gd so ii bn vn wv an;omega
  have h44 : 0≤2*k-w+4*i-4*v+e+a := by clear * - er wm eu en gd so ii bn vn wv an;omega
  have h46 : 0≤ D+2-(k-r+w)-2*e+4*((k-r+w+e)/4) := by clear * - tw ord zd lo eu en;omega
  have h47 : 0≤ D+(k-r+w)+e-4*((k-r+w+e)/4)+e := by clear * - tw ord zd lo eu en;omega
  by_contra! bad69
  have bad : 0≤-1-(63*k+56*r-25*e-12*w-59*g+113*i+39*b-169*v+31*D+32*y) := by clear * - bad69;omega
  rcases lt_or_ge (k+i) (85) with hh0|hh0
  ·linarith only[bad,h19,h2,h22,h24,h25,h28,h3,h33,h4,h40,h43,h9,hh0]
  ·rcases lt_or_ge (k-r) (-2) with hh1|hh1
   ·linarith only[bad,h19,h2,h22,h24,h28,h3,h4,h40,h6,h9,hh0,hh1]
   ·rcases lt_or_ge (k+i) (86) with hh2|hh2
    ·rcases lt_or_ge ((k-r+w+e)/4) (43) with hh3|hh3
     ·linarith only[bad,h16,h19,h2,h22,h24,h25,h28,h38,h4,h40,h46,h9,hh2,hh3]
     ·linarith only[h16,h2,h20,h3,h34,h6,h9,hh2,hh3]
    ·rcases lt_or_ge (k-r) (1) with hh3|hh3
     ·rcases lt_or_ge r (86) with hh4|hh4
      ·linarith only[bad,h10,h19,h2,h22,h24,h25,h28,h34,h41,h42,h6,hh2,hh4]
      ·rcases lt_or_ge (2*r-w+i-4*v) (3) with hh5|hh5
       ·rcases lt_or_ge (i) (1) with hh6|hh6
        ·rcases lt_or_ge (g/128) (2) with hh7|hh7
         ·rcases h32 with h32|h32
          ·linarith only[bad,h13,h19,h2,h22,h24,h28,h32,h35,h6,hh2,hh3,hh4,hh7]
          ·rcases h36 with h36|h36
           ·linarith only[bad,h0,h13,h2,h22,h24,h28,h35,h36,h46,h47,h6,hh2,hh4,hh7]
           ·rcases lt_or_ge ((r-e)/2) (43) with hh10|hh10
            ·linarith only[h12,h6,hh10,hh4]
            ·rcases lt_or_ge ((k-r+w+e)/4) (43) with hh11|hh11
             ·linarith only[bad,h16,h2,h22,h24,h25,h28,h32,h33,h36,h38,h4,h46,h9,hh11,hh5]
             ·linarith only[h12,h13,h16,h20,h33,h36,hh10,hh11,hh3,hh7]
         ·linarith only[bad,h13,h19,h2,h22,h24,h28,h33,h41,h42,h43,h44,h9,hh6,hh7]
        ·rcases lt_or_ge (g/128) (2) with hh7|hh7
         ·linarith only[bad,h13,h19,h2,h22,h24,h28,h35,h4,h6,hh2,hh4,hh6,hh7]
         ·linarith only[bad,h13,h19,h2,h22,h24,h28,h33,h4,h40,h41,h42,h43,h9,hh7]
       ·linarith only[bad,h19,h2,h22,h24,h28,h3,h33,h40,h43,h6,hh1,hh2,hh5]
     ·linarith only[bad,h0,h19,h2,h22,h24,h25,h28,h34,h40,h42,h6,hh3]
end ProximityPrize.SubmissionBinaryLower.T60
