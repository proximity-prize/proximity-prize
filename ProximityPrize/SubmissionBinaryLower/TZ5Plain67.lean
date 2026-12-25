import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem z5_plain67 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (hc:c=g-g%64) (cut:g=32 → e+u≠41) :
  0  ≤  34*k+58*r-24*e-21*w-34*g+117*i+1*b-112*v+34*D+1*c:=by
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
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h14 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h23 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h24 : 0 ≤ r+i-w := by clear * - wi;omega
  have h25 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h26 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 iv ii;omega
  have h28 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  have h29 : 0 ≤ c := by clear * - hc gd g0;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(34*k+58*r-24*e-21*w-34*g+117*i+1*b-112*v+34*D+1*c) := by clear * - bad64;omega
  rcases h26 with h26|h26
  ·rcases h28 with h28|h28
   ·linarith only[bad,h0,h11,h14,h2,h23,h24,h26,h28,h29,h7]
   ·rcases h25 with h25|h25
    ·linarith only[bad,h0,h11,h14,h2,h23,h25,h28,h29,h8,h9]
    ·linarith only[bad,h0,h11,h14,h2,h23,h25,h26,h28,h29,h9]
  ·linarith only[bad,h0,h17,h2,h23,h26,h29,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h24 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h29 : 0 ≤ c := by clear * - hc gd ge;omega
  have h31 : 0 ≤ r-g := by clear * - gr;omega
  have h35 : 0 ≤ 2*r+i-w := by clear * - wc;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(34*k+58*r-24*e-21*w-34*g+117*i+1*b-112*v+34*D+1*c) := by clear * - bad64;omega
  linarith only[bad,h0,h17,h2,h24,h29,h31,h35,h4,h6,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h29 : 0 ≤ c := by clear * - hc gd ge;omega
  have h31 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h33 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h35 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr iv ii;omega
  have h37 : 0 ≤ r+i-g+D := by clear * - lg;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(34*k+58*r-24*e-21*w-34*g+117*i+1*b-112*v+34*D+1*c) := by clear * - bad64;omega
  rcases lt_or_ge k (1) with hh1|hh1
  ·linarith only[bad,h11,h2,h29,h33,h37,h4,h7,h9,hh1]
  ·rcases h35 with h35|h35
   ·linarith only[bad,h0,h11,h2,h29,h33,h35,h37,h6,hh1]
   ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
    ·linarith only[h12,h35,h6,hh4]
    ·linarith only[bad,h0,h12,h2,h29,h31,h37,h4,h6,h9,hh4]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h14 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h15 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h16 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h18 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h19 : 0 ≤ (2*k-w+3*i-b-4*v)-2*k+w-3*i+b+4*v ∧ 0 ≤ -((2*k-w+3*i-b-4*v)-2*k+w-3*i+b+4*v) := by omega
  have h20 : 0 ≤ (2*k-w+3*i-b-4*v) := by clear * - so;omega
  have h21 : 0 ≤ c-64*(g/64) ∧ 0 ≤ -(c-64*(g/64)) := by clear * - hc;omega
  have h23 : 0 ≤ 31-g ∨ 0 ≤ g-33 ∨ 0 ≤ 40-e-(k-r+w) ∨ 0 ≤ e+(k-r+w)-42 := by clear * - cut ord zz;omega
  have h24 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h25 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve iv ii;omega
  have h26 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by clear * - gd ge;omega
  have h29 : 0 ≤ c := by clear * - hc gd ge;omega
  have h30 : 0 ≤ c-g+32 := by clear * - hc gd;omega
  have h31 : 0 ≤ (3*r-2*g-a+i-4*v)+a+i-e-2*(((3*r-2*g-a+i-4*v)+a+i-e)/2) ∧ 0 ≤ -(3*r-2*g-a+i-4*v)-a-i+e+2*(((3*r-2*g-a+i-4*v)+a+i-e)/2) := by clear * - wm er;omega
  have h32 : 0 ≤ (2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e-2*((k-r+w+e)%2)-8*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) ∧ 0 ≤ -(2*k-w+3*i-b-4*v)-(3*r-2*g-a+i-4*v)-b-4*a+4*i-2*e+2*((k-r+w+e)%2)+8*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) := by clear * - ord zz wm so gd er tw;omega
  have h33 : 0 ≤ ((k-r+w+e)%2) ∧ 0 ≤ 1-((k-r+w+e)%2) := by omega
  have h34 : 0 ≤ D+e+((k-r+w+e)%2) := by clear * - lo ord zz en eu;omega
  have h35 : 0 ≤ D+2-((k-r+w+e)%2)-e := by clear * - lo ord zz en eu;omega
  have h36 : 0 ≤ D+((k-r+w+e)%2)-e ∨ 0 ≤ e-1 := by clear * - lo ord zz en eu;omega
  have h38 : 0 ≤ (2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b-2*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) ∧ 0 ≤ -(2*k-w+3*i-b-4*v)-(3*r-2*g-a+i-4*v)-b+2*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) := by clear * - wm;omega
  have h40 : 0 ≤ (3*r-2*g-a+i-4*v)+a+i+4*v-1 ∨ 0 ≤ g-64 := by clear * - gd ge wm wv an ii vn ii vn;omega
  have h41 : 0 ≤ (3*r-2*g-a+i-4*v)+a+i+4*v-2 ∨ 0 ≤ i-1 ∨ 0 ≤ g-64 := by clear * - gd ge wm wv an ii vn ii vn;omega
  have h42 : 0 ≤ (3*r-2*g-a+i-4*v)-3*r+2*g+a-i+4*v ∧ 0 ≤ -((3*r-2*g-a+i-4*v)-3*r+2*g+a-i+4*v) := by omega
  have h43 : 0 ≤ (3*r-2*g-a+i-4*v) := by clear * - wm wv ii vn;omega
  have h45 : 0 ≤ 2*D+2+(2*k-w+3*i-b-4*v) := by clear * - lo so;omega
  have h46 : 0 ≤ 3*r-2*g+i-a-4*v := by clear * - wm wv ii vn;omega
  have h48 : 0 ≤ 3*r-2*g+2*i := by clear * - wm wv an vn ii vn;omega
  have h49 : 0 ≤ 32-g ∨ 0 ≤ g-96 ∨ 0 ≤ g-64 ∧ 0 ≤ 64-g := by clear * - gd ge;omega
  have h51 : 0 ≤ 3*k+5*i-2*g ∨ 0 ≤ 3*r-2*g-1 := by clear * - wm so an bn vn ii;omega
  have h52 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h53 : 0 ≤ 2*r+i-4*v-w := by clear * - wv ii vn;omega
  have h54 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h55 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va iv ii;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(34*k+58*r-24*e-21*w-34*g+117*i+1*b-112*v+34*D+1*c) := by clear * - bad64;omega
  rcases h23 with h23|h23|h23|h23
  ·linarith only[h23,h24]
  ·rcases h26 with h26|h26
   ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh2|hh2
    ·rcases lt_or_ge r (43) with hh3|hh3
     ·linarith only[h10,h26,h3,h4,h46,hh3]
     ·rcases h55 with h55|h55
      ·rcases h49 with h49|h49|h49
       ·linarith only[h26,h49]
       ·rcases lt_or_ge ((k-r+w+e)/4) (32) with hh6|hh6
        ·linarith only[bad,h0,h10,h14,h18,h19,h2,h3,h30,h45,h49,h5,h52,h9,hh6]
        ·rcases lt_or_ge ((r-e)/2) (32) with hh7|hh7
         ·linarith only[h10,h12,h3,h4,h46,h49,h6,hh7]
         ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh8|hh8
          ·rcases lt_or_ge ((k-r+w)/2) (64) with hh9|hh9
           ·linarith only[h0,h10,h12,h14,h16,h18,h2,h31,h42,h52,h55,h9,hh6,hh7,hh8,hh9]
           ·rcases lt_or_ge r (65) with hh10|hh10
            ·linarith only[bad,h0,h12,h14,h15,h2,h3,h30,h48,h53,hh10,hh7,hh9]
            ·rcases h51 with h51|h51
             ·rcases lt_or_ge g (98) with hh12|hh12
              ·linarith only[h0,h10,h19,h31,h32,h33,h42,h51,h52,h55,hh10,hh12,hh2,hh8]
              ·rcases lt_or_ge (g/64) (2) with hh13|hh13
               ·linarith only[h21,h30,hh12,hh13]
               ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh16|hh16
                ·linarith only[h0,h10,h31,h43,h6,hh16]
                ·rcases lt_or_ge w (187) with hh17|hh17
                 ·linarith only[bad,h0,h19,h2,h21,h3,h31,h32,h35,h42,h45,h52,h53,h9,hh13,hh16,hh17,hh2]
                 ·rcases lt_or_ge r (94) with hh18|hh18
                  ·linarith only[bad,h19,h2,h21,h3,h31,h42,h45,h53,h54,hh13,hh16,hh17,hh18]
                  ·rcases lt_or_ge (g/32) (5) with hh19|hh19
                   ·linarith only[bad,h13,h2,h20,h30,h31,h32,h35,h43,h52,h53,h54,h9,hh17,hh18,hh19,hh2,hh8]
                   ·rcases lt_or_ge i (1) with hh20|hh20
                    ·rcases h36 with h36|h36
                     ·rcases lt_or_ge ((k-r+w+e)/4) (54) with hh22|hh22
                      ·linarith only[h10,h13,h14,h18,h31,h42,h5,h51,h52,h55,hh19,hh20,hh22,hh8]
                      ·rcases lt_or_ge (g/64) (3) with hh23|hh23
                       ·linarith only[bad,h0,h14,h18,h19,h2,h21,h3,h30,h31,h32,h35,h36,h42,h52,h53,hh16,hh2,hh22,hh23]
                       ·linarith only[bad,h0,h10,h17,h19,h2,h21,h30,h35,h36,h45,h46,h51,h53,hh23]
                     ·linarith only[bad,h10,h13,h19,h2,h30,h31,h32,h35,h36,h42,h51,h52,h55,hh16,hh19,hh2,hh20]
                    ·linarith only[bad,h13,h19,h2,h3,h30,h31,h42,h45,h53,h6,hh16,hh19,hh20]
             ·linarith only[h0,h10,h2,h20,h31,h32,h33,h42,h51,h55,hh2,hh8]
          ·linarith only[bad,h0,h14,h18,h19,h2,h3,h30,h31,h32,h33,h42,h45,h5,h52,h9,hh2,hh6,hh8]
       ·rcases lt_or_ge (g/64) (1) with hh6|hh6
        ·linarith only[h21,h26,h30,hh6]
        ·linarith only[bad,h0,h10,h19,h2,h21,h32,h35,h42,h45,h49,h52,h55,h9,hh2,hh3,hh6]
      ·rcases h49 with h49|h49|h49
       ·linarith only[h26,h49]
       ·linarith only[bad,h19,h2,h3,h30,h32,h33,h35,h43,h45,h46,h49,h53,h55,h9,hh2]
       ·linarith only[bad,h19,h2,h30,h32,h33,h43,h45,h46,h49,h5,h53,h55,h9,hh2,hh3]
    ·rcases lt_or_ge (g/64) (1) with hh3|hh3
     ·linarith only[h21,h26,h30,hh3]
     ·rcases lt_or_ge r (44) with hh4|hh4
      ·linarith only[bad,h0,h19,h2,h21,h26,h3,h32,h34,h42,h52,h54,h6,hh2,hh3,hh4]
      ·rcases h49 with h49|h49|h49
       ·linarith only[h26,h49]
       ·rcases h36 with h36|h36
        ·linarith only[bad,h0,h19,h2,h30,h32,h35,h36,h42,h45,h46,h49,h52,h54,h9,hh2]
        ·rcases lt_or_ge (3*r-2*g-a+i-4*v) (2) with hh9|hh9
         ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh10|hh10
          ·linarith only[bad,h0,h19,h2,h30,h31,h32,h33,h35,h43,h46,h49,h52,h54,h6,hh10,hh2]
          ·linarith only[bad,h0,h19,h2,h30,h31,h36,h42,h45,h49,h52,h54,hh10,hh9]
         ·linarith only[bad,h0,h19,h2,h3,h30,h32,h33,h35,h42,h45,h49,h52,h6,hh2,hh9]
       ·linarith only[bad,h0,h19,h2,h21,h32,h34,h42,h45,h46,h49,h53,h6,hh2,hh3,hh4]
   ·linarith only[h23,h26]
  ·linarith only[bad,h0,h10,h14,h19,h2,h23,h24,h29,h3,h45,h5,h52,h9]
  ·rcases h36 with h36|h36
   ·rcases h40 with h40|h40
    ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh3|hh3
     ·linarith only[h18,h23,hh3]
     ·rcases h26 with h26|h26
      ·rcases lt_or_ge ((k-r+w)/2) (42) with hh5|hh5
       ·linarith only[bad,h0,h10,h14,h16,h19,h2,h26,h3,h30,h35,h36,h45,h52,h9,hh5]
       ·rcases lt_or_ge (g/64) (1) with hh6|hh6
        ·linarith only[h21,h26,h30,hh6]
        ·rcases lt_or_ge ((r-e)/2) (22) with hh7|hh7
         ·linarith only[bad,h0,h10,h12,h2,h21,h26,h35,h36,h40,h42,h46,h53,h9,hh6,hh7]
         ·rcases h49 with h49|h49|h49
          ·linarith only[h26,h49]
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·rcases lt_or_ge r (65) with hh10|hh10
            ·linarith only[h40,h42,h49,hh10,hh9]
            ·rcases lt_or_ge (3*r-2*g-a+i-4*v) (2) with hh11|hh11
             ·rcases lt_or_ge k (65) with hh12|hh12
              ·linarith only[h2,h42,h52,h9,hh10,hh11,hh12,hh9]
              ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh13|hh13
               ·rcases h55 with h55|h55
                ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh15|hh15
                 ·linarith only[h10,h2,h20,h31,h32,h33,h40,h55,hh13,hh15,hh9]
                 ·linarith only[bad,h0,h19,h2,h30,h31,h32,h35,h36,h52,h54,h55,h6,h9,hh12,hh13,hh15]
                ·linarith only[bad,h0,h2,h30,h31,h35,h36,h43,h46,h52,h54,h55,h9,hh10,hh13]
               ·linarith only[bad,h0,h19,h2,h3,h30,h31,h35,h36,h42,h45,h54,h9,hh12,hh13]
             ·linarith only[bad,h0,h10,h19,h2,h3,h30,h35,h36,h42,h45,h52,h9,hh10,hh11]
           ·linarith only[bad,h10,h19,h2,h30,h35,h36,h40,h42,h45,h46,h49,h53,h9,hh9]
          ·linarith only[bad,h0,h12,h14,h15,h19,h2,h21,h45,h49,h5,h53,hh5,hh6,hh7]
      ·rcases h41 with h41|h41|h41
       ·rcases lt_or_ge k (22) with hh7|hh7
        ·linarith only[bad,h14,h18,h2,h29,h30,h35,h36,h41,h42,h53,h54,h9,hh3,hh7]
        ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh10|hh10
         ·linarith only[bad,h10,h14,h18,h19,h2,h26,h30,h32,h35,h36,h41,h42,h52,h53,h6,hh10,hh3]
         ·rcases h25 with h25|h25
          ·linarith only[bad,h0,h14,h18,h19,h2,h25,h26,h30,h32,h35,h36,h42,h52,h54,hh10,hh3,hh7]
          ·linarith only[bad,h0,h19,h2,h25,h29,h30,h32,h35,h36,h42,h46,h52,h54,h9,hh10]
       ·linarith only[bad,h14,h18,h2,h26,h3,h30,h35,h36,h41,h53,h54,h6,hh3]
       ·linarith only[h26,h41]
    ·rcases lt_or_ge r (43) with hh3|hh3
     ·linarith only[h10,h3,h4,h40,h46,hh3]
     ·rcases lt_or_ge (g/64) (1) with hh4|hh4
      ·linarith only[h21,h30,h40,hh4]
      ·rcases h49 with h49|h49|h49
       ·linarith only[h40,h49]
       ·rcases lt_or_ge (3*r-2*g-a+i-4*v) (2) with hh7|hh7
        ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh8|hh8
         ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (0) with hh10|hh10
          ·linarith only[bad,h10,h2,h20,h3,h30,h31,h32,h33,h35,h43,h46,h49,h53,h9,hh10,hh8]
          ·rcases lt_or_ge a (1) with hh11|hh11
           ·rcases lt_or_ge e (1) with hh12|hh12
            ·linarith only[bad,h0,h19,h2,h3,h30,h32,h36,h42,h48,h49,h52,hh10,hh11,hh12]
            ·rcases lt_or_ge (k-r+w) (128) with hh13|hh13
             ·linarith only[bad,h0,h10,h14,h2,h30,h35,h36,h42,h49,h52,h9,hh12,hh13,hh7]
             ·rcases lt_or_ge ((k-r+w)/2) (64) with hh14|hh14
              ·linarith only[h16,hh13,hh14]
              ·rcases h51 with h51|h51
               ·rcases lt_or_ge (3*r-2*g-a+i-4*v) (1) with hh16|hh16
                ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh17|hh17
                 ·linarith only[h0,h10,h31,h43,h6,hh17]
                 ·linarith only[bad,h19,h2,h3,h30,h31,h32,h36,h42,h49,h54,hh10,hh11,hh12,hh16,hh17]
                ·linarith only[bad,h0,h10,h14,h15,h2,h30,h35,h36,h42,h51,h52,h9,hh12,hh14,hh16]
               ·rcases lt_or_ge r (65) with hh16|hh16
                ·linarith only[h49,h51,hh16]
                ·rcases h55 with h55|h55
                 ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) (1) with hh18|hh18
                  ·linarith only[h0,h2,h20,h38,h42,h51,h55,hh11,hh18]
                  ·linarith only[bad,h0,h10,h19,h2,h30,h35,h36,h38,h42,h51,h52,hh12,hh16,hh18,hh7]
                 ·linarith only[h55,hh11]
           ·linarith only[bad,h0,h2,h30,h31,h35,h36,h43,h46,h49,h52,h54,h9,hh11,hh8]
         ·linarith only[bad,h0,h19,h2,h3,h30,h31,h35,h36,h42,h45,h49,h54,h9,hh8]
        ·linarith only[bad,h0,h10,h19,h2,h3,h30,h35,h36,h42,h45,h49,h52,h9,hh7]
       ·rcases h25 with h25|h25
        ·linarith only[bad,h0,h19,h2,h21,h25,h35,h36,h45,h49,h53,h9,hh3,hh4]
        ·linarith only[bad,h0,h10,h2,h21,h25,h35,h36,h46,h49,h53,h9,hh3,hh4]
   ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh2|hh2
    ·linarith only[h18,h23,hh2]
    ·rcases h26 with h26|h26
     ·rcases lt_or_ge (g/64) (1) with hh4|hh4
      ·linarith only[h21,h26,h30,hh4]
      ·rcases lt_or_ge ((k-r+w)/2) (42) with hh5|hh5
       ·linarith only[bad,h0,h10,h14,h16,h19,h2,h21,h26,h3,h45,h52,h6,h9,hh4,hh5]
       ·rcases lt_or_ge (k-r+w) (85) with hh6|hh6
        ·linarith only[bad,h0,h10,h14,h15,h2,h21,h26,h3,h52,h6,h9,hh4,hh5,hh6]
        ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh7|hh7
         ·linarith only[h18,h36,hh6,hh7]
         ·rcases h49 with h49|h49|h49
          ·linarith only[h26,h49]
          ·rcases lt_or_ge ((r-e)/2) (32) with hh12|hh12
           ·linarith only[h10,h12,h3,h4,h46,h49,h6,hh12]
           ·rcases lt_or_ge g (97) with hh13|hh13
            ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh14|hh14
             ·linarith only[h0,h10,h31,h43,h6,hh14]
             ·rcases lt_or_ge i (1) with hh15|hh15
              ·rcases lt_or_ge r (66) with hh17|hh17
               ·rcases lt_or_ge v (1) with hh18|hh18
                ·rcases lt_or_ge k (65) with hh19|hh19
                 ·linarith only[bad,h0,h12,h19,h2,h30,h36,h45,h9,hh12,hh13,hh18,hh19]
                 ·linarith only[bad,h0,h12,h2,h30,h34,h35,h36,h54,hh12,hh13,hh18,hh19]
                ·linarith only[h31,h36,h42,h49,hh14,hh15,hh17,hh18]
               ·linarith only[bad,h0,h19,h2,h30,h4,h45,h53,h6,hh13,hh17]
              ·linarith only[bad,h12,h19,h2,h30,h36,h4,h45,h53,hh12,hh13,hh15]
            ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) (2) with hh14|hh14
             ·rcases lt_or_ge ((k-r+w)/2) (64) with hh15|hh15
              ·linarith only[bad,h0,h10,h14,h16,h19,h2,h30,h38,h42,h45,h52,h6,h9,hh13,hh14,hh15]
              ·rcases lt_or_ge ((k-r+w+e)/4) (33) with hh16|hh16
               ·linarith only[bad,h0,h10,h14,h15,h18,h2,h3,h30,h36,h52,h9,hh13,hh15,hh16]
               ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh17|hh17
                ·linarith only[h0,h10,h31,h43,h6,hh17]
                ·rcases lt_or_ge w (131) with hh18|hh18
                 ·linarith only[bad,h0,h14,h17,h18,h2,h30,h31,h33,h35,h42,h53,h54,hh16,hh17,hh18]
                 ·rcases lt_or_ge (g/32) (4) with hh19|hh19
                  ·linarith only[bad,h0,h13,h19,h2,h30,h45,h53,h54,h6,hh18,hh19]
                  ·rcases lt_or_ge (g/64) (2) with hh20|hh20
                   ·linarith only[h13,h21,h30,hh19,hh20]
                   ·rcases lt_or_ge r (90) with hh21|hh21
                    ·linarith only[bad,h0,h19,h2,h21,h3,h31,h42,h45,h54,h6,hh17,hh20,hh21]
                    ·rcases lt_or_ge ((r-e)/2) (45) with hh22|hh22
                     ·linarith only[h12,h6,hh21,hh22]
                     ·rcases lt_or_ge k (91) with hh23|hh23
                      ·linarith only[bad,h0,h10,h12,h19,h2,h21,h3,h36,h45,h52,h9,hh20,hh22,hh23]
                      ·rcases lt_or_ge (g/32) (5) with hh24|hh24
                       ·linarith only[bad,h0,h12,h13,h17,h19,h2,h21,h31,h42,h45,h53,hh17,hh20,hh22,hh23,hh24]
                       ·rcases lt_or_ge D (0) with hh25|hh25
                        ·rcases lt_or_ge r (107) with hh26|hh26
                         ·linarith only[bad,h13,h19,h2,h3,h30,h31,h36,h42,h45,h53,hh17,hh24,hh26]
                         ·rcases lt_or_ge i (1) with hh27|hh27
                          ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh28|hh28
                           ·linarith only[h10,h2,h20,h31,h32,h35,h36,hh17,hh25,hh27,hh28]
                           ·rcases h55 with h55|h55
                            ·linarith only[bad,h0,h13,h17,h19,h2,h30,h32,h33,h42,h45,h52,h54,h55,h6,hh24,hh28]
                            ·linarith only[bad,h0,h17,h19,h2,h3,h30,h32,h33,h42,h52,h54,h55,h6,hh26,hh28]
                          ·linarith only[bad,h19,h2,h3,h30,h31,h42,h45,h53,h6,hh17,hh26,hh27]
                        ·linarith only[bad,h0,h13,h2,h3,h30,h31,h42,h54,h6,h9,hh17,hh24,hh25]
             ·linarith only[bad,h0,h10,h12,h19,h2,h3,h30,h33,h34,h35,h38,h42,h48,h54,hh12,hh14]
          ·linarith only[bad,h0,h14,h18,h2,h21,h33,h35,h48,h49,h53,h54,h6,hh4,hh7]
     ·rcases h40 with h40|h40
      ·rcases lt_or_ge r (22) with hh6|hh6
       ·linarith only[bad,h14,h18,h2,h24,h29,h3,h34,h35,h40,h42,h53,h6,hh2,hh6]
       ·rcases lt_or_ge ((r-e)/2) (11) with hh7|hh7
        ·linarith only[h12,h6,hh6,hh7]
        ·rcases h55 with h55|h55
         ·linarith only[bad,h0,h12,h19,h2,h26,h30,h36,h45,h54,h55,hh7]
         ·linarith only[bad,h0,h12,h14,h18,h2,h26,h30,h34,h35,h36,h52,h53,h55,hh2,hh7]
      ·linarith only[h26,h40]
end ProximityPrize.SubmissionBinaryLower.T60
