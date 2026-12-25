import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem z5_ratio67 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (hc:c=g-g%64) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%16-2*e ≤ y) :
  0  ≤  336*k+505*r-207*e-183*w-317*g+857*i+227*b-1018*v+298*D+1*c+19*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h14 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h18 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h23 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h24 : 0 ≤ y+2*((k-r+w)+e-2*((k-r+w+e)/2)) := by clear * - yl ord zd;omega
  have h25 : 0 ≤ y+2 := by clear * - yl;omega
  have h26 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h27 : 0 ≤ r+i-w := by clear * - wi;omega
  have h29 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 iv ii;omega
  have h31 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  have h32 : 0 ≤ c := by clear * - hc gd g0;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(336*k+505*r-207*e-183*w-317*g+857*i+227*b-1018*v+298*D+1*c+19*y) := by clear * - bad64;omega
  rcases h29 with h29|h29
  ·rcases lt_or_ge k (1) with hh1|hh1
   ·rcases h31 with h31|h31
    ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh4|hh4
     ·linarith only[bad,h0,h14,h2,h23,h25,h26,h29,h31,h32,h5,h7,h8,hh4]
     ·linarith only[bad,h11,h14,h2,h24,h26,h27,h29,h31,h32,h7,h9,hh1,hh4]
    ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh4|hh4
     ·linarith only[bad,h0,h11,h14,h17,h18,h2,h25,h26,h29,h32,h7,h8,hh4]
     ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh5|hh5
      ·linarith only[h18,h23,hh4,hh5]
      ·linarith only[bad,h0,h11,h14,h2,h23,h24,h26,h29,h31,h32,h9,hh5]
   ·linarith only[bad,h0,h11,h17,h2,h25,h26,h27,h29,h32,h7,hh1]
  ·linarith only[bad,h0,h17,h2,h25,h26,h29,h32,h4,h6,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h25 : 0 ≤ y+2 := by clear * - yl;omega
  have h26 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h31 : 0 ≤ c := by clear * - hc gd ge;omega
  have h33 : 0 ≤ r-g := by clear * - gr;omega
  have h37 : 0 ≤ 2*r+i-w := by clear * - wc;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(336*k+505*r-207*e-183*w-317*g+857*i+227*b-1018*v+298*D+1*c+19*y) := by clear * - bad64;omega
  linarith only[bad,h0,h17,h2,h25,h26,h31,h33,h37,h4,h6,h9]
 ·have near:=ny un np (by omega)
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h21 : 0 ≤ c-64*(g/64) ∧ 0 ≤ -(c-64*(g/64)) := by clear * - hc;omega
  have h26 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h27 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve iv ii;omega
  have h28 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by clear * - gd ge;omega
  have h31 : 0 ≤ c := by clear * - hc gd ge;omega
  have h32 : 0 ≤ c-g+32 := by clear * - hc gd;omega
  have h33 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h36 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h38 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr iv ii;omega
  have h39 : 0 ≤ n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 np;omega
  have h40 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h42 : 0 ≤ 16*(n/16)-g+16*r+16*i := by clear * - near nv0 an kn ki rn ii gd ge np;omega
  have h43 : 0 ≤ 16*(n/16)-g+16*i+16*(r-e) := by clear * - near nv0 an kn ki rn ii gd er en eu ge np;omega
  have h46 : 0 ≤ n-16*(n/16) ∧ 0 ≤ 15-n+16*(n/16) := by omega
  have h47 : 0 ≤ y+2*e-16*(n/16) := by clear * - near;omega
  have h48 : 0 ≤ y+2*e-n+15 := by clear * - near;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(336*k+505*r-207*e-183*w-317*g+857*i+227*b-1018*v+298*D+1*c+19*y) := by clear * - bad64;omega
  rcases h27 with h27|h27
  ·rcases h39 with h39|h39
   ·linarith only[bad,h0,h10,h11,h2,h26,h27,h31,h33,h39,h40,h48,h6,h9]
   ·rcases lt_or_ge w (1) with hh4|hh4
    ·linarith only[bad,h11,h2,h27,h31,h36,h40,h42,h43,h47,h9,hh4]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
     ·rcases lt_or_ge n (32) with hh6|hh6
      ·rcases lt_or_ge k (0) with hh7|hh7
       ·linarith only[h2,h26,h3,h36,h39,h4,h9,hh6,hh7]
       ·linarith only[bad,h12,h2,h26,h27,h31,h36,h39,h40,h43,h47,h6,hh5,hh6,hh7]
      ·rcases lt_or_ge (n/16) (2) with hh7|hh7
       ·linarith only[h46,hh6,hh7]
       ·rcases lt_or_ge i (1) with hh9|hh9
        ·linarith only[h12,h3,h33,h6,hh4,hh5,hh9]
        ·rcases lt_or_ge w (2) with hh10|hh10
         ·rcases h28 with h28|h28
          ·rcases lt_or_ge e (1) with hh12|hh12
           ·rcases lt_or_ge (g/64) (1) with hh13|hh13
            ·linarith only[h21,h28,h32,hh13]
            ·rcases lt_or_ge (n/16) (4) with hh15|hh15
             ·linarith only[h12,h28,h3,h39,h4,h46,hh12,hh15,hh5]
             ·rcases lt_or_ge g (70) with hh16|hh16
              ·linarith only[bad,h11,h2,h21,h27,h33,h40,h47,h9,hh12,hh13,hh15,hh16,hh4]
              ·rcases lt_or_ge (g/32) (3) with hh17|hh17
               ·linarith only[h13,hh16,hh17]
               ·rcases lt_or_ge n (96) with hh18|hh18
                ·linarith only[h12,h13,h3,h39,h4,hh12,hh17,hh18,hh5]
                ·rcases lt_or_ge (n/16) (6) with hh19|hh19
                 ·linarith only[h46,hh18,hh19]
                 ·rcases lt_or_ge g (102) with hh20|hh20
                  ·linarith only[bad,h11,h2,h27,h32,h33,h40,h47,h9,hh12,hh19,hh20,hh4]
                  ·rcases lt_or_ge (g/32) (4) with hh21|hh21
                   ·linarith only[h13,hh20,hh21]
                   ·rcases lt_or_ge (g/64) (2) with hh22|hh22
                    ·linarith only[h13,h21,h32,hh21,hh22]
                    ·rcases lt_or_ge n (128) with hh23|hh23
                     ·linarith only[h12,h13,h3,h39,h4,hh12,hh21,hh23,hh5]
                     ·rcases lt_or_ge (n/16) (8) with hh24|hh24
                      ·linarith only[h46,hh23,hh24]
                      ·rcases lt_or_ge g (137) with hh25|hh25
                       ·linarith only[bad,h11,h2,h21,h27,h33,h40,h47,h9,hh12,hh22,hh24,hh25,hh4]
                       ·rcases lt_or_ge (g/32) (5) with hh26|hh26
                        ·linarith only[h13,hh25,hh26]
                        ·rcases lt_or_ge n (160) with hh27|hh27
                         ·linarith only[h12,h13,h3,h39,h4,hh12,hh26,hh27,hh5]
                         ·rcases lt_or_ge (n/16) (10) with hh28|hh28
                          ·linarith only[h46,hh27,hh28]
                          ·rcases lt_or_ge g (170) with hh29|hh29
                           ·linarith only[bad,h11,h2,h27,h32,h33,h40,h47,h9,hh12,hh28,hh29,hh4]
                           ·rcases lt_or_ge (g/32) (6) with hh30|hh30
                            ·linarith only[h13,hh29,hh30]
                            ·rcases lt_or_ge (g/64) (3) with hh31|hh31
                             ·linarith only[h13,h21,h32,hh30,hh31]
                             ·rcases lt_or_ge n (192) with hh32|hh32
                              ·linarith only[h12,h13,h3,h39,h4,hh12,hh30,hh32,hh5]
                              ·rcases lt_or_ge (n/16) (12) with hh33|hh33
                               ·linarith only[h46,hh32,hh33]
                               ·rcases lt_or_ge g (205) with hh34|hh34
                                ·linarith only[bad,h11,h2,h21,h27,h33,h40,h47,h9,hh12,hh31,hh33,hh34,hh4]
                                ·rcases lt_or_ge (g/32) (7) with hh35|hh35
                                 ·linarith only[h13,hh34,hh35]
                                 ·rcases lt_or_ge n (224) with hh36|hh36
                                  ·linarith only[h12,h13,h3,h39,h4,hh12,hh35,hh36,hh5]
                                  ·rcases lt_or_ge (n/16) (14) with hh37|hh37
                                   ·linarith only[h46,hh36,hh37]
                                   ·rcases lt_or_ge (g/64) (4) with hh38|hh38
                                    ·linarith only[bad,h11,h2,h21,h27,h32,h33,h40,h47,h9,hh12,hh37,hh38,hh4]
                                    ·linarith only[bad,h11,h2,h21,h27,h33,h39,h40,h48,h9,hh12,hh38,hh4]
           ·linarith only[bad,h11,h2,h27,h28,h32,h36,h40,h43,h47,hh10,hh12,hh9]
          ·linarith only[bad,h11,h2,h27,h28,h32,h36,h40,h47,h9,hh10,hh7,hh9]
         ·linarith only[h12,h3,h33,h4,h6,hh10,hh5]
     ·linarith only[bad,h0,h12,h2,h27,h31,h33,h39,h40,h48,h6,h9,hh5]
  ·rcases h38 with h38|h38
   ·rcases h39 with h39|h39
    ·linarith only[bad,h0,h10,h11,h2,h26,h31,h33,h38,h39,h40,h48,h6,h9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
     ·rcases lt_or_ge w (2) with hh7|hh7
      ·rcases lt_or_ge i (1) with hh8|hh8
       ·rcases lt_or_ge k (1) with hh9|hh9
        ·linarith only[h11,h2,h27,h3,h36,h9,hh8,hh9]
        ·linarith only[bad,h0,h12,h2,h31,h36,h38,h40,h43,h47,h6,hh6,hh9]
       ·linarith only[bad,h11,h2,h27,h31,h36,h38,h40,h43,h47,hh7,hh8]
      ·linarith only[h12,h3,h33,h4,h6,hh6,hh7]
     ·linarith only[bad,h0,h12,h2,h31,h33,h38,h39,h40,h48,h6,h9,hh6]
   ·rcases h39 with h39|h39
    ·linarith only[bad,h0,h10,h2,h26,h31,h33,h38,h39,h4,h40,h48,h6,h9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
     ·linarith only[h12,h38,h6,hh6]
     ·rcases lt_or_ge k (1) with hh7|hh7
      ·linarith only[bad,h12,h2,h31,h36,h39,h4,h40,h48,h6,h9,hh6,hh7]
      ·rcases lt_or_ge i (1) with hh8|hh8
       ·rcases lt_or_ge w (2) with hh9|hh9
        ·rcases lt_or_ge n (31) with hh10|hh10
         ·linarith only[bad,h0,h2,h26,h31,h36,h39,h4,h40,h48,h6,hh10,hh9]
         ·rcases lt_or_ge v (1) with hh11|hh11
          ·linarith only[bad,h0,h12,h2,h27,h32,h36,h39,h40,h48,hh10,hh11,hh6,hh9]
          ·rcases lt_or_ge k (3) with hh12|hh12
           ·linarith only[h12,h2,h27,h36,h9,hh11,hh12,hh6,hh8]
           ·linarith only[bad,h0,h12,h2,h32,h36,h39,h4,h40,h48,h6,hh10,hh12,hh6]
        ·linarith only[bad,h2,h31,h33,h39,h40,h48,h6,h9,hh7,hh8,hh9]
       ·linarith only[bad,h12,h2,h31,h36,h39,h4,h40,h48,h6,hh6,hh7,hh8]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by omega
  have h16 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h17 : 0 ≤ D+1 := by clear * - lo;omega
  have h18 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h19 : 0 ≤ (2*k-w+3*i-b-4*v)-2*k+w-3*i+b+4*v ∧ 0 ≤ -((2*k-w+3*i-b-4*v)-2*k+w-3*i+b+4*v) := by omega
  have h20 : 0 ≤ (2*k-w+3*i-b-4*v) := by clear * - so;omega
  have h21 : 0 ≤ c-64*(g/64) ∧ 0 ≤ -(c-64*(g/64)) := by clear * - hc;omega
  have h23 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h24 : 0 ≤ y+2*((k-r+w)+e-2*((k-r+w+e)/2)) := by clear * - yl ord zd;omega
  have h25 : 0 ≤ y+2 := by clear * - yl;omega
  have h26 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h27 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve iv ii;omega
  have h28 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by clear * - gd ge;omega
  have h31 : 0 ≤ c := by clear * - hc gd ge;omega
  have h32 : 0 ≤ c-g+32 := by clear * - hc gd;omega
  have h33 : 0 ≤ (3*r-2*g-a+i-4*v)+a+i-e-2*(((3*r-2*g-a+i-4*v)+a+i-e)/2) ∧ 0 ≤ -(3*r-2*g-a+i-4*v)-a-i+e+2*(((3*r-2*g-a+i-4*v)+a+i-e)/2) := by clear * - wm er;omega
  have h34 : 0 ≤ (2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e-2*((k-r+w+e)%2)-8*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) ∧ 0 ≤ -(2*k-w+3*i-b-4*v)-(3*r-2*g-a+i-4*v)-b-4*a+4*i-2*e+2*((k-r+w+e)%2)+8*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) := by clear * - ord zz wm so gd er tw;omega
  have h35 : 0 ≤ ((k-r+w+e)%2) ∧ 0 ≤ 1-((k-r+w+e)%2) := by omega
  have h36 : 0 ≤ D+e+((k-r+w+e)%2) := by clear * - lo ord zz en eu;omega
  have h37 : 0 ≤ D+2-((k-r+w+e)%2)-e := by clear * - lo ord zz en eu;omega
  have h38 : 0 ≤ D+((k-r+w+e)%2)-e ∨ 0 ≤ e-1 := by clear * - lo ord zz en eu;omega
  have h40 : 0 ≤ (2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b-2*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) ∧ 0 ≤ -(2*k-w+3*i-b-4*v)-(3*r-2*g-a+i-4*v)-b+2*(((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) := by clear * - wm;omega
  have h44 : 0 ≤ y+2*((k-r+w+e)%2) := by clear * - yl ord zz;omega
  have h45 : 0 ≤ (3*r-2*g-a+i-4*v)-3*r+2*g+a-i+4*v ∧ 0 ≤ -((3*r-2*g-a+i-4*v)-3*r+2*g+a-i+4*v) := by omega
  have h46 : 0 ≤ (3*r-2*g-a+i-4*v) := by clear * - wm wv ii vn;omega
  have h48 : 0 ≤ 2*D+2+(2*k-w+3*i-b-4*v) := by clear * - lo so;omega
  have h49 : 0 ≤ 3*r-2*g+i-a-4*v := by clear * - wm wv ii vn;omega
  have h51 : 0 ≤ 3*r-2*g+2*i := by clear * - wm wv an vn ii vn;omega
  have h52 : 0 ≤ 32-g ∨ 0 ≤ g-96 ∨ 0 ≤ g-64 ∧ 0 ≤ 64-g := by clear * - gd ge;omega
  have h55 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h56 : 0 ≤ 2*r+i-4*v-w := by clear * - wv ii vn;omega
  have h57 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h58 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va iv ii;omega
  by_contra! bad64
  have bad : 0 ≤ -1-(336*k+505*r-207*e-183*w-317*g+857*i+227*b-1018*v+298*D+1*c+19*y) := by clear * - bad64;omega
  rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (0) with hh0|hh0
  ·linarith only[h10,h2,h20,h3,h34,h35,h4,h46,h5,hh0]
  ·rcases lt_or_ge ((r-e)/2) (11) with hh1|hh1
   ·linarith only[bad,h10,h12,h19,h2,h26,h3,h31,h34,h35,h37,h44,h45,h49,h56,h6,hh0,hh1]
   ·rcases h27 with h27|h27
    ·rcases h28 with h28|h28
     ·rcases lt_or_ge r (43) with hh4|hh4
      ·linarith only[h10,h28,h3,h4,h49,hh4]
      ·rcases h38 with h38|h38
       ·rcases lt_or_ge (g/64) (1) with hh6|hh6
        ·linarith only[h21,h28,h32,hh6]
        ·rcases h52 with h52|h52|h52
         ·linarith only[h28,h52]
         ·rcases lt_or_ge ((k-r+w+e)%2) (1) with hh8|hh8
          ·linarith only[bad,h0,h10,h2,h32,h36,h38,h44,h49,h51,h52,h56,h9,hh8]
          ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) (1) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (32) with hh10|hh10
            ·linarith only[h12,h34,h40,h52,h55,h57,h6,hh0,hh10,hh8,hh9]
            ·rcases lt_or_ge w (129) with hh11|hh11
             ·linarith only[h0,h12,h2,h20,h27,h34,h40,h45,h52,h55,hh0,hh10,hh11,hh8,hh9]
             ·rcases lt_or_ge i (1) with hh12|hh12
              ·rcases lt_or_ge r (65) with hh13|hh13
               ·linarith only[h3,h56,hh11,hh12,hh13]
               ·rcases lt_or_ge ((k-r+w)/2) (65) with hh14|hh14
                ·linarith only[h14,h16,h2,h20,h27,h40,h45,h55,h9,hh13,hh14,hh9]
                ·rcases lt_or_ge ((k-r+w+e)/4) (33) with hh15|hh15
                 ·linarith only[h16,h18,h5,hh14,hh15]
                 ·rcases lt_or_ge ((k-r+w+e)/2) (66) with hh16|hh16
                  ·linarith only[h18,h23,hh15,hh16]
                  ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh17|hh17
                   ·linarith only[h0,h10,h33,h46,h6,hh17]
                   ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh19|hh19
                    ·rcases lt_or_ge e (1) with hh20|hh20
                     ·linarith only[h0,h33,h34,h40,h46,hh0,hh19,hh20,hh8,hh9]
                     ·linarith only[h2,h20,h27,h33,h40,h45,h55,h57,hh12,hh17,hh20,hh9]
                    ·linarith only[bad,h14,h2,h20,h24,h25,h27,h32,h33,h40,h48,h5,h55,h57,h9,hh12,hh16,hh19,hh9]
              ·linarith only[bad,h19,h2,h3,h32,h34,h37,h38,h44,h45,h48,h49,h52,h56,h9,hh0,hh12]
           ·linarith only[bad,h0,h10,h17,h19,h2,h25,h3,h32,h37,h38,h40,h45,h51,h52,h55,hh9]
         ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh9|hh9
          ·rcases lt_or_ge k (43) with hh10|hh10
           ·linarith only[bad,h10,h19,h2,h21,h33,h34,h38,h44,h45,h52,h55,h6,h9,hh0,hh10,hh4,hh6,hh9]
           ·linarith only[bad,h0,h2,h21,h25,h27,h33,h37,h38,h45,h52,h57,hh10,hh4,hh6,hh9]
          ·linarith only[bad,h0,h19,h2,h21,h25,h3,h33,h37,h38,h45,h48,h52,h57,h9,hh6,hh9]
       ·rcases lt_or_ge (g/64) (1) with hh6|hh6
        ·linarith only[h21,h28,h32,hh6]
        ·rcases h52 with h52|h52|h52
         ·linarith only[h28,h52]
         ·rcases lt_or_ge ((r-e)/2) (32) with hh8|hh8
          ·linarith only[h10,h12,h3,h4,h49,h52,h6,hh8]
          ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh9|hh9
           ·rcases lt_or_ge k (65) with hh10|hh10
            ·linarith only[h10,h12,h19,h2,h33,h34,h35,h38,h45,h55,h9,hh0,hh10,hh8,hh9]
            ·rcases lt_or_ge ((k-r+w+e)/2) (66) with hh11|hh11
             ·rcases lt_or_ge ((k-r+w+e)/4) (33) with hh13|hh13
              ·linarith only[h0,h10,h12,h14,h18,h27,h33,h38,h45,h55,hh10,hh13,hh8,hh9]
              ·linarith only[h18,h23,hh11,hh13]
             ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (2) with hh12|hh12
              ·rcases lt_or_ge b (1) with hh13|hh13
               ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh22|hh22
                ·rcases lt_or_ge i (1) with hh23|hh23
                 ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh24|hh24
                  ·linarith only[h0,h10,h33,h46,h6,hh24]
                  ·linarith only[h10,h2,h20,h33,h34,h35,h38,hh22,hh23,hh24]
                 ·linarith only[h33,h34,h35,h46,h6,hh0,hh12,hh13,hh23,hh9]
                ·linarith only[h0,h1,h27,h33,h34,h35,h45,h55,h57,h6,hh12,hh22,hh9]
               ·linarith only[bad,h1,h19,h3,h32,h34,h35,h37,h44,h45,h48,h49,h56,h6,hh0,hh10,hh13]
              ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh13|hh13
               ·linarith only[bad,h10,h14,h19,h2,h24,h3,h32,h34,h36,h37,h38,h44,h46,h49,h56,hh11,hh12,hh13]
               ·linarith only[bad,h0,h14,h17,h19,h2,h24,h27,h32,h34,h35,h37,h44,h45,h55,h57,hh11,hh12,hh13]
           ·linarith only[bad,h0,h19,h2,h3,h32,h33,h37,h38,h44,h45,h48,h52,h57,h9,hh9]
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) (1) with hh9|hh9
           ·linarith only[h2,h20,h27,h38,h40,h45,h52,h55,h57,hh4,hh9]
           ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh10|hh10
            ·linarith only[bad,h10,h19,h2,h21,h25,h3,h34,h37,h38,h40,h45,h52,h55,hh10,hh4,hh6,hh8,hh9]
            ·linarith only[bad,h0,h17,h19,h2,h21,h3,h34,h35,h40,h44,h45,h52,h55,h57,h6,hh10,hh6,hh9]
          ·linarith only[bad,h19,h2,h21,h27,h37,h44,h48,h52,h57,h6,h9,hh4,hh6,hh8]
     ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh4|hh4
      ·linarith only[bad,h0,h10,h12,h14,h18,h19,h2,h27,h31,h34,h36,h44,h45,h48,h55,h9,hh0,hh1,hh4]
      ·linarith only[bad,h0,h12,h14,h18,h2,h25,h27,h28,h32,h36,h37,h5,h57,hh1,hh4]
    ·rcases h28 with h28|h28
     ·rcases lt_or_ge (g/64) (1) with hh4|hh4
      ·linarith only[h21,h28,h32,hh4]
      ·rcases lt_or_ge r (43) with hh5|hh5
       ·linarith only[h10,h28,h3,h4,h49,hh5]
       ·rcases h52 with h52|h52|h52
        ·linarith only[h28,h52]
        ·rcases lt_or_ge ((r-e)/2) (32) with hh7|hh7
         ·linarith only[h10,h12,h3,h4,h49,h52,h6,hh7]
         ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (1) with hh8|hh8
          ·rcases lt_or_ge k (65) with hh9|hh9
           ·linarith only[h10,h12,h19,h2,h27,h33,h34,h35,h45,h55,h9,hh0,hh7,hh8,hh9]
           ·rcases lt_or_ge ((k-r+w+e)/2) (66) with hh10|hh10
            ·rcases lt_or_ge ((k-r+w+e)/4) (33) with hh12|hh12
             ·rcases h58 with h58|h58
              ·linarith only[h0,h10,h12,h14,h18,h27,h33,h45,h55,h58,hh12,hh7,hh8,hh9]
              ·rcases lt_or_ge v (1) with hh14|hh14
               ·linarith only[h0,h12,h14,h18,h27,h33,h45,h55,h58,hh12,hh14,hh7,hh8,hh9]
               ·linarith only[bad,h0,h19,h2,h32,h37,h44,h48,h49,h52,h56,h58,h6,h9,hh14]
             ·linarith only[h18,h23,hh10,hh12]
            ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (2) with hh11|hh11
             ·rcases lt_or_ge b (1) with hh12|hh12
              ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh13|hh13
               ·rcases lt_or_ge i (1) with hh17|hh17
                ·rcases lt_or_ge (((3*r-2*g-a+i-4*v)+a+i-e)/2) (0) with hh18|hh18
                 ·linarith only[h0,h10,h33,h46,h6,hh18]
                 ·linarith only[h10,h2,h20,h27,h33,h34,h35,hh13,hh17,hh18]
                ·linarith only[h33,h34,h35,h46,h6,hh0,hh11,hh12,hh17,hh8]
               ·linarith only[h0,h1,h33,h34,h35,h46,h6,hh11,hh13,hh8]
              ·linarith only[bad,h1,h19,h3,h32,h34,h35,h37,h44,h45,h48,h49,h56,h6,hh0,hh12,hh9]
             ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh12|hh12
              ·linarith only[bad,h10,h14,h17,h19,h2,h24,h27,h3,h32,h34,h37,h44,h46,h49,h56,hh10,hh11,hh12]
              ·linarith only[bad,h0,h14,h19,h2,h24,h32,h34,h36,h37,h44,h45,h49,h55,h57,h6,hh10,hh11,hh12]
          ·linarith only[bad,h0,h19,h2,h27,h3,h32,h33,h37,h44,h45,h48,h52,h57,h9,hh8]
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·rcases h58 with h58|h58
          ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b)/2) (1) with hh9|hh9
           ·linarith only[h2,h20,h27,h40,h45,h52,h55,h57,h58,hh5,hh9]
           ·rcases lt_or_ge (((2*k-w+3*i-b-4*v)+(3*r-2*g-a+i-4*v)+b+4*a-4*i+2*e)/8) (1) with hh10|hh10
            ·linarith only[bad,h10,h19,h2,h21,h25,h27,h3,h34,h37,h40,h45,h52,h55,hh10,hh4,hh5,hh7,hh9]
            ·linarith only[bad,h0,h17,h19,h2,h21,h3,h34,h35,h40,h44,h45,h52,h55,h57,h6,hh10,hh4,hh9]
          ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh9|hh9
           ·linarith only[bad,h0,h14,h18,h19,h2,h21,h27,h28,h3,h37,h44,h48,h55,h58,h9,hh4,hh9]
           ·linarith only[bad,h0,h14,h17,h18,h2,h21,h37,h44,h49,h52,h56,h57,h58,h6,hh4,hh9]
         ·linarith only[bad,h19,h2,h21,h37,h4,h44,h48,h52,h57,h6,h9,hh4,hh5,hh7]
     ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh4|hh4
      ·linarith only[bad,h0,h10,h12,h14,h18,h19,h2,h26,h27,h31,h37,h44,h48,h55,h9,hh1,hh4]
      ·linarith only[bad,h0,h12,h14,h18,h19,h2,h27,h28,h32,h37,h44,h48,h56,h9,hh1,hh4]
end ProximityPrize.SubmissionBinaryLower.T60
