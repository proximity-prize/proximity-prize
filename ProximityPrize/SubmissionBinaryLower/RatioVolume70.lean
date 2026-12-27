import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem ratio70_vol (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (ck:2*c≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0) :
  0 ≤ 2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h31 : 0 ≤ r+i-w := by clear * - wi;omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
  rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
  ·rcases lt_or_ge (((k-r+w+e)/2)) (-1) with hh2|hh2
   ·linarith only[bad,h0,h11,h16,h19,h2,h27,h29,h30,h7,h8,h9,hh2]
   ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh3|hh3
    ·linarith only[bad,h0,h11,h16,h19,h2,h20,h28,h30,h7,h8,h9,hh2,hh3]
    ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh4|hh4
     ·linarith only[h20,h27,hh3,hh4]
     ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh5|hh5
      ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (2) with hh6|hh6
       ·rcases lt_or_ge ((k-r+w)/2) (0) with hh7|hh7
        ·linarith only[bad,h0,h11,h16,h18,h19,h2,h28,h3,h30,h6,h9,hh4,hh7]
        ·rcases h33 with h33|h33
         ·rcases lt_or_ge (k+i) (1) with hh9|hh9
          ·linarith only[bad,h0,h11,h16,h17,h2,h28,h3,h30,h31,h9,hh4,hh7,hh9]
          ·linarith only[bad,h1,h11,h16,h19,h20,h29,h30,h31,h33,hh5,hh6,hh9]
         ·linarith only[h12,h33,h6,hh1]
       ·linarith only[bad,h0,h11,h16,h19,h2,h20,h29,h3,h30,h31,hh5,hh6]
      ·linarith only[bad,h0,h11,h16,h19,h2,h20,h29,h30,h31,h6,h9,hh5]
  ·linarith only[bad,h0,h12,h19,h2,h29,h3,h30,h31,h6,h9,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h33 : 0 ≤ r-g := by clear * - gr;omega
  have h37 : 0 ≤ 2*r+i-w := by clear * - wc;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
  linarith only[bad,h0,h19,h2,h29,h3,h30,h33,h37,h6,h9]
 ·have near:=ny un np (by omega)
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h32 : 0 ≤ y-D+8 := by clear * - near;omega
  have h33 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h34 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h36 : 0 ≤ e-i := by clear * - no ge;omega
  have h37 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h39 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
  have h41 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h42 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h43 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
  have h44 : 0 ≤ D+1-n := by clear * - near;omega
  have h45 : 0 ≤ r+i-2 ∨ 0 ≤ D-g := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
  have h46 : 0 ≤ r+i-6 ∨ 0 ≤ D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
  have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h51 : 0 ≤ 3*k-r+3*i-4*v-b := by clear * - kn so;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
  rcases h43 with h43|h43
  ·linarith only[bad,h2,h3,h32,h34,h4,h42,h43,h44,h50,h51,h6]
  ·rcases lt_or_ge (y-g) (0) with hh6|hh6
   ·rcases h33 with h33|h33
    ·rcases h39 with h39|h39
     ·linarith only[bad,h0,h1,h11,h33,h34,h37,h39,h41,h50,hh6]
     ·linarith only[bad,h0,h1,h33,h34,h37,h39,h41,h42,h50,h6]
    ·rcases h45 with h45|h45
     ·rcases lt_or_ge (k+i) (1) with hh9|hh9
      ·linarith only[h2,h3,h36,h45,h50,h51,hh9]
      ·rcases h46 with h46|h46
       ·linarith only[bad,h2,h3,h33,h34,h36,h4,h42,h43,h44,h46,h51]
       ·rcases h39 with h39|h39
        ·linarith only[bad,h1,h33,h34,h36,h37,h39,h4,h41,h46,hh9]
        ·linarith only[bad,h33,h34,h36,h37,h39,h41,h42,h46,h9,hh9]
     ·linarith only[h33,h45,h5,hh6]
   ·linarith only[bad,h0,h1,h11,h3,h34,h41,h42,h50,h8,hh6]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h32 : 0 ≤ e-i := by clear * - no ge;omega
  have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
  rcases lt_or_ge (k+i) (21) with hh0|hh0
  ·linarith only[bad,h10,h19,h2,h29,h3,h30,h33,h4,h6,h9,hh0]
  ·rcases lt_or_ge (k+i) (22) with hh1|hh1
   ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh3|hh3
    ·rcases lt_or_ge ((r-e)/2) (11) with hh5|hh5
     ·linarith only[h10,h12,h16,h20,h3,h30,h33,h4,h6,hh0,hh3,hh5]
     ·rcases lt_or_ge ((g/32)) (2) with hh6|hh6
      ·linarith only[bad,h0,h10,h12,h13,h16,h19,h2,h20,h29,h33,h9,hh0,hh3,hh5,hh6]
      ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h4,h6,h9,hh1,hh6]
    ·linarith only[h16,h2,h20,h3,h34,h6,h9,hh1,hh3]
   ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh2|hh2
    ·linarith only[bad,h10,h16,h19,h2,h20,h29,h3,h33,h4,h6,h9,hh1,hh2]
    ·rcases lt_or_ge (((k-r+w+e)/2)) (22) with hh3|hh3
     ·linarith only[h20,h27,hh2,hh3]
     ·rcases lt_or_ge (r) (22) with hh5|hh5
      ·linarith only[bad,h1,h10,h16,h19,h28,h3,h33,h34,h4,h6,hh1,hh3,hh5]
      ·rcases lt_or_ge ((r-e)/2) (11) with hh6|hh6
       ·linarith only[h12,h6,hh5,hh6]
       ·rcases lt_or_ge ((g/32)) (2) with hh7|hh7
        ·linarith only[bad,h0,h12,h13,h16,h19,h2,h28,h29,h35,h6,h9,hh3,hh6,hh7]
        ·rcases lt_or_ge (r) (43) with hh8|hh8
         ·linarith only[h10,h13,h3,h33,h34,h4,hh7,hh8]
         ·rcases lt_or_ge (k+i) (43) with hh9|hh9
          ·rcases lt_or_ge (((k-r+w+e)/2)) (42) with hh11|hh11
           ·rcases lt_or_ge ((k-r+w+e)/4) (21) with hh12|hh12
            ·linarith only[bad,h10,h13,h16,h19,h2,h20,h29,h3,h33,h4,h6,h9,hh12,hh7]
            ·linarith only[h20,h27,hh11,hh12]
           ·linarith only[bad,h10,h16,h19,h2,h28,h3,h33,h4,h6,h9,hh11,hh8,hh9]
          ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (1) with hh10|hh10
           ·rcases lt_or_ge (v) (1) with hh11|hh11
            ·rcases lt_or_ge ((g/32)) (3) with hh12|hh12
             ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh13|hh13
              ·linarith only[bad,h1,h13,h16,h19,h20,h29,h32,h4,hh10,hh11,hh12,hh13,hh9]
              ·linarith only[bad,h1,h13,h16,h19,h20,h29,h35,h4,h6,hh10,hh11,hh12,hh13]
             ·rcases lt_or_ge (((k-r+w+e)/2)) (64) with hh13|hh13
              ·rcases lt_or_ge (k+i) (64) with hh14|hh14
               ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h4,h6,h9,hh12,hh14]
               ·linarith only[bad,h10,h16,h19,h2,h27,h29,h3,h33,h4,h6,h9,hh13,hh14]
              ·rcases lt_or_ge (k+i) (65) with hh14|hh14
               ·rcases lt_or_ge ((r-e)/2) (32) with hh15|hh15
                ·linarith only[h1,h12,h16,h27,h3,h34,h4,h6,hh10,hh13,hh15]
                ·linarith only[bad,h10,h12,h16,h19,h2,h28,h3,h33,h4,h6,h9,hh13,hh14,hh15]
               ·rcases lt_or_ge ((g/32)) (4) with hh15|hh15
                ·linarith only[bad,h1,h13,h19,h29,h35,h4,h6,hh10,hh11,hh14,hh15]
                ·rcases lt_or_ge (e) (1) with hh16|hh16
                 ·linarith only[bad,h10,h13,h19,h2,h29,h3,h32,h33,h34,h9,hh15,hh16]
                 ·rcases lt_or_ge (k+i) (86) with hh17|hh17
                  ·rcases lt_or_ge ((k-r+w+e)/4) (43) with hh18|hh18
                   ·rcases lt_or_ge (k+i) (85) with hh19|hh19
                    ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h4,h6,h9,hh15,hh19]
                    ·linarith only[bad,h10,h16,h19,h2,h20,h29,h3,h33,h4,h6,h9,hh18,hh19]
                   ·linarith only[h16,h2,h20,h3,h34,h6,h9,hh17,hh18]
                  ·rcases lt_or_ge ((r-e)/2) (43) with hh18|hh18
                   ·linarith only[h1,h12,h3,h34,h4,h6,hh10,hh17,hh18]
                   ·rcases lt_or_ge ((g/32)) (5) with hh19|hh19
                    ·linarith only[bad,h0,h12,h13,h19,h2,h29,h3,h35,h6,h9,hh18,hh19]
                    ·rcases lt_or_ge (r) (107) with hh20|hh20
                     ·linarith only[h10,h13,h3,h33,h34,h4,hh19,hh20]
                     ·rcases lt_or_ge (k+i) (107) with hh21|hh21
                      ·rcases lt_or_ge (((k-r+w+e)/2)) (106) with hh22|hh22
                       ·linarith only[bad,h10,h13,h16,h19,h2,h27,h29,h3,h32,h33,h6,h9,hh19,hh22]
                       ·linarith only[bad,h10,h16,h19,h2,h28,h3,h32,h33,h6,h9,hh20,hh21,hh22]
                      ·rcases lt_or_ge ((k-r+w+e)/4) (54) with hh22|hh22
                       ·linarith only[bad,h10,h16,h19,h2,h20,h29,h32,h33,h4,h6,h9,hh21,hh22]
                       ·rcases lt_or_ge (((k-r+w+e)/2)) (108) with hh23|hh23
                        ·linarith only[h20,h27,hh22,hh23]
                        ·rcases lt_or_ge (k+i) (108) with hh24|hh24
                         ·linarith only[h16,h2,h27,h3,h34,h6,h9,hh23,hh24]
                         ·rcases lt_or_ge ((r-e)/2) (54) with hh25|hh25
                          ·linarith only[h1,h12,h3,h34,h4,h6,hh10,hh24,hh25]
                          ·rcases lt_or_ge g (163) with hh26|hh26
                           ·linarith only[bad,h0,h12,h19,h2,h29,h3,h35,h6,h9,hh25,hh26]
                           ·rcases lt_or_ge ((g/32)) (6) with hh27|hh27
                            ·linarith only[h13,hh26,hh27]
                            ·rcases lt_or_ge ((r-e)/2) (64) with hh28|hh28
                             ·linarith only[h10,h12,h13,h3,h33,h34,h4,h6,hh27,hh28]
                             ·rcases lt_or_ge g (193) with hh29|hh29
                              ·linarith only[bad,h0,h12,h19,h2,h29,h3,h35,h6,h9,hh28,hh29]
                              ·rcases lt_or_ge ((g/32)) (7) with hh30|hh30
                               ·linarith only[h13,hh29,hh30]
                               ·rcases lt_or_ge w (299) with hh31|hh31
                                ·linarith only[bad,h0,h10,h13,h19,h2,h29,h3,h33,h6,h9,hh30,hh31]
                                ·rcases lt_or_ge ((k-r+w)/2) (149) with hh32|hh32
                                 ·linarith only[bad,h10,h16,h18,h19,h2,h29,h3,h33,h4,h6,h9,hh31,hh32]
                                 ·rcases lt_or_ge b (1) with hh33|hh33
                                  ·rcases lt_or_ge ((k-r+w+e)/4) (75) with hh34|hh34
                                   ·linarith only[h18,h20,hh16,hh32,hh34]
                                   ·rcases lt_or_ge (((k-r+w+e)/2)) (150) with hh35|hh35
                                    ·linarith only[h20,h27,hh34,hh35]
                                    ·rcases lt_or_ge (r) (150) with hh36|hh36
                                     ·linarith only[bad,h10,h16,h17,h28,h3,h33,h34,h4,h6,hh32,hh33,hh35,hh36]
                                     ·rcases lt_or_ge ((r-e)/2) (75) with hh37|hh37
                                      ·linarith only[h12,h6,hh36,hh37]
                                      ·rcases lt_or_ge g (227) with hh38|hh38
                                       ·linarith only[bad,h0,h12,h19,h2,h29,h3,h35,h6,h9,hh37,hh38]
                                       ·rcases lt_or_ge ((g/32)) (8) with hh39|hh39
                                        ·linarith only[h13,hh38,hh39]
                                        ·rcases lt_or_ge (r) (171) with hh40|hh40
                                         ·linarith only[h10,h13,h3,h33,h34,h4,hh39,hh40]
                                         ·rcases lt_or_ge ((g/32)) (9) with hh41|hh41
                                          ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h35,h6,h9,hh40,hh41]
                                          ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h34,h4,h6,h9,hh41]
                                  ·linarith only[bad,h10,h16,h17,h29,h3,h33,h34,h4,h6,h9,hh31,hh32,hh33]
            ·linarith only[bad,h10,h19,h2,h29,h33,h34,h4,h6,h9,hh11,hh9]
           ·rcases lt_or_ge (((k-r+w+e)/2)) (43) with hh12|hh12
            ·rcases lt_or_ge ((r-e)/2) (22) with hh13|hh13
             ·linarith only[bad,h10,h12,h13,h16,h19,h27,h29,h33,h4,h6,hh10,hh12,hh13,hh7,hh9]
             ·linarith only[bad,h10,h12,h16,h19,h2,h27,h29,h3,h32,h33,h6,hh10,hh12,hh13]
            ·rcases lt_or_ge (k+i) (44) with hh13|hh13
             ·linarith only[bad,h10,h16,h19,h2,h28,h3,h32,h33,h6,hh10,hh12,hh13,hh8]
             ·rcases lt_or_ge w (86) with hh14|hh14
              ·linarith only[bad,h0,h1,h10,h19,h29,h33,h34,h6,hh13,hh14,hh8]
              ·rcases lt_or_ge ((g/32)) (3) with hh15|hh15
               ·rcases lt_or_ge (v) (1) with hh16|hh16
                ·linarith only[bad,h1,h13,h19,h29,h35,h6,hh13,hh14,hh15,hh16,hh8]
                ·linarith only[bad,h10,h19,h2,h29,h33,h34,h4,h6,hh10,hh14,hh16]
               ·rcases lt_or_ge ((r-e)/2) (32) with hh16|hh16
                ·linarith only[h10,h12,h13,h3,h33,h34,h4,h6,hh15,hh16]
                ·rcases lt_or_ge g (97) with hh17|hh17
                 ·linarith only[bad,h0,h12,h19,h2,h29,h3,h35,h6,hh10,hh16,hh17]
                 ·rcases lt_or_ge ((g/32)) (4) with hh18|hh18
                  ·linarith only[h13,hh17,hh18]
                  ·rcases lt_or_ge (k+i) (86) with hh19|hh19
                   ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h4,h6,hh10,hh18,hh19]
                   ·rcases lt_or_ge w (171) with hh20|hh20
                    ·linarith only[bad,h0,h1,h10,h13,h19,h29,h33,h34,h6,hh18,hh19,hh20]
                    ·rcases lt_or_ge (((k-r+w+e)/2)) (86) with hh21|hh21
                     ·linarith only[bad,h10,h16,h19,h2,h27,h29,h3,h33,h4,h6,hh10,hh19,hh21]
                     ·rcases lt_or_ge g (129) with hh22|hh22
                      ·linarith only[bad,h1,h16,h19,h28,h3,h34,h35,h6,hh19,hh20,hh21,hh22]
                      ·rcases lt_or_ge ((g/32)) (5) with hh23|hh23
                       ·linarith only[h13,hh22,hh23]
                       ·rcases lt_or_ge (r) (107) with hh24|hh24
                        ·linarith only[h10,h13,h3,h33,h34,h4,hh23,hh24]
                        ·rcases lt_or_ge g (161) with hh25|hh25
                         ·linarith only[bad,h0,h19,h2,h29,h3,h35,h6,hh10,hh24,hh25]
                         ·rcases lt_or_ge ((g/32)) (6) with hh26|hh26
                          ·linarith only[h13,hh25,hh26]
                          ·rcases lt_or_ge (r) (128) with hh27|hh27
                           ·linarith only[h10,h13,h3,h33,h34,h4,hh26,hh27]
                           ·rcases lt_or_ge ((g/32)) (7) with hh28|hh28
                            ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h34,h6,hh10,hh27,hh28]
                            ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h34,h4,h6,hh10,hh28]
end ProximityPrize.SubmissionBinaryLower.T60
