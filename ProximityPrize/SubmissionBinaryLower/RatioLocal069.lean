import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem ratio69_0 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (ck:2*c≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0) :
  746*c ≤ 443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D+132*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h23 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h24 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h25 : 0 ≤ r+i-3*c := by clear * - cr;omega
  have h26 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h31 : 0 ≤ r+i-w := by clear * - wi;omega
  have h32 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h35 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
  rcases lt_or_ge (r) (2) with hh0|hh0
  ·rcases h33 with h33|h33
   ·rcases h35 with h35|h35
    ·rcases lt_or_ge w (0) with hh4|hh4
     ·linarith only[bad,h0,h1,h11,h16,h25,h29,h30,h33,h35,h7,h8,hh4]
     ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh5|hh5
      ·linarith only[bad,h1,h16,h23,h24,h27,h29,h30,h35,h5,h7,h9,hh4,hh5]
      ·rcases lt_or_ge (c) (1) with hh7|hh7
       ·rcases lt_or_ge (k+i) (1) with hh8|hh8
        ·linarith only[bad,h0,h1,h11,h16,h24,h25,h28,h30,h31,h35,hh5,hh7,hh8]
        ·linarith only[bad,h1,h11,h19,h25,h29,h30,h31,h33,h7,hh7,hh8]
       ·linarith only[h25,h3,h4,hh0,hh7]
    ·rcases h32 with h32|h32
     ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh5|hh5
      ·linarith only[bad,h1,h16,h19,h20,h23,h29,h30,h32,h4,h5,h8,hh0,hh5]
      ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh6|hh6
       ·linarith only[h20,h27,hh5,hh6]
       ·rcases lt_or_ge k (1) with hh7|hh7
        ·linarith only[bad,h0,h1,h11,h16,h23,h24,h28,h30,h32,h35,hh6,hh7]
        ·linarith only[bad,h0,h1,h16,h25,h28,h29,h30,h33,h35,h6,hh0,hh6,hh7]
     ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh5|hh5
      ·linarith only[h16,h20,h32,h5,hh0,hh5]
      ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh6|hh6
       ·linarith only[h20,h27,hh5,hh6]
       ·rcases lt_or_ge k (1) with hh7|hh7
        ·linarith only[bad,h0,h1,h11,h16,h23,h24,h28,h30,h32,h35,hh6,hh7]
        ·linarith only[bad,h0,h1,h16,h25,h28,h29,h30,h33,h35,h6,hh0,hh6,hh7]
   ·linarith only[h33,hh0]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
   ·linarith only[h12,h6,hh0,hh1]
   ·rcases h32 with h32|h32
    ·linarith only[bad,h0,h1,h12,h19,h24,h25,h29,h30,h32,h4,hh0,hh1]
    ·rcases h26 with h26|h26
     ·linarith only[bad,h0,h1,h12,h19,h24,h26,h29,h30,h32,h4,hh0,hh1]
     ·linarith only[bad,h0,h1,h12,h19,h23,h24,h26,h29,h30,h32,hh0,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h23 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h24 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h25 : 0 ≤ r+i-3*c := by clear * - cr;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h33 : 0 ≤ r-g := by clear * - gr;omega
  have h34 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
  rcases h34 with h34|h34
  ·linarith only[bad,h0,h1,h19,h24,h25,h29,h30,h33,h34,h4,h6]
  ·linarith only[bad,h0,h1,h19,h23,h24,h29,h30,h34,h4,h6,h9]
 ·have near:=ny un np (by omega)
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h24 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h25 : 0 ≤ r+i-3*c := by clear * - cr;omega
  have h26 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h32 : 0 ≤ y-D+8 := by clear * - near;omega
  have h33 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h34 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h35 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h36 : 0 ≤ e-i := by clear * - no ge;omega
  have h37 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h39 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
  have h41 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h42 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h43 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
  have h44 : 0 ≤ D+1-n := by clear * - near;omega
  have h46 : 0 ≤ r+i-6 ∨ 0 ≤ D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
  have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h51 : 0 ≤ 3*k-r+3*i-4*v-b := by clear * - kn so;omega
  have h52 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h53 : 0 ≤ r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
  rcases h43 with h43|h43
  ·linarith only[bad,h0,h1,h24,h29,h3,h32,h34,h37,h42,h43,h44,h6]
  ·rcases h33 with h33|h33
   ·rcases lt_or_ge (e) (1) with hh6|hh6
    ·linarith only[bad,h1,h11,h24,h25,h33,h36,h37,h41,h53,hh6]
    ·rcases h39 with h39|h39
     ·rcases lt_or_ge (c) (1) with hh8|hh8
      ·linarith only[bad,h1,h33,h36,h37,h39,h41,h43,h44,h50,hh6,hh8]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
       ·linarith only[h12,h25,h3,h4,h6,hh8,hh9]
       ·linarith only[bad,h0,h1,h12,h24,h25,h33,h37,h39,h43,h44,h6,hh9]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
      ·linarith only[h12,h39,h6,hh8]
      ·rcases h26 with h26|h26
       ·linarith only[bad,h0,h1,h12,h24,h26,h33,h37,h43,h44,h52,h6,hh8]
       ·linarith only[bad,h0,h1,h12,h24,h25,h26,h33,h37,h43,h44,h6,hh8]
   ·rcases lt_or_ge (k+i) (1) with hh6|hh6
    ·linarith only[bad,h1,h24,h3,h33,h36,h37,h41,h50,h51,hh6]
    ·rcases h35 with h35|h35
     ·rcases lt_or_ge (c) (1) with hh8|hh8
      ·rcases h46 with h46|h46
       ·linarith only[bad,h1,h24,h33,h35,h36,h37,h4,h43,h44,h46,hh8]
       ·linarith only[bad,h1,h33,h35,h36,h37,h4,h41,h46,hh6,hh8]
      ·rcases h46 with h46|h46
       ·linarith only[bad,h1,h24,h25,h33,h35,h36,h37,h4,h43,h44,h46]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
        ·linarith only[h12,h25,h3,h4,h6,hh10,hh8]
        ·linarith only[bad,h1,h12,h24,h25,h33,h35,h36,h37,h46,hh10,hh8]
     ·rcases lt_or_ge (v) (1) with hh9|hh9
      ·rcases h46 with h46|h46
       ·linarith only[bad,h1,h24,h25,h33,h36,h37,h4,h43,h44,h46,hh9]
       ·rcases lt_or_ge (c) (1) with hh11|hh11
        ·linarith only[bad,h1,h33,h36,h37,h4,h41,h46,hh11,hh6,hh9]
        ·rcases lt_or_ge ((r-e)/2) (1) with hh12|hh12
         ·linarith only[h12,h25,h3,h4,h6,hh11,hh12]
         ·linarith only[bad,h1,h12,h24,h25,h33,h35,h37,h46,hh11,hh12,hh9]
      ·rcases h26 with h26|h26
       ·linarith only[bad,h1,h24,h26,h33,h35,h37,h4,h43,h44,h52,hh9]
       ·linarith only[h26,hh9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 ≤ a-4*c := by clear * - ca;omega
  have h24 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
  rcases lt_or_ge (k+i) (21) with hh0|hh0
  ·linarith only[bad,h0,h10,h19,h2,h24,h29,h3,h30,h33,h6,h9,hh0]
  ·rcases lt_or_ge (v) (1) with hh1|hh1
   ·rcases lt_or_ge (((k-r+w+e)/2)) (21) with hh2|hh2
    ·linarith only[bad,h0,h1,h16,h19,h22,h24,h27,h29,h30,h33,h9,hh0,hh1,hh2]
    ·rcases lt_or_ge y (0) with hh3|hh3
     ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh4|hh4
      ·linarith only[h20,h28,hh2,hh3,hh4]
      ·rcases lt_or_ge (((k-r+w+e)/2)) (22) with hh5|hh5
       ·linarith only[h20,h27,hh4,hh5]
       ·rcases lt_or_ge ((g/32)) (2) with hh6|hh6
        ·linarith only[bad,h1,h13,h16,h19,h22,h24,h28,h33,h34,h35,h4,h6,hh1,hh5,hh6]
        ·linarith only[bad,h0,h1,h10,h13,h19,h22,h29,h33,h34,h35,h6,h9,hh6]
     ·linarith only[bad,h0,h1,h10,h19,h22,h30,h33,h34,h35,h6,h9,hh3]
   ·linarith only[bad,h0,h1,h10,h19,h22,h24,h29,h30,h33,h34,h6,hh1]
end ProximityPrize.SubmissionBinaryLower.T60
