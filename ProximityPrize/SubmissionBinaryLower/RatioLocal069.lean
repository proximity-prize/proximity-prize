import ProximityPrize.SubmissionBinaryLower.TZH4New66

set_option Elab.async false

section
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
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem ratio69_1 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (ck:2*c≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0) :
  0 ≤ 1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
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
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h31 : 0 ≤ r+i-w := by clear * - wi;omega
  have h32 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h35 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
  rcases lt_or_ge (i) (1) with hh0|hh0
  ·rcases lt_or_ge ((r-e)/2) (2) with hh1|hh1
   ·rcases h32 with h32|h32
    ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh5|hh5
     ·linarith only[bad,h0,h1,h16,h19,h20,h29,h30,h32,h5,h9,hh5]
     ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh6|hh6
      ·linarith only[h20,h27,hh5,hh6]
      ·rcases lt_or_ge ((k-r+w)/2) (0) with hh7|hh7
       ·linarith only[bad,h0,h1,h16,h18,h19,h28,h30,h32,h6,h9,hh6,hh7]
       ·rcases lt_or_ge (k+i) (1) with hh8|hh8
        ·linarith only[bad,h0,h11,h16,h17,h2,h28,h3,h30,h31,h9,hh6,hh7,hh8]
        ·rcases lt_or_ge (e) (1) with hh9|hh9
         ·rcases h33 with h33|h33
          ·linarith only[bad,h0,h1,h11,h19,h29,h30,h31,h33,hh8,hh9]
          ·linarith only[bad,h0,h1,h16,h17,h28,h30,h33,h4,hh6,hh7,hh9]
         ·rcases h33 with h33|h33
          ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with hh11|hh11
           ·linarith only[bad,h0,h1,h11,h16,h17,h27,h29,h30,h33,hh11,hh7,hh8,hh9]
           ·linarith only[bad,h0,h1,h11,h16,h19,h28,h30,h31,h33,h6,hh11,hh8]
          ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
           ·linarith only[h12,h33,h6,hh11]
           ·linarith only[bad,h0,h1,h12,h16,h17,h28,h30,h33,h4,hh11,hh6,hh7,hh9]
    ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh4|hh4
     ·linarith only[h12,h16,h20,h32,hh1,hh4]
     ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh5|hh5
      ·linarith only[h20,h27,hh4,hh5]
      ·rcases h35 with h35|h35
       ·rcases lt_or_ge (k+i) (1) with hh7|hh7
        ·linarith only[bad,h0,h11,h16,h2,h28,h3,h30,h31,h35,h9,hh5,hh7]
        ·rcases lt_or_ge (e) (1) with hh8|hh8
         ·rcases h33 with h33|h33
          ·linarith only[bad,h0,h1,h11,h19,h29,h30,h31,h33,hh7,hh8]
          ·linarith only[bad,h0,h1,h16,h28,h30,h33,h35,h4,hh5,hh8]
         ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (2) with hh9|hh9
          ·rcases lt_or_ge (r) (2) with hh10|hh10
           ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with hh11|hh11
            ·rcases h33 with h33|h33
             ·linarith only[h1,h16,h27,h33,hh0,hh10,hh11,hh7,hh8,hh9]
             ·linarith only[h33,hh10]
            ·rcases h33 with h33|h33
             ·linarith only[bad,h0,h1,h11,h16,h19,h28,h30,h31,h33,h6,hh11,hh7]
             ·linarith only[h33,hh10]
           ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
            ·linarith only[h12,h6,hh10,hh11]
            ·rcases h33 with h33|h33
             ·linarith only[bad,h0,h1,h12,h16,h19,h29,h30,h33,h35,h9,hh11,hh8]
             ·linarith only[bad,h0,h1,h12,h16,h28,h30,h33,h35,h4,hh11,hh5,hh8]
          ·rcases h33 with h33|h33
           ·linarith only[bad,h0,h1,h11,h16,h19,h29,h30,h33,h35,hh8,hh9]
           ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
            ·linarith only[h12,h33,h6,hh11]
            ·linarith only[bad,h0,h1,h12,h16,h29,h30,h33,h35,h4,hh11,hh8,hh9]
       ·rcases lt_or_ge (k+i) (1) with hh7|hh7
        ·linarith only[bad,h0,h11,h16,h2,h28,h3,h30,h35,h9,hh5,hh7]
        ·rcases h33 with h33|h33
         ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with hh9|hh9
          ·linarith only[bad,h0,h1,h11,h16,h27,h29,h30,h33,h35,hh7,hh9]
          ·linarith only[bad,h0,h1,h11,h16,h28,h30,h31,h33,h35,h6,hh7,hh9]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·linarith only[h12,h33,h6,hh9]
          ·linarith only[bad,h0,h1,h12,h16,h28,h30,h33,h35,h4,h9,hh5,hh9]
   ·linarith only[bad,h0,h1,h12,h19,h29,h30,h4,h5,h8,h9,hh1]
  ·linarith only[bad,h1,h11,h19,h29,h30,h4,h7,h8,h9,hh0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h33 : 0 ≤ r-g := by clear * - gr;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
  linarith only[bad,h0,h1,h19,h29,h30,h33,h4,h6,h8,h9]
 ·have near:=ny un np (by omega)
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h32 : 0 ≤ y-D+8 := by clear * - near;omega
  have h33 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h34 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h35 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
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
  have h52 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h53 : 0 ≤ r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
  rcases h33 with h33|h33
  ·rcases h39 with h39|h39
   ·linarith only[bad,h0,h1,h11,h33,h37,h39,h41,h42,h50]
   ·rcases h43 with h43|h43
    ·linarith only[bad,h0,h1,h32,h33,h34,h4,h42,h43,h44,h6,h9]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
     ·linarith only[h12,h39,h6,hh7]
     ·rcases h46 with h46|h46
      ·linarith only[bad,h0,h1,h33,h42,h43,h44,h46,h52,h6,h9]
      ·rcases lt_or_ge (v) (1) with hh9|hh9
       ·linarith only[bad,h0,h1,h12,h33,h42,h46,h51,h6,hh7,hh9]
       ·linarith only[bad,h0,h1,h12,h33,h37,h46,h52,h6,hh7,hh9]
  ·rcases h43 with h43|h43
   ·linarith only[bad,h0,h1,h29,h32,h34,h4,h42,h43,h44,h6,h9]
   ·rcases h46 with h46|h46
    ·rcases h35 with h35|h35
     ·linarith only[bad,h0,h1,h33,h35,h43,h44,h46,h5,h51,h9]
     ·rcases lt_or_ge (v) (1) with hh8|hh8
      ·linarith only[bad,h0,h1,h33,h35,h43,h44,h46,h51,h9,hh8]
      ·rcases lt_or_ge (k+i) (4) with hh9|hh9
       ·linarith only[h2,h4,h46,h51,hh8,hh9]
       ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (1) with hh10|hh10
        ·rcases lt_or_ge ((r-e)/2) (4) with hh11|hh11
         ·linarith only[h0,h1,h12,h37,h4,h6,hh10,hh11,hh9]
         ·linarith only[bad,h0,h1,h12,h33,h35,h4,h43,h44,h51,h9,hh11]
        ·linarith only[bad,h0,h1,h33,h35,h37,h4,h43,h44,hh10,hh9]
    ·rcases lt_or_ge w (2) with hh6|hh6
     ·rcases h45 with h45|h45
      ·rcases h35 with h35|h35
       ·linarith only[bad,h0,h1,h33,h35,h37,h41,h45,h5,hh6]
       ·rcases lt_or_ge (v) (1) with hh9|hh9
        ·linarith only[bad,h0,h1,h33,h35,h41,h46,h50,hh6,hh9]
        ·linarith only[bad,h0,h1,h33,h35,h37,h46,h52,h53,hh9]
      ·linarith only[bad,h0,h1,h33,h41,h42,h45,h5,h51,h52]
     ·linarith only[bad,h0,h1,h33,h42,h46,h5,h9,hh6]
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
  have h31 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h32 : 0 ≤ e-i := by clear * - no ge;omega
  have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h36 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va vn iv ii;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
  rcases lt_or_ge w (39) with hh0|hh0
  ·linarith only[bad,h0,h1,h10,h19,h29,h30,h33,h4,h6,h9,hh0]
  ·rcases lt_or_ge (k-r+w) (36) with hh1|hh1
   ·linarith only[bad,h0,h1,h10,h16,h19,h29,h33,h4,h6,h9,hh0,hh1]
   ·rcases lt_or_ge (k+i) (21) with hh2|hh2
    ·linarith only[bad,h0,h10,h19,h2,h29,h3,h30,h33,h6,h9,hh2]
    ·rcases lt_or_ge ((k-r+w)/2) (18) with hh3|hh3
     ·linarith only[h18,hh1,hh3]
     ·rcases lt_or_ge w (40) with hh4|hh4
      ·linarith only[bad,h0,h1,h10,h16,h17,h29,h30,h33,h4,h6,hh1,hh3,hh4]
      ·rcases lt_or_ge (((k-r+w+e)/2)) (19) with hh5|hh5
       ·linarith only[bad,h0,h1,h10,h16,h17,h27,h29,h33,h4,h6,h9,hh3,hh4,hh5]
       ·rcases lt_or_ge ((k-r+w)/2) (19) with hh6|hh6
        ·linarith only[bad,h0,h1,h10,h16,h18,h19,h28,h33,h4,h6,h9,hh4,hh5,hh6]
        ·rcases lt_or_ge ((k-r+w+e)/4) (10) with hh7|hh7
         ·linarith only[bad,h0,h1,h10,h16,h17,h18,h20,h28,h33,h4,h9,hh4,hh5,hh6,hh7]
         ·rcases lt_or_ge (((k-r+w+e)/2)) (20) with hh8|hh8
          ·linarith only[h20,h27,hh7,hh8]
          ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (1) with hh9|hh9
           ·rcases lt_or_ge (e) (1) with hh10|hh10
            ·rcases lt_or_ge (r) (22) with hh11|hh11
             ·linarith only[h10,h3,h30,h32,h33,h34,hh10,hh11]
             ·rcases lt_or_ge (k+i) (22) with hh12|hh12
              ·linarith only[bad,h0,h1,h10,h19,h29,h30,h33,h9,hh10,hh11,hh12]
              ·rcases lt_or_ge ((g/32)) (2) with hh13|hh13
               ·rcases h31 with h31|h31
                ·linarith only[bad,h0,h1,h13,h19,h29,h31,h35,hh10,hh12,hh13,hh9]
                ·linarith only[h31,hh10]
               ·rcases h31 with h31|h31
                ·linarith only[bad,h0,h1,h10,h13,h19,h29,h31,h33,h34,h9,hh10,hh13]
                ·linarith only[h31,hh10]
            ·rcases lt_or_ge (((k-r+w+e)/2)) (21) with hh11|hh11
             ·rcases lt_or_ge (r) (23) with hh12|hh12
              ·linarith only[bad,h1,h10,h16,h19,h27,h29,h30,h33,h9,hh10,hh11,hh12,hh2]
              ·rcases lt_or_ge ((g/32)) (2) with hh13|hh13
               ·rcases h36 with h36|h36
                ·linarith only[bad,h0,h1,h13,h16,h19,h28,h29,h36,h6,h9,hh12,hh13,hh8]
                ·rcases lt_or_ge ((r-e)/2) (12) with hh15|hh15
                 ·linarith only[bad,h0,h1,h12,h16,h19,h27,h29,h30,h33,h36,h6,h9,hh11,hh15]
                 ·linarith only[bad,h0,h1,h12,h13,h16,h19,h28,h33,h36,h4,h9,hh10,hh13,hh15,hh8]
               ·linarith only[bad,h0,h1,h10,h13,h16,h19,h27,h29,h33,h4,h6,h9,hh11,hh13]
             ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh12|hh12
              ·linarith only[h20,h27,hh11,hh12]
              ·rcases lt_or_ge (((k-r+w+e)/2)) (22) with hh13|hh13
               ·linarith only[h20,h27,hh12,hh13]
               ·rcases lt_or_ge (k+i) (22) with hh14|hh14
                ·linarith only[bad,h10,h16,h19,h2,h27,h28,h3,h33,h35,h6,h9,hh13,hh14]
                ·rcases lt_or_ge ((r-e)/2) (11) with hh15|hh15
                 ·linarith only[bad,h1,h10,h12,h16,h19,h28,h3,h33,h34,h6,hh13,hh14,hh15,hh9]
                 ·rcases lt_or_ge (k+i) (23) with hh16|hh16
                  ·linarith only[bad,h0,h10,h12,h16,h19,h2,h28,h3,h33,h6,h9,hh13,hh15,hh16]
                  ·rcases h36 with h36|h36
                   ·rcases lt_or_ge ((g/32)) (2) with hh18|hh18
                    ·linarith only[bad,h0,h1,h13,h19,h29,h35,h36,h6,hh16,hh18,hh9]
                    ·rcases lt_or_ge (i) (1) with hh19|hh19
                     ·rcases lt_or_ge (k+i) (43) with hh20|hh20
                      ·linarith only[bad,h0,h10,h13,h19,h2,h29,h3,h33,h6,h9,hh18,hh20]
                      ·rcases lt_or_ge (a) (2) with hh22|hh22
                       ·rcases lt_or_ge g (65) with hh23|hh23
                        ·linarith only[h1,h33,h35,h36,hh10,hh19,hh20,hh22,hh23,hh9]
                        ·rcases lt_or_ge ((g/32)) (3) with hh24|hh24
                         ·linarith only[h13,hh23,hh24]
                         ·rcases lt_or_ge ((r-e)/2) (32) with hh25|hh25
                          ·linarith only[h10,h12,h13,h33,h35,h6,hh19,hh24,hh25]
                          ·rcases lt_or_ge ((g/32)) (4) with hh26|hh26
                           ·linarith only[bad,h0,h1,h10,h12,h13,h19,h29,h33,h36,h6,h9,hh25,hh26]
                           ·linarith only[bad,h0,h1,h10,h13,h19,h29,h33,h34,h36,h6,h9,hh26]
                       ·linarith only[bad,h0,h1,h19,h29,h33,h35,h36,h6,h9,hh20,hh22]
                     ·linarith only[bad,h1,h10,h13,h19,h29,h33,h34,h36,h6,h9,hh18,hh19]
                   ·rcases lt_or_ge g (33) with hh18|hh18
                    ·linarith only[h1,h16,h27,h33,h34,h36,h6,hh13,hh16,hh18,hh9]
                    ·rcases lt_or_ge ((g/32)) (2) with hh19|hh19
                     ·linarith only[h13,hh18,hh19]
                     ·rcases lt_or_ge (v) (1) with hh20|hh20
                      ·rcases lt_or_ge (k+i) (43) with hh21|hh21
                       ·linarith only[bad,h0,h13,h19,h2,h29,h3,h33,h36,h6,h9,hh19,hh21]
                       ·rcases lt_or_ge ((g/32)) (3) with hh22|hh22
                        ·linarith only[bad,h1,h13,h19,h29,h33,h35,h36,h6,hh20,hh21,hh22,hh9]
                        ·linarith only[bad,h0,h1,h13,h19,h29,h33,h35,h36,h6,h9,hh20,hh22]
                      ·rcases lt_or_ge (k+i) (44) with hh21|hh21
                       ·linarith only[bad,h0,h13,h19,h2,h29,h33,h36,h6,h9,hh19,hh20,hh21]
                       ·rcases lt_or_ge (r) (45) with hh22|hh22
                        ·linarith only[h13,h33,h34,h36,h4,hh19,hh20,hh22]
                        ·rcases lt_or_ge (((k-r+w+e)/2)) (42) with hh23|hh23
                         ·linarith only[bad,h0,h1,h16,h19,h27,h29,h33,h36,h4,h6,h9,hh21,hh23]
                         ·rcases lt_or_ge (k+i) (45) with hh24|hh24
                          ·linarith only[bad,h0,h16,h19,h2,h28,h33,h36,h6,h9,hh20,hh22,hh23,hh24]
                          ·rcases lt_or_ge ((g/32)) (3) with hh25|hh25
                           ·linarith only[h0,h1,h13,h33,h36,h4,hh22,hh24,hh25,hh9]
                           ·rcases lt_or_ge ((r-e)/2) (33) with hh26|hh26
                            ·linarith only[h12,h13,h33,h34,h36,h4,h6,hh20,hh25,hh26]
                            ·rcases lt_or_ge ((g/32)) (4) with hh27|hh27
                             ·linarith only[bad,h0,h1,h12,h13,h19,h29,h33,h36,h4,h6,h9,hh26,hh27]
                             ·linarith only[bad,h0,h1,h13,h19,h29,h33,h34,h36,h4,h6,h9,hh27]
           ·rcases lt_or_ge (k+i) (22) with hh10|hh10
            ·linarith only[bad,h0,h10,h19,h2,h29,h3,h30,h33,h6,hh10,hh9]
            ·rcases lt_or_ge ((k-r+w)/2) (20) with hh11|hh11
             ·linarith only[bad,h0,h1,h10,h16,h18,h19,h28,h30,h33,h4,h6,hh11,hh8,hh9]
             ·rcases h36 with h36|h36
              ·rcases lt_or_ge (r) (22) with hh13|hh13
               ·linarith only[bad,h1,h10,h19,h29,h3,h30,h33,h34,h6,hh10,hh13]
               ·rcases lt_or_ge ((r-e)/2) (11) with hh14|hh14
                ·linarith only[h12,h6,hh13,hh14]
                ·rcases lt_or_ge (k+i) (23) with hh15|hh15
                 ·linarith only[bad,h0,h1,h10,h12,h19,h29,h33,h36,h6,hh14,hh15,hh9]
                 ·rcases lt_or_ge ((g/32)) (2) with hh17|hh17
                  ·linarith only[bad,h0,h1,h12,h13,h19,h29,h35,h36,h6,hh14,hh15,hh17]
                  ·rcases lt_or_ge (k+i) (44) with hh18|hh18
                   ·linarith only[bad,h0,h10,h13,h19,h2,h29,h3,h33,h6,hh17,hh18,hh9]
                   ·rcases lt_or_ge ((g/32)) (3) with hh19|hh19
                    ·linarith only[bad,h0,h1,h13,h19,h29,h34,h35,h36,h6,hh18,hh19]
                    ·linarith only[bad,h0,h1,h10,h13,h19,h29,h33,h34,h36,h6,hh19,hh9]
              ·rcases lt_or_ge ((r-e)/2) (11) with hh13|hh13
               ·linarith only[bad,h1,h12,h19,h29,h30,h33,h34,h35,h36,h6,hh13,hh9]
               ·rcases lt_or_ge (k+i) (23) with hh14|hh14
                ·linarith only[bad,h0,h1,h12,h19,h29,h30,h33,h36,h6,hh13,hh14,hh9]
                ·rcases lt_or_ge (v) (1) with hh15|hh15
                 ·rcases lt_or_ge ((g/32)) (2) with hh16|hh16
                  ·linarith only[bad,h0,h1,h12,h13,h19,h29,h33,h35,h36,hh13,hh14,hh15,hh16]
                  ·linarith only[bad,h0,h1,h13,h19,h29,h33,h35,h36,h6,hh15,hh16,hh9]
                 ·rcases lt_or_ge ((r-e)/2) (12) with hh16|hh16
                  ·rcases lt_or_ge (((k-r+w+e)/2)) (22) with hh17|hh17
                   ·linarith only[h12,h16,h2,h27,h30,h33,h36,h4,h6,hh15,hh16,hh17,hh9]
                   ·linarith only[bad,h0,h1,h12,h16,h19,h27,h28,h33,h34,h36,h6,hh15,hh16,hh17]
                  ·rcases lt_or_ge (k-r+w) (41) with hh17|hh17
                   ·linarith only[bad,h0,h1,h12,h16,h17,h29,h33,h36,h4,h6,hh11,hh16,hh17,hh9]
                   ·rcases h31 with h31|h31
                    ·linarith only[h31,hh15]
                    ·rcases lt_or_ge (((k-r+w+e)/2)) (21) with hh19|hh19
                     ·linarith only[h27,h31,hh17,hh19]
                     ·rcases lt_or_ge ((g/32)) (2) with hh20|hh20
                      ·linarith only[bad,h0,h1,h12,h13,h16,h19,h28,h31,h33,h36,h4,hh16,hh19,hh20,hh9]
                      ·rcases lt_or_ge (r) (45) with hh21|hh21
                       ·linarith only[h13,h33,h34,h36,h4,hh15,hh20,hh21]
                       ·rcases lt_or_ge ((g/32)) (3) with hh22|hh22
                        ·linarith only[bad,h0,h1,h13,h19,h29,h33,h36,h4,h6,hh21,hh22,hh9]
                        ·linarith only[bad,h0,h1,h13,h19,h29,h33,h34,h36,h4,h6,hh22,hh9]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem ratio69_2 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (ck:2*c≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0) :
  0 ≤ 1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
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
  have h32 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h35 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
  rcases h32 with h32|h32
  ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh5|hh5
   ·linarith only[bad,h0,h1,h16,h19,h20,h29,h30,h32,h5,h9,hh5]
   ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh6|hh6
    ·linarith only[h20,h27,hh5,hh6]
    ·rcases lt_or_ge ((k-r+w)/2) (0) with hh7|hh7
     ·linarith only[bad,h0,h1,h16,h18,h19,h28,h30,h32,h6,h9,hh6,hh7]
     ·rcases lt_or_ge (k+i) (1) with hh8|hh8
      ·linarith only[bad,h0,h1,h11,h16,h17,h28,h30,h31,h7,h9,hh6,hh7,hh8]
      ·rcases h33 with h33|h33
       ·linarith only[bad,h0,h1,h11,h19,h29,h30,h31,h33,h7,hh8]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
        ·linarith only[h12,h33,h6,hh10]
        ·linarith only[bad,h0,h1,h12,h16,h17,h28,h30,h33,h4,h9,hh10,hh6,hh7]
  ·rcases h35 with h35|h35
   ·rcases h33 with h33|h33
    ·rcases lt_or_ge (k+i) (1) with hh6|hh6
     ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh7|hh7
      ·linarith only[bad,h0,h1,h16,h27,h29,h30,h32,h33,h35,h5,h9,hh7]
      ·linarith only[bad,h0,h1,h11,h16,h28,h30,h31,h35,h7,h9,hh6,hh7]
     ·linarith only[bad,h0,h1,h11,h19,h29,h30,h31,h33,h7,hh6]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
     ·linarith only[h12,h33,h6,hh6]
     ·rcases lt_or_ge (k+i) (3) with hh7|hh7
      ·rcases lt_or_ge (r) (3) with hh9|hh9
       ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh10|hh10
        ·linarith only[h16,h20,h32,h5,hh10,hh9]
        ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh11|hh11
         ·linarith only[h20,h27,hh10,hh11]
         ·linarith only[bad,h0,h1,h12,h16,h28,h30,h33,h35,h9,hh11,hh6,hh7]
       ·linarith only[bad,h0,h1,h16,h29,h30,h35,h4,h6,h9,hh7,hh9]
      ·linarith only[bad,h0,h1,h12,h19,h29,h30,h33,h4,hh6,hh7]
   ·rcases lt_or_ge (k+i) (1) with hh5|hh5
    ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh6|hh6
     ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
      ·linarith only[h12,h16,h27,h32,hh6,hh7]
      ·linarith only[bad,h0,h1,h12,h19,h29,h30,h32,h5,h9,hh5,hh7]
     ·linarith only[bad,h0,h1,h11,h16,h28,h30,h32,h35,h9,hh5,hh6]
    ·rcases h33 with h33|h33
     ·linarith only[bad,h0,h1,h11,h16,h29,h30,h32,h33,h35,hh5]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
      ·linarith only[h12,h33,h6,hh7]
      ·rcases lt_or_ge (v) (1) with hh8|hh8
       ·linarith only[bad,h0,h1,h12,h16,h19,h29,h30,h33,h35,hh5,hh7,hh8]
       ·rcases lt_or_ge (k+i) (2) with hh10|hh10
        ·linarith only[h2,h32,h9,hh10,hh8]
        ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh11|hh11
         ·linarith only[bad,h0,h1,h16,h19,h20,h29,h30,h32,h4,h5,hh10,hh11]
         ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh12|hh12
          ·linarith only[h20,h27,hh11,hh12]
          ·linarith only[bad,h0,h1,h12,h16,h28,h30,h33,h35,h4,h9,hh12,hh7]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h33 : 0 ≤ r-g := by clear * - gr;omega
  have h34 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
  rcases h34 with h34|h34
  ·linarith only[bad,h0,h1,h19,h29,h30,h33,h34,h4,h6,h9]
  ·linarith only[bad,h0,h1,h19,h29,h30,h34,h4,h6,h8,h9]
 ·have near:=ny un np (by omega)
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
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
  have bad : 0 ≤ -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
  rcases h43 with h43|h43
  ·linarith only[bad,h0,h1,h29,h32,h34,h4,h42,h43,h44,h6,h9]
  ·rcases h33 with h33|h33
   ·rcases h39 with h39|h39
    ·linarith only[bad,h0,h1,h11,h33,h39,h41,h42,h50,h52]
    ·rcases h46 with h46|h46
     ·linarith only[bad,h0,h1,h33,h4,h43,h44,h46,h51,h6,h9]
     ·rcases lt_or_ge (v) (1) with hh7|hh7
      ·linarith only[bad,h0,h1,h33,h39,h41,h42,h50,h51,hh7]
      ·linarith only[bad,h0,h1,h33,h37,h46,h52,h53,h6,hh7]
   ·rcases lt_or_ge (k+i) (1) with hh5|hh5
    ·linarith only[bad,h0,h1,h33,h41,h5,h51,h52,h9,hh5]
    ·rcases lt_or_ge (i) (1) with hh6|hh6
     ·rcases h46 with h46|h46
      ·rcases h35 with h35|h35
       ·linarith only[bad,h0,h1,h33,h35,h43,h44,h46,h5,h51,h9]
       ·rcases lt_or_ge ((r-e)/2) (3) with hh9|hh9
        ·linarith only[h12,h46,h6,hh6,hh9]
        ·rcases lt_or_ge (k+i) (4) with hh10|hh10
         ·linarith only[bad,h0,h1,h12,h33,h35,h42,h43,h44,h51,hh10,hh9]
         ·linarith only[bad,h0,h1,h33,h35,h4,h42,h43,h44,h51,hh10]
      ·rcases h35 with h35|h35
       ·linarith only[bad,h0,h1,h33,h35,h37,h41,h46,h5,hh5]
       ·rcases lt_or_ge (v) (1) with hh9|hh9
        ·linarith only[bad,h0,h1,h33,h35,h37,h41,h46,hh5,hh9]
        ·linarith only[bad,h0,h1,h33,h35,h37,h46,h52,h53,hh9]
     ·linarith only[bad,h1,h33,h36,h37,h4,h43,h44,h9,hh5,hh6]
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
  have h31 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h36 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va vn iv ii;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
  rcases lt_or_ge w (39) with hh0|hh0
  ·linarith only[bad,h0,h1,h10,h19,h29,h30,h33,h4,h6,h9,hh0]
  ·rcases lt_or_ge (((k-r+w+e)/2)) (18) with hh1|hh1
   ·linarith only[bad,h0,h1,h10,h16,h19,h27,h29,h33,h4,h5,h9,hh0,hh1]
   ·rcases lt_or_ge w (40) with hh3|hh3
    ·linarith only[bad,h0,h1,h10,h16,h19,h28,h30,h33,h4,h6,h9,hh1,hh3]
    ·rcases h31 with h31|h31
     ·rcases lt_or_ge ((r-e)/2) (11) with hh6|hh6
      ·linarith only[bad,h1,h10,h12,h19,h29,h3,h30,h33,h34,h6,h9,hh6]
      ·rcases lt_or_ge ((g/32)) (2) with hh7|hh7
       ·linarith only[bad,h0,h1,h10,h12,h13,h19,h29,h31,h33,h5,h9,hh6,hh7]
       ·linarith only[bad,h0,h1,h10,h13,h19,h29,h31,h33,h34,h6,h9,hh7]
     ·rcases lt_or_ge ((r-e)/2) (11) with hh5|hh5
      ·linarith only[bad,h1,h10,h12,h19,h29,h3,h30,h33,h34,h6,h9,hh5]
      ·rcases h36 with h36|h36
       ·rcases lt_or_ge ((g/32)) (2) with hh7|hh7
        ·linarith only[bad,h0,h1,h10,h12,h13,h19,h29,h31,h33,h36,h9,hh5,hh7]
        ·linarith only[bad,h0,h1,h10,h13,h19,h29,h33,h34,h36,h6,h9,hh7]
       ·rcases lt_or_ge (v) (1) with hh8|hh8
        ·rcases lt_or_ge (k+i) (23) with hh9|hh9
         ·linarith only[bad,h0,h1,h12,h19,h29,h31,h33,h36,h9,hh5,hh8,hh9]
         ·linarith only[bad,h0,h1,h19,h29,h33,h35,h36,h6,h9,hh8,hh9]
        ·rcases lt_or_ge (k-r+w) (37) with hh9|hh9
         ·linarith only[bad,h0,h1,h16,h19,h29,h33,h36,h4,h6,h9,hh3,hh9]
         ·rcases lt_or_ge ((k-r+w+e)/4) (10) with hh11|hh11
          ·linarith only[h20,h31,hh11,hh9]
          ·rcases lt_or_ge (((k-r+w+e)/2)) (20) with hh12|hh12
           ·linarith only[h20,h27,hh11,hh12]
           ·rcases lt_or_ge (k+i) (23) with hh13|hh13
            ·linarith only[bad,h0,h16,h19,h2,h28,h30,h33,h36,h6,h9,hh12,hh13,hh8]
            ·rcases lt_or_ge w (42) with hh14|hh14
             ·linarith only[bad,h0,h1,h19,h29,h30,h33,h36,h4,h6,hh13,hh14]
             ·rcases lt_or_ge ((k-r+w)/2) (20) with hh15|hh15
              ·linarith only[bad,h0,h1,h16,h18,h19,h28,h33,h36,h4,h6,h9,hh12,hh14,hh15]
              ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (2) with hh16|hh16
               ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh17|hh17
                ·linarith only[bad,h0,h1,h16,h17,h20,h29,h31,h33,h36,h4,h9,hh14,hh15,hh17]
                ·rcases lt_or_ge (((k-r+w+e)/2)) (22) with hh18|hh18
                 ·linarith only[h20,h27,hh17,hh18]
                 ·rcases lt_or_ge (r) (24) with hh19|hh19
                  ·linarith only[bad,h0,h1,h16,h19,h27,h28,h33,h34,h36,h6,hh18,hh19,hh8]
                  ·rcases lt_or_ge ((r-e)/2) (12) with hh20|hh20
                   ·linarith only[h12,h6,hh19,hh20]
                   ·rcases lt_or_ge (k+i) (25) with hh21|hh21
                    ·linarith only[bad,h0,h12,h16,h19,h2,h28,h31,h33,h36,h9,hh18,hh20,hh21,hh8]
                    ·rcases lt_or_ge ((g/32)) (2) with hh22|hh22
                     ·linarith only[h0,h1,h12,h13,h31,h33,h36,h4,hh16,hh20,hh21,hh22]
                     ·rcases lt_or_ge (r) (45) with hh23|hh23
                      ·linarith only[h13,h33,h34,h36,h4,hh22,hh23,hh8]
                      ·rcases lt_or_ge ((g/32)) (3) with hh24|hh24
                       ·linarith only[bad,h0,h1,h13,h19,h29,h33,h36,h4,h6,h9,hh23,hh24]
                       ·linarith only[bad,h0,h1,h13,h19,h29,h33,h34,h36,h4,h6,h9,hh24]
               ·linarith only[bad,h0,h1,h19,h29,h33,h34,h36,h4,h6,hh14,hh16]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2final70 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 20*k+8*r-4*e-13*w-4*g+40*i-5*b-35*v+4*D+3*(a-a%2)+4*(g-g%8)+5*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  have h25 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((20)*k+(8)*r+(-4)*e+(-13)*w+(-4)*g+(40)*i+(-5)*b+(-35)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h24 with h24|h24
     ·rcases h22 with h22|h22
      ·rcases h25 with h25|h25|h25
       ·linarith only[bad,h0,h19,h20,h22,h24,h25,h6,h9,hh0,hh1]
       ·linarith only[bad,h0,h11,h19,h2,h24,h25,h6,h8,h9,hh0,hh1,hh2]
       ·linarith only[bad,h0,h11,h19,h2,h20,h24,h25,h3,h9,hh0,hh1,hh2]
      ·linarith only[bad,h0,h18,h19,h2,h22,h24,h6,h9,hh0,hh1]
     ·linarith only[bad,h0,h11,h19,h2,h24,h3,h8,h9,hh0,hh1,hh2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ r-g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h28 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((20)*k+(8)*r+(1)*e+(-13)*w+(-4)*g+(40)*i+(-5)*b+(-35)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h27 with h27|h27
    ·linarith only[bad,h0,h2,h20,h21,h24,h27,h3,h5,h9,hh0,hh1]
    ·rcases lt_or_ge (a/2) (2) with hh3|hh3
     ·rcases lt_or_ge u (7) with hh4|hh4
      ·rcases lt_or_ge (u/2) (3) with hh5|hh5
       ·rcases lt_or_ge (a/2) (1) with hh6|hh6
        ·rcases lt_or_ge k (3) with hh7|hh7
         ·linarith only[bad,h0,h2,h20,h21,h24,h3,h5,h9,hh0,hh1,hh7]
         ·rcases lt_or_ge (u/2) (2) with hh8|hh8
          ·linarith only[bad,h0,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh1,hh7,hh8]
          ·linarith only[bad,h0,h15,h17,h18,h2,h20,h22,h24,h27,h3,h5,h9,hh1,hh6,hh8]
        ·linarith only[bad,h0,h11,h17,h19,h2,h20,h21,h24,h3,h5,h9,hh1,hh5,hh6]
       ·linarith only[bad,h0,h15,h18,h2,h21,h24,h27,h3,h5,h9,hh1,hh4,hh5]
      ·rcases lt_or_ge (g/4) (2) with hh5|hh5
       ·rcases h23 with h23|h23
        ·linarith only[bad,h0,h1,h13,h15,h17,h20,h22,h23,h24,h27,h5,hh1,hh3,hh4,hh5]
        ·linarith only[bad,h0,h13,h15,h17,h2,h20,h22,h23,h24,h27,h9,hh1,hh3,hh4,hh5]
       ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h5,h9,hh5]
     ·rcases lt_or_ge (g/4) (2) with hh4|hh4
      ·linarith only[bad,h0,h13,h2,h20,h24,h28,h3,h5,h9,hh1,hh3,hh4]
      ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h5,h9,hh4]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((20)*k+(8)*r+(1)*e+(-13)*w+(-4)*g+(40)*i+(-5)*b+(-35)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·linarith only[bad,h0,h2,h24,h29,h3,h5,h8,h9,hh0,hh1]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((20)*k+(8)*r+(1)*e+(-13)*w+(-4)*g+(40)*i+(-5)*b+(-35)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge k (4) with hh5|hh5
       ·rcases lt_or_ge (u/2) (3) with hh6|hh6
        ·rcases lt_or_ge k (3) with hh7|hh7
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·linarith only[h10,h17,h19,h2,h21,h22,h24,h3,h9,hh4,hh7,hh8]
          ·rcases lt_or_ge k (2) with hh9|hh9
           ·linarith only[h17,h19,h2,h22,h3,h4,h9,hh2,hh4,hh9]
           ·linarith only[bad,h10,h11,h12,h17,h19,h20,h24,h4,h6,h9,hh0,hh1,hh3,hh6,hh8,hh9]
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h1,h10,h11,h12,h17,h19,h20,h24,h27,h6,hh0,hh1,hh3,hh6,hh7]
          ·linarith only[h11,h12,h17,h19,h21,h24,h27,h6,hh3,hh6,hh7]
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·linarith only[bad,h1,h12,h13,h17,h18,h19,h22,h25,h26,hh0,hh1,hh2,hh3,hh5,hh6,hh7]
         ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh7]
       ·linarith only[bad,h0,h1,h10,h12,h20,h24,h25,h26,h6,hh0,hh1,hh3,hh5]
     ·rcases lt_or_ge w (5) with hh4|hh4
      ·linarith only[bad,h0,h10,h12,h2,h20,h24,h3,h5,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge g (5) with hh5|hh5
       ·rcases lt_or_ge k (3) with hh6|hh6
        ·linarith only[bad,h12,h2,h20,h3,h5,h9,hh0,hh1,hh3,hh4,hh5,hh6]
        ·rcases lt_or_ge (u/2) (2) with hh7|hh7
         ·linarith only[bad,h0,h11,h15,h17,h19,h2,h20,h24,h5,h9,hh1,hh4,hh5,hh6,hh7]
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·linarith only[bad,h0,h12,h17,h18,h2,h20,h22,h5,h9,hh0,hh1,hh3,hh5,hh7,hh8]
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·linarith only[h12,h15,h24,h5,hh3,hh5,hh8,hh9]
           ·rcases lt_or_ge (u/2) (3) with hh10|hh10
            ·linarith only[bad,h0,h11,h12,h15,h17,h19,h2,h20,h24,h3,h5,h9,hh1,hh10,hh3,hh9]
            ·linarith only[bad,h0,h12,h17,h18,h2,h22,h25,h26,h5,h9,hh1,hh10,hh3,hh5,hh9]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[h13,hh5,hh6]
        ·rcases lt_or_ge (g/8) (1) with hh7|hh7
         ·linarith only[h13,h14,hh6,hh7]
         ·rcases lt_or_ge w (15) with hh8|hh8
          ·linarith only[bad,h0,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh7,hh8]
          ·rcases lt_or_ge k (8) with hh9|hh9
           ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh7,hh8,hh9]
           ·rcases lt_or_ge (u/2) (8) with hh12|hh12
            ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh12,hh7,hh9]
            ·rcases lt_or_ge w (17) with hh13|hh13
             ·linarith only[bad,h0,h10,h17,h18,h2,h22,h24,h25,h3,h5,h9,hh0,hh12,hh13,hh7]
             ·rcases lt_or_ge r (9) with hh14|hh14
              ·linarith only[bad,h1,h10,h20,h24,h25,h3,h5,hh0,hh13,hh14,hh7,hh9]
              ·rcases lt_or_ge (g/4) (4) with hh15|hh15
               ·linarith only[bad,h0,h13,h15,h2,h20,h24,h3,h5,h9,hh14,hh15,hh7]
               ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                ·linarith only[h13,h14,hh15,hh16]
                ·rcases lt_or_ge ((r-e)/2) (8) with hh17|hh17
                 ·linarith only[bad,h0,h10,h12,h2,h20,h24,h25,h26,h3,h9,hh0,hh16,hh17]
                 ·linarith only[bad,h0,h12,h14,h2,h20,h25,h3,h5,h9,hh0,hh17]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2guard70 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 6*k+3*r+1*e-2*w-4*g+12*i-1*b-11*v+4*D+1*(a-a%2)+1*(g-g%8)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h21 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((6)*k+(3)*r+(1)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases h21 with h21|h21
    ·rcases h24 with h24|h24
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h19,h20,h21,h22,h24,h5,h9,hh0,hh1]
      ·linarith only[bad,h0,h19,h22,h24,h4,h5,h9,hh0,hh1]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[bad,h11,h19,h2,h21,h24,h4,h8,h9,hh0,hh1,hh4]
      ·linarith only[bad,h0,h11,h18,h19,h2,h21,h5,h8,h9,hh0,hh1,hh4]
    ·rcases h24 with h24|h24
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h19,h20,h22,h24,h5,h7,h9,hh0,hh1]
      ·linarith only[bad,h0,h19,h22,h24,h4,h5,h9,hh0,hh1]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[bad,h0,h11,h19,h2,h21,h24,h4,h9,hh0,hh1,hh4]
      ·linarith only[bad,h0,h11,h18,h19,h2,h21,h4,h5,h9,hh0,hh1,hh4]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h25 with h25|h25
    ·rcases lt_or_ge k (3) with hh3|hh3
     ·rcases lt_or_ge ((r-e)/2) (3) with hh4|hh4
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·rcases lt_or_ge w (4) with hh6|hh6
        ·linarith only[bad,h0,h12,h2,h20,h21,h25,h3,h9,hh0,hh1,hh4,hh6]
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[bad,h11,h12,h17,h19,h2,h20,h25,h3,h9,hh0,hh1,hh4,hh5,hh6,hh7]
         ·rcases lt_or_ge k (1) with hh8|hh8
          ·linarith only[h2,h3,h4,h9,hh6,hh8]
          ·linarith only[bad,h11,h12,h17,h19,h20,h24,h4,h5,h9,hh0,hh1,hh4,hh5,hh7,hh8]
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[bad,h17,h18,h2,h21,h22,h24,h3,h5,h9,hh0,hh1,hh3,hh5,hh6]
        ·linarith only[bad,h12,h17,h18,h2,h20,h22,h24,h4,h5,h9,hh0,hh1,hh4,hh5,hh6]
      ·rcases lt_or_ge (g/4) (2) with hh5|hh5
       ·linarith only[bad,h0,h12,h13,h2,h20,h25,h3,h5,h9,hh0,hh1,hh4,hh5]
       ·linarith only[bad,h13,h14,h2,h20,h25,h3,h4,h5,h9,hh0,hh3,hh5]
     ·rcases h27 with h27|h27
      ·rcases h23 with h23|h23
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h20,h23,h25,h27,hh0,hh1,hh3,hh6]
        ·rcases lt_or_ge g (6) with hh7|hh7
         ·linarith only[bad,h0,h12,h2,h20,h23,h5,h9,hh0,hh1,hh3,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[h13,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·linarith only[bad,h0,h2,h20,h25,h27,h3,h5,h9,hh0,hh9]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h13,h2,h20,h23,h25,h27,h9,hh0,hh1,hh3,hh6]
        ·linarith only[bad,h0,h13,h14,h2,h20,h23,h25,h27,h3,h9,hh0,hh6]
      ·rcases lt_or_ge (a/2) (1) with hh5|hh5
       ·rcases lt_or_ge (u/2) (2) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·rcases h23 with h23|h23
          ·linarith only[bad,h0,h1,h11,h12,h17,h19,h20,h23,h24,hh0,hh1,hh3,hh6,hh7]
          ·linarith only[bad,h0,h12,h2,h20,h23,h24,h25,h9,hh0,hh1,hh3,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h12,h13,h2,h20,h25,h5,h9,hh0,hh1,hh3,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·linarith only[bad,h0,h2,h20,h24,h25,h3,h5,h9,hh0,hh9]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge u (5) with hh8|hh8
          ·linarith only[bad,h0,h14,h17,h18,h2,h22,h23,h24,h5,h9,hh0,hh1,hh6,hh8]
          ·rcases lt_or_ge r (7) with hh9|hh9
           ·linarith only[bad,h0,h1,h15,h17,h20,h22,h23,h24,h27,h5,hh1,hh5,hh8,hh9]
           ·rcases lt_or_ge w (8) with hh10|hh10
            ·linarith only[bad,h0,h1,h14,h17,h20,h22,h23,h24,h5,hh0,hh10,hh8,hh9]
            ·rcases lt_or_ge (g/4) (2) with hh11|hh11
             ·linarith only[h13,h15,h27,hh10,hh11,hh5,hh9]
             ·rcases lt_or_ge (g/8) (1) with hh12|hh12
              ·linarith only[h13,h14,hh11,hh12]
              ·linarith only[bad,h0,h2,h20,h24,h25,h3,h5,h9,hh0,hh12]
         ·linarith only[bad,h0,h14,h17,h18,h2,h20,h22,h23,h24,h25,h9,hh0,hh1,hh6]
       ·linarith only[bad,h0,h15,h2,h20,h24,h27,h3,h5,h9,hh1,hh5]
    ·linarith only[bad,h0,h2,h20,h21,h25,h4,h5,h8,h9,hh0,hh1]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h25 : 0 ≤ u ∧ 0 ≤ -(u) := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (u/2) (0) with hh1|hh1
   ·linarith only[h19,h25,hh1]
   ·rcases lt_or_ge (g/8) (0) with hh2|hh2
    ·linarith only[h14,h21,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
     ·rcases h23 with h23|h23
      ·linarith only[bad,h12,h2,h23,h24,h29,h5,h9,hh0,hh2,hh4]
      ·linarith only[bad,h0,h12,h2,h23,h24,h29,h4,h9,hh0,hh2,hh4]
     ·rcases lt_or_ge k (1) with hh5|hh5
      ·linarith only[h12,h2,h24,h3,h4,h5,h9,hh4,hh5]
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·rcases lt_or_ge k (2) with hh8|hh8
        ·linarith only[h12,h2,h24,h3,h5,h9,hh4,hh7,hh8]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge r (6) with hh10|hh10
          ·linarith only[bad,h0,h1,h23,h24,h29,h5,hh0,hh10,hh2,hh8]
          ·rcases lt_or_ge g (6) with hh11|hh11
           ·linarith only[bad,h0,h17,h18,h2,h22,h23,h25,h5,h9,hh0,hh1,hh10,hh11,hh2]
           ·rcases lt_or_ge (g/4) (2) with hh12|hh12
            ·linarith only[h13,hh11,hh12]
            ·rcases lt_or_ge (g/8) (1) with hh13|hh13
             ·linarith only[h13,h14,hh12,hh13]
             ·linarith only[bad,h0,h14,h18,h2,h23,h24,h25,h29,h5,h9,hh0,hh1,hh13]
         ·linarith only[bad,h0,h14,h17,h18,h2,h22,h23,h24,h29,h4,h9,hh0,hh1,hh2]
       ·rcases lt_or_ge r (6) with hh8|hh8
        ·linarith only[bad,h24,h29,h4,h5,h9,hh0,hh2,hh5,hh7,hh8]
        ·rcases lt_or_ge g (7) with hh9|hh9
         ·linarith only[bad,h18,h2,h24,h25,h4,h5,h9,hh0,hh1,hh2,hh7,hh8,hh9]
         ·rcases lt_or_ge (g/4) (2) with hh10|hh10
          ·linarith only[h13,hh10,hh9]
          ·rcases lt_or_ge (g/8) (1) with hh11|hh11
           ·linarith only[h13,h14,hh10,hh11]
           ·linarith only[bad,h14,h17,h18,h2,h22,h24,h29,h4,h5,h9,hh0,hh1,hh11,hh7]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge (g/4) (2) with hh5|hh5
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·rcases lt_or_ge w (6) with hh7|hh7
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h24,h27,hh0,hh1,hh2,hh3,hh4,hh6,hh7]
          ·linarith only[h12,h21,h24,h27,h6,hh3,hh7]
         ·linarith only[bad,h12,h13,h2,h20,h26,h3,h9,hh0,hh1,hh2,hh3,hh5,hh7]
        ·linarith only[bad,h0,h10,h12,h13,h2,h24,h3,h9,hh0,hh1,hh2,hh3,hh5,hh6]
       ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh5]
     ·rcases lt_or_ge k (3) with hh4|hh4
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·rcases lt_or_ge r (5) with hh6|hh6
        ·rcases lt_or_ge (u/2) (1) with hh7|hh7
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·linarith only[h10,h11,h17,h19,h2,h21,h24,h3,h9,hh6,hh7,hh8]
          ·rcases lt_or_ge k (1) with hh9|hh9
           ·linarith only[h10,h2,h21,h24,h3,h4,h9,hh6,hh9]
           ·linarith only[bad,h10,h11,h17,h19,h20,h24,h4,h5,h9,hh0,hh1,hh6,hh7,hh8,hh9]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·linarith only[bad,h10,h12,h17,h18,h2,h22,h24,h3,h5,h9,hh0,hh1,hh3,hh4,hh7,hh9]
           ·linarith only[bad,h12,h13,h15,h17,h18,h2,h20,h22,h24,h4,h5,h9,hh1,hh3,hh7,hh8,hh9]
          ·linarith only[h10,h13,h2,h24,h3,h4,h9,hh4,hh6,hh8]
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·linarith only[h12,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h10,h12,h13,h2,h20,h24,h3,h5,h9,hh0,hh1,hh7,hh8]
          ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h5,h9,hh0,hh4,hh8]
       ·linarith only[bad,h10,h12,h2,h20,h24,h3,h9,hh0,hh1,hh3,hh4,hh5]
      ·rcases h23 with h23|h23
       ·rcases lt_or_ge w (5) with hh6|hh6
        ·linarith only[bad,h0,h1,h10,h12,h20,h23,h24,h5,hh0,hh1,hh3,hh4,hh6]
        ·rcases lt_or_ge a (1) with hh7|hh7
         ·rcases lt_or_ge g (5) with hh8|hh8
          ·linarith only[h12,h24,h5,hh3,hh6,hh7,hh8]
          ·rcases lt_or_ge (g/4) (2) with hh9|hh9
           ·linarith only[h13,hh8,hh9]
           ·rcases lt_or_ge (g/8) (1) with hh10|hh10
            ·linarith only[h13,h14,hh10,hh9]
            ·rcases lt_or_ge w (11) with hh11|hh11
             ·linarith only[bad,h0,h10,h13,h2,h20,h24,h3,h5,h9,hh0,hh10,hh11,hh9]
             ·rcases lt_or_ge r (6) with hh12|hh12
              ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh10,hh11,hh12]
              ·rcases lt_or_ge g (9) with hh13|hh13
               ·linarith only[h24,hh11,hh12,hh13,hh7]
               ·rcases lt_or_ge (g/4) (3) with hh14|hh14
                ·linarith only[h13,hh13,hh14]
                ·rcases lt_or_ge k (9) with hh15|hh15
                 ·rcases lt_or_ge r (8) with hh16|hh16
                  ·linarith only[h10,h13,h24,h25,h3,h4,hh14,hh16]
                  ·rcases lt_or_ge k (7) with hh17|hh17
                   ·linarith only[bad,h10,h13,h2,h20,h24,h3,h4,h5,h9,hh0,hh10,hh14,hh17]
                   ·rcases lt_or_ge i (1) with hh18|hh18
                    ·rcases lt_or_ge w (15) with hh19|hh19
                     ·linarith only[bad,h0,h10,h13,h2,h20,h24,h3,h5,h9,hh0,hh10,hh14,hh19]
                     ·rcases lt_or_ge k (8) with hh20|hh20
                      ·linarith only[h2,h3,h9,hh18,hh19,hh20]
                      ·rcases lt_or_ge (u/2) (8) with hh21|hh21
                       ·rcases lt_or_ge r (9) with hh22|hh22
                        ·linarith only[h10,h11,h13,h17,h19,h24,hh14,hh20,hh21,hh22]
                        ·rcases lt_or_ge (g/4) (4) with hh23|hh23
                         ·linarith only[bad,h0,h1,h13,h20,h23,h24,h5,hh0,hh10,hh20,hh22,hh23,hh7]
                         ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h5,h9,hh0,hh15,hh18,hh23]
                       ·linarith only[bad,h10,h17,h18,h2,h22,h24,h25,h3,h5,h9,hh0,hh10,hh15,hh18,hh21]
                    ·rcases lt_or_ge (g/4) (4) with hh19|hh19
                     ·linarith only[bad,h13,h20,h23,h24,h5,h9,hh0,hh10,hh16,hh17,hh18,hh19,hh7]
                     ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h5,h9,hh0,hh15,hh19]
                 ·rcases lt_or_ge r (9) with hh16|hh16
                  ·linarith only[bad,h0,h1,h10,h20,h24,h25,h3,h5,hh0,hh10,hh15,hh16]
                  ·rcases lt_or_ge (g/4) (4) with hh17|hh17
                   ·linarith only[bad,h0,h1,h13,h20,h23,h24,h5,hh0,hh10,hh15,hh16,hh17,hh7]
                   ·rcases lt_or_ge (g/8) (2) with hh18|hh18
                    ·linarith only[h13,h14,hh17,hh18]
                    ·rcases lt_or_ge g (20) with hh19|hh19
                     ·linarith only[bad,h0,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh18,hh19]
                     ·rcases lt_or_ge r (14) with hh20|hh20
                      ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh18,hh19,hh20]
                      ·rcases lt_or_ge (g/4) (6) with hh21|hh21
                       ·linarith only[bad,h0,h10,h13,h2,h20,h24,h3,h5,h9,hh0,hh18,hh20,hh21]
                       ·rcases lt_or_ge (g/8) (3) with hh22|hh22
                        ·linarith only[h13,h14,hh21,hh22]
                        ·linarith only[bad,h0,h10,h14,h2,h20,h24,h25,h3,h5,h9,hh0,hh22]
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h15,h20,h23,h24,h5,hh1,hh3,hh4,hh7,hh8]
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·rcases lt_or_ge g (5) with hh10|hh10
            ·linarith only[h12,h15,h24,h5,hh10,hh3,hh8,hh9]
            ·rcases lt_or_ge (g/4) (2) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge (g/8) (1) with hh12|hh12
              ·linarith only[h13,h14,hh11,hh12]
              ·rcases lt_or_ge (g/4) (3) with hh13|hh13
               ·linarith only[bad,h0,h13,h15,h2,h20,h24,h26,h3,h5,h9,hh12,hh13,hh7]
               ·rcases lt_or_ge ((r-e)/2) (5) with hh14|hh14
                ·rcases lt_or_ge u (17) with hh15|hh15
                 ·linarith only[bad,h11,h12,h13,h17,h2,h20,h24,h3,h9,hh0,hh12,hh13,hh14,hh15,hh7]
                 ·linarith only[bad,h12,h17,h2,h20,h22,h24,h25,h26,h3,h9,hh0,hh12,hh14,hh15,hh7]
                ·rcases lt_or_ge k (9) with hh15|hh15
                 ·linarith only[bad,h12,h2,h20,h24,h3,h5,h9,hh0,hh12,hh14,hh15,hh7]
                 ·rcases lt_or_ge g (14) with hh16|hh16
                  ·linarith only[bad,h0,h1,h12,h15,h20,h23,h24,h5,hh12,hh14,hh15,hh16,hh9]
                  ·rcases lt_or_ge (g/4) (4) with hh17|hh17
                   ·linarith only[h13,hh16,hh17]
                   ·rcases lt_or_ge (g/8) (2) with hh20|hh20
                    ·linarith only[h13,h14,hh17,hh20]
                    ·rcases lt_or_ge (g/4) (6) with hh21|hh21
                     ·linarith only[bad,h0,h13,h2,h20,h24,h26,h3,h5,h9,hh0,hh20,hh21,hh7]
                     ·rcases lt_or_ge ((r-e)/2) (9) with hh22|hh22
                      ·linarith only[bad,h12,h13,h14,h15,h2,h20,h24,h25,h26,h3,h9,hh21,hh22,hh7]
                      ·linarith only[bad,h0,h12,h14,h15,h2,h20,h24,h26,h3,h5,h9,hh22,hh7]
           ·rcases lt_or_ge k (4) with hh10|hh10
            ·linarith only[bad,h12,h15,h2,h20,h24,h3,h5,h9,hh1,hh10,hh3,hh9]
            ·rcases lt_or_ge r (5) with hh11|hh11
             ·linarith only[bad,h0,h1,h15,h20,h23,h24,h26,h5,hh1,hh10,hh11,hh9]
             ·rcases lt_or_ge g (6) with hh12|hh12
              ·linarith only[bad,h0,h2,h20,h23,h5,h9,hh1,hh10,hh11,hh12,hh9]
              ·rcases lt_or_ge (g/4) (2) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge (g/8) (1) with hh14|hh14
                ·linarith only[h13,h14,hh13,hh14]
                ·linarith only[bad,h0,h14,h15,h2,h20,h24,h26,h3,h5,h9,hh14,hh9]
       ·rcases lt_or_ge w (6) with hh6|hh6
        ·linarith only[bad,h0,h10,h12,h2,h20,h23,h24,h9,hh0,hh1,hh3,hh4,hh6]
        ·rcases lt_or_ge g (6) with hh7|hh7
         ·linarith only[bad,h0,h12,h2,h20,h23,h9,hh0,hh1,hh3,hh4,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[h13,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·rcases lt_or_ge ((r-e)/2) (4) with hh10|hh10
            ·linarith only[bad,h0,h10,h12,h2,h20,h23,h24,h26,h3,h9,hh0,hh10,hh9]
            ·rcases lt_or_ge k (9) with hh11|hh11
             ·linarith only[bad,h10,h12,h2,h20,h23,h24,h3,h9,hh0,hh10,hh11,hh9]
             ·rcases lt_or_ge g (14) with hh12|hh12
              ·linarith only[bad,h0,h10,h2,h20,h23,h24,h25,h9,hh0,hh11,hh12,hh9]
              ·rcases lt_or_ge (g/4) (4) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge (g/8) (2) with hh15|hh15
                ·linarith only[h13,h14,hh13,hh15]
                ·linarith only[bad,h0,h10,h14,h2,h20,h23,h24,h26,h3,h9,hh0,hh15]
end ProximityPrize.SubmissionBinaryLower.T60
end
