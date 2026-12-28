import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
section ProofsRatioLocal069
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uBDc (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  746*c <= 443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D+132*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h23 : 0 <= k+i-2*c := by clear * - ck;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 <= r+i-3*c := by clear * - cr;omega
 have h26 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h32 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 obtain hh0|hh0:=lt_or_ge (r) 2;obtain h33|h33:=h33;obtain h35|h35:=h35;obtain hh4|hh4:=lt_or_ge w 0;linarith only[bad,h0,h1,h11,h16,h25,h29,h30,h33,h35,h7,h8,hh4];obtain hh5|hh5:=lt_or_ge (((k-r+w+e)/2)) 0;linarith only[bad,h1,h16,h23,h24,h27,h29,h30,h35,h5,h7,h9,hh4,hh5];obtain hh7|hh7:=lt_or_ge (c) 1;obtain hh8|hh8:=lt_or_ge (k+i) 1;linarith only[bad,h0,h1,h11,h16,h24,h25,h28,h30,h31,h35,hh5,hh7,hh8];linarith only[bad,h1,h11,h19,h25,h29,h30,h31,h33,h7,hh7,hh8];linarith only[h25,h3,h4,hh0,hh7];obtain h32|h32:=h32;obtain hh5|hh5:=lt_or_ge ((k-r+w+e)/4) 0;linarith only[bad,h1,h16,h19,h20,h23,h29,h30,h32,h4,h5,h8,hh0,hh5];obtain hh6|hh6:=lt_or_ge (((k-r+w+e)/2)) 0;linarith only[h20,h27,hh5,hh6];obtain hh7|hh7:=lt_or_ge k 1;linarith only[bad,h0,h1,h11,h16,h23,h24,h28,h30,h32,h35,hh6,hh7];linarith only[bad,h0,h1,h16,h25,h28,h29,h30,h33,h35,h6,hh0,hh6,hh7];obtain hh5|hh5:=lt_or_ge ((k-r+w+e)/4) 0;linarith only[h16,h20,h32,h5,hh0,hh5];obtain hh6|hh6:=lt_or_ge (((k-r+w+e)/2)) 0;linarith only[h20,h27,hh5,hh6];obtain hh7|hh7:=lt_or_ge k 1;linarith only[bad,h0,h1,h11,h16,h23,h24,h28,h30,h32,h35,hh6,hh7];linarith only[bad,h0,h1,h16,h25,h28,h29,h30,h33,h35,h6,hh0,hh6,hh7];linarith only[h33,hh0];obtain hh1|hh1:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h6,hh0,hh1]
 obtain h32|h32:=h32;linarith only[bad,h0,h1,h12,h19,h24,h25,h29,h30,h32,h4,hh0,hh1];obtain h26|h26:=h26;linarith only[bad,h0,h1,h12,h19,h24,h26,h29,h30,h32,h4,hh0,hh1];linarith only[bad,h0,h1,h12,h19,h23,h24,h26,h29,h30,h32,hh0,hh1];rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h23 : 0 <= k+i-2*c := by clear * - ck;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 <= r+i-3*c := by clear * - cr;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 have h34 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by clear * - far;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 obtain h34|h34:=h34;linarith only[bad,h0,h1,h19,h24,h25,h29,h30,h33,h34,h4,h6];linarith only[bad,h0,h1,h19,h23,h24,h29,h30,h34,h4,h6,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h25 : 0 <= r+i-3*c := by clear * - cr;omega
 have h26 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h35 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h36 : 0 <= e-i := by clear * - no ge;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 <= r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 obtain h43|h43:=h43;linarith only[bad,h0,h1,h24,h29,h3,h32,h34,h37,h42,h43,h44,h6];obtain h33|h33:=h33;obtain hh6|hh6:=lt_or_ge (e) 1;linarith only[bad,h1,h11,h24,h25,h33,h36,h37,h41,h53,hh6];obtain h39|h39:=h39;obtain hh8|hh8:=lt_or_ge (c) 1;linarith only[bad,h1,h33,h36,h37,h39,h41,h43,h44,h50,hh6,hh8];obtain hh9|hh9:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h25,h3,h4,h6,hh8,hh9];linarith only[bad,h0,h1,h12,h24,h25,h33,h37,h39,h43,h44,h6,hh9];obtain hh8|hh8:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h39,h6,hh8];obtain h26|h26:=h26;linarith only[bad,h0,h1,h12,h24,h26,h33,h37,h43,h44,h52,h6,hh8];linarith only[bad,h0,h1,h12,h24,h25,h26,h33,h37,h43,h44,h6,hh8];obtain hh6|hh6:=lt_or_ge (k+i) 1;linarith only[bad,h1,h24,h3,h33,h36,h37,h41,h50,h51,hh6];obtain h35|h35:=h35;obtain hh8|hh8:=lt_or_ge (c) 1;obtain h46|h46:=h46;linarith only[bad,h1,h24,h33,h35,h36,h37,h4,h43,h44,h46,hh8];linarith only[bad,h1,h33,h35,h36,h37,h4,h41,h46,hh6,hh8];obtain h46|h46:=h46;linarith only[bad,h1,h24,h25,h33,h35,h36,h37,h4,h43,h44,h46];obtain hh10|hh10:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h25,h3,h4,h6,hh10,hh8];linarith only[bad,h1,h12,h24,h25,h33,h35,h36,h37,h46,hh10,hh8];obtain hh9|hh9:=lt_or_ge (v) 1;obtain h46|h46:=h46;linarith only[bad,h1,h24,h25,h33,h36,h37,h4,h43,h44,h46,hh9]
 obtain hh11|hh11:=lt_or_ge (c) 1;linarith only[bad,h1,h33,h36,h37,h4,h41,h46,hh11,hh6,hh9];obtain hh12|hh12:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h25,h3,h4,h6,hh11,hh12];linarith only[bad,h1,h12,h24,h25,h33,h35,h37,h46,hh11,hh12,hh9];obtain h26|h26:=h26;linarith only[bad,h1,h24,h26,h33,h35,h37,h4,h43,h44,h52,hh9];linarith only[h26,hh9]
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h22 : 0 <= a-4*c := by clear * - ca;omega
 have h24 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 by_contra! bad69
 have bad : 0 <= -1-(443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D-746*c+132*y) := by clear * - bad69;omega
 obtain hh0|hh0:=lt_or_ge (k+i) 21;linarith only[bad,h0,h10,h19,h2,h24,h29,h3,h30,h33,h6,h9,hh0];obtain hh1|hh1:=lt_or_ge (v) 1;obtain hh2|hh2:=lt_or_ge (((k-r+w+e)/2)) 21;linarith only[bad,h0,h1,h16,h19,h22,h24,h27,h29,h30,h33,h9,hh0,hh1,hh2];obtain hh3|hh3:=lt_or_ge y 0;obtain hh4|hh4:=lt_or_ge ((k-r+w+e)/4) 11;linarith only[h20,h28,hh2,hh3,hh4];obtain hh5|hh5:=lt_or_ge (((k-r+w+e)/2)) 22;linarith only[h20,h27,hh4,hh5];obtain hh6|hh6:=lt_or_ge ((g/32)) 2;linarith only[bad,h1,h13,h16,h19,h22,h24,h28,h33,h34,h35,h4,h6,hh1,hh5,hh6];linarith only[bad,h0,h1,h10,h13,h19,h22,h29,h33,h34,h35,h6,h9,hh6];linarith only[bad,h0,h1,h10,h19,h22,h30,h33,h34,h35,h6,h9,hh3];linarith only[bad,h0,h1,h10,h19,h22,h24,h29,h30,h33,h34,h6,hh1]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal069
section ProofsRatioLocal269
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uDFx (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  0 <= 1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h32 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 obtain h32|h32:=h32;obtain hh5|hh5:=lt_or_ge ((k-r+w+e)/4) 0;linarith only[bad,h0,h1,h16,h19,h20,h29,h30,h32,h5,h9,hh5];obtain hh6|hh6:=lt_or_ge (((k-r+w+e)/2)) 0;linarith only[h20,h27,hh5,hh6];obtain hh7|hh7:=lt_or_ge ((k-r+w)/2) 0;linarith only[bad,h0,h1,h16,h18,h19,h28,h30,h32,h6,h9,hh6,hh7];obtain hh8|hh8:=lt_or_ge (k+i) 1;linarith only[bad,h0,h1,h11,h16,h17,h28,h30,h31,h7,h9,hh6,hh7,hh8];obtain h33|h33:=h33;linarith only[bad,h0,h1,h11,h19,h29,h30,h31,h33,h7,hh8];obtain hh10|hh10:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h33,h6,hh10];linarith only[bad,h0,h1,h12,h16,h17,h28,h30,h33,h4,h9,hh10,hh6,hh7];obtain h35|h35:=h35;obtain h33|h33:=h33;obtain hh6|hh6:=lt_or_ge (k+i) 1;obtain hh7|hh7:=lt_or_ge (((k-r+w+e)/2)) 0;linarith only[bad,h0,h1,h16,h27,h29,h30,h32,h33,h35,h5,h9,hh7];linarith only[bad,h0,h1,h11,h16,h28,h30,h31,h35,h7,h9,hh6,hh7];linarith only[bad,h0,h1,h11,h19,h29,h30,h31,h33,h7,hh6];obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h33,h6,hh6];obtain hh7|hh7:=lt_or_ge (k+i) 3;obtain hh9|hh9:=lt_or_ge (r) 3;obtain hh10|hh10:=lt_or_ge ((k-r+w+e)/4) 0;linarith only[h16,h20,h32,h5,hh10,hh9];obtain hh11|hh11:=lt_or_ge (((k-r+w+e)/2)) 0;linarith only[h20,h27,hh10,hh11];linarith only[bad,h0,h1,h12,h16,h28,h30,h33,h35,h9,hh11,hh6,hh7]
 linarith only[bad,h0,h1,h16,h29,h30,h35,h4,h6,h9,hh7,hh9];linarith only[bad,h0,h1,h12,h19,h29,h30,h33,h4,hh6,hh7];obtain hh5|hh5:=lt_or_ge (k+i) 1;obtain hh6|hh6:=lt_or_ge (((k-r+w+e)/2)) 0;obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h16,h27,h32,hh6,hh7];linarith only[bad,h0,h1,h12,h19,h29,h30,h32,h5,h9,hh5,hh7];linarith only[bad,h0,h1,h11,h16,h28,h30,h32,h35,h9,hh5,hh6];obtain h33|h33:=h33;linarith only[bad,h0,h1,h11,h16,h29,h30,h32,h33,h35,hh5];obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h33,h6,hh7];obtain hh8|hh8:=lt_or_ge (v) 1;linarith only[bad,h0,h1,h12,h16,h19,h29,h30,h33,h35,hh5,hh7,hh8];obtain hh10|hh10:=lt_or_ge (k+i) 2;linarith only[h2,h32,h9,hh10,hh8];obtain hh11|hh11:=lt_or_ge ((k-r+w+e)/4) 0;linarith only[bad,h0,h1,h16,h19,h20,h29,h30,h32,h4,h5,hh10,hh11];obtain hh12|hh12:=lt_or_ge (((k-r+w+e)/2)) 0;linarith only[h20,h27,hh11,hh12];linarith only[bad,h0,h1,h12,h16,h28,h30,h33,h35,h4,h9,hh12,hh7];rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 have h34 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by clear * - far;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 obtain h34|h34:=h34;linarith only[bad,h0,h1,h19,h29,h30,h33,h34,h4,h6,h9];linarith only[bad,h0,h1,h19,h29,h30,h34,h4,h6,h8,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h35 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h36 : 0 <= e-i := by clear * - no ge;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 <= r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 obtain h43|h43:=h43;linarith only[bad,h0,h1,h29,h32,h34,h4,h42,h43,h44,h6,h9];obtain h33|h33:=h33;obtain h39|h39:=h39;linarith only[bad,h0,h1,h11,h33,h39,h41,h42,h50,h52];obtain h46|h46:=h46;linarith only[bad,h0,h1,h33,h4,h43,h44,h46,h51,h6,h9];obtain hh7|hh7:=lt_or_ge (v) 1;linarith only[bad,h0,h1,h33,h39,h41,h42,h50,h51,hh7];linarith only[bad,h0,h1,h33,h37,h46,h52,h53,h6,hh7];obtain hh5|hh5:=lt_or_ge (k+i) 1;linarith only[bad,h0,h1,h33,h41,h5,h51,h52,h9,hh5];obtain hh6|hh6:=lt_or_ge (i) 1;obtain h46|h46:=h46;obtain h35|h35:=h35;linarith only[bad,h0,h1,h33,h35,h43,h44,h46,h5,h51,h9];obtain hh9|hh9:=lt_or_ge ((r-e)/2) 3;linarith only[h12,h46,h6,hh6,hh9];obtain hh10|hh10:=lt_or_ge (k+i) 4;linarith only[bad,h0,h1,h12,h33,h35,h42,h43,h44,h51,hh10,hh9];linarith only[bad,h0,h1,h33,h35,h4,h42,h43,h44,h51,hh10];obtain h35|h35:=h35;linarith only[bad,h0,h1,h33,h35,h37,h41,h46,h5,hh5];obtain hh9|hh9:=lt_or_ge (v) 1;linarith only[bad,h0,h1,h33,h35,h37,h41,h46,hh5,hh9];linarith only[bad,h0,h1,h33,h35,h37,h46,h52,h53,hh9];linarith only[bad,h1,h33,h36,h37,h4,h43,h44,h9,hh5,hh6]
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h31 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 have h36 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by clear * - va vn iv ii;omega
 by_contra! bad69
 have bad : 0 <= -1-(1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y) := by clear * - bad69;omega
 obtain hh0|hh0:=lt_or_ge w 39;linarith only[bad,h0,h1,h10,h19,h29,h30,h33,h4,h6,h9,hh0];obtain hh1|hh1:=lt_or_ge (((k-r+w+e)/2)) 18;linarith only[bad,h0,h1,h10,h16,h19,h27,h29,h33,h4,h5,h9,hh0,hh1];obtain hh3|hh3:=lt_or_ge w 40;linarith only[bad,h0,h1,h10,h16,h19,h28,h30,h33,h4,h6,h9,hh1,hh3];obtain h31|h31:=h31;obtain hh6|hh6:=lt_or_ge ((r-e)/2) 11;linarith only[bad,h1,h10,h12,h19,h29,h3,h30,h33,h34,h6,h9,hh6];obtain hh7|hh7:=lt_or_ge ((g/32)) 2;linarith only[bad,h0,h1,h10,h12,h13,h19,h29,h31,h33,h5,h9,hh6,hh7];linarith only[bad,h0,h1,h10,h13,h19,h29,h31,h33,h34,h6,h9,hh7];obtain hh5|hh5:=lt_or_ge ((r-e)/2) 11;linarith only[bad,h1,h10,h12,h19,h29,h3,h30,h33,h34,h6,h9,hh5];obtain h36|h36:=h36;obtain hh7|hh7:=lt_or_ge ((g/32)) 2;linarith only[bad,h0,h1,h10,h12,h13,h19,h29,h31,h33,h36,h9,hh5,hh7];linarith only[bad,h0,h1,h10,h13,h19,h29,h33,h34,h36,h6,h9,hh7];obtain hh8|hh8:=lt_or_ge (v) 1;obtain hh9|hh9:=lt_or_ge (k+i) 23;linarith only[bad,h0,h1,h12,h19,h29,h31,h33,h36,h9,hh5,hh8,hh9];linarith only[bad,h0,h1,h19,h29,h33,h35,h36,h6,h9,hh8,hh9];obtain hh9|hh9:=lt_or_ge (k-r+w) 37;linarith only[bad,h0,h1,h16,h19,h29,h33,h36,h4,h6,h9,hh3,hh9];obtain hh11|hh11:=lt_or_ge ((k-r+w+e)/4) 10;linarith only[h20,h31,hh11,hh9];obtain hh12|hh12:=lt_or_ge (((k-r+w+e)/2)) 20
 linarith only[h20,h27,hh11,hh12];obtain hh13|hh13:=lt_or_ge (k+i) 23;linarith only[bad,h0,h16,h19,h2,h28,h30,h33,h36,h6,h9,hh12,hh13,hh8];obtain hh14|hh14:=lt_or_ge w 42;linarith only[bad,h0,h1,h19,h29,h30,h33,h36,h4,h6,hh13,hh14];obtain hh15|hh15:=lt_or_ge ((k-r+w)/2) 20;linarith only[bad,h0,h1,h16,h18,h19,h28,h33,h36,h4,h6,h9,hh12,hh14,hh15];obtain hh16|hh16:=lt_or_ge (2*k-w+3*i-b-4*v) 2;obtain hh17|hh17:=lt_or_ge ((k-r+w+e)/4) 11;linarith only[bad,h0,h1,h16,h17,h20,h29,h31,h33,h36,h4,h9,hh14,hh15,hh17];obtain hh18|hh18:=lt_or_ge (((k-r+w+e)/2)) 22;linarith only[h20,h27,hh17,hh18];obtain hh19|hh19:=lt_or_ge (r) 24;linarith only[bad,h0,h1,h16,h19,h27,h28,h33,h34,h36,h6,hh18,hh19,hh8];obtain hh20|hh20:=lt_or_ge ((r-e)/2) 12;linarith only[h12,h6,hh19,hh20];obtain hh21|hh21:=lt_or_ge (k+i) 25;linarith only[bad,h0,h12,h16,h19,h2,h28,h31,h33,h36,h9,hh18,hh20,hh21,hh8];obtain hh22|hh22:=lt_or_ge ((g/32)) 2;linarith only[h0,h1,h12,h13,h31,h33,h36,h4,hh16,hh20,hh21,hh22];obtain hh23|hh23:=lt_or_ge (r) 45;linarith only[h13,h33,h34,h36,h4,hh22,hh23,hh8];obtain hh24|hh24:=lt_or_ge ((g/32)) 3;linarith only[bad,h0,h1,h13,h19,h29,h33,h36,h4,h6,h9,hh23,hh24];linarith only[bad,h0,h1,h13,h19,h29,h33,h34,h36,h4,h6,h9,hh24];linarith only[bad,h0,h1,h19,h29,h33,h34,h36,h4,h6,hh14,hh16]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal269
section ProofsRatioLocal169
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uDFw (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  0 <= 1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h32 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 have h35 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 obtain hh0|hh0:=lt_or_ge (i) 1;obtain hh1|hh1:=lt_or_ge ((r-e)/2) 2;obtain h32|h32:=h32;obtain hh5|hh5:=lt_or_ge ((k-r+w+e)/4) 0;linarith only[bad,h0,h1,h16,h19,h20,h29,h30,h32,h5,h9,hh5];obtain hh6|hh6:=lt_or_ge (((k-r+w+e)/2)) 0;linarith only[h20,h27,hh5,hh6];obtain hh7|hh7:=lt_or_ge ((k-r+w)/2) 0;linarith only[bad,h0,h1,h16,h18,h19,h28,h30,h32,h6,h9,hh6,hh7];obtain hh8|hh8:=lt_or_ge (k+i) 1;linarith only[bad,h0,h11,h16,h17,h2,h28,h3,h30,h31,h9,hh6,hh7,hh8];obtain hh9|hh9:=lt_or_ge (e) 1;obtain h33|h33:=h33;linarith only[bad,h0,h1,h11,h19,h29,h30,h31,h33,hh8,hh9];linarith only[bad,h0,h1,h16,h17,h28,h30,h33,h4,hh6,hh7,hh9];obtain h33|h33:=h33;obtain hh11|hh11:=lt_or_ge (((k-r+w+e)/2)) 1;linarith only[bad,h0,h1,h11,h16,h17,h27,h29,h30,h33,hh11,hh7,hh8,hh9];linarith only[bad,h0,h1,h11,h16,h19,h28,h30,h31,h33,h6,hh11,hh8];obtain hh11|hh11:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h33,h6,hh11];linarith only[bad,h0,h1,h12,h16,h17,h28,h30,h33,h4,hh11,hh6,hh7,hh9];obtain hh4|hh4:=lt_or_ge ((k-r+w+e)/4) 0;linarith only[h12,h16,h20,h32,hh1,hh4];obtain hh5|hh5:=lt_or_ge (((k-r+w+e)/2)) 0;linarith only[h20,h27,hh4,hh5];obtain h35|h35:=h35;obtain hh7|hh7:=lt_or_ge (k+i) 1;linarith only[bad,h0,h11,h16,h2,h28,h3,h30,h31,h35,h9,hh5,hh7];obtain hh8|hh8:=lt_or_ge (e) 1
 obtain h33|h33:=h33;linarith only[bad,h0,h1,h11,h19,h29,h30,h31,h33,hh7,hh8];linarith only[bad,h0,h1,h16,h28,h30,h33,h35,h4,hh5,hh8];obtain hh9|hh9:=lt_or_ge (2*k-w+3*i-b-4*v) 2;obtain hh10|hh10:=lt_or_ge (r) 2;obtain hh11|hh11:=lt_or_ge (((k-r+w+e)/2)) 1;obtain h33|h33:=h33;linarith only[h1,h16,h27,h33,hh0,hh10,hh11,hh7,hh8,hh9];linarith only[h33,hh10];obtain h33|h33:=h33;linarith only[bad,h0,h1,h11,h16,h19,h28,h30,h31,h33,h6,hh11,hh7];linarith only[h33,hh10];obtain hh11|hh11:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h6,hh10,hh11];obtain h33|h33:=h33;linarith only[bad,h0,h1,h12,h16,h19,h29,h30,h33,h35,h9,hh11,hh8];linarith only[bad,h0,h1,h12,h16,h28,h30,h33,h35,h4,hh11,hh5,hh8];obtain h33|h33:=h33;linarith only[bad,h0,h1,h11,h16,h19,h29,h30,h33,h35,hh8,hh9];obtain hh11|hh11:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h33,h6,hh11];linarith only[bad,h0,h1,h12,h16,h29,h30,h33,h35,h4,hh11,hh8,hh9];obtain hh7|hh7:=lt_or_ge (k+i) 1;linarith only[bad,h0,h11,h16,h2,h28,h3,h30,h35,h9,hh5,hh7];obtain h33|h33:=h33;obtain hh9|hh9:=lt_or_ge (((k-r+w+e)/2)) 1;linarith only[bad,h0,h1,h11,h16,h27,h29,h30,h33,h35,hh7,hh9];linarith only[bad,h0,h1,h11,h16,h28,h30,h31,h33,h35,h6,hh7,hh9];obtain hh9|hh9:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h33,h6,hh9];linarith only[bad,h0,h1,h12,h16,h28,h30,h33,h35,h4,h9,hh5,hh9]
 linarith only[bad,h0,h1,h12,h19,h29,h30,h4,h5,h8,h9,hh1];linarith only[bad,h1,h11,h19,h29,h30,h4,h7,h8,h9,hh0];rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 linarith only[bad,h0,h1,h19,h29,h30,h33,h4,h6,h8,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h35 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h45 : 0 <= r+i-2 \/ 0 <= D-g := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 have h52 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
 have h53 : 0 <= r-3*v := by clear * - vr er rn vn ii iv ve en eu;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 obtain h33|h33:=h33;obtain h39|h39:=h39;linarith only[bad,h0,h1,h11,h33,h37,h39,h41,h42,h50];obtain h43|h43:=h43;linarith only[bad,h0,h1,h32,h33,h34,h4,h42,h43,h44,h6,h9];obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1;linarith only[h12,h39,h6,hh7];obtain h46|h46:=h46;linarith only[bad,h0,h1,h33,h42,h43,h44,h46,h52,h6,h9];obtain hh9|hh9:=lt_or_ge (v) 1;linarith only[bad,h0,h1,h12,h33,h42,h46,h51,h6,hh7,hh9];linarith only[bad,h0,h1,h12,h33,h37,h46,h52,h6,hh7,hh9];obtain h43|h43:=h43;linarith only[bad,h0,h1,h29,h32,h34,h4,h42,h43,h44,h6,h9];obtain h46|h46:=h46;obtain h35|h35:=h35;linarith only[bad,h0,h1,h33,h35,h43,h44,h46,h5,h51,h9];obtain hh8|hh8:=lt_or_ge (v) 1;linarith only[bad,h0,h1,h33,h35,h43,h44,h46,h51,h9,hh8];obtain hh9|hh9:=lt_or_ge (k+i) 4;linarith only[h2,h4,h46,h51,hh8,hh9];obtain hh10|hh10:=lt_or_ge (2*k-w+3*i-b-4*v) 1;obtain hh11|hh11:=lt_or_ge ((r-e)/2) 4;linarith only[h0,h1,h12,h37,h4,h6,hh10,hh11,hh9];linarith only[bad,h0,h1,h12,h33,h35,h4,h43,h44,h51,h9,hh11];linarith only[bad,h0,h1,h33,h35,h37,h4,h43,h44,hh10,hh9];obtain hh6|hh6:=lt_or_ge w 2;obtain h45|h45:=h45;obtain h35|h35:=h35;linarith only[bad,h0,h1,h33,h35,h37,h41,h45,h5,hh6];obtain hh9|hh9:=lt_or_ge (v) 1;linarith only[bad,h0,h1,h33,h35,h41,h46,h50,hh6,hh9];linarith only[bad,h0,h1,h33,h35,h37,h46,h52,h53,hh9]
 linarith only[bad,h0,h1,h33,h41,h42,h45,h5,h51,h52];linarith only[bad,h0,h1,h33,h42,h46,h5,h9,hh6]
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h31 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
 have h32 : 0 <= e-i := by clear * - no ge;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 have h36 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by clear * - va vn iv ii;omega
 by_contra! bad69
 have bad : 0 <= -1-(1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y) := by clear * - bad69;omega
 obtain hh0|hh0:=lt_or_ge w 39;linarith only[bad,h0,h1,h10,h19,h29,h30,h33,h4,h6,h9,hh0];obtain hh1|hh1:=lt_or_ge (k-r+w) 36;linarith only[bad,h0,h1,h10,h16,h19,h29,h33,h4,h6,h9,hh0,hh1];obtain hh2|hh2:=lt_or_ge (k+i) 21;linarith only[bad,h0,h10,h19,h2,h29,h3,h30,h33,h6,h9,hh2];obtain hh3|hh3:=lt_or_ge ((k-r+w)/2) 18;linarith only[h18,hh1,hh3];obtain hh4|hh4:=lt_or_ge w 40;linarith only[bad,h0,h1,h10,h16,h17,h29,h30,h33,h4,h6,hh1,hh3,hh4];obtain hh5|hh5:=lt_or_ge (((k-r+w+e)/2)) 19;linarith only[bad,h0,h1,h10,h16,h17,h27,h29,h33,h4,h6,h9,hh3,hh4,hh5];obtain hh6|hh6:=lt_or_ge ((k-r+w)/2) 19;linarith only[bad,h0,h1,h10,h16,h18,h19,h28,h33,h4,h6,h9,hh4,hh5,hh6];obtain hh7|hh7:=lt_or_ge ((k-r+w+e)/4) 10;linarith only[bad,h0,h1,h10,h16,h17,h18,h20,h28,h33,h4,h9,hh4,hh5,hh6,hh7];obtain hh8|hh8:=lt_or_ge (((k-r+w+e)/2)) 20;linarith only[h20,h27,hh7,hh8];obtain hh9|hh9:=lt_or_ge (2*k-w+3*i-b-4*v) 1;obtain hh10|hh10:=lt_or_ge (e) 1;obtain hh11|hh11:=lt_or_ge (r) 22;linarith only[h10,h3,h30,h32,h33,h34,hh10,hh11];obtain hh12|hh12:=lt_or_ge (k+i) 22;linarith only[bad,h0,h1,h10,h19,h29,h30,h33,h9,hh10,hh11,hh12];obtain hh13|hh13:=lt_or_ge ((g/32)) 2;obtain h31|h31:=h31;linarith only[bad,h0,h1,h13,h19,h29,h31,h35,hh10,hh12,hh13,hh9];linarith only[h31,hh10]
 obtain h31|h31:=h31;linarith only[bad,h0,h1,h10,h13,h19,h29,h31,h33,h34,h9,hh10,hh13];linarith only[h31,hh10];obtain hh11|hh11:=lt_or_ge (((k-r+w+e)/2)) 21;obtain hh12|hh12:=lt_or_ge (r) 23;linarith only[bad,h1,h10,h16,h19,h27,h29,h30,h33,h9,hh10,hh11,hh12,hh2];obtain hh13|hh13:=lt_or_ge ((g/32)) 2;obtain h36|h36:=h36;linarith only[bad,h0,h1,h13,h16,h19,h28,h29,h36,h6,h9,hh12,hh13,hh8];obtain hh15|hh15:=lt_or_ge ((r-e)/2) 12;linarith only[bad,h0,h1,h12,h16,h19,h27,h29,h30,h33,h36,h6,h9,hh11,hh15];linarith only[bad,h0,h1,h12,h13,h16,h19,h28,h33,h36,h4,h9,hh10,hh13,hh15,hh8];linarith only[bad,h0,h1,h10,h13,h16,h19,h27,h29,h33,h4,h6,h9,hh11,hh13];obtain hh12|hh12:=lt_or_ge ((k-r+w+e)/4) 11;linarith only[h20,h27,hh11,hh12];obtain hh13|hh13:=lt_or_ge (((k-r+w+e)/2)) 22;linarith only[h20,h27,hh12,hh13];obtain hh14|hh14:=lt_or_ge (k+i) 22;linarith only[bad,h10,h16,h19,h2,h27,h28,h3,h33,h35,h6,h9,hh13,hh14];obtain hh15|hh15:=lt_or_ge ((r-e)/2) 11;linarith only[bad,h1,h10,h12,h16,h19,h28,h3,h33,h34,h6,hh13,hh14,hh15,hh9];obtain hh16|hh16:=lt_or_ge (k+i) 23;linarith only[bad,h0,h10,h12,h16,h19,h2,h28,h3,h33,h6,h9,hh13,hh15,hh16];obtain h36|h36:=h36;obtain hh18|hh18:=lt_or_ge ((g/32)) 2;linarith only[bad,h0,h1,h13,h19,h29,h35,h36,h6,hh16,hh18,hh9];obtain hh19|hh19:=lt_or_ge (i) 1
 obtain hh20|hh20:=lt_or_ge (k+i) 43;linarith only[bad,h0,h10,h13,h19,h2,h29,h3,h33,h6,h9,hh18,hh20];obtain hh22|hh22:=lt_or_ge (a) 2;obtain hh23|hh23:=lt_or_ge g 65;linarith only[h1,h33,h35,h36,hh10,hh19,hh20,hh22,hh23,hh9];obtain hh24|hh24:=lt_or_ge ((g/32)) 3;linarith only[h13,hh23,hh24];obtain hh25|hh25:=lt_or_ge ((r-e)/2) 32;linarith only[h10,h12,h13,h33,h35,h6,hh19,hh24,hh25];obtain hh26|hh26:=lt_or_ge ((g/32)) 4;linarith only[bad,h0,h1,h10,h12,h13,h19,h29,h33,h36,h6,h9,hh25,hh26];linarith only[bad,h0,h1,h10,h13,h19,h29,h33,h34,h36,h6,h9,hh26];linarith only[bad,h0,h1,h19,h29,h33,h35,h36,h6,h9,hh20,hh22];linarith only[bad,h1,h10,h13,h19,h29,h33,h34,h36,h6,h9,hh18,hh19];obtain hh18|hh18:=lt_or_ge g 33;linarith only[h1,h16,h27,h33,h34,h36,h6,hh13,hh16,hh18,hh9];obtain hh19|hh19:=lt_or_ge ((g/32)) 2;linarith only[h13,hh18,hh19];obtain hh20|hh20:=lt_or_ge (v) 1;obtain hh21|hh21:=lt_or_ge (k+i) 43;linarith only[bad,h0,h13,h19,h2,h29,h3,h33,h36,h6,h9,hh19,hh21];obtain hh22|hh22:=lt_or_ge ((g/32)) 3;linarith only[bad,h1,h13,h19,h29,h33,h35,h36,h6,hh20,hh21,hh22,hh9];linarith only[bad,h0,h1,h13,h19,h29,h33,h35,h36,h6,h9,hh20,hh22];obtain hh21|hh21:=lt_or_ge (k+i) 44;linarith only[bad,h0,h13,h19,h2,h29,h33,h36,h6,h9,hh19,hh20,hh21];obtain hh22|hh22:=lt_or_ge (r) 45
 linarith only[h13,h33,h34,h36,h4,hh19,hh20,hh22];obtain hh23|hh23:=lt_or_ge (((k-r+w+e)/2)) 42;linarith only[bad,h0,h1,h16,h19,h27,h29,h33,h36,h4,h6,h9,hh21,hh23];obtain hh24|hh24:=lt_or_ge (k+i) 45;linarith only[bad,h0,h16,h19,h2,h28,h33,h36,h6,h9,hh20,hh22,hh23,hh24];obtain hh25|hh25:=lt_or_ge ((g/32)) 3;linarith only[h0,h1,h13,h33,h36,h4,hh22,hh24,hh25,hh9];obtain hh26|hh26:=lt_or_ge ((r-e)/2) 33;linarith only[h12,h13,h33,h34,h36,h4,h6,hh20,hh25,hh26];obtain hh27|hh27:=lt_or_ge ((g/32)) 4;linarith only[bad,h0,h1,h12,h13,h19,h29,h33,h36,h4,h6,h9,hh26,hh27];linarith only[bad,h0,h1,h13,h19,h29,h33,h34,h36,h4,h6,h9,hh27];obtain hh10|hh10:=lt_or_ge (k+i) 22;linarith only[bad,h0,h10,h19,h2,h29,h3,h30,h33,h6,hh10,hh9];obtain hh11|hh11:=lt_or_ge ((k-r+w)/2) 20;linarith only[bad,h0,h1,h10,h16,h18,h19,h28,h30,h33,h4,h6,hh11,hh8,hh9];obtain h36|h36:=h36;obtain hh13|hh13:=lt_or_ge (r) 22;linarith only[bad,h1,h10,h19,h29,h3,h30,h33,h34,h6,hh10,hh13];obtain hh14|hh14:=lt_or_ge ((r-e)/2) 11;linarith only[h12,h6,hh13,hh14];obtain hh15|hh15:=lt_or_ge (k+i) 23;linarith only[bad,h0,h1,h10,h12,h19,h29,h33,h36,h6,hh14,hh15,hh9];obtain hh17|hh17:=lt_or_ge ((g/32)) 2;linarith only[bad,h0,h1,h12,h13,h19,h29,h35,h36,h6,hh14,hh15,hh17];obtain hh18|hh18:=lt_or_ge (k+i) 44
 linarith only[bad,h0,h10,h13,h19,h2,h29,h3,h33,h6,hh17,hh18,hh9];obtain hh19|hh19:=lt_or_ge ((g/32)) 3;linarith only[bad,h0,h1,h13,h19,h29,h34,h35,h36,h6,hh18,hh19];linarith only[bad,h0,h1,h10,h13,h19,h29,h33,h34,h36,h6,hh19,hh9];obtain hh13|hh13:=lt_or_ge ((r-e)/2) 11;linarith only[bad,h1,h12,h19,h29,h30,h33,h34,h35,h36,h6,hh13,hh9];obtain hh14|hh14:=lt_or_ge (k+i) 23;linarith only[bad,h0,h1,h12,h19,h29,h30,h33,h36,h6,hh13,hh14,hh9];obtain hh15|hh15:=lt_or_ge (v) 1;obtain hh16|hh16:=lt_or_ge ((g/32)) 2;linarith only[bad,h0,h1,h12,h13,h19,h29,h33,h35,h36,hh13,hh14,hh15,hh16];linarith only[bad,h0,h1,h13,h19,h29,h33,h35,h36,h6,hh15,hh16,hh9];obtain hh16|hh16:=lt_or_ge ((r-e)/2) 12;obtain hh17|hh17:=lt_or_ge (((k-r+w+e)/2)) 22;linarith only[h12,h16,h2,h27,h30,h33,h36,h4,h6,hh15,hh16,hh17,hh9];linarith only[bad,h0,h1,h12,h16,h19,h27,h28,h33,h34,h36,h6,hh15,hh16,hh17];obtain hh17|hh17:=lt_or_ge (k-r+w) 41;linarith only[bad,h0,h1,h12,h16,h17,h29,h33,h36,h4,h6,hh11,hh16,hh17,hh9];obtain h31|h31:=h31;linarith only[h31,hh15];obtain hh19|hh19:=lt_or_ge (((k-r+w+e)/2)) 21;linarith only[h27,h31,hh17,hh19];obtain hh20|hh20:=lt_or_ge ((g/32)) 2;linarith only[bad,h0,h1,h12,h13,h16,h19,h28,h31,h33,h36,h4,hh16,hh19,hh20,hh9];obtain hh21|hh21:=lt_or_ge (r) 45
 linarith only[h13,h33,h34,h36,h4,hh15,hh20,hh21];obtain hh22|hh22:=lt_or_ge ((g/32)) 3;linarith only[bad,h0,h1,h13,h19,h29,h33,h36,h4,h6,hh21,hh22,hh9];linarith only[bad,h0,h1,h13,h19,h29,h33,h34,h36,h4,h6,hh22,hh9]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioLocal169
