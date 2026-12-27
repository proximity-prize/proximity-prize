import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y zh : ℤ}
theorem cost4round71 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (site:g=0 → i+v>0 → e=0)
 (zr:Z5.Round71 false (e+u) (zh+(e+u)))
 (sn:u=0 → 0<n → 0<g → Z5.Round71 false (e+n) (zh+e)) :
 75*c ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have large:=mid.large
 simp [Z5.Round71] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h14 : 0 ≤ r-3*c := by clear * - cr;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h17 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h23 : 0 ≤ -c ∨ 0 ≤ k+i-3 ∨ 0 ≤ c-2 := by clear * - ck;omega
  have h25 : 0 ≤ (k-r+w+e)-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h26 : 0 ≤ (k-r+w+e)-8*((k-r+w+e)/8) ∧ 0 ≤ 5-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ zh+(k-r+w+e)-8*((k-r+w+e)/8) := by clear * - zr ord zd;omega
  have h32 : 0 ≤ zh+5 := by clear * - zr tw ord zd;omega
  have h33 : 0 ≤ zh+(k-r+w+e)-4*((k-r+w+e)/4)+4 := by clear * - zr tw ord zd;omega
  have h34 : 0 ≤ k-a-2*g+2*w ∨ 0 ≤ 2*k-r+2*w := by clear * - shift;omega
  have h36 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h37 : 0 ≤ r+i-w := by clear * - wi;omega
  have h39 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h41 : 0 ≤ D+k-r+w ∨ 0 ≤ D-k+r-w := by clear * - zl;omega
  have h42 : 0 ≤ -v ∨ 0 ≤ k-1+2*w ∧ 0 ≤ 1-k-2*w ∨ 0 ≤ 2*k-2-r+2*w := by clear * - three g0 vn iv ii;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases lt_or_ge ((k-r+w+e)/8) (0) with hh0|hh0
  ·rcases lt_or_ge w (1) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (2) with hh2|hh2
    ·rcases h34 with h34|h34
     ·exfalso;linarith only[h10,h16.2,h26.2,h34,h36.1,hh0,hh1,hh2]
     ·exfalso;linarith only[h16.2,h26.2,h34,h5,hh0,hh2]
    ·rcases lt_or_ge ((k-r+w+e)/4) (-1) with hh3|hh3
     ·rcases h34 with h34|h34
      ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h25.2,h28.1,h30,h32,h34,h36.1,h5,h8,hh3]
      ·exfalso;linarith only[bad,h0,h14,h15,h2,h25.2,h28.1,h30,h32,h34,h36.2,h4,h5,hh3]
     ·rcases lt_or_ge v (1) with hh4|hh4
      ·rcases h23 with h23|h23|h23
       ·exfalso;linarith only[bad,h0,h16.1,h23,h28.1,h29,h33,h36.2,h5,hh1,hh2,hh3,hh4]
       ·exfalso;linarith only[bad,h0,h13,h14,h23,h26.2,h28.1,h28.2,h29,h30,h32,h36.2,hh0,hh4]
       ·exfalso;linarith only[bad,h0,h13,h14,h23,h26.2,h28.1,h28.2,h29,h30,h32,h36.2,hh0,hh4]
      ·rcases h42 with h42|h42|h42
       ·exfalso;linarith only[h42,hh4]
       ·rcases h22 with h22|h22
        ·exfalso;linarith only[bad,h0,h15,h2,h22,h26.2,h28.1,h28.2,h30,h32,h36.2,h42.1,h5,hh0,hh4]
        ·exfalso;linarith only[h22,hh4]
       ·exfalso;linarith only[bad,h0,h14,h15,h2,h26.2,h28.1,h28.2,h30,h32,h36.2,h4,h42,h5,hh0]
   ·exfalso;linarith only[bad,h13,h15,h2,h25.2,h26.2,h28.1,h30,h32,h36.2,h4,h5,h8,hh0,hh1]
  ·rcases h41 with h41|h41
   ·rcases lt_or_ge y (0) with hh2|hh2
    ·rcases h23 with h23|h23|h23
     ·rcases h39 with h39|h39
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases lt_or_ge r (1) with hh6|hh6
        ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh7|hh7
         ·exfalso;linarith only[h25.2,h26.1,hh0,hh7]
         ·exfalso;linarith only[bad,h14,h17,h29,h31,h36.2,h37,h39,h41,hh0,hh2,hh5,hh6,hh7]
        ·exfalso;linarith only[bad,h15,h17,h2,h28.2,h29,h3,h30,h31,h36.2,h41,hh0,hh5,hh6]
       ·exfalso;linarith only[bad,h0,h14,h17,h23,h28.2,h29,h31,h36.2,h37,h39,h41,hh0,hh5]
      ·exfalso;linarith only[bad,h0,h15,h2,h23,h28.2,h29,h31,h36.2,h39.1,h39.2,h4,h41,h6,hh0]
     ·rcases h22 with h22|h22
      ·rcases h39 with h39|h39
       ·exfalso;linarith only[bad,h0,h14,h17,h22,h23,h28.1,h28.2,h29,h31,h36.2,h37,h39,hh0]
       ·exfalso;linarith only[bad,h0,h22,h23,h28.2,h29,h31,h36.2,h39.1,h39.2,h4,h6,hh0,hh2]
      ·exfalso;linarith only[bad,h0,h14,h15,h2,h22,h23,h28.2,h29,h31,h36.2,h37,h6,hh0,hh2]
     ·exfalso;linarith only[bad,h0,h14,h15,h2,h23,h28.2,h29,h31,h32,h33,h36.2,h4,h6,hh0]
    ·rcases lt_or_ge (c/2) (1) with hh3|hh3
     ·rcases lt_or_ge k (1) with hh5|hh5
      ·exfalso;linarith only[bad,h0,h14,h15,h17,h2,h31,h36.2,h37,h41,h9,hh0,hh2,hh5]
      ·rcases h39 with h39|h39
       ·rcases h23 with h23|h23|h23
        ·exfalso;linarith only[bad,h0,h17,h23,h28.2,h29,h31,h36.2,h37,h39,h41,hh0,hh2,hh5]
        ·exfalso;linarith only[bad,h0,h14,h2,h21,h23,h28.1,h28.2,h31,h33,h36.2,h37,h39,hh0,hh2,hh3]
        ·exfalso;linarith only[bad,h0,h14,h19,h2,h21,h23,h28.2,h31,h33,h36.2,h39,h41,hh0,hh2,hh3]
       ·rcases h22 with h22|h22
        ·exfalso;linarith only[bad,h0,h15,h2,h22,h31,h36.2,h39.1,h39.2,h4,h41,h6,hh0,hh2]
        ·exfalso;linarith only[bad,h0,h14,h19,h22,h31,h36.2,h39.1,h39.2,h41,h6,hh0,hh2,hh3]
     ·exfalso;linarith only[bad,h0,h14,h15,h18.1,h2,h28.2,h29,h31,h33,h36.2,h4,h6,hh0,hh2,hh3]
   ·rcases lt_or_ge k (1) with hh2|hh2
    ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh4|hh4
     ·exfalso;linarith only[h25.2,h26.1,hh0,hh4]
     ·exfalso;linarith only[bad,h0,h13,h14,h15,h17,h2,h28.1,h29,h31,h36.2,h41,hh0,hh2,hh4]
    ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh4|hh4
     ·rcases h39 with h39|h39
      ·rcases h23 with h23|h23|h23
       ·exfalso;linarith only[bad,h0,h17,h23,h25.2,h30,h31,h36.2,h37,h39,h41,hh0,hh2,hh4]
       ·exfalso;linarith only[bad,h0,h14,h15,h2,h23,h25.2,h30,h31,h36.2,h39,h41,h6,hh0,hh4]
       ·exfalso;linarith only[bad,h0,h14,h15,h2,h23,h28.2,h29,h30,h31,h36.2,h39,h41,h6,hh0]
      ·rcases h22 with h22|h22
       ·exfalso;linarith only[bad,h0,h15,h2,h22,h28.2,h29,h30,h31,h36.2,h39.1,h4,h41,h6,hh0]
       ·exfalso;linarith only[bad,h0,h13,h14,h22,h28.2,h29,h31,h36.2,h39.1,h39.2,h41,h6,hh0]
     ·exfalso;linarith only[bad,h0,h14,h15,h17,h2,h29,h33,h36.2,h37,h4,h41,h6,hh4]
 have gp:0<g:=by omega
 have payT (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) :
     75*c ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
  have near:=ny un np gp
  have sn:=sn un np gp
  simp [Z5.Round71] at sn
  have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n:=by
   by_cases h:2*g+3*c≤r+i
   ·right;omega
   by_cases hp:a+2*g≤w+r
   ·left;omega
   exact (strong gp (by omega) (by omega)).2.2
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ c := by clear * - cn;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h17 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h24 : 0 ≤ r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h26 : 0 ≤ k+i-2*c-1 ∨ 0 ≤ 2*c-k-i := by clear * - ki;omega
  have h36 : 0 ≤ y+2 := by clear * - yl;omega
  have h42 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h44 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h45 : 0 ≤ e-i := by clear * - no ge;omega
  have h46 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h47 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h49 : 0 ≤ 3*k-r+3*i-4*v-b-3*c := by clear * - kn cw;omega
  have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h51 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h57 : 0 ≤ 3*k-r+3*i-4*v-b-4*c+2*(c/2) := by clear * - kn cw;omega
  have h60 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h62 : 0 ≤ D+1-n := by clear * - near;omega
  have h65 : 0 ≤ n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g-3*c+r+i := by clear * - ch;omega
  have h74 : 0 ≤ zh+e := by clear * - zr un en eu;omega
  have h75 : 0 ≤ zh+5-n := by clear * - sn;omega
  have h76 : 0 ≤ g-n-e-1 ∨ 0 ≤ zh+e-g+0 := by clear * - sn gd;omega
  have h77 : 0 ≤ g-n-e-3 ∨ 0 ≤ zh+e-g+4 := by clear * - sn gd;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases h65 with h65|h65
  ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h3,h36,h42,h46.2,h6,h62,h65,h74,h75]
  ·rcases h26 with h26|h26
   ·rcases h77 with h77|h77
    ·rcases h60 with h60|h60
     ·exfalso;linarith only[bad,h0,h11,h2,h42,h46.1,h5,h51,h60,h62,h65,h75,h77,h9]
     ·exfalso;linarith only[bad,h0,h11,h2,h4,h42,h46.1,h5,h60,h62,h65,h75,h77,h9]
    ·rcases h60 with h60|h60
     ·rcases h76 with h76|h76
      ·exfalso;linarith only[bad,h0,h15,h2,h42,h47,h49,h51,h60,h62,h65,h76,h77,h9]
      ·exfalso;linarith only[bad,h0,h17,h18.2,h2,h21,h24,h42,h47,h51,h57,h6,h60,h76]
     ·rcases h76 with h76|h76
      ·rcases h44 with h44|h44
       ·exfalso;linarith only[bad,h0,h11,h2,h26,h42,h44,h46.2,h60,h62,h65,h76,h77,h9]
       ·exfalso;linarith only[bad,h0,h11,h2,h42,h44,h46.1,h51,h60,h62,h65,h76,h77,h9]
      ·exfalso;linarith only[bad,h0,h2,h21,h24,h42,h47,h49,h51,h57,h6,h60,h62,h65,h76]
   ·rcases h76 with h76|h76
    ·exfalso;linarith only[h2,h26,h3,h45,h49,h5,h65,h76]
    ·rcases h60 with h60|h60
     ·exfalso;linarith only[bad,h0,h17,h19,h2,h21,h24,h26,h42,h47,h50,h57,h60,h76]
     ·exfalso;linarith only[bad,h0,h15,h2,h21,h24,h26,h42,h47,h50,h57,h60,h62,h65,h76]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
  case neg =>
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   exact payT (by clear * - un ord zz0;omega) (by clear * - gr ii lo1 np;omega) (by clear * - ge gr;omega) un np
  have ne:=away
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h14 : 0 ≤ r-3*c := by clear * - cr;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 ≤ D+1 := by clear * - lo;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h32 : 0 ≤ zh+5 := by clear * - zr tw ord zd;omega
  have h36 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h40 : 0 ≤ r-g := by clear * - gr;omega
  have h41 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
  have h46 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g ∨ 0 ≤ D+1-a-2*g+w+r ∨ 0 ≤ 2*D+2-2*g+r+i-3*c := by clear * - ne;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases h41 with h41|h41
  ·rcases h46 with h46|h46|h46|h46
   ·exfalso;linarith only[bad,h0,h13,h15,h2,h28.1,h28.2,h29,h32,h36,h41,h46,h9]
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h27,h28.2,h29,h3,h32,h36,h40,h41,h46]
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h28.2,h29,h3,h30,h32,h36,h40,h41,h46,h6]
   ·exfalso;linarith only[bad,h0,h15,h2,h3,h30,h32,h36,h40,h41,h46,h6,h9]
  ·exfalso;linarith only[bad,h0,h13,h14,h15,h2,h28.1,h28.2,h29,h32,h36,h4,h41]
 ·exact payT kn (by clear * - lg;omega) vr un np
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h22 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h25 : 0 ≤ (k-r+w+e)-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h26 : 0 ≤ (k-r+w+e)-8*((k-r+w+e)/8) ∧ 0 ≤ 5-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ D+1 := by clear * - lo;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ zh+(k-r+w+e)-8*((k-r+w+e)/8) := by clear * - zr ord zd;omega
  have h32 : 0 ≤ zh+5 := by clear * - zr tw ord zd;omega
  have h33 : 0 ≤ zh+(k-r+w+e)-4*((k-r+w+e)/4)+4 := by clear * - zr tw ord zd;omega
  have h36 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h37 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h38 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h39 : 0 ≤ e-i := by clear * - no ge;omega
  have h40 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h41 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h42 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases lt_or_ge ((k-r+w+e)/4) (8) with hh0|hh0
  ·exfalso;linarith only[bad,h0,h10,h12,h2,h27,h28.2,h29,h3,h30,h32,h36,h40.1,h9,hh0]
  ·rcases lt_or_ge ((k-r+w+e)/8) (4) with hh1|hh1
   ·exfalso;linarith only[h25.1,h26.2,hh0,hh1]
   ·rcases lt_or_ge ((r-e)/2) (12) with hh2|hh2
    ·rcases lt_or_ge ((k-r+w+e)/8) (5) with hh3|hh3
     ·exfalso;linarith only[h10,h16.2,h2,h26.2,h3,h36,h4,h40.1,h6,h9,hh2,hh3]
     ·rcases lt_or_ge g (34) with hh4|hh4
      ·rcases lt_or_ge (g/32) (2) with hh5|hh5
       ·rcases lt_or_ge c (1) with hh6|hh6
        ·rcases lt_or_ge w (44) with hh7|hh7
         ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh8|hh8
          ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h25.2,h27,h28.2,h3,h30,h31,h36,h40.1,hh3,hh8]
          ·rcases lt_or_ge ((r-e)/2) (11) with hh9|hh9
           ·exfalso;linarith only[bad,h10,h12,h16.2,h25.1,h27,h29,h3,h33,h36,h40.1,h41,h6,hh8,hh9]
           ·exfalso;linarith only[bad,h0,h15,h16.1,h2,h27,h28.2,h29,h33,h37.2,h41,hh5,hh6,hh7,hh8,hh9]
         ·exfalso;linarith only[bad,h15,h16.2,h2,h28.1,h28.2,h29,h31,h33,h37.2,h41,h42,hh2,hh3,hh5,hh6,hh7]
        ·exfalso;linarith only[bad,h12,h15,h16.2,h2,h28.2,h29,h3,h32,h33,h36,h40.1,h42,h6,hh2,hh6]
       ·exfalso;linarith only[h37.1,hh4,hh5]
      ·rcases lt_or_ge (g/32) (2) with hh6|hh6
       ·exfalso;linarith only[h37.2,hh4,hh6]
       ·exfalso;linarith only[h10,h16.2,h3,h37.1,h4,h40.1,h42,h6,hh2,hh6]
    ·rcases lt_or_ge w (41) with hh3|hh3
     ·rcases lt_or_ge ((k-r+w+e)/4) (9) with hh4|hh4
      ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h25.2,h28.1,h28.2,h3,h30,h31,h36,h40.1,hh1,hh4]
      ·rcases h38 with h38|h38
       ·rcases lt_or_ge y (0) with hh6|hh6
        ·exfalso;linarith only[bad,h0,h12,h16.1,h28.1,h28.2,h29,h33,h36,h38,h40.1,hh2,hh3,hh4,hh6]
        ·rcases lt_or_ge g (33) with hh7|hh7
         ·exfalso;linarith only[bad,h0,h12,h15,h16.1,h2,h28.1,h28.2,h33,h38,h40.1,hh2,hh3,hh4,hh6,hh7]
         ·exfalso;linarith only[bad,h0,h10,h12,h28.1,h29,h33,h38,h40.1,h6,hh3,hh4,hh7]
       ·rcases lt_or_ge y (0) with hh6|hh6
        ·rcases lt_or_ge D (0) with hh7|hh7
         ·exfalso;linarith only[h28.2,h29,h38,hh6,hh7]
         ·rcases lt_or_ge v (1) with hh8|hh8
          ·exfalso;linarith only[bad,h0,h12,h15,h16.1,h2,h29,h33,h40.1,h6,hh2,hh3,hh4,hh6,hh7,hh8]
          ·rcases lt_or_ge k (22) with hh9|hh9
           ·exfalso;linarith only[h16.1,h2,h29,h4,h9,hh2,hh4,hh6,hh8,hh9]
           ·rcases h22 with h22|h22
            ·rcases lt_or_ge (g/32) (2) with hh11|hh11
             ·exfalso;linarith only[bad,h0,h15,h16.1,h2,h22,h30,h32,h37.2,h38,h4,hh11,hh2,hh7,hh9]
             ·exfalso;linarith only[bad,h0,h10,h12,h2,h29,h33,h37.1,h4,h40.1,h6,h9,hh11,hh3,hh4,hh7]
            ·exfalso;linarith only[h22,hh8]
        ·rcases lt_or_ge g (33) with hh7|hh7
         ·exfalso;linarith only[bad,h0,h10,h12,h15,h16.1,h2,h28.2,h33,h38,h4,h40.1,hh2,hh4,hh6,hh7]
         ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h28.2,h32,h33,h38,h40.1,hh3,hh4,hh6,hh7]
     ·rcases lt_or_ge k (21) with hh4|hh4
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·exfalso;linarith only[h2,h3,h9,hh3,hh4,hh5]
       ·rcases lt_or_ge (g/32) (2) with hh6|hh6
        ·exfalso;linarith only[bad,h12,h15,h16.1,h2,h28.2,h29,h31,h32,h33,h37.2,h39,h4,h40.1,hh1,hh2,hh5,hh6]
        ·exfalso;linarith only[bad,h10,h15,h2,h28.2,h29,h3,h32,h33,h37.1,h39,h4,h40.1,h9,hh4,hh6]
      ·rcases lt_or_ge ((k-r+w+e)/4) (9) with hh5|hh5
       ·exfalso;linarith only[bad,h0,h12,h15,h2,h25.2,h27,h28.2,h30,h31,h40.1,h9,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge ((r-e)/2) (13) with hh6|hh6
        ·rcases lt_or_ge ((k-r+w+e)/4) (10) with hh7|hh7
         ·exfalso;linarith only[h16.2,h25.2,hh3,hh4,hh6,hh7]
         ·rcases lt_or_ge ((k-r+w+e)/8) (5) with hh8|hh8
          ·exfalso;linarith only[h25.1,h26.2,hh7,hh8]
          ·rcases lt_or_ge (g/32) (2) with hh9|hh9
           ·exfalso;linarith only[bad,h0,h12,h15,h16.1,h2,h27,h30,h31,h32,h37.2,h4,h40.1,h5,hh2,hh8,hh9]
           ·exfalso;linarith only[h10,h16.2,h3,h37.1,h4,h40.1,h42,h6,hh6,hh9]
        ·rcases lt_or_ge g (34) with hh7|hh7
         ·exfalso;linarith only[bad,h0,h12,h15,h16.1,h2,h27,h28.1,h30,h32,h40.1,h5,hh3,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/32) (2) with hh8|hh8
          ·exfalso;linarith only[h37.2,hh7,hh8]
          ·rcases lt_or_ge w (85) with hh9|hh9
           ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h27,h28.2,h29,h3,h32,h37.1,h40.1,hh8,hh9]
           ·rcases lt_or_ge ((k-r+w+e)/4) (21) with hh10|hh10
            ·exfalso;linarith only[bad,h0,h12,h15,h2,h25.2,h27,h28.2,h3,h30,h32,h40.1,h9,hh10,hh9]
            ·rcases lt_or_ge r (43) with hh11|hh11
             ·exfalso;linarith only[bad,h12,h15,h2,h28.2,h29,h3,h32,h33,h39,h40.1,h41,h9,hh11,hh9]
             ·rcases lt_or_ge k (43) with hh12|hh12
              ·exfalso;linarith only[bad,h12,h15,h2,h28.2,h29,h3,h32,h33,h40.1,h9,hh10,hh11,hh12]
              ·rcases lt_or_ge (g/32) (3) with hh13|hh13
               ·rcases lt_or_ge w (86) with hh14|hh14
                ·rcases lt_or_ge v (1) with hh15|hh15
                 ·exfalso;linarith only[bad,h0,h12,h15,h2,h27,h28.2,h29,h32,h40.1,hh11,hh12,hh14,hh15]
                 ·exfalso;linarith only[bad,h0,h12,h15,h2,h27,h28.2,h29,h32,h40.1,h41,h9,hh15,hh9]
                ·exfalso;linarith only[bad,h0,h12,h15,h2,h27,h28.2,h29,h3,h32,h37.2,h40.1,hh11,hh13,hh14]
               ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h27,h28.2,h29,h3,h30,h32,h37.1,h40.1,h42,hh13]
theorem cost8round71 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (site:g=0 → i+v>0 → e=0)
 (zr:Z5.Round71 true (e+u) (zh+(e+u)))
 (sn:u=0 → 0<n → 0<g → Z5.Round71 true (e+n) (zh+e)) :
 1003*c ≤ 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have large:=mid.large
 simp [Z5.Round71] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h14 : 0 ≤ r-3*c := by clear * - cr;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h17 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 ≤ 2*(c/2)-c ∨ 0 ≤ c-2*(c/2)-1 := by clear * - cn;omega
  have h24 : 0 ≤ r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h25 : 0 ≤ r-3*c+e-c+2*(c/2) := by clear * - cr er en eu;omega
  have h26 : 0 ≤ k+i-2*c-1 ∨ 0 ≤ 2*c-k-i := by clear * - ki;omega
  have h28 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h30 : 0 ≤ -c ∨ 0 ≤ r-4 ∨ 0 ≤ e-1 := by clear * - cr er en eu;omega
  have h31 : 0 ≤ (k-r+w+e)-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h33 : 0 ≤ D+1 := by clear * - lo;omega
  have h34 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h35 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h36 : 0 ≤ y+2 := by clear * - yl;omega
  have h37 : 0 ≤ -(k-r+w+e)+4*((k-r+w+e)/4) ∨ 0 ≤ 1-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - zr tw ord zd;omega
  have h38 : 0 ≤ 4*((k-r+w+e)/4)-8*((k-r+w+e)/8) ∧ 0 ≤ 4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h39 : 0 ≤ k-a-2*g+2*w ∨ 0 ≤ 2*k-r+2*w := by clear * - shift;omega
  have h41 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h42 : 0 ≤ r+i-w := by clear * - wi;omega
  have h44 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h46 : 0 ≤ D+k-r+w ∨ 0 ≤ D-k+r-w := by clear * - zl;omega
  have h47 : 0 ≤ -v ∨ 0 ≤ k-1+2*w ∧ 0 ≤ 1-k-2*w ∨ 0 ≤ 2*k-2-r+2*w := by clear * - three g0 vn iv ii;omega
  have h49 : 0 ≤ -i-v ∨ 0 ≤ -e := by clear * - site g0 ii vn;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h26 with h26|h26
  ·rcases h44 with h44|h44
   ·rcases lt_or_ge (r) (1) with hh3|hh3
    ·exfalso;linarith only[bad,h0,h1,h14,h26,h34.1,h34.2,h35,h36,h41.2,h42,h44,hh3]
    ·rcases lt_or_ge (w) (1) with hh4|hh4
     ·exfalso;linarith only[bad,h0,h1,h14,h26,h34.1,h34.2,h35,h36,h41.2,h44,hh3,hh4]
     ·rcases h22 with h22|h22
      ·rcases h30 with h30|h30|h30
       ·exfalso;linarith only[bad,h0,h1,h26,h30,h33,h34.2,h35,h36,h41.2,h42,h44,hh3]
       ·rcases lt_or_ge (((k-r+w+e)/4)) (1) with hh7|hh7
        ·exfalso;linarith only[bad,h0,h1,h18.1,h25,h26,h30,h31.2,h33,h34.2,h36,h41.2,h44,hh7]
        ·exfalso;linarith only[bad,h0,h1,h21,h24,h25,h33,h34.1,h35,h36,h41.2,h42,h44,hh7]
       ·exfalso;linarith only[bad,h0,h1,h21,h22,h24,h26,h30,h34.2,h35,h36,h41.2,h42,h44]
      ·rcases lt_or_ge (((k-r+w+e)/4)) (1) with hh6|hh6
       ·exfalso;linarith only[bad,h0,h1,h21,h22,h25,h26,h34.2,h35,h36,h41.2,h44,hh4,hh6]
       ·exfalso;linarith only[bad,h0,h1,h21,h22,h24,h25,h34.2,h35,h36,h41.2,h42,h44,hh6]
   ·rcases h28 with h28|h28
    ·rcases lt_or_ge (v) (1) with hh3|hh3
     ·exfalso;linarith only[bad,h0,h1,h26,h28,h34.1,h34.2,h35,h36,h41.2,h44.1,h44.2,hh3]
     ·rcases h46 with h46|h46
      ·exfalso;linarith only[bad,h0,h1,h15,h28,h34.2,h35,h36,h4,h41.2,h44.1,h46,h6]
      ·rcases h49 with h49|h49
       ·exfalso;linarith only[h0,h49,hh3]
       ·rcases h47 with h47|h47|h47
        ·exfalso;linarith only[h47,hh3]
        ·exfalso;linarith only[bad,h0,h15,h2,h28,h36,h41.2,h44.1,h46,h47.1,h49,hh3]
        ·exfalso;linarith only[bad,h0,h1,h15,h28,h36,h4,h41.2,h44.1,h46,h47,h49]
    ·exfalso;linarith only[bad,h0,h1,h14,h26,h28,h34.1,h34.2,h35,h36,h41.2,h44.1,h44.2]
  ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with hh1|hh1
   ·rcases h39 with h39|h39
    ·exfalso;linarith only[bad,h0,h1,h10,h12,h13,h15,h31.2,h34.1,h36,h39,h41.2,hh1]
    ·rcases h28 with h28|h28
     ·exfalso;linarith only[bad,h0,h1,h15,h26,h28,h31.2,h34.1,h36,h39,h41.2,h5,hh1]
     ·rcases lt_or_ge (((k-r+w+e)/8)) (0) with hh4|hh4
      ·rcases h37 with h37|h37
       ·exfalso;linarith only[bad,h0,h1,h13,h14,h19,h24,h28,h34.1,h35,h37,h39,h41.2,hh1]
       ·exfalso;linarith only[bad,h0,h1,h13,h14,h18.1,h25,h28,h34.1,h34.2,h36,h37,h39,h41.2,hh4]
      ·exfalso;linarith only[h38.1,hh1,hh4]
   ·exfalso;linarith only[bad,h0,h17,h19,h2,h21,h24,h26,h3,h34.1,h35,h41.2,hh1]
 have gp:0<g:=by omega
 have payT (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) :
     1003*c ≤ 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
  have near:=ny un np gp
  have sn:=sn un np gp
  simp [Z5.Round71] at sn
  have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n:=by
   by_cases h:2*g+3*c≤r+i
   ·right;omega
   by_cases hp:a+2*g≤w+r
   ·left;omega
   exact (strong gp (by omega) (by omega)).2.2
  have g32:g=32*(g/32):=by clear * - gd;omega
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ c := by clear * - cn;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 ≤ 2*(c/2)-c ∨ 0 ≤ c-2*(c/2)-1 := by clear * - cn;omega
  have h24 : 0 ≤ r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h25 : 0 ≤ r-3*c+e-c+2*(c/2) := by clear * - cr er en eu;omega
  have h26 : 0 ≤ k+i-2*c-1 ∨ 0 ≤ 2*c-k-i := by clear * - ki;omega
  have h28 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h36 : 0 ≤ y+2 := by clear * - yl;omega
  have h41 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h42 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h43 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h44 : 0 ≤ e-i := by clear * - no ge;omega
  have h45 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h46 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h47 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
  have h48 : 0 ≤ 3*k-r+3*i-4*v-b-3*c := by clear * - kn cw;omega
  have h49 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h50 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h51 : 0 ≤ y+2*e := by clear * - yl un en eu;omega
  have h52 : 0 ≤ -v ∨ 0 ≤ v-1 := by clear * - vn;omega
  have h53 : 0 ≤ -e ∨ 0 ≤ e-1 := by clear * - en;omega
  have h54 : 0 ≤ -i ∨ 0 ≤ i-1 := by clear * - ii;omega
  have h56 : 0 ≤ 3*k-r+3*i-4*v-b-4*c+2*(c/2) := by clear * - kn cw;omega
  have h57 : 0 ≤ r+i-3*c-2 ∨ 0 ≤ D-g ∨ 0 ≤ D+1-2*g+w+r-4*c := by clear * - ch ca near gd;omega
  have h58 : 0 ≤ y-D+8 := by clear * - near;omega
  have h59 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h61 : 0 ≤ D+1-n := by clear * - near;omega
  have h62 : 0 ≤ D-2*(n/2) := by clear * - near;omega
  have h63 : 0 ≤ n-2*(n/2) ∧ 0 ≤ 1-n+2*(n/2) := by clear * - np;omega
  have h64 : 0 ≤ n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g-3*c+r+i := by clear * - ch;omega
  have h65 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ 2*D+2-2*g+r+i-3*c := by clear * - ch ca near;omega
  have h67 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-6 ∨ 0 ≤ D-g+2 := by clear * - ch ca near gd;omega
  have h68 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-10 ∨ 0 ≤ D-g+4 := by clear * - ch ca near gd;omega
  have h70 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-18 ∨ 0 ≤ D-g+8 := by clear * - ch ca near gd;omega
  have h71 : 0 ≤ n+e-8*((n+e)/8) ∧ 0 ≤ 7-n-e+8*((n+e)/8) := by clear * - np;omega
  have h73 : 0 ≤ e-1 ∨ 0 ≤ 2*(n/2)-n ∨ 0 ≤ 1-n-e+8*((n+e)/8) := by clear * - sn en eu;omega
  have h74 : 0 ≤ D-g ∨ 0 ≤ g-n-2 ∨ 0 ≤ e-1 := by clear * - sn gd near en eu;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h59 with h59|h59
  ·rcases h22 with h22|h22
   ·rcases h26 with h26|h26
    ·rcases h47 with h47|h47
     ·rcases h64 with h64|h64
      ·exfalso;linarith only[bad,h0,h12,h15,h2,h3,h41,h45.2,h49,h58,h59,h6,h61,h64]
      ·exfalso;linarith only[bad,h0,h1,h22,h24,h26,h45.2,h46,h47,h59,h6,h61,h64]
     ·rcases lt_or_ge (((r-e)/2)) (1) with hh4|hh4
      ·exfalso;linarith only[h16.2,h47,h6,hh4]
      ·rcases h28 with h28|h28
       ·exfalso;linarith only[bad,h0,h1,h15,h16.1,h28,h46,h48,h50,h59,h6,hh4]
       ·rcases h64 with h64|h64
        ·exfalso;linarith only[bad,h0,h12,h15,h2,h3,h41,h45.2,h49,h58,h59,h6,h61,h64]
        ·exfalso;linarith only[bad,h0,h1,h16.1,h22,h24,h26,h28,h45.2,h59,h6,h61,h64,hh4]
    ·rcases h57 with h57|h57|h57
     ·exfalso;linarith only[h2,h24,h26,h3,h44,h48,h56,h57]
     ·exfalso;linarith only[bad,h0,h2,h21,h22,h24,h26,h3,h49,h56,h57,h59]
     ·exfalso;linarith only[bad,h0,h15,h2,h3,h41,h45.2,h49,h57,h58,h59,h6]
   ·rcases h64 with h64|h64
    ·exfalso;linarith only[bad,h0,h12,h15,h2,h3,h41,h45.2,h49,h58,h59,h6,h61,h64]
    ·rcases h28 with h28|h28
     ·rcases h47 with h47|h47
      ·exfalso;linarith only[bad,h0,h1,h19,h21,h22,h28,h45.2,h46,h47,h49,h59]
      ·exfalso;linarith only[bad,h0,h1,h21,h22,h28,h46,h47,h50,h56,h59,h6]
     ·exfalso;linarith only[bad,h0,h1,h19,h22,h24,h28,h45.2,h46,h59,h6,h61,h64]
  ·rcases h22 with h22|h22
   ·rcases h26 with h26|h26
    ·rcases h64 with h64|h64
     ·rcases lt_or_ge (r-3*c) (34) with hh4|hh4
      ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h3,h41,h45.2,h58,h6,h61,h64,hh4]
      ·rcases h53 with h53|h53
       ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h3,h48,h51,h53,h58,h61,h64,hh4]
       ·rcases lt_or_ge (((r-e)/2)) (17) with hh6|hh6
        ·exfalso;linarith only[h11,h16.2,h6,hh4,hh6]
        ·rcases lt_or_ge (k+i-2*c) (12) with hh7|hh7
         ·exfalso;linarith only[h2,h3,h48,hh4,hh7]
         ·rcases lt_or_ge (2*k-w-3*c+3*i-b-4*v) (1) with hh8|hh8
          ·rcases h52 with h52|h52
           ·rcases lt_or_ge ((D-g)) (-26) with hh11|hh11
            ·rcases lt_or_ge (((n/2)-(16*(g/32)))) (-13) with hh12|hh12
             ·rcases lt_or_ge ((((n+e)/8)-(4*(g/32)))) (-4) with hh13|hh13
              ·exfalso;linarith only[g32,bad,h0,h12,h15,h2,h3,h36,h45.2,h58,h6,h61,h64,h71.2,h9,hh13]
              ·rcases lt_or_ge (((r-e)/2)) (18) with hh14|hh14
               ·exfalso;linarith only[g32,bad,h1,h10,h12,h16.2,h36,h45.2,h52,h6,h61,h63.2,h64,h9,hh12,hh14,hh7]
               ·rcases lt_or_ge (w) (25) with hh15|hh15
                ·exfalso;linarith only[h0,h1,h16.1,h45.1,h52,h53,hh14,hh15,hh7,hh8]
                ·rcases lt_or_ge (k+i-2*c) (13) with hh17|hh17
                 ·rcases h54 with h54|h54
                  ·rcases lt_or_ge ((c/2)) (1) with hh19|hh19
                   ·exfalso;linarith only[h2,h21,h3,h54,hh15,hh17,hh19]
                   ·rcases lt_or_ge ((g/32)) (2) with hh20|hh20
                    ·exfalso;linarith only[g32,bad,h0,h1,h12,h15,h18.1,h36,h45.2,h52,h6,h61,h64,hh19,hh20,hh7]
                    ·exfalso;linarith only[g32,bad,h0,h12,h15,h18.1,h2,h3,h48,h58,h6,h61,h64,hh17,hh19,hh20]
                  ·exfalso;linarith only[bad,h12,h15,h16.1,h2,h3,h36,h45.2,h54,h58,h6,h61,h64,hh14,hh7]
                 ·rcases lt_or_ge ((g/32)) (2) with hh18|hh18
                  ·exfalso;linarith only[g32,bad,h0,h1,h12,h15,h36,h45.2,h52,h6,h61,h64,h9,hh17,hh18]
                  ·exfalso;linarith only[g32,bad,h0,h12,h15,h2,h3,h45.2,h58,h6,h61,h64,h71.1,h9,hh13,hh18]
             ·exfalso;linarith only[g32,h62,hh11,hh12]
            ·exfalso;linarith only[bad,h0,h1,h45.2,h52,h58,h6,h9,hh11,hh7,hh8]
           ·exfalso;linarith only[bad,h0,h12,h15,h16.1,h2,h36,h41,h45.2,h52,h58,h6,h61,h64,hh6]
          ·exfalso;linarith only[bad,h0,h10,h12,h2,h3,h36,h45.2,h58,h6,h61,h64,hh7,hh8]
     ·rcases h57 with h57|h57|h57
      ·rcases h53 with h53|h53
       ·rcases h74 with h74|h74|h74
        ·exfalso;linarith only[bad,h0,h1,h15,h48,h5,h50,h57,h59,h74,h9]
        ·rcases h73 with h73|h73|h73
         ·exfalso;linarith only[h53,h73]
         ·exfalso;linarith only[bad,h0,h1,h15,h48,h5,h50,h59,h62,h64,h73,h74,h9]
         ·rcases h67 with h67|h67|h67
          ·exfalso;linarith only[bad,h0,h15,h2,h3,h41,h48,h53,h58,h61,h64,h67,h9]
          ·rcases lt_or_ge ((D-g)) (-3) with hh9|hh9
           ·rcases lt_or_ge ((((n+e)/8)-(4*(g/32)))) (0) with hh10|hh10
            ·rcases lt_or_ge (k+i-2*c) (5) with hh11|hh11
             ·exfalso;linarith only[g32,h2,h3,h44,h48,h5,h64,h73,hh10,hh11]
             ·rcases h43 with h43|h43
              ·rcases h70 with h70|h70|h70
               ·exfalso;linarith only[bad,h0,h15,h2,h3,h41,h48,h53,h58,h61,h64,h70,h9]
               ·exfalso;linarith only[bad,h0,h1,h15,h43,h48,h53,h58,h61,h64,h70,h9]
               ·exfalso;linarith only[bad,h0,h1,h11,h43,h45.2,h58,h59,h61,h64,h70,hh11]
              ·exfalso;linarith only[h43,h53]
            ·exfalso;linarith only[g32,h53,h61,h71.1,hh10,hh9]
           ·exfalso;linarith only[bad,h0,h1,h15,h4,h48,h5,h59,h67,h9,hh9]
          ·exfalso;linarith only[bad,h0,h1,h15,h48,h5,h50,h59,h64,h67,h74,h9]
        ·exfalso;linarith only[h53,h74]
       ·rcases lt_or_ge (((r-e)/2)) (1) with hh6|hh6
        ·exfalso;linarith only[bad,h1,h16.2,h26,h4,h45.2,h46,h49,h53,h57,h59,hh6]
        ·rcases h67 with h67|h67|h67
         ·exfalso;linarith only[bad,h0,h15,h2,h3,h41,h48,h58,h6,h61,h64,h67,h9]
         ·rcases h54 with h54|h54
          ·rcases lt_or_ge (((r-e)/2)) (3) with hh9|hh9
           ·exfalso;linarith only[h11,h16.2,h54,h6,h67,hh9]
           ·rcases lt_or_ge (k) (3) with hh10|hh10
            ·exfalso;linarith only[h16.1,h2,h3,h45.1,h53,h54,h9,hh10,hh9]
            ·rcases lt_or_ge (2*k-w-3*c+3*i-b-4*v) (1) with hh13|hh13
             ·rcases lt_or_ge (w-c) (5) with hh14|hh14
              ·rcases lt_or_ge (r) (8) with hh16|hh16
               ·rcases h28 with h28|h28
                ·rcases h68 with h68|h68|h68
                 ·exfalso;linarith only[bad,h0,h1,h41,h45.1,h53,h58,h59,h68,h9,hh14,hh16]
                 ·exfalso;linarith only[h54,h68,h9,hh13,hh16]
                 ·exfalso;linarith only[bad,h0,h1,h15,h16.1,h28,h4,h48,h53,h59,h68,hh9]
                ·exfalso;linarith only[h0,h1,h28,h45.2,h67,hh10,hh13,hh16]
               ·rcases lt_or_ge (((r-e)/2)) (4) with hh17|hh17
                ·exfalso;linarith only[h16.2,h6,hh16,hh17]
                ·rcases lt_or_ge ((c/2)) (1) with hh18|hh18
                 ·exfalso;linarith only[h0,h1,h16.1,h22,h4,h53,h56,hh13,hh14,hh17,hh18]
                 ·rcases h28 with h28|h28
                  ·exfalso;linarith only[h18.1,h28,hh18]
                  ·exfalso;linarith only[bad,h0,h1,h15,h18.1,h28,h48,h53,h59,h61,h64,h67,hh18]
              ·exfalso;linarith only[bad,h0,h1,h15,h3,h48,h53,h59,h61,h64,hh10,hh14]
             ·exfalso;linarith only[bad,h0,h1,h16.1,h4,h45.1,h53,h59,h61,h64,h67,hh13,hh9]
          ·exfalso;linarith only[bad,h1,h15,h4,h48,h53,h54,h59,h61,h64,h67,h9]
         ·rcases h28 with h28|h28
          ·exfalso;linarith only[bad,h0,h1,h15,h16.1,h28,h48,h50,h53,h59,h67,hh6]
          ·exfalso;linarith only[bad,h0,h1,h16.1,h26,h28,h45.2,h53,h59,h61,h64,h67,hh6]
      ·exfalso;linarith only[bad,h0,h1,h15,h18.1,h25,h26,h48,h5,h50,h57,h59]
      ·exfalso;linarith only[bad,h0,h15,h2,h3,h41,h48,h57,h58,h6,h61,h64,h9]
    ·rcases h57 with h57|h57|h57
     ·exfalso;linarith only[h2,h24,h26,h3,h44,h48,h56,h57]
     ·exfalso;linarith only[bad,h0,h1,h15,h18.1,h25,h46,h48,h5,h50,h57,h59]
     ·exfalso;linarith only[bad,h15,h2,h26,h3,h41,h48,h57,h58,h59,h6,h9]
   ·rcases h65 with h65|h65
    ·exfalso;linarith only[bad,h0,h11,h2,h21,h22,h3,h36,h41,h45.2,h58,h6,h65]
    ·rcases h57 with h57|h57|h57
     ·rcases h43 with h43|h43
      ·rcases h53 with h53|h53
       ·rcases h74 with h74|h74|h74
        ·exfalso;linarith only[bad,h0,h1,h21,h22,h43,h5,h56,h57,h59,h74,h9]
        ·rcases h64 with h64|h64
         ·exfalso;linarith only[bad,h0,h12,h15,h2,h3,h41,h48,h53,h58,h61,h64,h65,h9]
         ·rcases h73 with h73|h73|h73
          ·exfalso;linarith only[h53,h73]
          ·exfalso;linarith only[bad,h0,h1,h11,h21,h22,h43,h5,h56,h59,h62,h64,h73,h74]
          ·rcases h67 with h67|h67|h67
           ·exfalso;linarith only[bad,h0,h15,h2,h3,h41,h48,h53,h58,h65,h67,h9]
           ·rcases lt_or_ge ((((n+e)/8)-(4*(g/32)))) (0) with hh10|hh10
            ·exfalso;linarith only[g32,bad,h0,h1,h11,h21,h22,h43,h5,h56,h59,h64,h65,h73,hh10]
            ·exfalso;linarith only[g32,bad,h0,h1,h11,h21,h22,h43,h53,h56,h59,h61,h67,h71.1,hh10]
           ·exfalso;linarith only[bad,h0,h1,h11,h21,h22,h43,h5,h56,h59,h64,h67,h74]
        ·exfalso;linarith only[h53,h74]
       ·exfalso;linarith only[bad,h0,h1,h21,h22,h43,h46,h53,h56,h57,h59,h65]
      ·exfalso;linarith only[bad,h0,h1,h21,h22,h43,h46,h50,h56,h57,h59,h65]
     ·exfalso;linarith only[bad,h0,h1,h21,h22,h25,h46,h5,h50,h56,h57,h59]
     ·exfalso;linarith only[bad,h0,h15,h2,h3,h41,h48,h57,h58,h6,h65,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
  case neg =>
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   exact payT (by clear * - un ord zz0;omega) (by clear * - gr ii lo1 np;omega) (by clear * - ge gr;omega) un np
  have ne:=away
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h34 : 0 ≤ r+i-w ∨ 0 ≤ r+2*g+2*i-2*w-e ∨ 0 ≤ 8*r+8*g+10*i+4-10*w-4*e := by clear * - large;omega
  have h35 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h39 : 0 ≤ r-g := by clear * - gr;omega
  have h44 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g := by clear * - away;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h44 with h44|h44
  ·exfalso;linarith only[bad,h0,h1,h13,h15,h28.1,h28.2,h29,h30,h35,h4,h44,h9]
  ·rcases h34 with h34|h34|h34
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h28.1,h28.2,h29,h3,h30,h34,h35,h44,h9]
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h28.1,h28.2,h29,h3,h30,h34,h35,h39,h44]
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h28.1,h28.2,h29,h3,h30,h34,h35,h39,h44]
 ·exact payT kn (by clear * - lg;omega) vr un np
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 ≤ D+1 := by clear * - lo;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ -(k-r+w+e)+4*((k-r+w+e)/4) ∨ 0 ≤ 1-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - zr tw ord zd;omega
  have h32 : 0 ≤ 4*((k-r+w+e)/4)-8*((k-r+w+e)/8) ∧ 0 ≤ 4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h35 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h39 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h41 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h31 with h31|h31
  ·exfalso;linarith only[bad,h0,h12,h15,h2,h28.1,h28.2,h29,h3,h31,h35,h39.1,h41,h9]
  ·rcases lt_or_ge ((k-r+w+e)/8) (6) with hh1|hh1
   ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h27,h28.2,h29,h3,h30,h31,h35,h39.1,hh1]
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h27,h28.2,h29,h3,h30,h32.1,h35,h39.1,h41,hh1]
end ProximityPrize.SubmissionBinaryLower.T60
