import ProximityPrize.SubmissionBinaryLower.TZH4New66

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem z5_log67 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl:(if 8 ≤ (e+u)%16 then (-8:ℤ) else if 4 ≤ (e+u)%16 then -4 else 0) ≤ y)
 (odd:u=0 → n%2=1 → D=n-1)
 (ny:u=0 → 0<n → 0<g → (D+2*e)%16=0 ∧ n+e-(n+e)%16 ≤ y) :
  0  ≤  22*k+40*r-18*e-8*w-29*g+78*i-75*v+22*D+7*y:=by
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
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h25 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h26 : 0 ≤ (k-r+w)+e-16*((k-r+w+e)/16) ∧ 0 ≤ 15-(k-r+w)-e+16*((k-r+w+e)/16) := by clear * - ii;omega
  have h27 : 0 ≤ y ∨ 0 ≤ (k-r+w)+e-16*((k-r+w+e)/16)-4 ∧ 0 ≤ y+4 ∨ 0 ≤ (k-r+w)+e-16*((k-r+w+e)/16)-8 ∧ 0 ≤ y+8 := by clear * - yl ord zd;split_ifs at yl <;> omega
  have h28 : 0 ≤ y+8 := by clear * - yl;split_ifs at yl <;> omega
  have h29 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h30 : 0 ≤ r+i-w := by clear * - wi;omega
  have h31 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h32 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h34 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(22*k+40*r-18*e-8*w-29*g+78*i-75*v+22*D+7*y) := by clear * - bad69;omega
  rcases lt_or_ge ((r-e)/2) (2) with hh0|hh0
  ·rcases h31 with h31|h31
   ·rcases lt_or_ge (k+i) (4) with hh3|hh3
    ·rcases lt_or_ge (i) (1) with hh4|hh4
     ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh5|hh5
      ·linarith only[bad,h16,h19,h2,h20,h28,h29,h31,h5,h8,h9,hh4,hh5]
      ·rcases lt_or_ge (((k-r+w+e)/16)) (0) with hh6|hh6
       ·linarith only[h20,h26,hh5,hh6]
       ·rcases h34 with h34|h34
        ·rcases h27 with h27|h27|h27
         ·rcases h32 with h32|h32
          ·linarith only[bad,h0,h11,h16,h27,h29,h30,h32,h34,h7]
          ·linarith only[bad,h0,h16,h27,h29,h32,h34,h4,h6]
         ·rcases h32 with h32|h32
          ·linarith only[bad,h0,h11,h16,h19,h27,h29,h30,h32,h6,hh6]
          ·linarith only[h0,h16,h27,h32,h6,hh3,hh6]
         ·linarith only[h16,h27,h30,h6,hh3,hh6]
        ·rcases h27 with h27|h27|h27
         ·linarith only[bad,h0,h11,h16,h2,h27,h29,h31,h34,h8,h9]
         ·linarith only[bad,h0,h11,h16,h2,h27,h29,h34,h4,h9,hh6]
         ·linarith only[h16,h27,h30,h6,hh3,hh6]
     ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with hh5|hh5
      ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh6|hh6
       ·linarith only[bad,h16,h19,h20,h28,h29,h31,h4,h5,h8,hh4,hh6]
       ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh7|hh7
        ·linarith only[h20,h25,hh6,hh7]
        ·rcases lt_or_ge (((k-r+w+e)/16)) (0) with hh8|hh8
         ·linarith only[h25,h26,hh7,hh8]
         ·rcases h27 with h27|h27|h27
          ·linarith only[bad,h11,h16,h19,h2,h25,h27,h29,h4,h7,h9,hh4,hh7]
          ·linarith only[h25,h27,hh5,hh8]
          ·linarith only[h25,h27,hh5,hh8]
      ·linarith only[bad,h11,h16,h19,h25,h28,h29,h30,h4,h6,hh4,hh5]
    ·rcases h32 with h32|h32
     ·linarith only[bad,h0,h11,h19,h28,h29,h30,h32,h7,hh3]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
      ·linarith only[h12,h32,h6,hh5]
      ·linarith only[bad,h0,h12,h19,h28,h29,h32,h4,hh3,hh5]
   ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh3|hh3
    ·linarith only[h12,h16,h20,h31,hh0,hh3]
    ·rcases lt_or_ge (((k-r+w+e)/16)) (0) with hh4|hh4
     ·linarith only[h20,h26,hh3,hh4]
     ·rcases h34 with h34|h34
      ·rcases h27 with h27|h27|h27
       ·rcases h32 with h32|h32
        ·linarith only[bad,h0,h11,h16,h27,h29,h30,h32,h34,h7]
        ·linarith only[bad,h0,h16,h27,h29,h32,h34,h4,h6]
       ·rcases h32 with h32|h32
        ·linarith only[bad,h0,h11,h16,h19,h27,h29,h30,h32,h6,hh4]
        ·linarith only[bad,h0,h16,h19,h27,h29,h32,h4,h6,hh4]
       ·linarith only[bad,h0,h11,h16,h19,h27,h28,h29,h30,h4,h6,hh4]
      ·rcases h27 with h27|h27|h27
       ·rcases h32 with h32|h32
        ·linarith only[bad,h0,h11,h16,h2,h27,h29,h31,h32,h34,h9]
        ·linarith only[bad,h0,h16,h19,h2,h20,h27,h29,h32,h4,h6,h9,hh3]
       ·linarith only[bad,h0,h11,h16,h2,h27,h29,h34,h4,h9,hh4]
       ·linarith only[bad,h0,h11,h16,h27,h28,h29,h30,h34,h4,h6,hh4]
  ·linarith only[bad,h0,h12,h19,h2,h28,h29,h4,h5,h8,h9,hh0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h28 : 0 ≤ y+8 := by clear * - yl;split_ifs at yl <;> omega
  have h29 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h31 : 0 ≤ r-g := by clear * - gr;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(22*k+40*r-18*e-8*w-29*g+78*i-75*v+22*D+7*y) := by clear * - bad69;omega
  linarith only[bad,h0,h19,h2,h28,h29,h31,h4,h6,h8,h9]
 ·obtain ⟨dm,ym⟩:=ny un np (by omega)
  have od:=odd un
  have cut:n-14 ≤ 16*((n+e)/16):=by clear * - od dm en eu;omega
  have npay:16*((n+e)/16)≤y:=by clear * - ym;omega
  have gn:32≤g:=by clear * - gd ge;omega
  have lb:g-D≤r+i:=by clear * - lg;omega
  have st: r+4*v-3*i ≤ 3*k:=by clear * - kn so bn;omega
  have ve1: v≤e:=by clear * - vn iv ii ve en;omega
  have vr1: 3*v≤r:=by clear * - vn iv ii ve1 vr er rn en eu;omega
  have cap:g-16*((n+e)/16) ≤ 2*(r+i) ∨ r+i<14:=by
   clear * - nv0 cut kn ki ii rn an np en;omega
  by_cases big:14≤r+i
  ·clear * - big cap npay lb st vn iv ii en eu kn;omega
  have fb:g-D≤2*e:=by clear * - lb dm gd big en;omega
  have b1:g-16*((n+e)/16)≤16:=by
   clear * - nv0 cut kn ki ii rn an np en gd gn big;omega
  have b0:r+i≤3 → g-16*((n+e)/16)≤0:=by
   clear * - nv0 cut kn ki ii rn an np en gd gn;omega
  clear * - b1 b0 fb npay st ve1 vr1 ii iv vn en eu kn rn er
  have ev : e=0∨e=1:=by omega
  have vv : v=0∨v=1:=by omega
  have lowK: e≤k+i:=by omega
  have lowV: 3*v≤k+i:=by omega
  have h4: r+i≤3 ∨ 4≤r+i:=by omega
  rcases h4 with h4|h4
  ·specialize b0 h4
   rcases vv with hv|hv <;> omega
  ·rcases vv with hv|hv <;> omega
 ·let c:=64*(g/64)
  have hc:c=64*(g/64):=rfl
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h21 : 0 ≤ c-64*(g/64) ∧ 0 ≤ -(c-64*(g/64)) := by clear * - hc;omega
  have h22 : 0 ≤ g-64*(g/64) ∧ 0 ≤ 63+64*(g/64)-g := by clear * - ii;omega
  have h24 : 0 ≤ c-g+32 := by clear * - hc gd;omega
  have h28 : 0 ≤ y+8 := by clear * - yl;split_ifs at yl <;> omega
  have h29 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h30 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h31 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h32 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h33 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h34 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va vn iv ii;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(22*k+40*r-18*e-8*w-29*g+78*i-75*v+22*D+7*y) := by clear * - bad69;omega
  rcases lt_or_ge (g/64) (1) with hh0|hh0
  ·rcases lt_or_ge (i) (1) with hh4|hh4
   ·rcases lt_or_ge r (22) with hh5|hh5
    ·linarith only[h10,h29,h3,h31,h32,hh4,hh5]
    ·rcases lt_or_ge ((r-e)/2) (11) with hh6|hh6
     ·linarith only[h12,h6,hh5,hh6]
     ·rcases h30 with h30|h30
      ·linarith only[bad,h0,h10,h12,h19,h2,h21,h24,h28,h30,h31,h9,hh0,hh5,hh6]
      ·rcases h34 with h34|h34
       ·linarith only[bad,h0,h10,h12,h19,h2,h21,h24,h28,h30,h31,h34,h9,hh0,hh6]
       ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh9|hh9
        ·linarith only[bad,h0,h16,h19,h2,h20,h28,h29,h31,h34,h4,h6,h9,hh9]
        ·linarith only[bad,h0,h12,h16,h19,h20,h21,h24,h28,h31,h32,h34,h6,hh0,hh6,hh9]
   ·rcases lt_or_ge ((k-r+w)/2) (21) with hh5|hh5
    ·linarith only[bad,h10,h16,h18,h19,h2,h28,h29,h31,h4,h6,h9,hh4,hh5]
    ·linarith only[bad,h10,h16,h17,h21,h24,h28,h3,h31,h32,h6,hh0,hh4,hh5]
  ·linarith only[bad,h0,h10,h19,h2,h22,h28,h31,h32,h33,h6,h9,hh0]
end ProximityPrize.SubmissionBinaryLower.T60
