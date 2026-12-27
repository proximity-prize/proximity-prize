import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false

set_option linter.all false
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem z5_log67 (mid:Middle69 i v k r e w g a) (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl:(if 8 ≤ (e+u)%16 then (-8:ℤ) else if 4 ≤ (e+u)%16 then -4 else 0) ≤ y)
 (odd:u=0 → n%2=1 → D=n-1) (nder:u=0 → n-n%2≤D)
 (near:u=0 → 0<n → 0<g → (D+2*e)%16=0 ∧ max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4) ≤ y) :
  0≤5*k+10*r-5*e-9*g+38*i-19*b-20*v+5*D+4*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ (u-z)-k+r-w ∧ 0≤ -((u-z)-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+(u-z)-2*((u-z)/2):=by clear * - lo zd4;omega
  have h14: 0≤ (u-z)-2*((u-z)/2) ∧ 0≤ 1-(u-z)+2*((u-z)/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ D+k-r+w ∨ 0≤ D-k+r-w:=by clear * - zl;omega
  have h23: 0≤ -v ∨ 0≤ k-1+2*w ∧ 0≤ 1-2*w-k ∨ 0≤ 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h24: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h25: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h27: 0≤ y+8:=by clear * - yl;split_ifs at yl <;> omega
  have h28: 0≤ e+(u-z)-4*((e+(u-z))/4) ∧ 0≤ 1-e-(u-z)+4*((e+(u-z))/4):=by clear * - tw zd4;omega
  have h29: 0≤ e+(u-z)-16*((e+u-z)/16) ∧ 0≤ 15-e-(u-z)+16*((e+u-z)/16):=by clear * - ii;omega
  have h30: 0≤ y ∨ 0≤ e+(u-z)-16*((e+u-z)/16)-4 ∧ 0≤ y+4 ∨ 0≤ e+(u-z)-16*((e+u-z)/16)-8 ∧ 0≤ y+8:=by clear * - yl zd4;split_ifs at yl <;> omega
  have h31: 0≤ y+e+(u-z)-16*((e+u-z)/16):=by clear * - yl zd4;split_ifs at yl <;> omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+10*r-5*e-9*g+38*i-19*b-20*v+5*D+4*y):=by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·linarith only[h11,h6,h7,hh0]
  ·rcases lt_or_ge ((e+u-z)/16) (0) with hh1|hh1
   ·rcases lt_or_ge ((e+(u-z))/4) (0) with hh2|hh2
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[bad,h1,h10,h11,h12,h15,h16,h25,h27,h28,h3,h5,h9,hh2,hh4]
      ·rcases h19 with h19|h19
       ·linarith only[bad,h0,h1,h10,h11,h15,h16,h19,h25,h27,h5,h9,hh4]
       ·rcases h23 with h23|h23|h23
        ·linarith only[bad,h0,h1,h10,h11,h15,h16,h23,h25,h27,h5,h9,hh4]
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·linarith only[bad,h0,h1,h11,h15,h16,h19,h23,h27,h5,hh4,hh7]
         ·rcases lt_or_ge w (0) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h15,h16,h23,h27,h28,h4,h5,hh2,hh8]
          ·linarith only[h2,h23,h4,h9,hh7,hh8]
        ·linarith only[bad,h0,h1,h12,h15,h16,h19,h23,h27,h28,h4,h5,hh2]
     ·linarith only[bad,h0,h1,h12,h15,h16,h25,h27,h28,h4,h5,h9,hh2]
    ·linarith only[h28,h29,hh1,hh2]
   ·rcases h19 with h19|h19
    ·rcases h21 with h21|h21
     ·rcases h30 with h30|h30|h30
      ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h30,h7,hh0]
      ·rcases lt_or_ge ((e+(u-z))/4) (1) with hh6|hh6
       ·linarith only[h28,h30,hh1,hh6]
       ·rcases h24 with h24|h24|h24|h24
        ·rcases lt_or_ge ((u-z)/2) (2) with hh8|hh8
         ·linarith only[h11,h14,h24,h28,hh0,hh6,hh8]
         ·linarith only[bad,h0,h1,h11,h12,h13,h16,h17,h19,h30,h7,hh0,hh8]
        ·linarith only[bad,h0,h1,h12,h15,h16,h17,h19,h24,h28,h30,h6,hh6]
        ·rcases lt_or_ge ((u-z)/2) (2) with hh8|hh8
         ·linarith only[bad,h0,h1,h11,h12,h14,h15,h16,h19,h24,h28,h30,hh0,hh6,hh8]
         ·linarith only[bad,h0,h1,h11,h12,h13,h16,h17,h19,h30,h7,hh0,hh8]
        ·linarith only[bad,h0,h1,h12,h15,h16,h17,h19,h24,h28,h30,h6,hh6]
      ·linarith only[bad,h0,h1,h11,h12,h15,h16,h17,h19,h30,h31,hh0,hh1]
     ·linarith only[bad,h0,h1,h11,h12,h16,h19,h21,h29,h31,h8,hh0,hh1]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[h11,h19,h6,hh4]
     ·linarith only[bad,h0,h1,h11,h12,h15,h16,h19,h31,h4,h9,hh1,hh4]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-32:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h27: 0≤ y+8:=by clear * - yl;split_ifs at yl <;> omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+10*r-5*e-9*g+38*i-19*b-20*v+5*D+4*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·linarith only[bad,h0,h1,h15,h16,h19,h20,h21,h27,h6,h9]
  ·linarith only[bad,h0,h1,h15,h16,h19,h21,h27,h6,h8]
 ·have ny:=near un np (by omega)
  rw[max_le_iff] at ny
  have nd:=nder un
  have on:=odd un
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0≤ g-32:=by clear * - ge gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h24: 0≤ n-a-2*g+w+r ∨ 0≤ 2*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+D:=by clear * - lg;omega
  have h37: 0≤ y:=by clear * - ny np en;omega
  have h38: 0≤ y+4-g ∨ 0≤ g-3-e-n:=by clear * - ny gd0;omega
  have h39: 0≤ y-g ∨ 0≤ g-1-e-n:=by clear * - ny gd0;omega
  have h40: 0≤ D+2*e-g ∨ 0≤ g-D-2*e-16:=by clear * - ny gd0;omega
  have h41: 0≤ y-e-n+13:=by clear * - ny;omega
  have h44: 0≤ D-n+1:=by clear * - nd;omega
  have h46: 0≤ r-e-2 ∨ 0≤ e-r:=by clear * - er;omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+10*r-5*e-9*g+38*i-19*b-20*v+5*D+4*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·linarith only[bad,h0,h1,h10,h16,h20,h24,h37,h4,h41,h44,h6,h9]
  ·rcases h40 with h40|h40
   ·rcases h38 with h38|h38
    ·rcases h39 with h39|h39
     ·rcases lt_or_ge ((r-e)/2) (0) with hh5|hh5
      ·linarith only[h11,h6,h7,hh5]
      ·rcases h23 with h23|h23
       ·linarith only[bad,h0,h1,h11,h20,h23,h25,h39,h7,h9,hh5]
       ·rcases h46 with h46|h46
        ·linarith only[bad,h0,h1,h20,h39,h4,h40,h46,h6,h9]
        ·linarith only[h23,h46,h6]
     ·linarith only[bad,h0,h1,h19,h20,h24,h38,h39,h4,h40,h9]
    ·linarith only[bad,h0,h1,h19,h20,h24,h38,h4,h40,h41,h9]
   ·linarith only[bad,h0,h1,h19,h20,h24,h40,h41,h44,h5,h9]
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ u-z-k+r-w ∧ 0≤ -(u-z-k+r-w):=by clear * - ord zd4;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-32:=by clear * - ge gd0;omega
  have h17: 0≤ g-32*(g/32) ∧ 0≤ -(g-32*(g/32)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ y+8:=by clear * - yl;split_ifs at yl <;> omega
  have h27: 0≤ e+u-4*((e+u)/4) ∧ 0≤ 1-e-u+4*((e+u)/4):=by clear * - tw;omega
  by_contra! bad64
  have bad: 0≤ -1-(5*k+10*r-5*e-9*g+38*i-19*b-20*v+5*D+4*y):=by clear * - bad64;omega
  rcases lt_or_ge r (22) with hh0|hh0
  ·linarith only[bad,h1,h10,h15,h16,h20,h21,h26,h3,h6,h9,hh0]
  ·rcases lt_or_ge ((r-e)/2) (11) with hh1|hh1
   ·linarith only[h11,h6,hh0,hh1]
   ·rcases lt_or_ge k (22) with hh2|hh2
    ·linarith only[bad,h0,h1,h10,h11,h15,h16,h20,h26,h9,hh1,hh2]
    ·rcases h23 with h23|h23
     ·rcases lt_or_ge (g/32) (2) with hh5|hh5
      ·linarith only[bad,h0,h1,h11,h15,h17,h23,h26,hh0,hh1,hh2,hh5]
      ·linarith only[bad,h0,h1,h10,h15,h17,h20,h21,h26,h6,h9,hh5]
     ·rcases lt_or_ge k (23) with hh7|hh7
      ·linarith only[bad,h0,h1,h11,h15,h16,h20,h23,h26,h9,hh1,hh7]
      ·rcases lt_or_ge ((e+u)/4) (11) with hh8|hh8
       ·linarith only[bad,h0,h1,h12,h15,h16,h18,h20,h23,h26,h27,h4,hh7,hh8]
       ·rcases lt_or_ge (g/32) (2) with hh9|hh9
        ·linarith only[bad,h0,h1,h11,h12,h15,h17,h18,h21,h26,h27,h6,hh1,hh8,hh9]
        ·linarith only[bad,h0,h1,h15,h17,h20,h21,h23,h26,h6,h9,hh9]
end ProximityPrize.SubmissionBinaryLower.T60
