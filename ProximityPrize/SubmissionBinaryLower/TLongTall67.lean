import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long67tall0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) :
  0≤16*k+16*r-13*e-3*w-16*g+40*i+1*b-39*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 ∧ v≠1 ∨ e=0:=by by_cases h:i=1 ∨ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ -i ∨ 0 ≤ -e := by omega
 have h17 : 0 ≤ -v ∨ 0 ≤ -e := by omega
 have h18 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h19 : 0 ≤ r+i-w := by omega
 have h21 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h23 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by omega
 have h24 : 0 ≤ w+2*k+3*i-e := by omega
 have h25 : 0 ≤ w+2*k+3*i-3*v := by omega
 have h26 : 0 ≤ r-e := by omega
 have h27 : 0 ≤ r-2*v := by omega
 have h30 : 0 ≤ k+w+i-v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-13)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d) := by clear * - bad65;omega
 rcases h23 with h23|h23
 ·rcases h21 with h21|h21
  ·linarith only[bad,h0,h18,h19,h2,h21,h23,h26]
  ·linarith only[bad,h0,h18,h2,h21,h23,h27,h6]
 ·rcases h16 with h16|h16
  ·rcases h17 with h17|h17
   ·linarith only[bad,h16,h17,h18,h2,h23,h24,h25,h9]
   ·linarith only[bad,h16,h17,h18,h2,h23,h24,h25,h9]
  ·linarith only[bad,h16,h18,h2,h23,h24,h25,h30,h9]
private theorem long67tall1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) :
  0≤16*k+16*r-13*e-3*w-16*g+40*i+1*b-39*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ g-32 := by omega
 have h19 : 0 ≤ r-g := by omega
 have h20 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-13)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d) := by clear * - bad65;omega
 rcases h20 with h20|h20
 ·linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 ·linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private theorem long67tall2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) :
  0≤16*k+16*r-13*e-3*w-16*g+40*i+1*b-39*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h21 : 0 ≤ r+i-g+d := by omega
 have h22 : 0 ≤ d+r+2*i-g-e := by omega
 have h24 : 0 ≤ k+i-3*v := by omega
 have h29 : 0 ≤ r-1 ∨ 0 ≤ -e := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-13)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d) := by clear * - bad65;omega
 rcases lt_or_ge w (3) with hh0|hh0
 ·rcases h29 with h29|h29
  ·rcases lt_or_ge k (0) with hh2|hh2
   ·linarith only[h19,h2,h29,h3,h4,h9,hh2]
   ·rcases lt_or_ge i (1) with hh3|hh3
    ·linarith only[bad,h19,h2,h21,h22,h24,h29,h9,hh3]
    ·linarith only[bad,h2,h21,h22,h4,hh0,hh2,hh3]
  ·linarith only[bad,h2,h21,h22,h24,h29,h8,h9]
 ·linarith only[bad,h2,h21,h22,h4,h6,h9,hh0]
private theorem long67tall3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) :
  0≤16*k+16*r-13*e-3*w-16*g+40*i+1*b-39*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ g-32 := by omega
 have h19 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h20 : 0 ≤ 2*r+i-4*v-w := by omega
 have h21 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h22 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h24 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by omega
 have h30 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 have h32 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-13)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d) := by clear * - bad65;omega
 rcases h30 with h30|h30
 ·rcases h25 with h25|h25|h25|h25|h25
  ·linarith only[bad,h0,h10,h17,h19,h2,h25,h3,h30,h6,h9]
  ·rcases h24 with h24|h24|h24
   ·linarith only[bad,h0,h10,h17,h19,h2,h24,h3,h30,h6,h9]
   ·linarith only[h24,h25]
   ·linarith only[bad,h0,h10,h17,h19,h2,h24,h3,h30,h6,h9]
  ·linarith only[h16,h25]
  ·rcases lt_or_ge ((r-e)/2) (12) with hh3|hh3
   ·linarith only[bad,h10,h11,h16,h17,h19,h2,h25,h3,h6,h9,hh3]
   ·rcases h32 with h32|h32
    ·linarith only[bad,h0,h10,h16,h19,h2,h25,h3,h32,h6,h9]
    ·rcases h22 with h22|h22
     ·linarith only[bad,h0,h10,h11,h16,h19,h2,h22,h32,h6,h9,hh3]
     ·linarith only[bad,h0,h11,h16,h19,h2,h22,h25,h32,h6,h9,hh3]
  ·linarith only[bad,h0,h16,h19,h2,h21,h25,h3,h30,h6]
 ·rcases h24 with h24|h24|h24
  ·linarith only[bad,h0,h10,h17,h19,h2,h20,h21,h24,h6,h9]
  ·linarith only[h24,h30]
  ·linarith only[h24,h30]
theorem frlltall67 (node:g=0 → (i=1 ∨ v=1) → e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l)  :
  0≤16*k+16*r-13*e-3*w-16*g+40*i+1*b-39*v+16*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long67tall0 st an dv16 te par dp g0 wi zero z3 zl (node g0)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long67tall1 st an dv16 te par dp ge ve gr far fd wf wc
 ·exact long67tall2 st an dv16 te par dp ge ve kn vr lg
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact long67tall3 st an dv16 te par dp ge ve wm wv va wp bl
end ProximityPrize.SubmissionBinaryLower.T60
