import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 4000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long68narrow0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long68narrow1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem long68narrow2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e≥0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 ·by_cases kr:k≤3
  ·have lim:r≤5:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1≤d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 ·by_cases kr:k≤0
  ·have lim:r≤3:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem long68narrow3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 ≤ k-r+w-64*((k-r+w)/64) ∧ 0 ≤ -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+64 := by clear * - db;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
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
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear * - tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g≤512
  ·have g1:g=512:=by omega
   have div:k-r+w≤576 ∨ 704≤k-r+w ∨ 0≤d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge ((k-r+w)/64) (12) with hh2|hh2
   ·rcases h26 with h26|h26|h26|h26|h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,nv,ii,so,bn,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    ·rcases lt_or_ge ((r-e)/2) (171) with hh5|hh5
     ·linarith only[bad,nv,ii,so,bn,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     ·rcases h19 with h19|h19
      ·rcases lt_or_ge k (362) with hh7|hh7
       ·linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge k (363) with hh9|hh9
         ·linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         ·linarith only[bad,nv,ii,so,bn,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        ·linarith only[bad,nv,ii,so,bn,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      ·linarith only[bad,nv,ii,so,bn,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   ·linarith only[bad,nv,ii,so,bn,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  ·linarith only[h25,h31]
 ·linarith only[bad,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem frllnarrow68 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*((2:ℤ)^l*D)+142*(if 0<g then e else 0):=by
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
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long68narrow0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long68narrow1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=long68narrow2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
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
 have pay:=long68narrow3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
private theorem long71reserve0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r-52*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long71reserve1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(108)*e+(-5)*w+(-26)*g+(31)*i+(0)*b+(-104)*v+(26)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem long71reserve2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e≥0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 ·by_cases kr:k≤3
  ·have lim:r≤5:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1≤d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 ·by_cases kr:k≤0
  ·have lim:r≤3:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem long71reserve3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
  0≤52*k+52*r+216*e-10*w-52*g+92*i+0*b-208*v+52*d+cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 ≤ k-r+w-64*((k-r+w)/64) ∧ 0 ≤ -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+64 := by clear * - db;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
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
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear * - pos floor tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g≤512
  ·have g1:g=512:=by omega
   have div:k-r+w≤576 ∨ 704≤k-r+w ∨ 0≤d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((52)*k+(52)*r+(216)*e+(-10)*w+(-52)*g+(92)*i+(0)*b+(-208)*v+(52)*d+cash) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge ((k-r+w)/64) (12) with hh2|hh2
   ·rcases h26 with h26|h26|h26|h26|h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    ·rcases lt_or_ge ((r-e)/2) (171) with hh5|hh5
     ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     ·rcases h19 with h19|h19
      ·rcases lt_or_ge k (362) with hh7|hh7
       ·linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge k (363) with hh9|hh9
         ·linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  ·linarith only[h25,h31]
 ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem frllreserve71 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
  0≤52*k+52*r-104*e-10*w-52*g+92*i+0*b-208*v+52*((2:ℤ)^l*D)+320*(if 0<g then e else 0)+cash:=by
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
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  have pay:=long71reserve0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
  linarith only[pay,pos,st.1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long71reserve1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay,pos,st.1]
 ·have pay:=long71reserve2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay,pos,st.1]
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
 have pay:=long71reserve3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega : 0<g)]
 linarith only[pay,pos,st.1]
end ProximityPrize.SubmissionBinaryLower.T60
