import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
section ProofsTLongDeep69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUG (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=16*k+16*r-32*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUH (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUI (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 <= k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 <= -1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d) := by clear * - bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h22,h24,h25,h34,h36,h5,h9]
 ·linarith only[bad,h0,h2,h22,h34,h36,h4,h5,h9]
private theorem uCUJ (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 <= -1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h5,h9]
 ·obtain h31|h31:=h31
  ·obtain h26|h26|h26|h26|h26:=h26
   ·linarith only[h18,h25,h26]
   ·linarith only[h25,h26]
   ·linarith only[h16,h26]
   ·linarith only[bad,h0,h10,h16,h18,h2,h20,h26,h4,h5,h9]
   ·linarith only[bad,h0,h16,h20,h21,h22,h26,h31,h5]
  ·linarith only[h25,h31]
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h5,h9]
theorem uCGx (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=6) :
  0<=16*k+16*r-32*e-3*w-16*g+32*i-45*v+16*((2:ℤ)^l*D)+38*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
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
 have db:-64<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUG st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUH st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCUI st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUJ st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUe (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=461*k+461*r-922*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUf (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem uCUg (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 <= k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 <= -1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d) := by clear * - bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h22,h23,h24,h25,h34,h8,h9]
 ·linarith only[bad,h0,h2,h23,h34,h36,h4,h5,h9]
private theorem uCUh (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+64 := by clear * - db;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 <= -1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
 ·obtain h31|h31:=h31
  ·obtain h26|h26|h26|h26|h26:=h26
   ·linarith only[h18,h25,h26]
   ·linarith only[h25,h26]
   ·linarith only[h16,h26]
   ·linarith only[bad,h0,h10,h16,h18,h2,h20,h26,h4,h6,h9]
   ·obtain hh3|hh3:=lt_or_ge r 342
    ·linarith only[bad,h10,h16,h18,h20,h26,h3,h31,h6,hh3]
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 171
     ·linarith only[h11,h6,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge a 2
      ·linarith only[bad,h0,h11,h17,h20,h25,h26,h31,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge r 343
       ·linarith only[bad,h11,h16,h18,h20,h26,h3,h31,hh4,hh5,hh6]
       ·obtain h23|h23:=h23
        ·linarith only[bad,h0,h17,h22,h23,h25,h26,h6,hh6]
        ·linarith only[h23,hh5]
  ·linarith only[h25,h31]
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
theorem uCGy (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=6) :
  0<=461*k+461*r-922*e-87*w-461*g+1185*i-1207*v+461*((2:ℤ)^l*D)+659*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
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
 have db:-64<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUe st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUf st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCUg st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUh st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCU6 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=23*k+30*r-53*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 /\ v≠1 \/ e=0:=by by_cases h:i=1 \/ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h15 : 0 <= k-r+w-64*((k-r+w)/64) /\ 0 <= -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 <= d+64 := by clear * - db;omega
 have h17 : 0 <= -i \/ 0 <= -e := by clear * - ne ii iv vn;omega
 have h19 : 0 <= -v \/ 0 <= -e := by clear * - ne ii iv vn;omega
 have h20 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h21 : 0 <= r+i-w := by clear * - wi;omega
 have h25 : 0 <= d+k-r+w \/ 0 <= d-k+r-w := by clear * - zl;omega
 have h26 : 0 <= w+2*k+3*i-e := by clear * - ii te er eu zero k0;omega
 have h27 : 0 <= w+2*k+3*i-3*v := by clear * - ii vn iv z3 zero k0 so bn;omega
 have h28 : 0 <= r-e := by clear * - er eu en rn;omega
 have h29 : 0 <= r-2*v := by clear * - iv ii vn z3 rn;omega
 have h30 : 0 <= d+r+2*i-e \/ 0 <= d+k+i := by clear * - zl wi zero ii te er eu k0;omega
 have h32 : 0 <= k+w+i-v := by clear * - ii k0 zero z3 so bn vn iv;omega
 have h34 : 0 <= cash := by clear * - pos floor;omega
 have h35 : 0 <= cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((23)*k+(30)*r+(-53)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash) := by clear * - bad65;omega
 obtain h25|h25:=h25;obtain h19|h19:=h19;obtain hh2|hh2:=lt_or_ge k 64;obtain h17|h17:=h17;obtain hh4|hh4:=lt_or_ge ((k-r+w)/64) 1;obtain hh5|hh5:=lt_or_ge w 1;linarith only[bad,h0,h15,h19,h20,h25,h28,h34,hh4,hh5];linarith only[bad,h15,h17,h2,h20,h25,h3,h34,h6,h9,hh4,hh5];linarith only[h15,h17,h21,hh2,hh4];obtain hh4|hh4:=lt_or_ge ((k-r+w)/64) 1;linarith only[bad,h0,h15,h17,h20,h21,h25,h28,h29,h34,hh4];linarith only[bad,h15,h17,h20,h21,h25,h28,h29,h35,h4,hh4];linarith only[bad,h16,h19,h20,h21,h25,h28,h35,h6,hh2];obtain hh2|hh2:=lt_or_ge ((k-r+w)/64) 1;linarith only[bad,h0,h15,h19,h20,h21,h25,h28,h29,h34,hh2];linarith only[bad,h15,h19,h20,h21,h25,h28,h29,h35,h4,hh2];obtain h19|h19:=h19;obtain h17|h17:=h17;obtain hh3|hh3:=lt_or_ge e 1;linarith only[bad,h17,h20,h25,h26,h27,h32,h34,hh3];obtain hh4|hh4:=lt_or_ge k 3;obtain hh6|hh6:=lt_or_ge k 1;linarith only[h17,h2,h26,h3,h9,hh3,hh6];obtain h30|h30:=h30;linarith only[bad,h0,h19,h20,h25,h30,h34,h6,hh6];obtain hh8|hh8:=lt_or_ge ((k-r+w)/64) 0;linarith only[bad,h15,h19,h20,h30,h32,h34,h35,h6,hh4,hh8];linarith only[bad,h0,h15,h19,h20,h25,h28,h34,h6,hh6,hh8];linarith only[bad,h0,h19,h20,h25,h32,h35,h6,hh4];linarith only[bad,h17,h20,h25,h26,h27,h32,h34,h8];linarith only[bad,h19,h20,h25,h26,h27,h32,h34,h8]
private theorem uCU7 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 have h25 : 0 <= cash := by clear * - pos floor;omega
 have h26 : 0 <= cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((23)*k+(30)*r+(24)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h3,h5,h9]
 ·linarith only[bad,h16,h18,h2,h21,h25,h26,h4,h5,h8,h9]
private theorem uCU8 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h37 : 0 <= cash := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((23)*k+(30)*r+(24)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash) := by clear * - bad65;omega
 linarith only[bad,h2,h22,h23,h24,h36,h37,h5,h8,h9]
private theorem uCU9 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h34 : 0 <= cash := by clear * - pos floor;omega
 have h35 : 0 <= cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((23)*k+(30)*r+(24)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25;linarith only[bad,h10,h18,h2,h20,h22,h25,h3,h34,h35,h5,h9];obtain h26|h26|h26|h26|h26:=h26;linarith only[h18,h25,h26];linarith only[h25,h26];linarith only[h16,h26];linarith only[bad,h10,h16,h18,h2,h20,h26,h3,h34,h35,h5,h9];linarith only[bad,h16,h18,h21,h22,h26,h3,h35,h4,h5];linarith only[bad,h10,h18,h2,h20,h22,h25,h3,h34,h35,h5,h9]
theorem uCGz (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=6) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=23*k+30*r-53*e-2*w-30*g+64*i-43*v+30*((2:ℤ)^l*D)+77*(if 0<g then e else 0)+1*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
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
 have db:-64<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCU6 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCU7 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt pos floor
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCU8 st an dv16 te par dp ge ve kn vr lg db gp pd pt pos floor
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCU9 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongDeep69
section ProofsTLongBroad69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUC (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·have ep:e<=k+w:=by
    have nonneg:=zero h
    by_cases h0:k+w=0 <;> omega
   rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUD (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= g-128 := by omega
 have h19 : 0 <= r-g := by omega
 have h20 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d) := by clear * - bad65;omega
 obtain h20|h20:=h20
 ·linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 ·linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private theorem uCUE (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20 : 0 <= -v \/ 0 <= r-2 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h27 : 0 <= -e \/ 0 <= r-3 \/ 0 <= 1-r := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h29 : 0 <= r-1 \/ 0 <= -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h35 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 <= -1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d) := by clear * - bad65;omega
 obtain h33|h33:=h33;obtain h29|h29:=h29;obtain hh2|hh2:=lt_or_ge i 1;obtain h27|h27|h27:=h27;linarith only[bad,h0,h19,h2,h24,h27,h29,h33,h9];linarith only[bad,h0,h19,h2,h24,h27,h33,h6,h9];obtain h20|h20:=h20;obtain hh5|hh5:=lt_or_ge k 1;linarith only[h2,h29,h3,h35,hh2,hh5];linarith only[bad,h0,h19,h20,h22,h27,h6,hh5];linarith only[h20,h27];linarith only[bad,h2,h29,h33,h35,h4,h6,h9,hh2];linarith only[bad,h2,h22,h23,h29,h33,h35,h8,h9];linarith only[bad,h0,h2,h22,h33,h35,h4,h6,h9]
private theorem uCUF (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= g-128 := by omega
 have h19 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h20 : 0 <= 2*r+i-4*v-w := by omega
 have h21 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h30 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 <= -1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d) := by clear * - bad65;omega
 obtain h30|h30:=h30
 ·obtain h25|h25|h25|h25|h25:=h25
  ·linarith only[bad,h0,h10,h17,h19,h2,h20,h25,h30,h6,h9]
  ·obtain h24|h24|h24:=h24
   ·linarith only[bad,h0,h10,h17,h19,h2,h24,h30,h4,h6,h9]
   ·linarith only[h24,h25]
   ·linarith only[bad,h0,h10,h17,h19,h2,h24,h30,h4,h6,h9]
  ·linarith only[h16,h25]
  ·linarith only[bad,h0,h10,h16,h17,h19,h2,h25,h4,h6,h9]
  ·linarith only[bad,h0,h16,h17,h19,h20,h21,h25,h30,h6]
 ·obtain h24|h24|h24:=h24
  ·linarith only[bad,h0,h10,h17,h19,h2,h20,h21,h24,h6,h9]
  ·linarith only[h24,h30]
  ·linarith only[h24,h30]
theorem uCGu (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:4<=l) :
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact uCUC st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact uCUD st an dv16 te par dp ge ve gr far fd wf wc gp pd pt
 ·exact uCUE st an dv16 te par dp ge ve kn vr lg gp pd pt
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCUF st an dv16 te par dp ge ve wm wv va wp bl gp pd pt
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUa (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·have ep:e<=k+w:=by
    have nonneg:=zero h
    by_cases h0:k+w=0 <;> omega
   rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUb (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= g-128 := by omega
 have h19 : 0 <= r-g := by omega
 have h20 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d) := by clear * - bad65;omega
 obtain h20|h20:=h20
 ·linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 ·linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private theorem uCUc (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20 : 0 <= -v \/ 0 <= r-2 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h21 : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h27 : 0 <= -e \/ 0 <= r-3 \/ 0 <= 1-r := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h29 : 0 <= r-1 \/ 0 <= -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h35 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 <= -1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d) := by clear * - bad65;omega
 obtain h33|h33:=h33;obtain h29|h29:=h29;obtain hh2|hh2:=lt_or_ge i 1;obtain h27|h27|h27:=h27;linarith only[bad,h0,h2,h24,h27,h29,h33,h35,h9];linarith only[bad,h0,h2,h24,h27,h33,h35,h6,h9];obtain hh4|hh4:=lt_or_ge k 1;linarith only[h2,h29,h3,h35,hh2,hh4];obtain h20|h20:=h20;linarith only[bad,h0,h19,h20,h22,h27,h6,hh4];linarith only[h20,h27];linarith only[bad,h2,h29,h33,h35,h4,h6,h9,hh2];linarith only[bad,h2,h22,h23,h29,h33,h35,h8,h9];linarith only[bad,h2,h21,h22,h33,h35,h4,h6,h9]
private theorem uCUd (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 <= k-r+w-16*((k-r+w)/16) /\ 0 <= -(k-r+w-16*((k-r+w)/16)) := by clear * - pt;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= g-128 := by omega
 have h19 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h20 : 0 <= 2*r+i-4*v-w := by omega
 have h21 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h30 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 <= -1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d) := by clear * - bad65;omega
 obtain h30|h30:=h30
 ·obtain h25|h25|h25|h25|h25:=h25
  ·linarith only[bad,h0,h10,h17,h19,h2,h21,h25,h30,h6,h9]
  ·obtain h24|h24|h24:=h24
   ·linarith only[bad,h0,h10,h17,h19,h2,h21,h24,h30,h6,h9]
   ·linarith only[h24,h25]
   ·linarith only[bad,h0,h10,h17,h19,h2,h24,h3,h30,h6,h9]
  ·linarith only[h16,h25]
  ·linarith only[bad,h0,h10,h16,h17,h19,h2,h25,h6,h9]
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 43
   ·linarith only[bad,h11,h16,h17,h19,h20,h25,h3,h30,h6,hh2]
   ·obtain hh3|hh3:=lt_or_ge v 1
    ·obtain hh4|hh4:=lt_or_ge k 92
     ·linarith only[bad,h11,h16,h20,h21,h25,h4,hh2,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ((k-r+w)/16) 12
      ·linarith only[bad,h0,h11,h15,h16,h25,h6,hh2,hh3,hh4,hh5]
      ·linarith only[bad,h0,h15,h16,h19,h21,h25,h3,h30,h6,hh5]
    ·linarith only[bad,h0,h16,h17,h19,h21,h25,h30,h6,hh3]
 ·obtain h24|h24|h24:=h24
  ·linarith only[bad,h0,h10,h17,h19,h2,h20,h21,h24,h6,h9]
  ·linarith only[h24,h30]
  ·linarith only[h24,h30]
theorem uCGv (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:4<=l) :
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact uCUa st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact uCUb st an dv16 te par dp ge ve gr far fd wf wc gp pd pt
 ·exact uCUc st an dv16 te par dp ge ve kn vr lg gp pd pt
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCUd st an dv16 te par dp ge ve wm wv va wp bl gp pd pt
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCU2 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·have ep:e<=k+w:=by
    have nonneg:=zero h
    by_cases h0:k+w=0 <;> omega
   rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCU3 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= g-128 := by omega
 have h19 : 0 <= r-g := by omega
 have h20 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((152)*k+(152)*r+(-304)*e+(-28)*w+(-152)*g+(390)*i+(-368)*v+(152)*d) := by clear * - bad65;omega
 obtain h20|h20:=h20
 ·linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 ·linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private theorem uCU4 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20 : 0 <= -v \/ 0 <= r-2 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h27 : 0 <= -e \/ 0 <= r-3 \/ 0 <= 1-r := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h29 : 0 <= r-1 \/ 0 <= -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h35 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 <= -1-((152)*k+(152)*r+(-304)*e+(-28)*w+(-152)*g+(390)*i+(-368)*v+(152)*d) := by clear * - bad65;omega
 obtain h33|h33:=h33;obtain h29|h29:=h29;obtain hh2|hh2:=lt_or_ge i 1;obtain h27|h27|h27:=h27;linarith only[bad,h0,h2,h24,h27,h29,h33,h35,h9];linarith only[bad,h0,h2,h24,h27,h33,h35,h6,h9];obtain hh4|hh4:=lt_or_ge k 1;linarith only[h2,h29,h3,h35,hh2,hh4];obtain h20|h20:=h20;linarith only[bad,h0,h19,h20,h22,h27,h6,hh4];linarith only[h20,h27];linarith only[bad,h2,h29,h33,h35,h4,h6,h9,hh2];linarith only[bad,h2,h22,h23,h29,h33,h35,h8,h9];linarith only[bad,h0,h2,h22,h33,h35,h4,h6,h9]
private theorem uCU5 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-128*(g/128) /\ 0 <= -(g-128*(g/128)) := by clear * - gp ge;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= g-128 := by omega
 have h19 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h20 : 0 <= 2*r+i-4*v-w := by omega
 have h21 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h22 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by omega
 have h23 : 0 <= g-3*(g/3) /\ 0 <= 2-g+3*(g/3) := by omega
 have h24 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h30 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 <= -1-((152)*k+(152)*r+(-304)*e+(-28)*w+(-152)*g+(390)*i+(-368)*v+(152)*d) := by clear * - bad65;omega
 obtain h30|h30:=h30
 ·obtain h25|h25|h25|h25|h25:=h25
  ·linarith only[bad,h0,h10,h17,h19,h2,h21,h25,h30,h6,h9]
  ·obtain h24|h24|h24:=h24
   ·linarith only[bad,h0,h10,h17,h19,h2,h21,h24,h30,h6,h9]
   ·linarith only[h24,h25]
   ·linarith only[bad,h0,h10,h17,h19,h2,h24,h3,h30,h6,h9]
  ·linarith only[h16,h25]
  ·linarith only[bad,h0,h10,h16,h17,h19,h2,h25,h3,h6,h9]
  ·obtain h22|h22:=h22
   ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 43
    ·linarith only[bad,h10,h11,h16,h17,h19,h25,h3,h30,h6,hh5]
    ·obtain hh6|hh6:=lt_or_ge g 129
     ·linarith only[bad,h0,h11,h16,h21,h22,h25,h6,hh5,hh6]
     ·obtain hh7|hh7:=lt_or_ge (g/3) 43
      ·linarith only[h23,hh6,hh7]
      ·obtain h24|h24|h24:=h24
       ·linarith only[bad,h0,h10,h20,h21,h24,h25,h30,h6,hh6]
       ·obtain hh9|hh9:=lt_or_ge d (-16)
        ·obtain hh10|hh10:=lt_or_ge (g/128) 2
         ·linarith only[h13,h16,hh10,hh9]
         ·linarith only[bad,h0,h13,h16,h19,h21,h25,h3,h30,h6,hh10]
        ·linarith only[h24,hh7,hh9]
       ·linarith only[bad,h0,h10,h19,h21,h24,h25,h30,h6,hh6]
   ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 43
    ·linarith only[h11,h17,h19,h21,h22,h3,h4,h6,hh5]
    ·obtain hh6|hh6:=lt_or_ge (g/128) 2
     ·linarith only[bad,h0,h11,h13,h16,h19,h22,h25,h30,h6,hh5,hh6]
     ·linarith only[bad,h0,h13,h16,h19,h22,h25,h3,h30,h6,hh6]
 ·obtain h24|h24|h24:=h24
  ·linarith only[bad,h0,h10,h17,h19,h2,h20,h21,h24,h6,h9]
  ·linarith only[h24,h30]
  ·linarith only[h24,h30]
theorem uCGw (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:4<=l) :
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact uCU2 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact uCU3 st an dv16 te par dp ge ve gr far fd wf wc gp pd pt
 ·exact uCU4 st an dv16 te par dp ge ve kn vr lg gp pd pt
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCU5 st an dv16 te par dp ge ve wm wv va wp bl gp pd pt
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongBroad69
section ProofsTLongLow69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUK (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0<=21*k+21*r-42*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUL (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-256 := by clear * - gp ge;omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUM (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 <= -1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d) := by clear * - bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h22,h24,h34,h36,h5,h7,h9]
 ·linarith only[bad,h0,h2,h22,h34,h36,h4,h5,h9]
private theorem uCUN (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h12 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by clear * - an;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+32 := by clear * - db;omega
 have h18 : 0 <= g-256 := by clear * - gp ge;omega
 have h19 : 0 <= -v \/ 0 <= e-1 := by omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 <= -1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,h10,h18,h2,h20,h21,h22,h25,h4,h5,h9]
 ·obtain h31|h31:=h31
  ·obtain hh3|hh3:=lt_or_ge r 171
   ·linarith only[h10,h18,h3,h31,h4,hh3]
   ·obtain h26|h26|h26|h26|h26:=h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 86
     ·obtain hh6|hh6:=lt_or_ge i 1
      ·linarith only[bad,h11,h16,h18,h20,h22,h26,h3,h31,hh5,hh6]
      ·obtain hh7|hh7:=lt_or_ge w 343
       ·linarith only[bad,h11,h16,h18,h26,h4,hh3,hh5,hh6,hh7]
       ·linarith only[h11,h17,h22,h25,h3,h4,h6,hh5,hh7]
     ·obtain hh6|hh6:=lt_or_ge (a/2) 2
      ·obtain hh7|hh7:=lt_or_ge (a/2) 1
       ·linarith only[bad,h11,h12,h17,h20,h21,h25,h26,h31,h5,hh5,hh7]
       ·obtain hh8|hh8:=lt_or_ge k 182
        ·obtain hh9|hh9:=lt_or_ge i 1
         ·linarith only[h11,h18,h22,h26,h5,hh5,hh8,hh9]
         ·linarith only[bad,h11,h12,h17,h20,h25,h26,h4,h5,hh5,hh6,hh9]
        ·obtain h19|h19:=h19
         ·linarith only[bad,h0,h12,h17,h19,h20,h25,h31,h5,hh7,hh8]
         ·linarith only[bad,h11,h12,h17,h19,h20,h21,h25,h26,h31,hh5,hh6]
      ·obtain h23|h23:=h23
       ·linarith only[bad,h12,h16,h17,h20,h22,h23,h26,h4,h5,hh6]
       ·linarith only[h12,h23,hh6]
  ·linarith only[h25,h31]
 ·linarith only[bad,h10,h18,h2,h20,h21,h22,h25,h4,h5,h9]
theorem uCG0 (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=5) :
  0<=21*k+21*r-42*e-4*w-21*g+28*i-58*v+21*((2:ℤ)^l*D)+48*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-32<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUK st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUL st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCUM st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUN st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUi (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0<=83*k+83*r-166*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUj (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-256 := by clear * - gp ge;omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUk (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 <= -1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d) := by clear * - bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h24,h34,h36,h5,h7,h9]
 ·linarith only[bad,h2,h22,h3,h34,h36,h4,h5,h9]
private theorem uCUl (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h12 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by clear * - an;omega
 have h15 : 0 <= k-r+w-32*((k-r+w)/32) /\ 0 <= -(k-r+w-32*((k-r+w)/32)) := by clear * - pt;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+32 := by clear * - db;omega
 have h18 : 0 <= g-256 := by clear * - gp ge;omega
 have h19 : 0 <= -v \/ 0 <= e-1 := by omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 <= -1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·obtain h31|h31:=h31
  ·obtain hh3|hh3:=lt_or_ge r 171
   ·linarith only[h10,h18,h3,h31,h4,hh3]
   ·obtain hh4|hh4:=lt_or_ge ((k-r+w)/32) 12
    ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 86
     ·obtain h26|h26|h26|h26|h26:=h26
      ·linarith only[h18,h25,h26]
      ·linarith only[h25,h26]
      ·linarith only[h16,h26]
      ·linarith only[h10,h11,h18,h2,h20,h26,h3,h4,h6,h9,hh5]
      ·obtain hh7|hh7:=lt_or_ge i 1
       ·linarith only[bad,h11,h16,h18,h20,h26,h3,h31,hh3,hh5,hh7]
       ·obtain hh8|hh8:=lt_or_ge (a/2) 1
        ·linarith only[bad,h11,h12,h17,h20,h25,h26,h4,hh3,hh5,hh7,hh8]
        ·linarith only[h11,h12,h18,h20,h22,h3,h4,h6,hh5,hh8]
     ·obtain hh6|hh6:=lt_or_ge k 182
      ·obtain h26|h26|h26|h26|h26:=h26
       ·linarith only[h18,h25,h26]
       ·linarith only[h25,h26]
       ·linarith only[h16,h26]
       ·linarith only[bad,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
       ·obtain hh8|hh8:=lt_or_ge i 1
        ·linarith only[h11,h18,h22,h26,h5,hh5,hh6,hh8]
        ·obtain hh9|hh9:=lt_or_ge k 181
         ·linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh9]
         ·linarith only[bad,h11,h15,h17,h25,h4,h5,hh4,hh5,hh8,hh9]
      ·obtain h19|h19:=h19
       ·linarith only[bad,h0,h11,h15,h17,h19,h25,h5,hh4,hh5,hh6]
       ·obtain h23|h23:=h23
        ·linarith only[bad,h0,h11,h17,h19,h22,h23,h25,hh5,hh6]
        ·obtain h26|h26|h26|h26|h26:=h26
         ·linarith only[h18,h25,h26]
         ·linarith only[h25,h26]
         ·linarith only[h16,h26]
         ·linarith only[bad,h0,h17,h19,h20,h23,h25,h26,h4,hh6]
         ·linarith only[bad,h11,h17,h19,h20,h21,h23,h25,h26,h31,hh5]
    ·linarith only[bad,h15,h17,h21,h22,h25,h3,h5,hh4]
  ·linarith only[h25,h31]
 ·linarith only[bad,h10,h18,h2,h20,h21,h25,h3,h4,h5,h9]
theorem uCG1 (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=5) :
  0<=83*k+83*r-166*e-16*w-83*g+99*i-202*v+83*((2:ℤ)^l*D)+233*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-32<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUi st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUj st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCUk st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUl st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCVA (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=7*k+32*r-29*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 /\ v≠1 \/ e=0:=by by_cases h:i=1 \/ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 <= i := by clear * - ii;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h14 : 0 <= d-32*(d/32) /\ 0 <= -(d-32*(d/32)) := by clear * - pd;omega
 have h15 : 0 <= k-r+w-32*((k-r+w)/32) /\ 0 <= -(k-r+w-32*((k-r+w)/32)) := by clear * - pt;omega
 have h16 : 0 <= d+32 := by clear * - db;omega
 have h17 : 0 <= -i \/ 0 <= -e := by clear * - ne ii iv vn;omega
 have h19 : 0 <= -v \/ 0 <= -e := by clear * - ne ii iv vn;omega
 have h20 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h21 : 0 <= r+i-w := by clear * - wi;omega
 have h23 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - vn ii iv z3;omega
 have h24 : 0 <= -v \/ 0 <= w \/ 0 <= k+w-1 := by clear * - vn ii iv z3;omega
 have h25 : 0 <= d+k-r+w \/ 0 <= d-k+r-w := by clear * - zl;omega
 have h27 : 0 <= w+2*k+3*i-3*v := by clear * - ii vn iv z3 zero k0 so bn;omega
 have h28 : 0 <= r-e := by clear * - er eu en rn;omega
 have h29 : 0 <= r-2*v := by clear * - iv ii vn z3 rn;omega
 have h30 : 0 <= d+r+2*i-e \/ 0 <= d+k+i := by clear * - zl wi zero ii te er eu k0;omega
 have h32 : 0 <= k+w+i-v := by clear * - ii k0 zero z3 so bn vn iv;omega
 have h34 : 0 <= cash := by clear * - pos floor;omega
 have h35 : 0 <= cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((7)*k+(32)*r+(-29)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash) := by clear * - bad65;omega
 obtain h25|h25:=h25;obtain hh1|hh1:=lt_or_ge ((k-r+w)/32) 1;obtain h19|h19:=h19;linarith only[bad,h0,h15,h19,h20,h25,h28,h29,h34,hh1];linarith only[bad,h0,h15,h19,h20,h25,h28,h29,h34,hh1];linarith only[bad,h15,h20,h21,h25,h28,h3,h35,h4,h6,hh1];obtain h19|h19:=h19;obtain hh2|hh2:=lt_or_ge e 1;linarith only[bad,h0,h19,h20,h25,h32,h34,hh2];obtain hh3|hh3:=lt_or_ge d 0;obtain h17|h17:=h17;obtain hh5|hh5:=lt_or_ge (d/32) 0;obtain h30|h30:=h30;linarith only[bad,h17,h19,h20,h30,h32,h34,hh2];linarith only[bad,h14,h17,h19,h20,h25,h30,h32,h35,h6,hh5];linarith only[h14,hh3,hh5];linarith only[h17,hh2];linarith only[bad,h0,h19,h20,h28,h32,h34,hh2,hh3];obtain h23|h23:=h23;linarith only[bad,h0,h19,h20,h23,h25,h32,h34];obtain h24|h24|h24:=h24;linarith only[bad,h0,h19,h20,h24,h25,h32,h34];linarith only[bad,h19,h20,h24,h25,h27,h32,h34];obtain hh6|hh6:=lt_or_ge r 34;obtain hh7|hh7:=lt_or_ge d 0;obtain hh8|hh8:=lt_or_ge (d/32) 0;obtain hh9|hh9:=lt_or_ge ((r-e)/2) 17;linarith only[h11,h14,h19,h24,h25,hh8,hh9];linarith only[h11,h5,hh6,hh9];linarith only[h14,hh7,hh8];linarith only[bad,h0,h19,h20,h23,h29,h32,h34,hh7];linarith only[bad,h0,h16,h19,h20,h32,h34,h4,hh6]
private theorem uCVB (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-256 := by clear * - gp ge;omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 have h25 : 0 <= cash := by clear * - pos floor;omega
 have h26 : 0 <= cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((7)*k+(32)*r+(23)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h4,h5,h9]
 ·linarith only[bad,h16,h18,h21,h25,h26,h3,h4,h5,h8]
private theorem uCVC (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h19 : 0 <= -v \/ 0 <= e-1 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 <= k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h37 : 0 <= cash := by clear * - pos floor;omega
 have h38 : 0 <= cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((7)*k+(32)*r+(23)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash) := by clear * - bad65;omega
 obtain h19|h19:=h19
 ·linarith only[bad,h0,h19,h20,h22,h24,h37,h5]
 ·linarith only[bad,h19,h20,h23,h24,h25,h37,h38,h4]
private theorem uCVD (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+32 := by clear * - db;omega
 have h18 : 0 <= g-256 := by clear * - gp ge;omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h34 : 0 <= cash := by clear * - pos floor;omega
 have h35 : 0 <= cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((7)*k+(32)*r+(23)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25;linarith only[bad,h10,h18,h2,h20,h21,h22,h25,h34,h35,h5,h9];obtain h26|h26|h26|h26|h26:=h26;linarith only[h18,h25,h26];linarith only[h25,h26];linarith only[h16,h26];linarith only[bad,h10,h16,h18,h2,h20,h26,h34,h35,h4,h5,h9];obtain hh2|hh2:=lt_or_ge ((r-e)/2) 86;linarith only[bad,h11,h16,h18,h21,h22,h26,h3,h35,h4,hh2];linarith only[bad,h11,h17,h22,h25,h26,h34,h35,h4,h5,hh2];linarith only[bad,h10,h18,h2,h20,h21,h22,h25,h34,h35,h5,h9]
theorem uCG2 (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=5) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=7*k+32*r-29*e+7*w-32*g+52*i-52*v+32*((2:ℤ)^l*D)+52*(if 0<g then e else 0)+5*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-32<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCVA st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCVB st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt pos floor
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCVC st an dv16 te par dp ge ve kn vr lg db gp pd pt pos floor
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCVD st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongLow69
section ProofsTLongArc69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCT8 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=26*k+26*r-52*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCT9 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-128 := by omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUA (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 <= -1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d) := by clear * - bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h22,h24,h34,h36,h5,h8,h9]
 ·linarith only[bad,h0,h2,h23,h34,h36,h4,h5,h9]
private theorem uCUB (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+16 := by omega
 have h18 : 0 <= g-128 := by omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 <= -1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h25,h4,h5,h9]
 ·obtain h31|h31:=h31
  ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 43
   ·obtain h26|h26|h26|h26|h26:=h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[h10,h11,h18,h2,h20,h26,h3,h4,h6,h9,hh3]
    ·linarith only[bad,h11,h16,h18,h20,h21,h26,h3,h31,h6,hh3]
   ·obtain h26|h26|h26|h26|h26:=h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,h0,h10,h16,h18,h2,h20,h26,h4,h5,h9]
    ·obtain h23|h23:=h23
     ·obtain hh6|hh6:=lt_or_ge r 87
      ·obtain hh7|hh7:=lt_or_ge i 1
       ·linarith only[bad,h16,h18,h20,h26,h3,h31,h5,hh6,hh7]
       ·linarith only[bad,h11,h17,h22,h23,h25,h26,h5,hh3,hh7]
      ·linarith only[bad,h0,h17,h22,h23,h25,h26,h5,hh6]
     ·linarith only[bad,h11,h17,h20,h21,h23,h25,h26,h31,h5,hh3]
  ·linarith only[h25,h31]
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h25,h4,h5,h9]
theorem uCGr (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=4) :
  0<=26*k+26*r-52*e-5*w-26*g+47*i-79*v+26*((2:ℤ)^l*D)+57*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-16<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCT8 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCT9 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCUA st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUB st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUW (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=57*k+57*r-114*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUX (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-128 := by omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem uCUY (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 <= k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 <= d-g+r \/ 0 <= -i \/ 0 <= r-3 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 <= -1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d) := by clear * - bad65;omega
 obtain h33|h33|h33:=h33
 ·linarith only[bad,h2,h22,h23,h25,h33,h8,h9]
 ·linarith only[bad,h2,h22,h23,h25,h33,h8,h9]
 ·linarith only[bad,h2,h22,h23,h25,h33,h36,h4,h9]
private theorem uCUZ (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+16 := by omega
 have h18 : 0 <= g-128 := by omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 <= -1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
 ·obtain h31|h31:=h31
  ·obtain h26|h26|h26|h26|h26:=h26
   ·linarith only[h18,h25,h26]
   ·linarith only[h25,h26]
   ·linarith only[h16,h26]
   ·linarith only[bad,h0,h10,h16,h18,h2,h20,h26,h3,h6,h9]
   ·obtain hh3|hh3:=lt_or_ge k 92
    ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 43
     ·linarith only[bad,h11,h16,h18,h20,h21,h26,h3,h31,h6,hh5]
     ·obtain hh6|hh6:=lt_or_ge a 2
      ·linarith only[bad,h11,h16,h17,h20,h26,h3,h31,hh3,hh5,hh6]
      ·obtain hh7|hh7:=lt_or_ge w 172
       ·linarith only[h18,h20,h26,hh3,hh6,hh7]
       ·obtain h23|h23:=h23
        ·obtain hh9|hh9:=lt_or_ge i 1
         ·obtain hh10|hh10:=lt_or_ge k 91
          ·linarith only[h18,h22,h26,h5,hh10,hh7,hh9]
          ·linarith only[bad,h0,h17,h20,h22,h23,h25,h31,hh10,hh7]
         ·linarith only[bad,h11,h17,h21,h22,h25,h26,h5,hh5,hh9]
        ·linarith only[h23,hh6]
    ·linarith only[bad,h0,h17,h20,h25,h26,h31,h6,hh3]
  ·linarith only[h25,h31]
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
theorem uCGs (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=4) :
  0<=57*k+57*r-114*e-11*w-57*g+129*i-138*v+57*((2:ℤ)^l*D)+99*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-16<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUW st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUX st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCUY st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUZ st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUy (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=19*k+21*r-40*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 /\ v≠1 \/ e=0:=by by_cases h:i=1 \/ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 <= k-r+w-16*((k-r+w)/16) /\ 0 <= -(k-r+w-16*((k-r+w)/16)) := by clear * - pt;omega
 have h16 : 0 <= d+16 := by clear * - db;omega
 have h17 : 0 <= -i \/ 0 <= -e := by clear * - ne ii vn iv;omega
 have h19 : 0 <= -v \/ 0 <= -e := by clear * - ne ii vn iv;omega
 have h20 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h21 : 0 <= r+i-w := by clear * - wi;omega
 have h23 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - vn ii iv z3;omega
 have h25 : 0 <= d+k-r+w \/ 0 <= d-k+r-w := by clear * - zl;omega
 have h26 : 0 <= w+2*k+3*i-e := by clear * - ii te er eu zero k0;omega
 have h27 : 0 <= w+2*k+3*i-3*v := by clear * - ii vn iv z3 zero k0 so bn;omega
 have h28 : 0 <= r-e := by clear * - er eu en rn;omega
 have h29 : 0 <= r-2*v := by clear * - iv ii vn z3 rn;omega
 have h30 : 0 <= d+r+2*i-e \/ 0 <= d+k+i := by clear * - zl wi zero ii te er eu k0;omega
 have h31 : 0 <= k+w+i := by clear * - ii k0 zero;omega
 have h32 : 0 <= k+w+i-v := by clear * - ii k0 zero z3 so bn vn iv;omega
 have h34 : 0 <= cash := by clear * - pos floor;omega
 have h35 : 0 <= cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((19)*k+(21)*r+(-40)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash) := by clear * - bad65;omega
 obtain h25|h25:=h25;obtain h17|h17:=h17;obtain h19|h19:=h19;obtain hh5|hh5:=lt_or_ge k 1;linarith only[bad,h17,h2,h20,h21,h25,h28,h3,h34,h9,hh5];obtain hh6|hh6:=lt_or_ge ((k-r+w)/16) 1;linarith only[bad,h0,h15,h19,h20,h25,h28,h34,h6,hh5,hh6];linarith only[bad,h15,h17,h19,h20,h21,h25,h28,h35,h6,hh6];obtain h23|h23:=h23;obtain hh6|hh6:=lt_or_ge ((k-r+w)/16) 1;linarith only[bad,h0,h15,h19,h20,h21,h23,h25,h29,h34,hh6];linarith only[bad,h15,h17,h19,h20,h21,h23,h25,h29,h35,hh6];linarith only[bad,h0,h19,h20,h23,h25,h29,h34,h35];obtain hh4|hh4:=lt_or_ge ((k-r+w)/16) 1;linarith only[bad,h0,h15,h17,h2,h20,h21,h25,h29,h34,h9,hh4];linarith only[bad,h15,h17,h20,h21,h25,h28,h29,h35,h4,hh4];obtain h17|h17:=h17;obtain h19|h19:=h19;obtain hh3|hh3:=lt_or_ge e 1;linarith only[bad,h17,h2,h20,h25,h26,h27,h34,h9,hh3];obtain hh6|hh6:=lt_or_ge k 1;linarith only[h17,h2,h26,h3,h9,hh3,hh6];obtain h30|h30:=h30;linarith only[bad,h0,h19,h20,h25,h30,h34,h6,hh6];obtain hh8|hh8:=lt_or_ge ((k-r+w)/16) 0;linarith only[bad,h15,h17,h19,h20,h30,h32,h34,h6,hh6,hh8];linarith only[bad,h0,h15,h19,h20,h25,h28,h34,h6,hh6,hh8];linarith only[bad,h17,h19,h2,h20,h25,h26,h27,h34,h9];obtain hh2|hh2:=lt_or_ge i 1;linarith only[bad,h17,h2,h20,h25,h26,h27,h34,h9,hh2];obtain hh4|hh4:=lt_or_ge ((k-r+w)/16) 0
 obtain hh5|hh5:=lt_or_ge ((r-e)/2) 8;linarith only[h11,h15,h17,h3,h31,h4,hh4,hh5];linarith only[bad,h11,h16,h17,h2,h20,h34,h4,h8,h9,hh2,hh5];linarith only[bad,h15,h17,h20,h25,h29,h34,h4,h8,hh2,hh4]
private theorem uCUz (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-128 := by omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 have h25 : 0 <= cash := by clear * - pos floor;omega
 have h26 : 0 <= cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((19)*k+(21)*r+(6)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h4,h5,h9]
 ·linarith only[bad,h16,h18,h2,h21,h25,h26,h4,h5,h8,h9]
private theorem uCU0 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 <= k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 <= d-g+r \/ 0 <= -i \/ 0 <= r-3 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h37 : 0 <= cash := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((19)*k+(21)*r+(6)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash) := by clear * - bad65;omega
 obtain h33|h33|h33:=h33
 ·linarith only[bad,h2,h22,h25,h33,h37,h5,h8,h9]
 ·linarith only[bad,h2,h22,h25,h33,h37,h5,h8,h9]
 ·linarith only[bad,h2,h22,h25,h33,h36,h37,h4,h5,h9]
private theorem uCU1 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h12 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by clear * - an;omega
 have h15 : 0 <= k-r+w-16*((k-r+w)/16) /\ 0 <= -(k-r+w-16*((k-r+w)/16)) := by clear * - pt;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+16 := by omega
 have h18 : 0 <= g-128 := by omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 have h34 : 0 <= cash := by clear * - pos floor;omega
 have h35 : 0 <= cash-8*k+4*w+34+31*i := by clear * - pos floor;omega
 by_contra! bad65
 have bad : 0 <= -1-((19)*k+(21)*r+(6)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,h10,h18,h2,h20,h21,h22,h25,h34,h35,h5,h9]
 ·obtain h31|h31:=h31
  ·obtain hh2|hh2:=lt_or_ge ((k-r+w)/16) 12
   ·obtain hh3|hh3:=lt_or_ge r 86
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 43
     ·obtain h26|h26|h26|h26|h26:=h26
      ·linarith only[h18,h25,h26]
      ·linarith only[h25,h26]
      ·linarith only[h16,h26]
      ·linarith only[h10,h18,h2,h20,h26,h3,h4,h9,hh3]
      ·linarith only[bad,h10,h11,h16,h18,h20,h21,h26,h3,h31,h34,hh4]
     ·linarith only[h11,h5,hh3,hh4]
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·obtain h26|h26|h26|h26|h26:=h26
      ·linarith only[h18,h25,h26]
      ·linarith only[h25,h26]
      ·linarith only[h16,h26]
      ·linarith only[bad,h0,h10,h16,h18,h2,h20,h26,h3,h34,h5,h9]
      ·linarith only[bad,h12,h17,h20,h25,h26,h31,h34,h35,h5,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge k 91
      ·obtain h26|h26|h26|h26|h26:=h26
       ·linarith only[h18,h25,h26]
       ·linarith only[h25,h26]
       ·linarith only[h16,h26]
       ·linarith only[bad,h0,h12,h16,h18,h2,h20,h26,h3,h34,h5,h9,hh4]
       ·obtain hh7|hh7:=lt_or_ge i 1
        ·linarith only[h12,h18,h22,h26,h3,h31,h5,hh4,hh5,hh7]
        ·linarith only[bad,h17,h22,h25,h26,h34,h4,h5,hh3,hh7]
      ·obtain h23|h23:=h23
       ·linarith only[bad,h12,h15,h17,h23,h25,h31,h34,h35,h5,hh2,hh4,hh5]
       ·linarith only[h12,h23,hh4]
   ·linarith only[bad,h10,h15,h17,h20,h21,h22,h25,h31,h34,h5,hh2]
  ·linarith only[h25,h31]
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h34,h5,h9]
theorem uCGt (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=4) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash) :
  0<=19*k+21*r-40*e-3*w-21*g+38*i-49*v+21*((2:ℤ)^l*D)+46*(if 0<g then e else 0)+1*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-16<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUy st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUz st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt pos floor
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCU0 st an dv16 te par dp ge ve kn vr lg db gp pd pt pos floor
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCU1 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongArc69
