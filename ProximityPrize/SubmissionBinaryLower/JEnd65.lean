import ProximityPrize.SubmissionBinaryLower.JShort65
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem lower65 [PerfectRing F 2] (η:BF64 →+* F):
 ∃ (t:F[X]) (z:F),(linear η low5)^2=t+(C z*Polynomial.X)^128 ∧ t.natDegree≤64 ∧
 t.coeff 1=0 ∧ t.coeff 2≠0 ∧ (linear η low5).coeff 1≠0:=by
 let l:=linear η low5
 let a:=l.coeff 64
 let z:=((frobeniusEquiv F 2).symm^[7]) (a^2)
 have dz:z^128=a^2:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 _ 7
 let v:=l-C a*Polynomial.X^64
 have dv:v.natDegree≤32:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases eq:j=64
  ·subst j;simp[v,a]
  have w:l.coeff j=0:=by
   by_contra h
   obtain ⟨i,rfl⟩:=linear_shape η low5 j h
   have lim:2^i≤64:=(le_natDegree_of_ne_zero h).trans (linear_degree_le η low5 6 (by decide))
   have lo:5 < i:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp hj
   have hi:i≤6:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp lim
   have :i=6:=by omega
   subst i;exact eq rfl
  simp[v,w,coeff_C_mul,coeff_X_pow,eq,Ne.symm eq]
 have n:l.coeff 1≠0:=by
  have r:l.coeff 1=η (atIndex low5 0):=coeff_linear η low5 0
  rw[r]
  exact (map_ne_zero η).mpr (by decide +kernel)
 have vn:v.coeff 1≠0:=by simpa [v,coeff_C_mul,coeff_X_pow] using n
 refine ⟨v^2,z,?_,?_,?_,?_,n⟩
 ·have h:l=v+C a*Polynomial.X^64:=by unfold v;ring
  change l^2=_
  rw[h,CharTwo.add_sq,mul_pow,mul_pow,←map_pow C z 128,dz,map_pow C a 2,←pow_mul]
 ·rw[natDegree_pow];omega
 ·by_contra nz
  obtain ⟨k,hk,_⟩:=support_pow v 1 1 nz
  norm_num at hk;omega
 ·have eq:(v^2).coeff 2=(v.coeff 1)^2:=power v 1 1
  rw[eq];exact pow_ne_zero _ vn

private theorem cash65 (η:BF64 →+* F) {t:F[X]} {z:F}
 (eq:(linear η low5)^2=t+(C z*Polynomial.X)^128) (a b u:F):
 let P:=linear η base52+(t*C (a^128)+linear η low5*C (b^128)+C (u^128))
 scan η P=0 ∧ scan η (P^2)=0:=by
 intro P
 have z0:scan η ((C z*Polynomial.X)^128)=0:=by rw[mul_pow];exact scan_high _ _
 have z1:scan η (((C z*Polynomial.X)^128)^2)=0:=by
  rw[mul_pow,pow_two]
  rw[←mul_assoc]
  exact scan_high _ _
 have st:scan η t=0:=by
  have r:=scan4 η
  rwa[eq,scan_sum,z0,add_zero] at r
 have tt:scan η (t^2)=0:=by
  have r:=scan5 η
  rw[show (4:ℕ)=2*2 by decide,pow_mul,eq,CharTwo.add_sq,scan_sum,z1,add_zero] at r
  exact r
 have sc (x:F):scan η (C x)=0:=scan_small _ (by simp)
 have rwP:P=linear η base52+(C (a^128)*t+C (b^128)*linear η low5+C (u^128)):=by unfold P;ring
 rw[rwP]
 constructor
 ·simp only[scan_sum,scan_scale,scan1,scan2,st,sc,mul_zero,add_zero]
 simp only[CharTwo.add_sq,mul_pow,←map_pow,scan_sum,scan_scale,scan3,scan4,tt,sc,mul_zero,add_zero]

theorem end65 [PerfectRing F 2] (η:BF64 →+* F)
 {p e c d f g:F[X]} (cn:c≠0) (en:e≠0) (dp:p.natDegree≤65) (de:e.natDegree≤4)
 (mix:p*c^128=e*(linear η base52*c^128+(d^128*(linear η low5)^2+f^128*linear η low5+g^128)))
 (eq:c*e^2*linear η top52+(d*p^2+f*p*e+g*e^2)=0):False:=by
 obtain ⟨t,z,et,dt,ta,tb,nz⟩:=lower65 η
 let y:=linear η base52
 let l:=linear η low5
 let h:=linear η top52
 let v:=C z*Polynomial.X
 have dy:y.natDegree≤64:=linear_degree_le η base52 6 (by decide)
 have dl:l.natDegree≤64:=linear_degree_le η low5 6 (by decide)
 have dp':(p-e*y).natDegree≤70:=(natDegree_sub_le _ _).trans (max_le (by omega)
   (natDegree_mul_le.trans (by omega)))
 have link:(p-e*y)*c^128=t*e*d^128+l*e*f^128+e*(g+v*d)^128:=by
  change p*c^128=e*(y*c^128+(d^128*l^2+f^128*l+g^128)) at mix
  change l^2=t+v^128 at et
  rw[et] at mix
  rw[show (g+v*d)^128=g^128+(v*d)^128 from add_pow_char_pow _ _ 2 7,mul_pow]
  linear_combination mix
 obtain ⟨a,b,u,da,fb,gg,pp⟩:=short65 en cn dp' de dl dt nz ta tb link
 let P:=y+(t*C (a^128)+l*C (b^128)+C (u^128))
 have pet:p=e*P:=by unfold P;linear_combination pp
 have gt:g=(C u-v*C a)*c:=by rw[da] at gg;linear_combination gg
 have res:h+C a*P^2+C b*P+(C u-v*C a)=0:=by
  change c*e^2*h+(d*p^2+f*p*e+g*e^2)=0 at eq
  rw[gt,pet,da,fb] at eq
  apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 en))
  linear_combination eq
 have deg:(C u-v*C a).natDegree≤1:=by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·simp
  apply natDegree_mul_le.trans
  simpa using (show v.natDegree≤1 from natDegree_mul_le.trans (by simp))
 obtain ⟨cp,cq⟩:=cash65 η et a b u
 change scan η P=0 at cp
 change scan η (P^2)=0 at cq
 have hh:scan η h=1:=scan0 η
 have r:=congrArg (scan η) res
 rw[scan_sum,scan_sum,scan_sum,scan_scale,scan_scale,cp,cq,scan_small η deg,hh,
   scan_small η (p:=0) (by simp)] at r
 simpa using r
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
