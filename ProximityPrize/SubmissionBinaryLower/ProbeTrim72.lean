import ProximityPrize.SubmissionBinaryLower.ProbeAxes72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open Polynomial B6444Field
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem trim72 {s:ℕ} (en:S.e≠0) (pd:p.natDegree=S.e.natDegree+s) (sp:0<s):
 ∃ a:F,(p+C a*(Polynomial.X^s*S.e)).natDegree<p.natDegree:=by
 let q:=Polynomial.X^s*S.e
 have qn:q≠0:=mul_ne_zero (pow_ne_zero _ X_ne_zero) en
 have qd:q.natDegree=p.natDegree:=by
  unfold q
  rw[natDegree_mul (pow_ne_zero _ X_ne_zero) en,natDegree_X_pow,pd,add_comm]
 have nt:q.coeff p.natDegree≠0:=by rw[←qd];exact leadingCoeff_ne_zero.mpr qn
 let a:=-p.coeff p.natDegree/q.coeff p.natDegree
 refine ⟨a,?_⟩
 change (p+C a*q).natDegree<_
 have z:(p+C a*q).coeff p.natDegree=0:=by
  rw[coeff_add,coeff_C_mul]
  unfold a
  rw[div_mul_cancel₀ _ nt,add_neg_cancel]
 have le:=(natDegree_add_le p (C a*q)).trans
  (max_le le_rfl ((natDegree_C_mul_le _ _).trans qd.le))
 apply lt_of_le_of_ne le
 intro eq
 rw[←eq] at z
 have nz:p+C a*q≠0:=by intro hz;rw[hz,natDegree_zero] at eq;omega
 exact (leadingCoeff_ne_zero.mpr nz) z
theorem trimH72 (hd:h.natDegree=8192) (sp:Sparse h) (b:F):
 ∃ z:F,(C z*h+C b*Polynomial.X^8192).natDegree≤4096:=by
 have hn:h≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
 have nt:h.coeff 8192≠0:=by rw[←hd];exact leadingCoeff_ne_zero.mpr hn
 let z:=-b/h.coeff 8192
 refine ⟨z,?_⟩
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow]
 split
 ·next eq=>rw[eq,mul_one,show z= -b/h.coeff 8192 from rfl,div_mul_cancel₀ _ nt,neg_add_cancel]
 next ne=>
  have hh:h.coeff i=0:=by
   by_contra bad
   obtain ⟨j,rfl⟩:=sp i (by omega) bad
   by_cases sm:j≤12
   ·have:=Nat.pow_le_pow_right (by decide:0<2) sm;norm_num at this;omega
   have m:2^13≤(2:ℕ)^j:=Nat.pow_le_pow_right (by decide) (by omega)
   norm_num at m
   exact bad (coeff_eq_zero_of_natDegree_lt (by omega))
  rw[hh,mul_zero,mul_zero,add_zero]
theorem changed72 {a:F} {s b:ℕ} (f:Frame S 256 8192 h l p)
 (hd:h.natDegree=8192) (sp:Sparse h) (ld:l.natDegree=128)
 (eq:s*(256*2^b)=8192) (low:b=0∨b=1) (c r:ℕ)
 (cc:max S.e.natDegree p.natDegree≤c)
 (tail:(p+C a*(Polynomial.X^s*S.e)).natDegree=S.e.natDegree+r)
 (large:4096<256*2^b*r):
 Axis S 1 (2^b*256) c (256*2^b*S.e.natDegree) (256*2^b*r):=by
 let v:=S.e^256
 let t:=256*2^b
 let q:=p+C a*(Polynomial.X^s*S.e)
 obtain ⟨z,dz⟩:=trimH72 hd sp (a^t)
 let g:=C z*(h*v^(2^b))+S.U^(2^b)
 have xp:(C a*(Polynomial.X^s*S.e))^t=C (a^t)*Polynomial.X^8192*v^(2^b):=by
  unfold v
  rw[mul_pow,mul_pow,map_pow,←pow_mul,←pow_mul,show s*t=8192 from eq,mul_assoc]
 have qp:q^t=p^t+C (a^t)*Polynomial.X^8192*v^(2^b):=by
  have tt:t=2^(8+b):=by rw[pow_add];rfl
  rw[←xp,tt]
  exact add_pow_char_pow _ _ 2 _
 have up:S.U^(2^b)=l^(2^b)*v^(2^b)+p^t:=by
  rw[f.eu,f.len,add_pow_char_pow _ _ 2,mul_pow,←pow_mul p]
 have gg:g=(C z*h+C (a^t)*Polynomial.X^8192+l^(2^b))*v^(2^b)+q^t:=by
  unfold g
  rw[up,qp,add_mul,add_mul]
  have zz:=CharTwo.add_self_eq_zero (C (a^t)*Polynomial.X^8192*v^(2^b))
  linear_combination -zz
 have gd:g.natDegree=t*S.e.natDegree+t*r:=by
  rw[gg,natDegree_add_eq_right_of_natDegree_lt]
  ·rw[natDegree_pow,show q.natDegree=S.e.natDegree+r from tail,mul_add]
  have ld':(l^(2^b)).natDegree≤4096:=by rw[natDegree_pow,ld];rcases low with rfl|rfl <;>decide
  apply lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_add_le _ _).trans (max_le dz ld')) le_rfl))
  unfold v
  rw[natDegree_pow,natDegree_pow,natDegree_pow,show q.natDegree=S.e.natDegree+r from tail,mul_add]
  unfold t
  rw[←mul_assoc,mul_comm (2^b) 256]
  omega
 obtain ⟨p1,ph⟩:=f.hiAxis61 hd (by decide) c cc
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 rw[f.len] at pu pv
 have w0:Packed S 1 (2^b*256) c (v^(2^b)):=by simpa only [one_mul,mul_zero,add_zero,zero_add] using p1.mul (pv.pow (2^b))
 have w1:Packed S 1 (2^b*256) c g:=by
  apply Packed.add
  ·apply Packed.scale
   simpa only [mul_zero,add_zero,zero_add] using ph.mul (pv.pow (2^b))
  simpa only [one_mul,mul_zero,add_zero,zero_add] using p1.mul (pu.pow (2^b))
 exact ⟨⟨_,pow_ne_zero _ (pow_ne_zero _ f.en),by
    rw[natDegree_pow,natDegree_pow,←mul_assoc,mul_comm (2^b) 256],w0⟩,
   ⟨g,by intro n;rw[n,natDegree_zero] at gd;unfold t at gd;omega,gd,w1⟩⟩
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
