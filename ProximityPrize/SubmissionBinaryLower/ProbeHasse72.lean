import ProximityPrize.SubmissionBinaryLower.ProbeAxes72
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem trim72 {s:ℕ} (en:S.e≠0) (pd:p.natDegree=S.e.natDegree+s) (sp:0<s):
 ∃ a:F,(p+C a*(Polynomial.X^s*S.e)).natDegree<p.natDegree:=by
 let q:=Polynomial.X^s*S.e
 have qn:q≠0:=mul_ne_zero (pow_ne_zero _ X_ne_zero) en
 have qd:q.natDegree=p.natDegree:=by
  unfold q
  rw[natDegree_mul (pow_ne_zero _ X_ne_zero) en,natDegree_X_pow,pd,add_comm]
 have nt:q.coeff p.natDegree≠0:=by rw[<-qd];exact leadingCoeff_ne_zero.mpr qn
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
 rw[<-eq] at z
 have nz:p+C a*q≠0:=by intro hz;rw[hz,natDegree_zero] at eq;omega
 exact (leadingCoeff_ne_zero.mpr nz) z
theorem uDyn (hd:h.natDegree=8192) (sp:Sparse h) (b:F):
 ∃ z:F,(C z*h+C b*Polynomial.X^8192).natDegree<=4096:=by
 have hn:h≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
 have nt:h.coeff 8192≠0:=by rw[<-hd];exact leadingCoeff_ne_zero.mpr hn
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
   by_cases sm:j<=12
   ·have:=Nat.pow_le_pow_right (by decide:0<2) sm;norm_num at this;omega
   have m:2^13<=(2:ℕ)^j:=Nat.pow_le_pow_right (by decide) (by omega)
   norm_num at m
   exact bad (coeff_eq_zero_of_natDegree_lt (by omega))
  rw[hh,mul_zero,mul_zero,add_zero]
theorem uArP {a:F} {s b:ℕ} (f:Frame S 256 8192 h l p)
 (hd:h.natDegree=8192) (sp:Sparse h) (ld:l.natDegree=128)
 (eq:s*(256*2^b)=8192) (low:b=0\/b=1) (c r:ℕ)
 (cc:max S.e.natDegree p.natDegree<=c)
 (tail:(p+C a*(Polynomial.X^s*S.e)).natDegree=S.e.natDegree+r)
 (large:4096<256*2^b*r):
 Axis S 1 (2^b*256) c (256*2^b*S.e.natDegree) (256*2^b*r):=by
 let v:=S.e^256
 let t:=256*2^b
 let q:=p+C a*(Polynomial.X^s*S.e)
 obtain ⟨z,dz⟩:=uDyn hd sp (a^t)
 let g:=C z*(h*v^(2^b))+S.U^(2^b)
 have xp:(C a*(Polynomial.X^s*S.e))^t=C (a^t)*Polynomial.X^8192*v^(2^b):=by
  unfold v
  rw[mul_pow,mul_pow,map_pow,<-pow_mul,<-pow_mul,show s*t=8192 from eq,mul_assoc]
 have qp:q^t=p^t+C (a^t)*Polynomial.X^8192*v^(2^b):=by
  have tt:t=2^(8+b):=by rw[pow_add];rfl
  rw[<-xp,tt]
  exact add_pow_char_pow _ _ 2 _
 have up:S.U^(2^b)=l^(2^b)*v^(2^b)+p^t:=by
  rw[f.eu,f.len,add_pow_char_pow _ _ 2,mul_pow,<-pow_mul p]
 have gg:g=(C z*h+C (a^t)*Polynomial.X^8192+l^(2^b))*v^(2^b)+q^t:=by
  unfold g
  rw[up,qp,add_mul,add_mul]
  have zz:=CharTwo.add_self_eq_zero (C (a^t)*Polynomial.X^8192*v^(2^b))
  linear_combination -zz
 have gd:g.natDegree=t*S.e.natDegree+t*r:=by
  rw[gg,natDegree_add_eq_right_of_natDegree_lt]
  ·rw[natDegree_pow,show q.natDegree=S.e.natDegree+r from tail,mul_add]
  have ld':(l^(2^b)).natDegree<=4096:=by rw[natDegree_pow,ld];rcases low with rfl|rfl <;>decide
  apply lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_add_le _ _).trans (max_le dz ld')) le_rfl))
  unfold v
  rw[natDegree_pow,natDegree_pow,natDegree_pow,show q.natDegree=S.e.natDegree+r from tail,mul_add]
  unfold t
  rw[<-mul_assoc,mul_comm (2^b) 256]
  omega
 obtain ⟨p1,ph⟩:=f.u4e hd (by decide) c cc
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 rw[f.len] at pu pv
 have w0:Packed S 1 (2^b*256) c (v^(2^b)):=by simpa only [one_mul,mul_zero,add_zero,zero_add] using p1.mul (pv.pow (2^b))
 have w1:Packed S 1 (2^b*256) c g:=by
  apply Packed.add
  ·apply Packed.scale
   simpa only [mul_zero,add_zero,zero_add] using ph.mul (pv.pow (2^b))
  simpa only [one_mul,mul_zero,add_zero,zero_add] using p1.mul (pu.pow (2^b))
 exact ⟨⟨_,pow_ne_zero _ (pow_ne_zero _ f.en),by
    rw[natDegree_pow,natDegree_pow,<-mul_assoc,mul_comm (2^b) 256],w0⟩,
   ⟨g,by intro n;rw[n,natDegree_zero] at gd;unfold t at gd;omega,gd,w1⟩⟩
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem uCR3 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+32) (cc:p.natDegree<=52)
 (tail:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Cut S ((20480+3*S.U.natDegree)/11):=by
 obtain ⟨_,u⟩:=axes72 f hd 32 52 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:Axis S 1 256 52 (256*S.e.natDegree) (256*r):=
   uArP (b:=0) f hd sp ld (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 64 15 255 256 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases g':¬4∣r
 ·exact rect72 u v 40 15 511 256 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases g'':¬8∣r
 ·exact rect72 u v 43 7 1023 256 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact rect72 u v 64 3 2047 241 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
theorem uCR2 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+16) (cc:p.natDegree<=36)
 (tail:(p+C a*(Polynomial.X^16*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+12<(p+C a*(Polynomial.X^16*S.e)).natDegree):
 Cut S ((20480+3*S.U.natDegree)/11):=by
 obtain ⟨_,u⟩:=axes72 f hd 16 36 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:Axis S 1 512 36 (512*S.e.natDegree) (512*r):=
   uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 47 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact rect72 u v 64 3 1023 235 _ 2 7 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
theorem base16 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (s:ℕ)
 (pd:p.natDegree=S.e.natDegree+s) (case:s=16\/s=48) (cc:p.natDegree<=39):
 Cut S ((61439+S.U.natDegree)/15):=by
 obtain ⟨u,v⟩:=axes72 f hd s 39 pd (by omega) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact rect72 u v 7 1 4095 15 _ 1 (s/16) rfl (by omega) (by use s/32;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
theorem base48 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (s:ℕ)
 (pd:p.natDegree=S.e.natDegree+s) (case:s=16\/s=48) (cc:p.natDegree<=52):
 Cut S ((53247+S.U.natDegree)/13):=by
 obtain ⟨u,v⟩:=axes72 f hd s 52 pd (by omega) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact rect72 u v 6 1 4095 13 _ 1 (s/16) rfl (by omega) (by use s/32;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw ufC
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem uBDe {J e m q:F[X]} (hs:Sparse m) (hz:m.coeff 0=0)
 (eq:J=m*e+q) (bound:e.natDegree<=q.natDegree) (i:ℕ):
 (hasseD i J e).natDegree<=e.natDegree+q.natDegree:=by
 have sm:∀n:ℕ,(m^4).coeff n≠0->∃j,n=2^j:=by
  intro n nz
  by_cases nn:n=0
  ·subst n
   obtain ⟨u,hu,h⟩:=uiL m 2 0 nz
   rw[show u=0 by norm_num at hu;omega,hz] at h
   contradiction
  exact (hs.twist 2) n (by omega) nz
 have le:4*(2^0*e.natDegree)<=(q^4).natDegree:=by rw[natDegree_pow];omega
 have pow:J^4=m^4*e^4+q^4:=by
  rw[eq,show 4=2^2 by decide,add_pow_char_pow _ _ 2,mul_pow]
 have v:=uAg9 _ J e _ 0 i sm pow le
 rw[natDegree_pow] at v
 omega
theorem uAqA {s b:ℕ} {a:F} (f:Frame S 256 8192 h l p)
 (sp:Sparse h) (hz:h.coeff 0=0) (pow:s=16\/s=32)
 (pos:1<=b) (lo:(p+C a*(Polynomial.X^s*S.e)).natDegree<=S.e.natDegree+b)
 (i:ℕ): (hasseD i S.J S.e).natDegree<=2*S.e.natDegree+b:=by
 let m:=h+C a*Polynomial.X^s
 let q:=p+C a*(Polynomial.X^s*S.e)
 have sm:Sparse m:=by
  apply sp.add
  intro n _ nz
  by_cases g:n=s
  ·rw[g];rcases pow with rfl|rfl;exact ⟨4,rfl⟩;exact ⟨5,rfl⟩
  simp[coeff_C_mul,coeff_X_pow,g] at nz
 have mz:m.coeff 0=0:=by
  rw[show m=h+_ from rfl,coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),hz,mul_zero,add_zero]
 have eq:S.J=m*S.e+q:=by
  unfold m q
  rw[f.ej]
  linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^s*S.e))
 by_cases v:S.e.natDegree<=q.natDegree
 ·have hh:=uBDe sm mz eq v i
  change q.natDegree<=S.e.natDegree+b at lo
  omega
 let M:=m+Polynomial.X
 let Q:=q+Polynomial.X*S.e
 have qd:Q.natDegree=1+S.e.natDegree:=by
  have v1:(Polynomial.X*S.e).natDegree=1+S.e.natDegree:=by rw[natDegree_mul X_ne_zero f.en,natDegree_X]
  unfold Q
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega),v1]
 have MM:Sparse M:=sm.add (u1C (by rw[natDegree_X];decide))
 have MZ:M.coeff 0=0:=by simp[M,coeff_add,mz]
 have eq':S.J=M*S.e+Q:=by
  unfold M Q
  rw[eq]
  linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*S.e)
 have hh:=uBDe MM MZ eq' (by omega) i
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
