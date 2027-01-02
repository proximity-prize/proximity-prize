import ProximityPrize.SubmissionBinaryLower.ProbeAxes72
import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section _Merged_ProbeTrim72
set_option maxHeartbeats 2000000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Polynomial Fq
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{h l p:F[X]}
lemma btP{s:ℕ}(b:S.e≠0)(j:p.natDegree=S.e.natDegree+s)(sp:0<s):
 ∃ a:F,(p+C a*(Polynomial.X^s*S.e)).natDegree<p.natDegree:=by
 let q:=Polynomial.X^s*S.e
 have k:q≠0:=mul_ne_zero (pow_ne_zero _ X_ne_zero) b
 have d:q.natDegree=p.natDegree:=by
  unfold q
  rw[natDegree_mul (pow_ne_zero _ X_ne_zero) b,natDegree_X_pow,j,add_comm]
 have g:q.coeff p.natDegree≠0:=by rw[<-d];exact leadingCoeff_ne_zero.mpr k
 let a:=-p.coeff p.natDegree/q.coeff p.natDegree
 refine⟨a,?_⟩
 change (p+C a*q).natDegree<_
 have z:(p+C a*q).coeff p.natDegree=0:=by
  rw[coeff_add,coeff_C_mul]
  unfold a
  rw[div_mul_cancel₀ _ g,add_neg_cancel]
 have le:=(natDegree_add_le p (C a*q)).trans
  (max_le le_rfl ((natDegree_C_mul_le _ _).trans d.le))
 apply lt_of_le_of_ne le
 intro c
 rw[<-c] at z
 have h:p+C a*q≠0:=by intro f;rw[f,natDegree_zero] at c;omega
 exact(leadingCoeff_ne_zero.mpr h) z
lemma hWI(c:h.natDegree=8192)(sp:aa5 h)(b:F):
 ∃ z:F,(C z*h+C b*Polynomial.X^8192).natDegree<=4096:=by
 have e:h≠0:=by intro n;rw[n,natDegree_zero] at c;omega
 have f:h.coeff 8192≠0:=by rw[<-c];exact leadingCoeff_ne_zero.mpr e
 let z:=-b/h.coeff 8192
 refine⟨z,?_⟩
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i k
 rw[coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow]
 split
 ·next eq=>rw[eq,mul_one,show z= -b/h.coeff 8192 from rfl,div_mul_cancel₀ _ f,neg_add_cancel]
 next ne=>
  have d:h.coeff i=0:=by
   by_contra a
   obtain⟨j,rfl⟩:=sp i oT a
   by_cases g:j<=12
   ·have:=Nat.pow_le_pow_right (by decide:0<2) g;norm_num at this;omega
   have m:2^13<=(2:ℕ)^j:=Nat.pow_le_pow_right oQ oT
   norm_num at m
   exact a (coeff_eq_zero_of_natDegree_lt oT)
  rw[d,mul_zero,mul_zero,add_zero]
lemma bxN{a:F}{s b:ℕ}(f:Frame S 256 8192 h l p)
 (u:h.natDegree=8192)(sp:aa5 h)(A:l.natDegree=128)
 (x:s*(256*2^b)=8192)(o:b=0\/b=1)(c r:ℕ)
 (w:max S.e.natDegree p.natDegree<=c)
 (d:(p+C a*(Polynomial.X^s*S.e)).natDegree=S.e.natDegree+r)
 (k:4096<256*2^b*r):
 abG S 1 (2^b*256) c (256*2^b*S.e.natDegree) (256*2^b*r):=by
 let v:=S.e^256
 let t:=256*2^b
 let q:=p+C a*(Polynomial.X^s*S.e)
 obtain⟨z,dz⟩:=hWI u sp (a^t)
 let g:=C z*(h*v^(2^b))+S.U^(2^b)
 have I:(C a*(Polynomial.X^s*S.e))^t=C (a^t)*Polynomial.X^8192*v^(2^b):=by
  unfold v
  rw[mul_pow,mul_pow,map_pow,<-pow_mul,<-pow_mul,show s*t=8192 from x,mul_assoc]
 have B:q^t=p^t+C (a^t)*Polynomial.X^8192*v^(2^b):=by
  have D:t=2^(8+b):=by rw[pow_add];rfl
  rw[<-I,D]
  exact add_pow_char_pow _ _ 2 _
 have E:S.U^(2^b)=l^(2^b)*v^(2^b)+p^t:=by
  rw[f.eu,f.len,add_pow_char_pow _ _ 2,mul_pow,<-pow_mul p]
 have y:g=(C z*h+C (a^t)*Polynomial.X^8192+l^(2^b))*v^(2^b)+q^t:=by
  unfold g
  rw[E,B,add_mul,add_mul]
  have J:=CharTwo.add_self_eq_zero (C (a^t)*Polynomial.X^8192*v^(2^b))
  linear_combination -J
 have j:g.natDegree=t*S.e.natDegree+t*r:=by
  rw[y,natDegree_add_eq_right_of_natDegree_lt]
  ·rw[natDegree_pow,show q.natDegree=S.e.natDegree+r from d,mul_add]
  have m:(l^(2^b)).natDegree<=4096:=by rw[natDegree_pow,A];rcases o with rfl|rfl<;>decide
  apply lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_add_le _ _).trans (max_le dz m)) le_rfl))
  unfold v
  rw[natDegree_pow,natDegree_pow,natDegree_pow,show q.natDegree=S.e.natDegree+r from d,mul_add]
  unfold t
  rw[<-mul_assoc,mul_comm (2^b) 256]
  omega
 obtain⟨p1,ph⟩:=f.u4e u oQ c w
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 rw[f.len] at pu pv
 have G:GQ S 1 (2^b*256) c (v^(2^b)):=by simpa only[one_mul,mul_zero,add_zero,zero_add] using p1.mul (pv.pow (2^b))
 have H:GQ S 1 (2^b*256) c g:=by
  apply GQ.add
  ·apply GQ.scale
   simpa only[mul_zero,add_zero,zero_add] using ph.mul (pv.pow (2^b))
  simpa only[one_mul,mul_zero,add_zero,zero_add] using p1.mul (pu.pow (2^b))
 exact⟨⟨_,pow_ne_zero _ (pow_ne_zero _ f.en),by
    rw[natDegree_pow,natDegree_pow,<-mul_assoc,mul_comm (2^b) 256],G⟩,
   ⟨g,by intro n;rw[n,natDegree_zero] at j;unfold t at j;omega,j,H⟩⟩
end ProximityPrize.SubmissionBinaryLower.DE.umB
end _Merged_ProbeTrim72
section _Merged_ProbeSpecial72
set_option maxHeartbeats 2000000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Polynomial Fq
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{h l p:F[X]}
lemma lY6{a:F}(f:Frame S 256 8192 h l p)(c:h.natDegree=8192)(sp:aa5 h)
 (m:l.natDegree=128)(n:p.natDegree=S.e.natDegree+32)(j:p.natDegree<=52)
 (d:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (q:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Pb S ((20480+3*S.U.natDegree)/11):=by
 obtain⟨_,u⟩:=aDU f c 32 52 n oQ j
 have s:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:abG S 1 256 52 (256*S.e.natDegree) (256*r):=
   bxN (b:=0) f c sp m oQ (Or.inl rfl) _ _ oT hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact ad1 u v 64 15 255 256 _ 5 r rfl oT (by use r/2;omega) oQ
    oQ (by rw[f.len]) oT oQ
 by_cases o:¬4∣r
 ·exact ad1 u v 40 15 511 256 _ 4 (r/2) rfl oT (by use r/4;omega) oQ
    oQ (by rw[f.len]) oT oQ
 by_cases k:¬8∣r
 ·exact ad1 u v 43 7 1023 256 _ 3 (r/4) rfl oT (by use r/8;omega) oQ
    oQ (by rw[f.len]) oT oQ
 exact ad1 u v 64 3 2047 241 _ 2 3 rfl oT oQ oQ
    oQ (by rw[f.len];decide) oT oQ
lemma lY5{a:F}(f:Frame S 256 8192 h l p)(c:h.natDegree=8192)(sp:aa5 h)
 (k:l.natDegree=128)(m:p.natDegree=S.e.natDegree+16)(j:p.natDegree<=36)
 (d:(p+C a*(Polynomial.X^16*S.e)).natDegree<p.natDegree)
 (n:S.e.natDegree+12<(p+C a*(Polynomial.X^16*S.e)).natDegree):
 Pb S ((20480+3*S.U.natDegree)/11):=by
 obtain⟨_,u⟩:=aDU f c 16 36 m oQ j
 have o:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:abG S 1 512 36 (512*S.e.natDegree) (512*r):=
   bxN (b:=1) f c sp k oQ (Or.inr rfl) _ _ oT hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact ad1 u v 47 7 511 256 _ 3 r rfl oT (by use r/2;omega) oQ
    oQ (by rw[f.len]) oT oQ
 exact ad1 u v 64 3 1023 235 _ 2 7 rfl oT oQ oQ
    oQ (by rw[f.len];decide) oT oQ
lemma i4p(f:Frame S 256 8192 h l p)(c:h.natDegree=8192)(s:ℕ)
 (d:p.natDegree=S.e.natDegree+s)(a:s=16\/s=48)(b:p.natDegree<=39):
 Pb S ((61439+S.U.natDegree)/15):=by
 obtain⟨u,v⟩:=aDU f c s 39 d oT b
 have g:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact ad1 u v 7 1 4095 15 _ 1 (s/16) rfl oT (by use s/32;omega) oQ
    oQ (by rw[f.len];decide) oT oQ
lemma i4q(f:Frame S 256 8192 h l p)(c:h.natDegree=8192)(s:ℕ)
 (d:p.natDegree=S.e.natDegree+s)(a:s=16\/s=48)(b:p.natDegree<=52):
 Pb S ((53247+S.U.natDegree)/13):=by
 obtain⟨u,v⟩:=aDU f c s 52 d oT b
 have g:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact ad1 u v 6 1 4095 13 _ 1 (s/16) rfl oT (by use s/32;omega) oQ
    oQ (by rw[f.len];decide) oT oQ
end ProximityPrize.SubmissionBinaryLower.DE.umB
end _Merged_ProbeSpecial72
set_option maxHeartbeats 2100000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Polynomial Fq ufC
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{h l p:F[X]}
lemma bWE{J e m q:F[X]}(d:aa5 m)(f:m.coeff 0=0)
 (c:J=m*e+q)(bound:e.natDegree<=q.natDegree)(i:ℕ):
 (Ny i J e).natDegree<=e.natDegree+q.natDegree:=by
 have k:∀n:ℕ,(m^4).coeff n≠0->∃j,n=2^j:=by
  intro n b
  by_cases l:n=0
  ·subst n
   obtain⟨u,hu,h⟩:=uiL m 2 0 b
   rw[show u=0 by norm_num at hu;omega,f] at h
   contradiction
  exact(d.ad4 2) n oT b
 have g:4*(2^0*e.natDegree)<=(q^4).natDegree:=by rw[natDegree_pow];omega
 have a:J^4=m^4*e^4+q^4:=by
  rw[c,show 4=2^2 by decide,add_pow_char_pow _ _ 2,mul_pow]
 have v:=fsl _ J e _ 0 i k a g
 rw[natDegree_pow] at v
 omega
lemma bWB{s b:ℕ}{a:F}(f:Frame S 256 8192 h l p)
 (sp:aa5 h)(w:h.coeff 0=0)(d:s=16\/s=32)
 (z:1<=b)(x:(p+C a*(Polynomial.X^s*S.e)).natDegree<=S.e.natDegree+b)
 (i:ℕ):(Ny i S.J S.e).natDegree<=2*S.e.natDegree+b:=by
 let m:=h+C a*Polynomial.X^s
 let q:=p+C a*(Polynomial.X^s*S.e)
 have o:aa5 m:=by
  apply sp.add
  intro n _ y
  by_cases g:n=s
  ·rw[g];rcases d with rfl|rfl;exact⟨4,rfl⟩;exact⟨5,rfl⟩
  simp[coeff_C_mul,coeff_X_pow,g] at y
 have k:m.coeff 0=0:=by
  rw[show m=h+_ from rfl,coeff_add,coeff_C_mul,coeff_X_pow,if_neg oT,w,mul_zero,add_zero]
 have j:S.J=m*S.e+q:=by
  unfold m q
  rw[f.ej]
  linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^s*S.e))
 by_cases v:S.e.natDegree<=q.natDegree
 ·have u:=bWE o k j v i
  change q.natDegree<=S.e.natDegree+b at x
  omega
 let M:=m+Polynomial.X
 let Q:=q+Polynomial.X*S.e
 have B:Q.natDegree=1+S.e.natDegree:=by
  have A:(Polynomial.X*S.e).natDegree=1+S.e.natDegree:=by rw[natDegree_mul X_ne_zero f.en,natDegree_X]
  unfold Q
  rw[natDegree_add_eq_right_of_natDegree_lt oT,A]
 have r:aa5 M:=o.add (u1C (by rw[natDegree_X];decide))
 have t:M.coeff 0=0:=by simp[M,coeff_add,k]
 have c:S.J=M*S.e+Q:=by
  unfold M Q
  rw[j]
  linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*S.e)
 have u:=bWE r t c oT i
 omega
