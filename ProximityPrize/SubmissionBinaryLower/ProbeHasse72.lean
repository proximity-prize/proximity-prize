import ProximityPrize.SubmissionBinaryLower.ProbeAxes72
import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option Elab.async false
set_option linter.all false
section _Merged_ProbeTrim72
set_option maxHeartbeats 2000000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
lemma trim72 {s:ℕ}(b:S.e≠0)(i:p.natDegree=S.e.natDegree+s)(sp:0<s):
 ∃ a:F,(p+C a*(Polynomial.X^s*S.e)).natDegree<p.natDegree:=by
 let q:=Polynomial.X^s*S.e;have j:q≠0:=mul_ne_zero (pow_ne_zero _ X_ne_zero) b
 have d:q.natDegree=p.natDegree:=by
  unfold q;rw[natDegree_mul (pow_ne_zero _ X_ne_zero) b,natDegree_X_pow,i,add_comm]
 have g:q.coeff p.natDegree≠0:=by rw[<-d];exact leadingCoeff_ne_zero.mpr j
 let a:=-p.coeff p.natDegree/q.coeff p.natDegree;refine ⟨a,?_⟩;change (p+C a*q).natDegree<_
 have z:(p+C a*q).coeff p.natDegree=0:=by
  rw[coeff_add,coeff_C_mul];unfold a;rw[div_mul_cancel₀ _ g,add_neg_cancel]
 have le:=(natDegree_add_le p (C a*q)).trans
  (max_le le_rfl ((natDegree_C_mul_le _ _).trans d.le))
 apply lt_of_le_of_ne le;intro c;rw[<-c] at z;have h:p+C a*q≠0:=by intro f;rw[f,natDegree_zero] at c;omega
 exact (leadingCoeff_ne_zero.mpr h) z
lemma uDyn (a:h.natDegree=8192)(sp:Sparse h)(b:F):
 ∃ z:F,(C z*h+C b*Polynomial.X^8192).natDegree<=4096:=by
 have d:h≠0:=by intro n;rw[n,natDegree_zero] at a;omega
 have nt:h.coeff 8192≠0:=by rw[<-a];exact leadingCoeff_ne_zero.mpr d
 let z:=-b/h.coeff 8192;refine ⟨z,?_⟩;apply natDegree_le_iff_coeff_eq_zero.mpr;intro i hi;rw[coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow]
 split
 .next eq=>rw[eq,mul_one,show z= -b/h.coeff 8192 from rfl,div_mul_cancel₀ _ nt,neg_add_cancel]
 next ne=>
  have c:h.coeff i=0:=by
   by_contra bad
   obtain ⟨j,rfl⟩:=sp i (by omega) bad
   by_cases e:j<=12
   .have:=Nat.pow_le_pow_right (by decide:0<2) e;norm_num at this;omega
   have m:2^13<=(2:ℕ)^j:=Nat.pow_le_pow_right (by decide) (by omega)
   norm_num at m;exact bad (coeff_eq_zero_of_natDegree_lt (by omega))
  rw[c,mul_zero,mul_zero,add_zero]
lemma uArP {a:F} {s b:ℕ}(f:Frame S 256 8192 h l p)(j:h.natDegree=8192)(sp:Sparse h)(y:l.natDegree=128)(w:s*(256*2^b)=8192)(m:b=0\/b=1)(c r:ℕ)(o:max S.e.natDegree p.natDegree<=c)(i:(p+C a*(Polynomial.X^s*S.e)).natDegree=S.e.natDegree+r)(aa:4096<256*2^b*r):
 Axis S 1 (2^b*256) c (256*2^b*S.e.natDegree) (256*2^b*r):=by
 let v:=S.e^256;let t:=256*2^b;let q:=p+C a*(Polynomial.X^s*S.e);obtain ⟨z,dz⟩:=uDyn j sp (a^t);let g:=C z*(h*v^(2^b))+S.U^(2^b)
 have xp:(C a*(Polynomial.X^s*S.e))^t=C (a^t)*Polynomial.X^8192*v^(2^b):=by
  unfold v;rw[mul_pow,mul_pow,map_pow,<-pow_mul,<-pow_mul,show s*t=8192 from w,mul_assoc]
 have qp:q^t=p^t+C (a^t)*Polynomial.X^8192*v^(2^b):=by
  have tt:t=2^(8+b):=by rw[pow_add];rfl
  rw[<-xp,tt];exact add_pow_char_pow _ _ 2 _
 have up:S.U^(2^b)=l^(2^b)*v^(2^b)+p^t:=by
  rw[f.eu,f.len,add_pow_char_pow _ _ 2,mul_pow,<-pow_mul p]
 have x:g=(C z*h+C (a^t)*Polynomial.X^8192+l^(2^b))*v^(2^b)+q^t:=by
  unfold g;rw[up,qp,add_mul,add_mul];have zz:=CharTwo.add_self_eq_zero (C (a^t)*Polynomial.X^8192*v^(2^b));linear_combination -zz
 have d:g.natDegree=t*S.e.natDegree+t*r:=by
  rw[x,natDegree_add_eq_right_of_natDegree_lt]
  .rw[natDegree_pow,show q.natDegree=S.e.natDegree+r from i,mul_add]
  have k:(l^(2^b)).natDegree<=4096:=by rw[natDegree_pow,y];rcases m with rfl|rfl <;>decide
  apply lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_add_le _ _).trans (max_le dz k)) le_rfl))
  unfold v;rw[natDegree_pow,natDegree_pow,natDegree_pow,show q.natDegree=S.e.natDegree+r from i,mul_add];unfold t;rw[<-mul_assoc,mul_comm (2^b) 256];omega
 obtain ⟨p1,ph⟩:=f.u4e j (by decide) c o
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _);rw[f.len] at pu pv;have w0:Packed S 1 (2^b*256) c (v^(2^b)):=by simpa only[one_mul,mul_zero,add_zero,zero_add] using p1.mul (pv.pow (2^b))
 have w1:Packed S 1 (2^b*256) c g:=by
  apply Packed.add
  .apply Packed.scale
   simpa only[mul_zero,add_zero,zero_add] using ph.mul (pv.pow (2^b))
  simpa only[one_mul,mul_zero,add_zero,zero_add] using p1.mul (pu.pow (2^b))
 exact ⟨⟨_,pow_ne_zero _ (pow_ne_zero _ f.en),by
    rw[natDegree_pow,natDegree_pow,<-mul_assoc,mul_comm (2^b) 256],w0⟩,
   ⟨g,by intro n;rw[n,natDegree_zero] at d;unfold t at d;omega,d,w1⟩⟩
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end _Merged_ProbeTrim72
section _Merged_ProbeSpecial72
set_option maxHeartbeats 2000000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
lemma uCR3 {a:F}(f:Frame S 256 8192 h l p)(c:h.natDegree=8192)(sp:Sparse h)(i:l.natDegree=128)(j:p.natDegree=S.e.natDegree+32)(d:p.natDegree<=52)(k:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)(o:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Cut S ((20480+3*S.U.natDegree)/11):=by
 obtain ⟨_,u⟩:=axes72 f c 32 52 j (by decide) d
 have q:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top;obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:Axis S 1 256 52 (256*S.e.natDegree) (256*r):=
   uArP (b:=0) f c sp i (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 .exact rect72 u v 64 15 255 256 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases n:¬4∣r
 .exact rect72 u v 40 15 511 256 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases m:¬8∣r
 .exact rect72 u v 43 7 1023 256 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact rect72 u v 64 3 2047 241 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
lemma uCR2 {a:F}(f:Frame S 256 8192 h l p)(c:h.natDegree=8192)(sp:Sparse h)(i:l.natDegree=128)(j:p.natDegree=S.e.natDegree+16)(d:p.natDegree<=36)(k:(p+C a*(Polynomial.X^16*S.e)).natDegree<p.natDegree)(m:S.e.natDegree+12<(p+C a*(Polynomial.X^16*S.e)).natDegree):
 Cut S ((20480+3*S.U.natDegree)/11):=by
 obtain ⟨_,u⟩:=axes72 f c 16 36 j (by decide) d
 have n:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top;obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:Axis S 1 512 36 (512*S.e.natDegree) (512*r):=
   uArP (b:=1) f c sp i (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 .exact rect72 u v 47 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact rect72 u v 64 3 1023 235 _ 2 7 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
lemma base16 (f:Frame S 256 8192 h l p)(b:h.natDegree=8192)(s:ℕ)(c:p.natDegree=S.e.natDegree+s)(case:s=16\/s=48)(a:p.natDegree<=39):
 Cut S ((61439+S.U.natDegree)/15):=by
 obtain ⟨u,v⟩:=axes72 f b s 39 c (by omega) a
 have d:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact rect72 u v 7 1 4095 15 _ 1 (s/16) rfl (by omega) (by use s/32;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
lemma base48 (f:Frame S 256 8192 h l p)(b:h.natDegree=8192)(s:ℕ)(c:p.natDegree=S.e.natDegree+s)(case:s=16\/s=48)(a:p.natDegree<=52):
 Cut S ((53247+S.U.natDegree)/13):=by
 obtain ⟨u,v⟩:=axes72 f b s 52 c (by omega) a
 have d:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact rect72 u v 6 1 4095 13 _ 1 (s/16) rfl (by omega) (by use s/32;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end _Merged_ProbeSpecial72
set_option maxHeartbeats 2100000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw ufC
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
lemma uBDe {J e m q:F[X]}(b:Sparse m)(c:m.coeff 0=0)(a:J=m*e+q)(bound:e.natDegree<=q.natDegree)(i:ℕ):
 (hasseD i J e).natDegree<=e.natDegree+q.natDegree:=by
 have d:∀n:ℕ,(m^4).coeff n≠0->∃j,n=2^j:=by
  intro n nz
  by_cases f:n=0
  .subst n
   obtain ⟨u,hu,h⟩:=uiL m 2 0 nz;rw[show u=0 by norm_num at hu;omega,c] at h
   contradiction
  exact (b.twist 2) n (by omega) nz
 have le:4*(2^0*e.natDegree)<=(q^4).natDegree:=by rw[natDegree_pow];omega
 have pow:J^4=m^4*e^4+q^4:=by
  rw[a,show 4=2^2 by decide,add_pow_char_pow _ _ 2,mul_pow]
 have v:=uAg9 _ J e _ 0 i d pow le;rw[natDegree_pow] at v;omega
lemma uAqA {s b:ℕ} {a:F}(f:Frame S 256 8192 h l p)(sp:Sparse h)(x:h.coeff 0=0)(o:s=16\/s=32)(aa:1<=b)(y:(p+C a*(Polynomial.X^s*S.e)).natDegree<=S.e.natDegree+b)(i:ℕ): (hasseD i S.J S.e).natDegree<=2*S.e.natDegree+b:=by
 let m:=h+C a*Polynomial.X^s;let q:=p+C a*(Polynomial.X^s*S.e)
 have j:Sparse m:=by
  apply sp.add;intro n _ nz
  by_cases g:n=s
  .rw[g];rcases o with rfl|rfl;exact ⟨4,rfl⟩;exact ⟨5,rfl⟩
  simp[coeff_C_mul,coeff_X_pow,g] at nz
 have d:m.coeff 0=0:=by
  rw[show m=h+_ from rfl,coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),x,mul_zero,add_zero]
 have c:S.J=m*S.e+q:=by
  unfold m q;rw[f.ej];linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^s*S.e))
 by_cases v:S.e.natDegree<=q.natDegree
 .have w:=uBDe j d c v i
  change q.natDegree<=S.e.natDegree+b at y;omega
 let M:=m+Polynomial.X;let Q:=q+Polynomial.X*S.e
 have qd:Q.natDegree=1+S.e.natDegree:=by
  have z:(Polynomial.X*S.e).natDegree=1+S.e.natDegree:=by rw[natDegree_mul X_ne_zero f.en,natDegree_X]
  unfold Q;rw[natDegree_add_eq_right_of_natDegree_lt (by omega),z]
 have r:Sparse M:=j.add (u1C (by rw[natDegree_X];decide))
 have t:M.coeff 0=0:=by simp[M,coeff_add,d]
 have k:S.J=M*S.e+Q:=by
  unfold M Q;rw[c];linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*S.e)
 have w:=uBDe r t k (by omega) i
 omega
