-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart171
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace geU
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial Pointwise
open dRo.dTh
open a6C (L)
open gfm gfn gfo ge0 gfs
open ge2 ge3 lxo
section FieldSetup
lemma myP:CharP L bb9:=
 charP_of_injective_algebraMap (algebraMap K1.K L).injective bb9
lemma my2:Nat.Prime bb9:=by
 have:CharP L bb9:=myP
 have h0:bb9≠0:=by decide
 exact(CharP.char_is_prime_or_zero L bb9).resolve_right h0
lemma gf7:ringChar L=bb9:=by
 have:CharP L bb9:=myP
 exact ringChar.eq L bb9
lemma myQ:CharP dVZ bb9:=by
 have:CharP L bb9:=myP
 have hinj:Function.Injective ((algebraMap (Polynomial L) dVZ).comp Polynomial.C):=
  (IsFractionRing.injective (Polynomial L) dVZ).comp Polynomial.C_injective
 exact charP_of_injective_ringHom hinj bb9
lemma myR:CharP gdz bb9:=by
 have:CharP dVZ bb9:=myQ
 have hinj:Function.Injective ((algebraMap (Polynomial dVZ) gdz).comp Polynomial.C):=
  (IsFractionRing.injective (Polynomial dVZ) gdz).comp Polynomial.C_injective
 exact charP_of_injective_ringHom hinj bb9
def gft:dVZ ≃ₐ[L] RatFunc L:=
 (IsLocalization.algEquiv (nonZeroDivisors (Polynomial L)) dVZ (RatFunc L)).restrictScalars L
lemma gfu(f:Polynomial L):
  gft (algebraMap (Polynomial L) dVZ f) =
   algebraMap (Polynomial L) (RatFunc L) f:=
 (IsLocalization.algEquiv (nonZeroDivisors (Polynomial L)) dVZ (RatFunc L)).commutes f
private def myX:Polynomial dVZ →+* RatFunc (RatFunc L):=
 (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))).comp
  (Polynomial.mapRingHom gft.toRingHom)
private def myZ:Polynomial (RatFunc L) →+* gdz:=
 (algebraMap (Polynomial dVZ) gdz).comp
  (Polynomial.mapRingHom gft.symm.toRingHom)
private lemma myY(s:nonZeroDivisors (Polynomial dVZ)):
  IsUnit (myX s.1):=by
 refine @Ne.isUnit (RatFunc (RatFunc L)) _ _ fun h0=> ?_
 have h1:s.1.map gft.toRingHom=0:=
  (map_eq_zero_iff (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
   (IsFractionRing.injective (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).mp h0
 exact nonZeroDivisors.ne_zero s.2
  (Polynomial.map_injective gft.toRingHom gft.injective
   (by rw[h1,Polynomial.map_zero]))
private lemma my0(s:nonZeroDivisors (Polynomial (RatFunc L))):
  IsUnit (myZ s.1):=by
 refine @Ne.isUnit gdz _ _ fun h0=> ?_
 have h1:s.1.map gft.symm.toRingHom=0:=
  (map_eq_zero_iff (algebraMap (Polynomial dVZ) gdz)
   (IsFractionRing.injective (Polynomial dVZ) gdz)).mp h0
 exact nonZeroDivisors.ne_zero s.2
  (Polynomial.map_injective gft.symm.toRingHom gft.symm.injective
   (by rw[h1,Polynomial.map_zero]))
private def mzc:gdz →+* RatFunc (RatFunc L):=
 IsLocalization.lift (M:=nonZeroDivisors (Polynomial dVZ)) myY
private def my4:RatFunc (RatFunc L) →+* gdz:=
 IsLocalization.lift (M:=nonZeroDivisors (Polynomial (RatFunc L))) my0
private lemma mzd(q:Polynomial dVZ):
  mzc (algebraMap (Polynomial dVZ) gdz q) =
   algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
    (q.map gft.toRingHom):=
 IsLocalization.lift_eq (M:=nonZeroDivisors (Polynomial dVZ)) myY q
private lemma my5(q:Polynomial (RatFunc L)):
  my4 (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q) =
   algebraMap (Polynomial dVZ) gdz (q.map gft.symm.toRingHom):=
 IsLocalization.lift_eq (M:=nonZeroDivisors (Polynomial (RatFunc L))) my0 q
def my8:gdz ≃ₐ[L] RatFunc (RatFunc L):=by
 have hleft:Function.LeftInverse my4 mzc:=fun x=>by
  obtain⟨⟨a,s⟩,hxs⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial dVZ)) x
  have hs0:algebraMap (Polynomial dVZ) gdz s.1≠0:=
   fun h0=>nonZeroDivisors.ne_zero s.2
    ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
  have hx:x=algebraMap (Polynomial dVZ) gdz a /
    algebraMap (Polynomial dVZ) gdz s.1:=eq_div_of_mul_eq hs0 hxs
  have h1:∀q:Polynomial dVZ,
    my4 (mzc (algebraMap (Polynomial dVZ) gdz q)) =
     algebraMap (Polynomial dVZ) gdz q:=fun q=>by
   rw[mzd,my5,Polynomial.map_map]
   have hcomp:gft.symm.toRingHom.comp gft.toRingHom =
     RingHom.id dVZ:=RingHom.ext fun r=>gft.symm_apply_apply r
   rw[hcomp,Polynomial.map_id]
  rw[hx,map_div₀,map_div₀,h1 a,h1 s.1]
 have hright:Function.RightInverse my4 mzc:=fun y=>by
  obtain⟨⟨a,s⟩,hys⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) y
  have hs0:algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1≠0:=
   fun h0=>nonZeroDivisors.ne_zero s.2
    ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
  have h1:∀q:Polynomial (RatFunc L),
    mzc (my4 (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q)) =
     algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q:=fun q=>by
   rw[my5,mzd,Polynomial.map_map]
   have hcomp:gft.toRingHom.comp gft.symm.toRingHom =
     RingHom.id (RatFunc L):=RingHom.ext fun r=>gft.apply_symm_apply r
   rw[hcomp,Polynomial.map_id]
  have hmul:mzc (my4 y) *
     algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 =
    y*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1:=
   calc mzc (my4 y) *
       algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1
     = mzc (my4 y) *
       mzc (my4
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)):=by rw[h1 s.1]
    _=mzc (my4
       (y*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)):=by
      rw[←map_mul, ←map_mul]
    _=mzc (my4
       (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) a)):=by rw[hys]
    _=algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) a:=h1 a
    _=y*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1:=hys.symm
  have hinv:algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 *
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹=1:=
   @mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hs0
  calc mzc (my4 y)
    = mzc (my4 y)*1:=(mul_one _).symm
   _=mzc (my4 y) *
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 *
       (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹):=by rw[hinv]
   _=(mzc (my4 y) *
      algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1) *
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹:=(mul_assoc _ _ _).symm
   _=(y*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1) *
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹:=by rw[hmul]
   _=y*(algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 *
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹):=mul_assoc _ _ _
   _=y*1:=by rw[hinv]
   _=y:=mul_one _
 let re:gdz ≃+* RatFunc (RatFunc L):=
  { toFun:=mzc
    invFun:=my4
    left_inv:=hleft
    right_inv:=hright
    map_mul':=map_mul mzc
    map_add':=map_add mzc }
 refine AlgEquiv.ofRingEquiv (f:=re) fun c=> ?_
 change mzc (algebraMap (Polynomial dVZ) gdz (Polynomial.C (algebraMap L dVZ c))) =
  algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C (algebraMap L (RatFunc L) c))
 rw[mzd,Polynomial.map_C]
 congr 2
 exact gft.commutes c
lemma mzb(q:Polynomial dVZ):
  my8 (algebraMap (Polynomial dVZ) gdz q) =
   algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
    (q.map gft.toRingHom):=by
 change mzc (algebraMap (Polynomial dVZ) gdz q)=_
 exact mzd q
lemma mza(r:dVZ):
  my8 (algebraMap dVZ gdz r) =
   algebraMap (RatFunc L) (RatFunc (RatFunc L)) (gft r):=by
 have h1:algebraMap dVZ gdz r=algebraMap (Polynomial dVZ) gdz (Polynomial.C r):=rfl
 rw[h1,mzb,Polynomial.map_C]
 rfl
lemma my9:
  my8 (algebraMap (Polynomial dVZ) gdz Polynomial.X) =
   (RatFunc.X:RatFunc (RatFunc L)):=by
 rw[mzb,Polynomial.map_X];rfl
def my6:gdz ≃ₐ[L] k74 L:=
 my8.trans ((k74.k8k L).symm.restrictScalars L)
lemma my7:
  my6 (algebraMap (Polynomial dVZ) gdz Polynomial.X) =
   k74.z0 L:=by
 unfold my6
 rw[AlgEquiv.trans_apply,my9]
 rfl
end FieldSetup
section CurveKSetup
def myW:Submonoid bdH where
 carrier:={s | ∃f:Polynomial dVZ,f≠0∧s=Polynomial.aeval (MvPolynomial.X (3:Fin 4)) f}
 one_mem':=⟨1,one_ne_zero,by simp⟩
 mul_mem':=by
  rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
  exact⟨f*g,mul_ne_zero hf hg,by rw[map_mul]⟩
lemma toPoly3Z_aeval_X3(f:Polynomial dVZ):
  toPoly3Z (Polynomial.aeval (MvPolynomial.X (3:Fin 4)) f) =
   MvPolynomial.C (algebraMap (Polynomial dVZ) gdz f):=by
 induction f using Polynomial.induction_on' with
 | add f₁ f₂ h₁ h₂=>rw[map_add,map_add,map_add,map_add,h₁,h₂]
 | monomial n r=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,
   Polynomial.aeval_X,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
  have hC:toPoly3Z (MvPolynomial.C r) =
    MvPolynomial.C (algebraMap (Polynomial dVZ) gdz (Polynomial.C r)):=by
   unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_C];rfl
  have hX:toPoly3Z (MvPolynomial.X (3:Fin 4)) =
    MvPolynomial.C (algebraMap (Polynomial dVZ) gdz Polynomial.X):=by
   unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_X'];rfl
  change toPoly3Z (MvPolynomial.C r)*toPoly3Z (MvPolynomial.X (3:Fin 4))^n=_
  rw[hC,hX]
lemma toPoly3Z_X_lt(i:Fin 3):
  toPoly3Z (MvPolynomial.X i.castSucc)=MvPolynomial.X i:=by
 fin_cases i<;>(unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_X'];rfl)
lemma toPoly3Z_C(r:dVZ):
  toPoly3Z (MvPolynomial.C r)=MvPolynomial.C (algebraMap dVZ gdz r):=by
 unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_C];rfl
def bcS(m:Fin 3 →₀ ℕ):Fin 4 →₀ ℕ:=
 Finsupp.single 0 (m 0)+Finsupp.single 1 (m 1)+Finsupp.single 2 (m 2)
def my3(m:Fin 4 →₀ ℕ):Fin 3 →₀ ℕ:=
 Finsupp.single 0 (m 0)+Finsupp.single 1 (m 1)+Finsupp.single 2 (m 2)
private lemma myS{m m':Fin 4 →₀ ℕ}
  (hproj:my3 m'=my3 m)(h3:m' 3=m 3):m'=m:=by
 ext i
 fin_cases i
 · have h0:=DFunLike.congr_fun hproj 0;simpa[my3] using h0
 · have h1:=DFunLike.congr_fun hproj 1;simpa[my3] using h1
 · have h2:=DFunLike.congr_fun hproj 2;simpa[my3] using h2
 · exact h3
lemma toPoly3Z_monomial_embed3(m:Fin 3 →₀ ℕ):
  toPoly3Z (MvPolynomial.monomial (bcS m) (1:dVZ)) =
   MvPolynomial.monomial m (1:gdz):=by
 have h4:(MvPolynomial.monomial (bcS m) (1:dVZ):bdH) =
   MvPolynomial.X 0^m 0*MvPolynomial.X 1^m 1*MvPolynomial.X 2^m 2:=by
  rw[MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
   Fin.prod_univ_four]
  simp[bcS]
 have h3:(MvPolynomial.monomial m (1:gdz):Poly3Z) =
   MvPolynomial.X 0^m 0*MvPolynomial.X 1^m 1*MvPolynomial.X 2^m 2:=by
  rw[MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
   Fin.prod_univ_three]
 rw[h4,h3,map_mul,map_mul,map_pow,map_pow,map_pow]
 have h0:toPoly3Z (MvPolynomial.X (0:Fin 4))=MvPolynomial.X 0:=toPoly3Z_X_lt 0
 have h1:toPoly3Z (MvPolynomial.X (1:Fin 4))=MvPolynomial.X 1:=toPoly3Z_X_lt 1
 have h2:toPoly3Z (MvPolynomial.X (2:Fin 4))=MvPolynomial.X 2:=toPoly3Z_X_lt 2
 rw[h0,h1,h2]
private lemma toPoly3Z_monomial_eq(m:Fin 4 →₀ ℕ)(r:dVZ):
  toPoly3Z (MvPolynomial.monomial m r) =
   MvPolynomial.monomial (my3 m)
    (algebraMap (Polynomial dVZ) gdz (Polynomial.monomial (m 3) r)):=by
 have hm_eq:(MvPolynomial.monomial m r:bdH) =
   MvPolynomial.C r*MvPolynomial.monomial (bcS (my3 m)) 1 *
    MvPolynomial.X (3:Fin 4)^m 3:=by
  rw[MvPolynomial.monomial_eq,MvPolynomial.monomial_eq,map_one,one_mul,
   Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
   Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
   Fin.prod_univ_four,Fin.prod_univ_four]
  have h0:bcS (my3 m) 0=m 0:=by simp[bcS,my3]
  have h1:bcS (my3 m) 1=m 1:=by simp[bcS,my3]
  have h2:bcS (my3 m) 2=m 2:=by simp[bcS,my3]
  have h3:bcS (my3 m) 3=0:=by simp[bcS]
  rw[h0,h1,h2,h3,pow_zero,mul_one];ring
 rw[hm_eq,map_mul,map_mul,map_pow,toPoly3Z_C,toPoly3Z_monomial_embed3]
 have hX3:toPoly3Z (MvPolynomial.X (3:Fin 4)) =
   MvPolynomial.C (algebraMap (Polynomial dVZ) gdz Polynomial.X):=by
  unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_X'];rfl
 rw[hX3, ←map_pow,mul_comm (MvPolynomial.C _*MvPolynomial.monomial (my3 m) 1),
  ←mul_assoc, ←map_mul,MvPolynomial.C_mul_monomial,mul_one]
 congr 1
 rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,mul_comm];rfl
lemma toPoly3Z_coeff_eq(p:bdH)(α:Fin 3 →₀ ℕ):
  (toPoly3Z p).coeff α=algebraMap (Polynomial dVZ) gdz
   (∑m∈p.support.filter (fun m=>my3 m=α),
    Polynomial.monomial (m 3) (p.coeff m)):=by
 conv_lhs=>rw[p.as_sum]
 rw[map_sum,MvPolynomial.coeff_sum,map_sum]
 have hterm:∀m∈p.support,
   (toPoly3Z (MvPolynomial.monomial m (p.coeff m))).coeff α =
   if my3 m=α then algebraMap (Polynomial dVZ) gdz (Polynomial.monomial (m 3) (p.coeff m))
   else 0:=fun m _=>by
  rw[toPoly3Z_monomial_eq,MvPolynomial.coeff_monomial]
 rw[Finset.sum_congr rfl hterm, ←Finset.sum_filter]
lemma toPoly3Z_injective:Function.Injective toPoly3Z:=by
 rw[injective_iff_map_eq_zero]
 intro p hp
 ext m
 by_contra hm_ne
 have hm_supp:m∈p.support:=MvPolynomial.mem_support_iff.mpr hm_ne
 have h0:(toPoly3Z p).coeff (my3 m)=0:=by rw[hp];simp
 rw[toPoly3Z_coeff_eq] at h0
 have hpoly0:(∑m'∈p.support.filter (fun m'=>my3 m'=my3 m),
   Polynomial.monomial (m' 3) (p.coeff m'))=0:=
  (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial dVZ) gdz)).mp h0
 have hc0:=congr_arg (fun q:Polynomial dVZ=>q.coeff (m 3)) hpoly0
 rw[Polynomial.coeff_zero, ←Polynomial.lcoeff_apply,map_sum] at hc0
 have hterm:∀m'∈p.support.filter (fun m'=>my3 m'=my3 m),
   Polynomial.lcoeff dVZ (m 3) (Polynomial.monomial (m' 3) (p.coeff m')) =
   if m'=m then p.coeff m else 0:=fun m' hm'=>by
  rw[Polynomial.lcoeff_apply,Polynomial.coeff_monomial]
  by_cases hEq:m'=m
  · subst hEq;simp
  · have h3ne:m' 3≠m 3:=fun h3=>hEq (myS (Finset.mem_filter.mp hm').2 h3)
    simp[h3ne,hEq]
 rw[Finset.sum_congr rfl hterm,Finset.sum_ite_eq'] at hc0
 have hm_filt:m∈p.support.filter (fun m'=>my3 m'=my3 m):=
  Finset.mem_filter.mpr ⟨hm_supp,rfl⟩
 rw[ite_eq_left hm_filt] at hc0
 exact hm_ne hc0
lemma myV:
  letI:Algebra bdH Poly3Z:=toPoly3Z.toAlgebra
  IsLocalization myW Poly3Z:=by
 let:Algebra bdH Poly3Z:=toPoly3Z.toAlgebra
 refine
  { map_units:= ?_
    surj:= ?_
    exists_of_eq:= ?_ }
 · rintro ⟨s,f,hf,rfl⟩
   change IsUnit (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) f))
   rw[toPoly3Z_aeval_X3]
   have hne:algebraMap (Polynomial dVZ) gdz f≠0:=
    fun h0=>hf ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
   exact(IsUnit.mk0 _ hne).map MvPolynomial.C
 · intro g
   have hcoeff_clear:∀α:Fin 3 →₀ ℕ, ∃(num:Polynomial dVZ) (den:Polynomial dVZ),
     den≠0∧g.coeff α*algebraMap (Polynomial dVZ) gdz den =
      algebraMap (Polynomial dVZ) gdz num:=fun α=>by
    obtain⟨⟨num,⟨den,hden⟩⟩,hEq⟩:=
     IsLocalization.surj (nonZeroDivisors (Polynomial dVZ)) (g.coeff α)
    exact⟨num,den,nonZeroDivisors.ne_zero hden,hEq⟩
   choose num den hden_ne hden_eq using hcoeff_clear
   let D:Polynomial dVZ:= ∏α∈g.support,den α
   have hD_ne:D≠0:=Finset.prod_ne_zero_iff.mpr fun α _=>hden_ne α
   let s:myW:=⟨Polynomial.aeval (MvPolynomial.X 3) D,D,hD_ne,rfl⟩
   let h_poly:bdH:= ∑α∈g.support,
    Polynomial.aeval (MvPolynomial.X 3) (num α * ∏β∈g.support.erase α,den β) *
     MvPolynomial.monomial (bcS α) 1
   refine⟨⟨h_poly,s⟩, ?_⟩
   change g*toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) D)=toPoly3Z h_poly
   rw[toPoly3Z_aeval_X3]
   conv_lhs=>rw[g.as_sum,Finset.sum_mul]
   rw[map_sum]
   refine Finset.sum_congr rfl fun α hα=> ?_
   rw[map_mul,toPoly3Z_aeval_X3,toPoly3Z_monomial_embed3,MvPolynomial.C_mul_monomial,mul_one,
    mul_comm,MvPolynomial.C_mul_monomial]
   congr 1
   have hD_split:D=den α * ∏β∈g.support.erase α,den β:=
    (Finset.mul_prod_erase g.support den hα).symm
   rw[hD_split,map_mul,map_mul]
   calc algebraMap (Polynomial dVZ) gdz (den α) *
       algebraMap (Polynomial dVZ) gdz (∏β∈g.support.erase α,den β)*g.coeff α
     = (g.coeff α*algebraMap (Polynomial dVZ) gdz (den α)) *
       algebraMap (Polynomial dVZ) gdz (∏β∈g.support.erase α,den β):=by ring
    _=algebraMap (Polynomial dVZ) gdz (num α) *
       algebraMap (Polynomial dVZ) gdz (∏β∈g.support.erase α,den β):=by
      rw[hden_eq α]
 · intro x y hxy
   refine⟨1, ?_⟩
   change (1:bdH)*x=(1:bdH)*y
   rw[one_mul,one_mul]
   exact toPoly3Z_injective hxy
namespace myO
lemma mze{E:Type*} [Field E]{p:Polynomial E}
  (hp:Irreducible p)(hder:p.derivative≠0):p.Separable:=by
 refine hp.coprime_iff_not_dvd.mpr fun hdvd=> ?_
 have hdeg_ne:p.natDegree≠0:=fun h0=>
  hder (by rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C])
 have hle:p.natDegree≤p.derivative.natDegree:=Polynomial.natDegree_le_of_dvd hdvd hder
 have hlt:p.derivative.natDegree<p.natDegree:=Polynomial.natDegree_derivative_lt hdeg_ne
 omega
lemma k3o{E F:Type*} [Field E][Field F][Algebra E F]
  [FiniteDimensional E F]{p:ℕ} [CharP E p](_hp:Nat.Prime p)
  (hlt:Module.finrank E F<p):
  Algebra.IsSeparable E F:=by
 refine⟨fun x=> ?_⟩
 have hint:IsIntegral E x:=Algebra.IsIntegral.isIntegral x
 have hirr:Irreducible (minpoly E x):=minpoly.irreducible hint
 have hdeg_pos:0<(minpoly E x).natDegree:=minpoly.natDegree_pos hint
 have hdeg_le:(minpoly E x).natDegree≤Module.finrank E F:=by
  let b:=IntermediateField.adjoin.powerBasis hint
  have h1:b.dim=(minpoly E x).natDegree:=rfl
  have h2:Module.finrank E (IntermediateField.adjoin E ({x}:Set F))=b.dim:=b.finrank
  have h3:Module.finrank E (IntermediateField.adjoin E ({x}:Set F))≤Module.finrank E F:=
   Submodule.finrank_le (IntermediateField.adjoin E ({x}:Set F)).toSubmodule
  omega
 have hdeg_lt:(minpoly E x).natDegree<p:=lt_of_le_of_lt hdeg_le hlt
 have hderiv_ne:(minpoly E x).derivative≠0:=by
  intro h0
  have hc:=congr_arg (fun q:Polynomial E=>q.coeff ((minpoly E x).natDegree-1)) h0
  rw[Polynomial.coeff_zero,Polynomial.coeff_derivative,Nat.sub_add_cancel hdeg_pos,
   Polynomial.coeff_natDegree,(minpoly.monic hint).leadingCoeff,one_mul,
   ←Nat.cast_add_one,Nat.sub_add_cancel hdeg_pos] at hc
  have hdvd:p∣(minpoly E x).natDegree:=(CharP.cast_eq_zero_iff E p _).mp hc
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hdeg_pos hdvd) hdeg_lt
 exact mze hirr hderiv_ne
end myO
end CurveKSetup
section Deg3CapBridge
lemma myT{F V:Type*} [Field F][Infinite F]
  [AddCommGroup V][Module F V]{ι:Type*}(s:Finset ι)(H:ι→ Submodule F V)
  (hproper:∀i∈s,H i≠ ⊤):
  ∃v:V, ∀i∈s,v∉H i:=by
 induction s using Finset.induction with
 | empty=>exact⟨0,by simp⟩
 | @insert a t ha ih=>
  obtain⟨v,hv⟩:=ih (fun i hi=>hproper i (Finset.mem_insert_of_mem hi))
  by_cases hva:v∉H a
  · exact⟨v,fun i hi=>by
     rcases Finset.mem_insert.mp hi with rfl | hit
     · exact hva
     · exact hv i hit⟩
  · push Not at hva
    have hex_w:∃w:V,w∉H a:=by
     by_contra hall;push Not at hall
     exact hproper a (Finset.mem_insert_self a t) (eq_top_iff.mpr fun x _=>hall x)
    obtain⟨w,hw⟩:=hex_w
    have hbad_sub:∀i∈t,Set.Subsingleton {c:F | v+c•w∈H i}:=fun i hi c₁ hc₁ c₂ hc₂=>by
     by_contra hne
     have hsub:(c₁-c₂)•w∈H i:=by
      have:=(H i).sub_mem hc₁ hc₂
      simpa[sub_smul] using this
     have hw_i:w∈H i:=by
      have:=(H i).smul_mem (c₁-c₂)⁻¹ hsub
      rwa[smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul] at this
     have hv_i:v∈H i:=by
      have:=(H i).sub_mem hc₁ ((H i).smul_mem c₁ hw_i)
      simpa using this
     exact hv i hi hv_i
    have hbad_fin:(⋃ i∈t,{c:F | v+c•w∈H i}).Finite:=
     t.finite_toSet.biUnion fun i hi=>(hbad_sub i hi).finite
    have hex_c:∃c:F,c≠0∧c ∉ ⋃ i∈t,{c:F | v+c•w∈H i}:=by
     have hfin':({(0:F)} ∪ ⋃ i∈t,{c:F | v+c•w∈H i}).Finite:=
      (Set.finite_singleton 0).union hbad_fin
     obtain⟨c,hc⟩:=Infinite.exists_notMem_finset hfin'.toFinset
     rw[Set.Finite.mem_toFinset] at hc
     exact⟨c,fun h0=>hc (Or.inl h0),fun hmem=>hc (Or.inr hmem)⟩
    obtain⟨c,hc0,hc_not⟩:=hex_c
    refine⟨v+c•w,fun i hi=> ?_⟩
    by_cases hia:i=a
    · subst hia
      intro hmem
      have hcw:c•w∈H i:=by
       have:=(H i).sub_mem hmem hva;simpa using this
      have hwa:w∈H i:=by
       have:=(H i).smul_mem c⁻¹ hcw
       rwa[smul_smul,inv_mul_cancel₀ hc0,one_smul] at this
      exact hw hwa
    · have hit:i∈t:=(Finset.mem_insert.mp hi).resolve_left hia
      intro hmem
      exact hc_not (Set.mem_biUnion hit hmem)
lemma myU{F K:Type*} [Field F][Field K]
  [Algebra F K][Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
  [Algebra F[X] K][IsScalarTower F F[X] K][IsScalarTower F[X] (RatFunc F) K]
  [Algebra (k1y F) K][IsScalarTower F (k1y F) K]
  [IsScalarTower (k1y F) (RatFunc F) K]
  [FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
  {D:Divisor F K}(hD:0≤D):
  letI:=lx4.lye F K
  (Module.finrank F (k3Y F K D):ℤ) ≤
   Divisor.deg F K D+(Module.finrank F (lx8 F K):ℤ):=by
 let:FiniteDimensional F (lx8 F K):=lx4.lye F K
 obtain⟨e,hval_eq,_,hdeg_eq⟩:=lx4.lyc F K
 let F':=lx8 F K
 let K':=lx4 F K
 let D':Divisor F' K':=Finsupp.equivMapDomain e D
 have hD'_apply:∀P:Place F K,D' (e P)=D P:=fun P=>by
  dsimp only[D'];rw[Finsupp.equivMapDomain_apply,e.symm_apply_apply]
 have hD'_nonneg:0≤D':=fun Q=>by
  obtain⟨P,rfl⟩:=e.surjective Q
  rw[Finsupp.zero_apply,hD'_apply];exact hD P
 have hdeg_D:Divisor.deg F K D=(Module.finrank F F':ℤ)*Divisor.deg F' K' D':=by
  unfold Divisor.deg
  have hD'_eq:D'=D.mapDomain e:=Finsupp.equivMapDomain_eq_mapDomain e D
  rw[hD'_eq,Finsupp.sum_mapDomain_index_inj e.injective,Finsupp.sum,Finsupp.sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _=> ?_
  rw[hdeg_eq P,Nat.cast_mul];ring
 let:Module F (k3Y F' K' D'):=Module.compHom (k3Y F' K' D') (algebraMap F F')
 have:IsScalarTower F F' (k3Y F' K' D'):=IsScalarTower.of_algebraMap_smul fun _ _=>rfl
 let eqSet:k3Y F K D ≃ₗ[F] (k3Y F' K' D'):=
  { toFun:=fun x=>⟨x.1,fun Q=>by
     obtain⟨P,rfl⟩:=e.surjective Q
     rw[hval_eq P x.1,hD'_apply P];exact x.2 P⟩
    invFun:=fun y=>⟨y.1,fun P=>by
     have h:=y.2 (e P);rwa[hval_eq P y.1,hD'_apply P] at h⟩
    map_add':=fun _ _=>Subtype.ext rfl
    map_smul':=fun c x=>Subtype.ext (by
     change c•(x.1:K)=(algebraMap F F' c)•(x.1:K)
     rw[Algebra.smul_def,Algebra.smul_def]
     rfl)
    left_inv:=fun _=>Subtype.ext rfl
    right_inv:=fun _=>Subtype.ext rfl }
 have hfinrank_eq:Module.finrank F (k3Y F K D) =
   Module.finrank F F'*Module.finrank F' (k3Y F' K' D'):=by
  rw[eqSet.finrank_eq]
  exact(Module.finrank_mul_finrank F F' (k3Y F' K' D')).symm
 have hrr:=ge2.k3T F' K' D'
 have hW_mono:k3Y F' K' (k1G F' K'-D')≤k3Y F' K' (k1G F' K'):=
  k31 F' K' (sub_le_self _ hD'_nonneg)
 have hlW_le:k3V F' K' (k1G F' K'-D')≤k2z F' K':=by
  have hspec:=ge2.k37 F' K' 0
  rw[sub_zero] at hspec
  change Module.finrank F' (k3Y F' K' (k1G F' K'-D'))≤k36 F' K' 0
  rw[hspec]
  exact Submodule.finrank_mono hW_mono
 have hlD'_le:(Module.finrank F' (k3Y F' K' D'):ℤ)≤Divisor.deg F' K' D'+1:=by
  change (k3V F' K' D':ℤ)≤_;omega
 rw[hfinrank_eq,hdeg_D,Nat.cast_mul]
 have hr_nn:(0:ℤ)≤(Module.finrank F F':ℤ):=Nat.cast_nonneg _
 nlinarith
lemma my1(P:Polynomial ℚ)(e M₁ C_up N₀:ℕ)
  (hlo:∀N≥N₀,(e:ℚ)*((N:ℚ)-(M₁:ℚ))≤P.eval (N:ℚ))
  (hhi:∀N≥N₀,P.eval (N:ℚ)≤(e:ℚ)*(N:ℚ)+(C_up:ℚ)):
  P.coeff 1=(e:ℚ):=by
 have hdeg_le:P.natDegree≤1:=by
  by_contra hgt;push Not at hgt
  let d:=P.natDegree
  have hd2:2≤d:=hgt
  have hlc_ne:P.leadingCoeff≠0:=Polynomial.leadingCoeff_ne_zero.mpr (by
   intro h0;rw[h0,Polynomial.natDegree_zero] at hgt;omega)
  let B:ℚ:= ∑i∈Finset.range d, |P.coeff i|
  have hB_nn:0≤B:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hdiff:∀N:ℕ,1≤N →
    |P.eval (N:ℚ)-P.leadingCoeff*(N:ℚ)^d| ≤ B*(N:ℚ)^(d-1):=fun N hN1=>by
   have hN1_q:(1:ℚ)≤(N:ℚ):=by exact_mod_cast hN1
   rw[Polynomial.eval_eq_sum_range,Finset.sum_range_succ,Polynomial.coeff_natDegree,
    add_sub_cancel_right]
   calc |∑i∈Finset.range d,P.coeff i*(N:ℚ)^i|
     ≤ ∑i∈Finset.range d, |P.coeff i*(N:ℚ)^i| := Finset.abs_sum_le_sum_abs _ _
    _≤ ∑i∈Finset.range d, |P.coeff i| * (N:ℚ)^(d-1):=by
      refine Finset.sum_le_sum fun i hi=> ?_
      rw[abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) N)]
      exact mul_le_mul_of_nonneg_left
       (pow_le_pow_right₀ hN1_q (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _)
    _=B*(N:ℚ)^(d-1):=by rw[Finset.sum_mul]
  let K_big:ℚ:=(B+(e:ℚ)+(C_up:ℚ)+(e:ℚ)*(M₁:ℚ)+2) / |P.leadingCoeff|
  obtain⟨N₁,hN₁⟩:=exists_nat_gt K_big
  let N:ℕ:=max (max N₀ 1) N₁
  have hN_ge0:N₀≤N:=(le_max_left _ _).trans (le_max_left _ _)
  have hN_ge1:1≤N:=(le_max_right _ _).trans (le_max_left _ _)
  have hN_ge1q:(1:ℚ)≤(N:ℚ):=by exact_mod_cast hN_ge1
  have hN_gt:K_big<(N:ℚ):=lt_of_lt_of_le hN₁ (by exact_mod_cast le_max_right _ _)
  have hlc_pos:0 < |P.leadingCoeff| := abs_pos.mpr hlc_ne
  have hN_mul:B+(e:ℚ)+(C_up:ℚ)+(e:ℚ)*(M₁:ℚ)+2 < |P.leadingCoeff| * (N:ℚ):=by
   have:=(div_lt_iff₀ hlc_pos).mp hN_gt
   linarith
  have hpow_ge:(N:ℚ)≤(N:ℚ)^(d-1):=by
   calc (N:ℚ)=(N:ℚ)^1:=(pow_one _).symm
    _≤(N:ℚ)^(d-1):=pow_le_pow_right₀ hN_ge1q (by omega)
  have hpow_pos:(0:ℚ)<(N:ℚ)^(d-1):=pow_pos (by linarith) _
  have hNd_eq:(N:ℚ)^d=(N:ℚ)*(N:ℚ)^(d-1):=by
   conv_lhs=>rw[show d=(d-1)+1 by omega,pow_succ,mul_comm]
  have hlo_N:=hlo N hN_ge0
  have hhi_N:=hhi N hN_ge0
  have hP_abs: |P.eval (N:ℚ)| ≤ ((e:ℚ)+(C_up:ℚ)+(e:ℚ)*(M₁:ℚ))*(N:ℚ)^(d-1):=by
   rw[abs_le]
   have h1:(e:ℚ)*(N:ℚ)+(C_up:ℚ) ≤
     ((e:ℚ)+(C_up:ℚ)+(e:ℚ)*(M₁:ℚ))*(N:ℚ)^(d-1):=by nlinarith
   have h2: -(((e:ℚ)+(C_up:ℚ)+(e:ℚ)*(M₁:ℚ))*(N:ℚ)^(d-1)) ≤
     (e:ℚ)*((N:ℚ)-(M₁:ℚ)):=by nlinarith
   exact⟨le_trans h2 hlo_N,le_trans hhi_N h1⟩
  have htri:=abs_sub_abs_le_abs_sub (P.leadingCoeff*(N:ℚ)^d) (P.eval (N:ℚ))
  rw[abs_sub_comm] at htri
  have hd_N:=hdiff N hN_ge1
  rw[abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) N),hNd_eq] at htri
  rw[hNd_eq] at hd_N
  nlinarith
 have heval_lin:∀x:ℚ,P.eval x=P.coeff 0+P.coeff 1*x:=fun x=>by
  rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le),Finset.sum_range_succ,
   Finset.sum_range_one]
  simp
 by_contra hne
 have hpos:0 < |P.coeff 1-(e:ℚ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
 let K_b:ℚ:=(|P.coeff 0| + (C_up:ℚ)+(e:ℚ)*(M₁:ℚ)+1) / |P.coeff 1-(e:ℚ)|
 obtain⟨N₁,hN₁⟩:=exists_nat_gt K_b
 let N:ℕ:=max N₀ N₁
 have hN_ge0:N₀≤N:=le_max_left _ _
 have hN_gt:K_b<(N:ℚ):=lt_of_lt_of_le hN₁ (by exact_mod_cast le_max_right _ _)
 have hmul: |P.coeff 0| + (C_up:ℚ)+(e:ℚ)*(M₁:ℚ)+1 < |P.coeff 1-(e:ℚ)| * (N:ℚ):=by
  have:=(div_lt_iff₀ hpos).mp hN_gt;linarith
 have hlo_N:=hlo N hN_ge0
 have hhi_N:=hhi N hN_ge0
 rw[heval_lin] at hlo_N hhi_N
 have habs_le: |(P.coeff 1-(e:ℚ))*(N:ℚ)| ≤ |P.coeff 0| + (C_up:ℚ)+(e:ℚ)*(M₁:ℚ):=by
  rw[abs_le]
  have h0:=neg_abs_le (P.coeff 0)
  have h1:=le_abs_self (P.coeff 0)
  constructor<;>nlinarith
 rw[abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) N)] at habs_le
 linarith
end Deg3CapBridge
end
end geU
