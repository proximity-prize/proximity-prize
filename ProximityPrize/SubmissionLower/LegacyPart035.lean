-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart031
import ProximityPrize.SubmissionLower.LegacyPart034
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Valuation.ValuationSubring
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace gfm
set_option autoImplicit false
open IsLocalRing k4t
section SurfaceLocalHelpers
def k7A{C K:Type*} [Field C][Field K][Algebra C K]
  (A:Subalgebra C K)(p:Ideal A) [p.IsPrime]:Subalgebra C K where
 carrier:={ x:K | ∃(a s:A),s∉p∧x=a.1/s.1 }
 mul_mem':=by
  rintro x y ⟨a₁,s₁,hs₁,rfl⟩ ⟨a₂,s₂,hs₂,rfl⟩
  refine⟨a₁*a₂,s₁*s₂,p.primeCompl.mul_mem hs₁ hs₂, ?_⟩
  push_cast;ring
 one_mem':=⟨1,1,p.primeCompl.one_mem,by simp⟩
 add_mem':=by
  rintro x y ⟨a₁,s₁,hs₁,rfl⟩ ⟨a₂,s₂,hs₂,rfl⟩
  have hs₁0:s₁.1≠0:=fun h=>hs₁ (by
   have:s₁=0:=Subtype.ext h;rw[this];exact p.zero_mem)
  have hs₂0:s₂.1≠0:=fun h=>hs₂ (by
   have:s₂=0:=Subtype.ext h;rw[this];exact p.zero_mem)
  refine⟨a₁*s₂+a₂*s₁,s₁*s₂,p.primeCompl.mul_mem hs₁ hs₂, ?_⟩
  push_cast;field_simp [hs₁0,hs₂0]
 zero_mem':=⟨0,1,p.primeCompl.one_mem,by simp⟩
 algebraMap_mem':=fun c=>⟨algebraMap C A c,1,p.primeCompl.one_mem,by simp⟩
lemma k7z{C K:Type*} [Field C][Field K][Algebra C K]
  (A:Subalgebra C K)(p:Ideal A) [p.IsPrime]:A≤k7A A p:=
 fun x hx=>⟨⟨x,hx⟩,1,p.primeCompl.one_mem,by simp⟩
lemma k7H{C K:Type*} [Field C][Field K][Algebra C K]
  (A:Subalgebra C K)(p:Ideal A) [p.IsPrime]:
  letI:Algebra A (k7A A p):=
   (Subalgebra.inclusion (k7z A p)).toRingHom.toAlgebra
  IsLocalization.AtPrime (k7A A p) p:=by
 let:Algebra A (k7A A p):=
  (Subalgebra.inclusion (k7z A p)).toRingHom.toAlgebra
 refine⟨⟨?_, ?_, ?_⟩⟩
 · intro s
   have hs0:s.1.1≠0:=fun h=>s.2 (by
    have:s.1=0:=Subtype.ext h;rw[this];exact p.zero_mem)
   refine isUnit_iff_exists_inv.mpr ⟨⟨(s.1.1)⁻¹,⟨1,s.1,s.2,by simp⟩⟩,Subtype.ext ?_⟩
   change s.1.1*(s.1.1)⁻¹=1
   exact mul_inv_cancel₀ hs0
 · rintro ⟨x,a,s,hs,rfl⟩
   have hs0:s.1≠0:=fun h=>hs (by
    have:s=0:=Subtype.ext h;rw[this];exact p.zero_mem)
   refine⟨(a,⟨s,hs⟩),Subtype.ext ?_⟩
   change a.1/s.1*s.1=a.1
   exact div_mul_cancel₀ a.1 hs0
 · intro x y h
   have hval:x.1=y.1:=congr_arg (fun z:k7A A p=>z.1) h
   exact⟨1,by simp[Subtype.ext hval]⟩
noncomputable def k7B{C K:Type*} [Field C][Field K][Algebra C K]
  (A:Subalgebra C K)(p:Ideal A) [p.IsPrime]:
  Localization.AtPrime p ≃+* k7A A p:=by
 let:Algebra A (k7A A p):=
  (Subalgebra.inclusion (k7z A p)).toRingHom.toAlgebra
 have:IsLocalization.AtPrime (k7A A p) p:=k7H A p
 exact(IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (k7A A p)).toRingEquiv
lemma k7G{C K:Type*} [Field C][Field K][Algebra C K]
  (A:Subalgebra C K)(p:Ideal A) [p.IsPrime]:
  IsLocalRing (k7A A p):=by
 let:Algebra A (k7A A p):=
  (Subalgebra.inclusion (k7z A p)).toRingHom.toAlgebra
 have:IsLocalization.AtPrime (k7A A p) p:=k7H A p
 exact IsLocalization.AtPrime.isLocalRing (k7A A p) p
lemma k7I{C K:Type*} [Field C][Field K][Algebra C K]
  (A:Subalgebra C K)[IsNoetherianRing A](p:Ideal A) [p.IsPrime]:
  IsNoetherianRing (k7A A p):=by
 let:Algebra A (k7A A p):=
  (Subalgebra.inclusion (k7z A p)).toRingHom.toAlgebra
 have:IsLocalization.AtPrime (k7A A p) p:=k7H A p
 exact IsLocalization.isNoetherianRing p.primeCompl (k7A A p) inferInstance
lemma k7F{C K:Type*} [Field C][Field K][Algebra C K]
  (A:Subalgebra C K)[IsFractionRing A K](p:Ideal A) [p.IsPrime]:
  IsFractionRing (k7A A p) K:=by
 refine⟨⟨?_, ?_, ?_⟩⟩
 · intro s
   exact isUnit_iff_ne_zero.mpr fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
 · intro z
   obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors A) z
   have hs_mem:(⟨s.1.1,k7z A p s.1.2⟩:k7A A p) ∈
     nonZeroDivisors (k7A A p):=
    mem_nonZeroDivisors_of_ne_zero fun h0=>
     nonZeroDivisors.ne_zero s.2 (Subtype.ext (congr_arg (fun z:k7A A p=>z.1) h0))
   refine⟨(⟨a.1,k7z A p a.2⟩,⟨⟨s.1.1,k7z A p s.1.2⟩,hs_mem⟩), ?_⟩
   exact hzs
 · intro x y h
   exact⟨1,by simp[Subtype.ext h]⟩
lemma k7L{C K:Type*} [Field C][Field K][Algebra C K]
  (A:Subalgebra C K)(p:Ideal A) [p.IsPrime](a:A):
  a∈p↔ ¬ IsUnit (⟨a.1,k7z A p a.2⟩:k7A A p):=by
 constructor
 · intro hap hu
   obtain⟨⟨v,b,s,hs,hv⟩,hmul⟩:=isUnit_iff_exists_inv.mp hu
   have hs0:s.1≠0:=fun h=>hs (by
    have:s=0:=Subtype.ext h;rw[this];exact p.zero_mem)
   have hK:a.1*(b.1/s.1)=1:=by
    have:=congr_arg Subtype.val hmul
    simpa[hv] using this
   have hA:a*b=s:=Subtype.ext (by
    change a.1*b.1=s.1
    have h1:=congr_arg (· * s.1) hK
    simp only[one_mul] at h1
    rw[mul_assoc,div_mul_cancel₀ _ hs0] at h1
    exact h1)
   exact hs (hA ▸ p.mul_mem_right b hap)
 · intro hnu
   by_contra hap
   have ha0:a.1≠0:=fun h=>hap (by
    have:a=0:=Subtype.ext h;rw[this];exact p.zero_mem)
   apply hnu
   refine isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹,⟨1,a,hap,by simp⟩⟩,Subtype.ext ?_⟩
   change a.1*a.1⁻¹=1
   exact mul_inv_cancel₀ ha0
lemma k7E{C K:Type*} [Field C][Field K][Algebra C K]
  (A:Subalgebra C K)(p q:Ideal A) [p.IsPrime] [q.IsPrime]:
  k7A A p=k7A A q↔p=q:=by
 constructor
 · intro heq
   ext a
   rw[k7L A p a,k7L A q a]
   constructor
   · intro hnp hu
     apply hnp
     obtain⟨⟨v,hv⟩,hmul⟩:=isUnit_iff_exists_inv.mp hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨v,heq ▸ hv⟩,Subtype.ext (congr_arg (fun z:k7A A q=>z.1) hmul)⟩
   · intro hnq hu
     apply hnq
     obtain⟨⟨v,hv⟩,hmul⟩:=isUnit_iff_exists_inv.mp hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨v,heq.symm ▸ hv⟩,Subtype.ext (congr_arg (fun z:k7A A p=>z.1) hmul)⟩
 · rintro rfl;rfl
lemma k7K{C K:Type*} [Field C][Field K][Algebra C K]
  (A:Subalgebra C K)(p:Ideal A) [p.IsPrime]
  (x:k7A A p):
  letI:IsLocalRing (k7A A p):=k7G A p
  x∈maximalIdeal (k7A A p)↔ ∃(a s:A),a∈p∧s∉p∧x.1=a.1/s.1:=by
 let:IsLocalRing (k7A A p):=k7G A p
 rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
 constructor
 · intro hnu
   obtain⟨a,s,hs,hx⟩:=x.2
   refine⟨a,s, ?_,hs,hx⟩
   by_contra ha
   have ha0:a.1≠0:=fun h=>ha (by
    have:a=0:=Subtype.ext h;rw[this];exact p.zero_mem)
   have hs0:s.1≠0:=fun h=>hs (by
    have:s=0:=Subtype.ext h;rw[this];exact p.zero_mem)
   apply hnu
   refine isUnit_iff_exists_inv.mpr ⟨⟨s.1/a.1,⟨s,a,ha,rfl⟩⟩,Subtype.ext ?_⟩
   change x.1*(s.1/a.1)=1
   rw[hx];field_simp [ha0,hs0]
 · rintro ⟨a,s,ha,hs,hx⟩ hu
   have hs0:s.1≠0:=fun h=>hs (by
    have:s=0:=Subtype.ext h;rw[this];exact p.zero_mem)
   have ha_unit:IsUnit (⟨a.1,k7z A p a.2⟩:k7A A p):=by
    have hs_unit:IsUnit (⟨s.1,k7z A p s.2⟩:k7A A p):=
     not_not.mp ((k7L A p s).not.mp hs)
    have heq:(⟨a.1,k7z A p a.2⟩:k7A A p) =
      x*⟨s.1,k7z A p s.2⟩:=Subtype.ext (by
     change a.1=x.1*s.1;rw[hx,div_mul_cancel₀ _ hs0])
    rw[heq];exact hu.mul hs_unit
   exact(k7L A p a).mp ha ha_unit
theorem k7Y
  {C A:Type*} [Field C][IsAlgClosed C][CommRing A][Algebra C A]
  [Algebra.FiniteType C A](m:Ideal A) [m.IsMaximal]:
  Function.Bijective (algebraMap C (A ⧸ m)):=by
 let:Field (A ⧸ m):=Ideal.Quotient.field m
 have:Algebra.FiniteType C (A ⧸ m):=Algebra.FiniteType.of_surjective
  (Ideal.Quotient.mkₐ C m) Ideal.Quotient.mk_surjective
 have:Module.Finite C (A ⧸ m):=finite_of_finite_type_of_isJacobsonRing C (A ⧸ m)
 refine⟨(algebraMap C (A ⧸ m)).injective,fun y=> ?_⟩
 have hy_int:IsIntegral C y:=(Algebra.IsIntegral.of_finite C (A ⧸ m)).isIntegral y
 let f:=minpoly C y
 have hf_irr:Irreducible f:=minpoly.irreducible hy_int
 have hf_deg1:f.natDegree=1:=
  Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible C hf_irr)
 have hf_mon:f.Monic:=minpoly.monic hy_int
 have hf_eq:f=Polynomial.X+Polynomial.C (f.coeff 0):=by
  ext n
  rcases n with _ | _ | n
  · simp
  · rw[Polynomial.coeff_add,Polynomial.coeff_X_one,Polynomial.coeff_C_succ,add_zero]
    have:f.coeff f.natDegree=1:=hf_mon
    rwa[hf_deg1] at this
  · simp only[Polynomial.coeff_add,Polynomial.coeff_X,Polynomial.coeff_C_succ,add_zero]
    rw[ite_eq_right_iff.mpr (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
 have heval:Polynomial.aeval y f=0:=minpoly.aeval C y
 rw[hf_eq,map_add,Polynomial.aeval_X,Polynomial.aeval_C] at heval
 refine⟨-(f.coeff 0), ?_⟩
 rw[map_neg]
 exact eq_neg_of_add_eq_zero_left heval |>.symm
lemma k7J
  {R:Type*} [CommRing R] [k4s R]
  (P:Ideal R)[P.IsPrime](hht:P.height=1):
  IsDiscreteValuationRing (Localization.AtPrime P) ∧
   ∃π:R,P=Ideal.span ({π}:Set R)∧Irreducible (algebraMap R (Localization.AtPrime P) π):=by
 obtain⟨hP_ne0,hP_ne_max⟩:=(k4s.k4A P).mp hht
 obtain⟨⟨π,hπP⟩⟩:=k4s.k4B P hP_ne0 hP_ne_max
 have hπP':P=Ideal.span ({π}:Set R):=hπP
 have hπ0:π≠0:=fun h0=>hP_ne0 (by rw[hπP',h0,Ideal.span_singleton_zero])
 let V:=Localization.AtPrime P
 have hmaxV:maximalIdeal V=Ideal.span ({algebraMap R V π}:Set V):=by
  have h1:=congr_arg (Ideal.map (algebraMap R V)) hπP'
  rw[IsLocalization.AtPrime.map_eq_maximalIdeal P V,Ideal.map_span,Set.image_singleton] at h1
  exact h1
 have hπV0:algebraMap R V π≠0:=
  (map_ne_zero_iff _ (IsLocalization.injective V P.primeCompl_le_nonZeroDivisors)).mpr hπ0
 have hnot_field:¬ IsField V:=by
  intro hf
  have hbot:maximalIdeal V= ⊥ := isField_iff_maximalIdeal_eq.mp hf
  have:algebraMap R V π∈(⊥ : Ideal V):=by
   rw[←hbot,hmaxV];exact Ideal.subset_span (Set.mem_singleton _)
  exact hπV0 this
 have hprV:(maximalIdeal V).IsPrincipal:=⟨⟨algebraMap R V π,hmaxV⟩⟩
 have hdvr:IsDiscreteValuationRing V:=((IsDiscreteValuationRing.TFAE V hnot_field).out 5 1).mp hprV
 have hirr:Irreducible (algebraMap R V π):=(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmaxV
 exact⟨hdvr,π,hπP',hirr⟩
theorem k7f
  {C R:Type*} [Field C][CommRing R][IsDomain R][Algebra C R]
  [Algebra.FiniteType C R]
  (hnot_field:∃m:Ideal R,m.IsPrime∧m≠ ⊥)
  (hdim1:∀p:Ideal R,p.IsPrime→p≠ ⊥ → p.IsMaximal):
  ∃φ:Polynomial C →ₐ[C] R,Function.Injective φ∧φ.toRingHom.Finite:=by
 obtain⟨s,g,hg_inj,hg_fin⟩:=exists_finite_inj_algHom_of_fg C R
 have hg_int:g.toRingHom.IsIntegral:=RingHom.IsIntegral.of_finite hg_fin
 have hs_ne0:s≠0:=by
  intro hs0
  subst hs0
  obtain⟨m,hm_pr,hm_ne0⟩:=hnot_field
  obtain⟨r,hrm,hr0⟩:∃r∈m,r≠0:=by
   by_contra h;push Not at h
   exact hm_ne0 (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
  have hC_int:IsIntegral C r:=by
   obtain⟨f,hf_mon,hf_eval⟩:=hg_int r
   let e0:MvPolynomial (Fin 0) C ≃ₐ[C] C:=MvPolynomial.isEmptyAlgEquiv C (Fin 0)
   refine⟨f.map e0.toRingHom,hf_mon.map _, ?_⟩
   rw[Polynomial.eval₂_map]
   have hcomp:(algebraMap C R).comp e0.toRingHom=g.toRingHom:=by
    apply MvPolynomial.ringHom_ext
    · intro c;simp[e0]
    · intro i;exact Fin.elim0 i
   rw[hcomp];exact hf_eval
  let f:=minpoly C r
  have hf_mon:f.Monic:=minpoly.monic hC_int
  have hf_eval:Polynomial.aeval r f=0:=minpoly.aeval C r
  have hc0_ne0:f.coeff 0≠0:=by
   intro hc0
   obtain⟨q,hq⟩:=Polynomial.X_dvd_iff.mpr hc0
   have hq_mon:q.Monic:=by
    have h1:(Polynomial.X*q).Monic:=hq ▸ hf_mon
    rwa[Polynomial.Monic,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_X,one_mul] at h1
   have hq_eval:Polynomial.aeval r q=0:=by
    have h1:r*Polynomial.aeval r q=0:=by
     have:=congr_arg (Polynomial.aeval r) hq
     rw[hf_eval,map_mul,Polynomial.aeval_X] at this;exact this.symm
    exact(mul_eq_zero.mp h1).resolve_left hr0
   have hdeg_le:f.degree≤q.degree:=minpoly.min C r hq_mon hq_eval
   rw[Polynomial.degree_eq_natDegree hf_mon.ne_zero,Polynomial.degree_eq_natDegree hq_mon.ne_zero] at hdeg_le
   have hnat_le:f.natDegree≤q.natDegree:=WithBot.coe_le_coe.mp hdeg_le
   have hdeg_eq:f.natDegree=q.natDegree+1:=by
    have hq':f=Polynomial.X*q:=hq
    rw[hq',Polynomial.natDegree_X_mul hq_mon.ne_zero]
   omega
  have hc0_m:algebraMap C R (f.coeff 0)∈m:=by
   have h1:Polynomial.aeval r f =
     ∑i∈Finset.range (f.natDegree+1),algebraMap C R (f.coeff i)*r^i:=by
    rw[Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _=>by rw[Algebra.smul_def]
   rw[hf_eval,Finset.sum_range_succ'] at h1
   have hrest: ∑i∈Finset.range f.natDegree,algebraMap C R (f.coeff (i+1))*r^(i+1)∈m:=
    sum_mem fun i _=>by rw[pow_succ, ←mul_assoc];exact m.mul_mem_left _ hrm
   have heq:algebraMap C R (f.coeff 0) =
     -(∑i∈Finset.range f.natDegree,algebraMap C R (f.coeff (i+1))*r^(i+1)):=by
    have:algebraMap C R (f.coeff 0) +
      ∑i∈Finset.range f.natDegree,algebraMap C R (f.coeff (i+1))*r^(i+1)=0:=by
     simpa[add_comm] using h1.symm
    exact eq_neg_of_add_eq_zero_left this
   rw[heq];exact m.neg_mem hrest
  exact hm_pr.ne_top (Ideal.eq_top_of_isUnit_mem m hc0_m ((isUnit_iff_ne_zero.mpr hc0_ne0).map (algebraMap C R)))
 have hs_le1:s≤1:=by
  by_contra hgt
  have hs2:2≤ s:=by omega
  let i0:Fin s:=⟨0,by omega⟩
  let i1:Fin s:=⟨1,by omega⟩
  let ev1:MvPolynomial (Fin s) C →+* MvPolynomial (Fin s) C:=
   (MvPolynomial.aeval (R:=C) fun i:Fin s=>if i=i0 then (0:MvPolynomial (Fin s) C) else MvPolynomial.X i).toRingHom
  let ev2:MvPolynomial (Fin s) C →+* MvPolynomial (Fin s) C:=
   (MvPolynomial.aeval (R:=C) fun i:Fin s=>
    if i=i0∨i=i1 then (0:MvPolynomial (Fin s) C) else MvPolynomial.X i).toRingHom
  let q1:Ideal (MvPolynomial (Fin s) C):=RingHom.ker ev1
  let q2:Ideal (MvPolynomial (Fin s) C):=RingHom.ker ev2
  have hq1_pr:q1.IsPrime:=RingHom.ker_isPrime ev1
  have hq2_pr:q2.IsPrime:=RingHom.ker_isPrime ev2
  have hq1_le_q2:q1≤q2:=by
   intro p hp
   change ev2 p=0
   have hev:ev2=ev2.comp ev1:=by
    apply MvPolynomial.ringHom_ext
    · intro c;simp[ev1,ev2]
    · intro i
      change ev2 (MvPolynomial.X i)=ev2 (ev1 (MvPolynomial.X i))
      simp only[ev1,ev2,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,MvPolynomial.aeval_X]
      by_cases h0:i=i0
      · subst h0;simp
      · simp[h0]
   rw[hev,RingHom.comp_apply,show ev1 p=0 from hp,map_zero]
  have hX0_q1:MvPolynomial.X i0∈q1:=by
   change ev1 (MvPolynomial.X i0)=0;simp[ev1]
  have hX1_not_q1:MvPolynomial.X i1∉q1:=by
   intro hmem
   have h1:ev1 (MvPolynomial.X i1)=0:=hmem
   have hne:i1≠i0:=fun h=>by have:=congr_arg Fin.val h;simp[i0,i1] at this
   simp only[ev1,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,MvPolynomial.aeval_X,hne, ↓reduceIte] at h1
   exact MvPolynomial.X_ne_zero i1 h1
  have hX1_q2:MvPolynomial.X i1∈q2:=by
   change ev2 (MvPolynomial.X i1)=0;simp[ev2]
  let:Algebra (MvPolynomial (Fin s) C) R:=g.toRingHom.toAlgebra
  have:Algebra.IsIntegral (MvPolynomial (Fin s) C) R:=Algebra.isIntegral_def.mpr hg_int
  have hbot_comap:(⊥ : Ideal R).comap (algebraMap (MvPolynomial (Fin s) C) R)= ⊥ := by
   ext x;simp only[Ideal.mem_comap,Ideal.mem_bot]
   exact⟨fun h=>hg_inj (h.trans (map_zero g).symm),fun h=>by rw[h,map_zero]⟩
  have hbot_le:(⊥ : Ideal R).under (MvPolynomial (Fin s) C)≤q1:=by
   change (⊥ : Ideal R).comap (algebraMap (MvPolynomial (Fin s) C) R)≤q1
   rw[hbot_comap];exact bot_le
  obtain⟨Q1,_,hQ1_pr,hQ1_over⟩:=
   Ideal.exists_ideal_over_prime_of_isIntegral q1 (⊥ : Ideal R) hbot_le
  have hq1_le_q2':Q1.under (MvPolynomial (Fin s) C)≤q2:=by
   rw[hQ1_over];exact hq1_le_q2
  obtain⟨Q2,hQ1_le_Q2,hQ2_pr,hQ2_over⟩:=
   Ideal.exists_ideal_over_prime_of_isIntegral q2 Q1 hq1_le_q2'
  have hQ1_ne0:Q1≠ ⊥ := fun h0=>by
   have:MvPolynomial.X i0∈Q1.under (MvPolynomial (Fin s) C):=hQ1_over.symm ▸ hX0_q1
   change g (MvPolynomial.X i0)∈Q1 at this
   rw[h0,Ideal.mem_bot] at this
   exact MvPolynomial.X_ne_zero i0 (hg_inj (this.trans (map_zero g).symm))
  have hQ1_max:Q1.IsMaximal:=hdim1 Q1 hQ1_pr hQ1_ne0
  have hQ1_eq_Q2:Q1=Q2:=hQ1_max.eq_of_le hQ2_pr.ne_top hQ1_le_Q2
  have hq1_eq_q2:q1=q2:=by
   rw[←hQ1_over, ←hQ2_over,hQ1_eq_Q2]
  exact hX1_not_q1 (hq1_eq_q2 ▸ hX1_q2)
 have hs1:s=1:=by omega
 subst hs1
 let e1:Polynomial C ≃ₐ[C] MvPolynomial (Fin 1) C:=
  AlgEquiv.ofAlgHom
   (Polynomial.aeval (R:=C) (MvPolynomial.X (0:Fin 1)))
   (MvPolynomial.aeval (R:=C) fun _:Fin 1=>(Polynomial.X:Polynomial C))
   (by
    apply MvPolynomial.algHom_ext
    intro i;fin_cases i;simp)
   (by
    apply Polynomial.algHom_ext;simp)
 refine⟨g.comp e1.toAlgHom,hg_inj.comp e1.injective, ?_⟩
 exact RingHom.Finite.comp hg_fin (RingHom.Finite.of_surjective e1.toRingHom e1.surjective)
noncomputable abbrev k7W(C:Type*)[Field C]:RatFunc C:=
 algebraMap (Polynomial C) (RatFunc C) Polynomial.X
lemma k7x
  {F L:Type*} [Field F][Field L][Algebra F L][FiniteDimensional F L]
  (p:ℕ)(hp:Nat.Prime p)[CharP F p](x:L):
  IsSeparable F (x^(p^Module.finrank F L)):=by
 classical
 have:ExpChar F p:=ExpChar.prime hp
 have hx_int:IsIntegral F x:=(Algebra.IsIntegral.of_finite F L).isIntegral x
 obtain⟨e,g,hg_sep,hg_eq⟩:=
  Polynomial.exists_separable_of_irreducible p (minpoly.irreducible hx_int) hp.ne_zero
 have hdeg_le:(minpoly F x).natDegree≤Module.finrank F L:=by
  have h1:Module.finrank F (IntermediateField.adjoin F ({x}:Set L))=(minpoly F x).natDegree:=
   IntermediateField.adjoin.finrank hx_int
  have h2:Module.finrank F (IntermediateField.adjoin F ({x}:Set L))≤Module.finrank F L:=
   LinearMap.finrank_le_finrank_of_injective
    (f:=(IntermediateField.adjoin F ({x}:Set L)).val.toLinearMap)
    (IntermediateField.adjoin F ({x}:Set L)).val.injective
  omega
 have hg_deg_pos:1≤g.natDegree:=by
  by_contra h0
  have hd0:g.natDegree=0:=by omega
  obtain⟨c,rfl⟩:=Polynomial.natDegree_eq_zero.mp hd0
  have hconst:Polynomial.expand F (p^e) (Polynomial.C c)=Polynomial.C c:=
   Polynomial.expand_C (p^e) c
  rw[hconst] at hg_eq
  have hne:(minpoly F x).natDegree≠0:=(minpoly.natDegree_pos hx_int).ne'
  rw[←hg_eq,Polynomial.natDegree_C] at hne
  exact hne rfl
 have hpe_le:p^e≤(minpoly F x).natDegree:=by
  rw[←hg_eq,Polynomial.natDegree_expand]
  exact Nat.le_mul_of_pos_left (p^e) (by omega)
 have he_le:e≤Module.finrank F L:=by
  have h1:e<2^e:=Nat.lt_two_pow_self
  have h2:2^e≤p^e:=Nat.pow_le_pow_left hp.two_le e
  omega
 have hxe_sep:IsSeparable F (x^(p^e)):=by
  have heval:Polynomial.aeval (x^(p^e)) g=0:=by
   have h1:Polynomial.aeval x (Polynomial.expand F (p^e) g)=0:=by
    rw[hg_eq];exact minpoly.aeval F x
   rwa[Polynomial.expand_aeval] at h1
  exact hg_sep.of_dvd (minpoly.dvd F _ heval)
 let E:IntermediateField F L:=IntermediateField.adjoin F ({x^(p^e)}:Set L)
 have hE_sep:Algebra.IsSeparable F E:=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F L).mpr hxe_sep
 have hxd_eq:x^(p^Module.finrank F L)=(x^(p^e))^(p^(Module.finrank F L-e)):=by
  rw[←pow_mul, ←pow_add,Nat.add_sub_of_le he_le]
 have hmem:x^(p^Module.finrank F L)∈E:=by
  rw[hxd_eq]
  exact Subalgebra.pow_mem E.toSubalgebra
   (IntermediateField.subset_adjoin F _ (Set.mem_singleton _)) (p^(Module.finrank F L-e))
 have hsep_E:IsSeparable F (⟨x^(p^Module.finrank F L),hmem⟩:E):=
  Algebra.IsSeparable.isSeparable F (⟨x^(p^Module.finrank F L),hmem⟩:E)
 rw[IsSeparable]
 have hmp:minpoly F (x^(p^Module.finrank F L)) =
   minpoly F (⟨x^(p^Module.finrank F L),hmem⟩:E):=
  minpoly.algHom_eq E.val E.val.injective ⟨x^(p^Module.finrank F L),hmem⟩
 rw[hmp]
 exact hsep_E
lemma k70
  {R S:Type*} [CommRing R][CommRing S](f:R →+* S)
  {ι:Type*} [Fintype ι](b:ι→ S)
  (hb:∀y:S, ∃c:ι→R,y= ∑i:ι,f (c i)*b i):
  f.Finite:=by
 classical
 let:Algebra R S:=f.toAlgebra
 refine RingHom.finite_algebraMap.mpr (Module.Finite.of_fg_top ⟨Finset.univ.image b, ?_⟩)
 rw[eq_top_iff];intro y _
 obtain⟨c,rfl⟩:=hb y
 refine Submodule.sum_mem _ fun i _=> ?_
 have hsm:f (c i)*b i=c i•b i:=rfl
 rw[hsm]
 exact Submodule.smul_mem _ _ (Submodule.subset_span
  (Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_univ i))))
lemma k7g{C:Type*} [Field C][IsAlgClosed C]
  {q:ℕ}(hq:0<q)(c:C):∃a:C,a^q=c:=by
 let poly:Polynomial C:=Polynomial.X^q-Polynomial.C c
 have hdeg:poly.degree≠0:=by
  have hd:poly.natDegree=q:=by
   rw[Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
   · exact Polynomial.natDegree_X_pow q
   · rw[Polynomial.natDegree_C,Polynomial.natDegree_X_pow];exact hq
  rw[Polynomial.degree_eq_natDegree (by intro h0;rw[h0,Polynomial.natDegree_zero] at hd;omega),hd]
  exact_mod_cast hq.ne'
 obtain⟨a,ha⟩:=IsAlgClosed.exists_root poly hdeg
 exact⟨a,sub_eq_zero.mp (by simpa[poly] using ha)⟩
lemma k7y
  (C:Type*)[Field C][IsAlgClosed C](p d:ℕ)(hp:Nat.Prime p)
  [CharP C p][ExpChar (Polynomial C) p]:
  (iterateFrobenius (Polynomial C) p d).Finite:=by
 classical
 let frobP:Polynomial C →+* Polynomial C:=iterateFrobenius (Polynomial C) p d
 let q:=p^d
 have hq_pos:0<q:=Nat.pow_pos hp.pos
 refine k70 frobP (fun k:Fin q=>(Polynomial.X:Polynomial C)^k.1) ?_
 intro f
 induction f using Polynomial.induction_on' with
 | add f₁ f₂ h₁ h₂=>
  obtain⟨c₁,hc₁⟩:=h₁
  obtain⟨c₂,hc₂⟩:=h₂
  refine⟨fun k=>c₁ k+c₂ k, ?_⟩
  rw[hc₁,hc₂, ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _=>by rw[map_add,add_mul]
 | monomial n c=>
  obtain⟨a,ha⟩:=k7g hq_pos c
  let k₀:Fin q:=⟨n%q,Nat.mod_lt n hq_pos⟩
  refine⟨fun k=>if k=k₀ then Polynomial.monomial (n/q) a else 0, ?_⟩
  rw[Finset.sum_eq_single k₀ (fun k _ hk=>by simp[hk]) (fun h=>absurd (Finset.mem_univ k₀) h)]
  simp only[↓reduceIte,k₀,frobP,iterateFrobenius_def,Polynomial.monomial_pow,
   Polynomial.monomial_mul_X_pow]
  rw[show p^d=q from rfl,ha,mul_comm (n/q) q,Nat.div_add_mod]
lemma k7o
  {K₁ K₂ V₁ V₂:Type*} [Field K₁][Field K₂]
  [AddCommGroup V₁][Module K₁ V₁][AddCommGroup V₂][Module K₂ V₂]
  [FiniteDimensional K₁ V₁]
  (eK:K₁ ≃+* K₂)(eV:V₁ ≃+ V₂)
  (hsmul:∀(c:K₁)(v:V₁),eV (c•v)=eK c•eV v):
  Module.finrank K₁ V₁=Module.finrank K₂ V₂:=by
 let b:=Module.finBasis K₁ V₁
 let b₂:Fin (Module.finrank K₁ V₁)→V₂:=fun i=>eV (b i)
 have hlin:LinearIndependent K₂ b₂:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc
  have hc₁: ∑i,eK.symm (c i)•b i=0:=eV.injective (by
   rw[map_zero,map_sum]
   simpa only[hsmul,RingEquiv.apply_symm_apply] using hc)
  have h0:=Fintype.linearIndependent_iff.mp b.linearIndependent _ hc₁
  intro i;exact eK.symm.injective ((h0 i).trans (map_zero eK.symm).symm)
 have hsp:Submodule.span K₂ (Set.range b₂)= ⊤ := by
  rw[eq_top_iff];intro v _
  have hv:eV.symm v= ∑i,b.repr (eV.symm v) i•b i:=(b.sum_repr _).symm
  have hv2:v= ∑i,eK (b.repr (eV.symm v) i)•b₂ i:=by
   have h1:=congr_arg eV hv
   rw[AddEquiv.apply_symm_apply,map_sum] at h1
   simpa only[hsmul] using h1
  rw[hv2];exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
 have hB₂:=Module.Basis.mk hlin (le_of_eq hsp.symm)
 rw[Module.finrank_eq_card_basis hB₂,Fintype.card_fin]
lemma k7p
  {F L:Type*} [Field F][Field L][Algebra F L][FiniteDimensional F L]
  (p:ℕ)(hp:Nat.Prime p)[CharP F p][CharP L p][ExpChar F p][ExpChar L p]
  (hFp:Module.finrank (frobenius F p).fieldRange F=p):
  Module.finrank (frobenius L p).fieldRange L=p:=by
 let frobL:L →+* L:=frobenius L p
 let frobF:F →+* F:=frobenius F p
 let Lp:Subfield L:=frobL.fieldRange
 let Fp:Subfield F:=frobF.fieldRange
 have:FiniteDimensional Fp F:=Module.finite_of_finrank_pos (hFp ▸ hp.pos)
 let F_L:Subfield L:=(algebraMap F L).fieldRange
 let Fp_L:Subfield L:=Fp.map (algebraMap F L)
 have hFp_L_le_Lp:Fp_L≤Lp:=by
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  exact⟨algebraMap F L y,by change (algebraMap F L y)^p=algebraMap F L (y^p);rw[map_pow]⟩
 have hFp_L_le_F:Fp_L≤F_L:=by rintro _ ⟨y,_,rfl⟩;exact⟨y,rfl⟩
 let:Algebra Fp_L Lp:=(Subfield.inclusion hFp_L_le_Lp).toAlgebra
 have:IsScalarTower Fp_L Lp L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let:Algebra Fp_L F_L:=(Subfield.inclusion hFp_L_le_F).toAlgebra
 have:IsScalarTower Fp_L F_L L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let eF:F ≃+* F_L:=RingEquiv.ofBijective (algebraMap F L).rangeRestrict
  ⟨fun _ _ h=>(algebraMap F L).injective (congr_arg Subtype.val h),fun ⟨_,y,hy⟩=>⟨y,Subtype.ext hy⟩⟩
 let eFp_hom:Fp →+* Fp_L:=
  { toFun:=fun x=>⟨algebraMap F L x.1,⟨x.1,x.2,rfl⟩⟩
    map_one':=Subtype.ext (map_one _)
    map_mul':=fun _ _=>Subtype.ext (map_mul _ _ _)
    map_zero':=Subtype.ext (map_zero _)
    map_add':=fun _ _=>Subtype.ext (map_add _ _ _) }
 let eFp:Fp ≃+* Fp_L:=RingEquiv.ofBijective eFp_hom
  ⟨fun _ _ h=>Subtype.ext ((algebraMap F L).injective (congr_arg Subtype.val h)),
   fun ⟨_,y,hy,hyeq⟩=>⟨⟨y,hy⟩,Subtype.ext hyeq⟩⟩
 have h1:Module.finrank Fp_L F_L=p:=by
  rw[←hFp]
  exact(k7o eFp eF.toAddEquiv
   fun c x=>Subtype.ext (map_mul (algebraMap F L) c.1 x)).symm
 have h2:Module.finrank F_L L=Module.finrank F L:=
  (k7o eF (AddEquiv.refl L) fun c x=>by
   rw[AddEquiv.refl_apply,AddEquiv.refl_apply,Algebra.smul_def]
   rfl).symm
 let eL:L ≃+* Lp:=RingEquiv.ofBijective frobL.rangeRestrict
  ⟨fun _ _ h=>frobL.injective (congr_arg Subtype.val h),fun ⟨_,y,hy⟩=>⟨y,Subtype.ext hy⟩⟩
 let eF_FpL_hom:F →+* Fp_L:=
  { toFun:=fun x=>⟨frobL (algebraMap F L x),⟨frobF x,⟨x,rfl⟩,by
     change algebraMap F L (x^p)=(algebraMap F L x)^p;rw[map_pow]⟩⟩
    map_one':=Subtype.ext (by simp)
    map_mul':=fun _ _=>Subtype.ext (by simp)
    map_zero':=Subtype.ext (by simp)
    map_add':=fun _ _=>Subtype.ext (by simp) }
 let eF_FpL:F ≃+* Fp_L:=RingEquiv.ofBijective eF_FpL_hom
  ⟨fun _ _ h=>(algebraMap F L).injective (frobL.injective (congr_arg Subtype.val h)),
   fun ⟨z,_,⟨y,rfl⟩,hy⟩=>⟨y,Subtype.ext (show frobL (algebraMap F L y)=z by
    rw[←hy];change (algebraMap F L y)^p=algebraMap F L (y^p);rw[map_pow])⟩⟩
 have h3:Module.finrank Fp_L Lp=Module.finrank F L:=
  (k7o eF_FpL eL.toAddEquiv fun c x=>Subtype.ext (by
   rw[Algebra.smul_def]
   change frobL (algebraMap F L c*x)=frobL (algebraMap F L c)*frobL x
   exact map_mul frobL _ _)).symm
 have:FiniteDimensional Fp_L F_L:=Module.finite_of_finrank_pos (h1 ▸ hp.pos)
 have:FiniteDimensional F_L L:=Module.finite_of_finrank_pos (h2 ▸ Module.finrank_pos)
 have:FiniteDimensional Fp_L L:=Module.Finite.trans F_L L
 have:FiniteDimensional Fp_L Lp:=Module.finite_of_finrank_pos (h3 ▸ Module.finrank_pos)
 have:FiniteDimensional Lp L:=Module.Finite.of_restrictScalars_finite Fp_L Lp L
 have ha:=Module.finrank_mul_finrank Fp_L Lp L
 have hb:=Module.finrank_mul_finrank Fp_L F_L L
 rw[h1,h2] at hb
 rw[h3] at ha
 have hpos:0<Module.finrank F L:=Module.finrank_pos
 exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
lemma k7w
  {F L:Type*} [Field F][Field L][Algebra F L][FiniteDimensional F L]
  (p:ℕ)(hp:Nat.Prime p)[CharP F p][CharP L p][ExpChar L p]
  (hLp_finrank:Module.finrank (frobenius L p).fieldRange L=p)
  (t₀:F)(ht_not_Lp:algebraMap F L t₀∉(frobenius L p).fieldRange):
  Algebra.IsSeparable F L:=by
 classical
 let t:L:=algebraMap F L t₀
 let Lp:Subfield L:=(frobenius L p).fieldRange
 have:FiniteDimensional Lp L:=Module.finite_of_finrank_pos (hLp_finrank ▸ hp.pos)
 have hLp_t_top:IntermediateField.adjoin Lp ({t}:Set L)= ⊤ := by
  let M:IntermediateField Lp L:=IntermediateField.adjoin Lp ({t}:Set L)
  have hfin_M:FiniteDimensional Lp M:=
   FiniteDimensional.of_injective M.val.toLinearMap M.val.injective
  have hfin_ML:FiniteDimensional M L:=Module.Finite.of_restrictScalars_finite Lp M L
  have hmul:=Module.finrank_mul_finrank Lp M L
  rw[hLp_finrank] at hmul
  have hM_gt1:1<Module.finrank Lp M:=by
   by_contra hle
   have hM1:Module.finrank Lp M=1:=le_antisymm (by omega) Module.finrank_pos
   have hbot:M= ⊥ := IntermediateField.finrank_eq_one_iff.mp hM1
   have htM:t∈M:=IntermediateField.subset_adjoin Lp _ (Set.mem_singleton t)
   rw[hbot,IntermediateField.mem_bot] at htM
   obtain⟨c,hc⟩:=htM
   have hc':c.1=t:=hc
   exact ht_not_Lp (show t∈Lp from hc' ▸ c.2)
  have hML1:Module.finrank M L=1:=by
   rcases (Nat.dvd_prime hp).mp ⟨Module.finrank M L,hmul.symm⟩ with h1' | hp'
   · omega
   · rw[hp'] at hmul;exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
  rw[eq_top_iff];intro x _
  have hspan:Submodule.span M ({(1:L)}:Set L)= ⊤ := by
   apply Submodule.eq_top_of_finrank_eq
   rw[finrank_span_singleton (one_ne_zero:(1:L)≠0),hML1]
  have hx:x∈Submodule.span M ({(1:L)}:Set L):=hspan ▸ Submodule.mem_top
  rw[Submodule.mem_span_singleton] at hx
  obtain⟨c,hc⟩:=hx
  have hcx:c.1=x:=by
   have:c.1*1=x:=hc
   simpa using this
  exact hcx ▸ c.2
 let Ksep:IntermediateField F L:=separableClosure F L
 have hpow_down:∀k:ℕ,(∀x:L,x^(p^(k+1))∈Ksep)→(∀x:L,x^(p^k)∈Ksep):=by
  intro k hk x
  have hxM:x∈IntermediateField.adjoin Lp ({t}:Set L):=hLp_t_top ▸ trivial
  let pk_preimage:IntermediateField Lp L:=
   { carrier:={ y:L | y^(p^k)∈Ksep }
     mul_mem':=fun {a b} ha hb=>by
      change (a*b)^(p^k)∈Ksep
      rw[mul_pow];exact Ksep.mul_mem ha hb
     one_mem':=by
      change (1:L)^(p^k)∈Ksep
      rw[one_pow];exact Ksep.one_mem
     add_mem':=fun {a b} ha hb=>by
      change (a+b)^(p^k)∈Ksep
      have:(a+b)^(p^k)=a^(p^k)+b^(p^k):=by
       change iterateFrobenius L p k (a+b)=iterateFrobenius L p k a+iterateFrobenius L p k b
       exact map_add _ a b
      rw[this];exact Ksep.add_mem ha hb
     zero_mem':=by
      change (0:L)^(p^k)∈Ksep
      rw[zero_pow (Nat.pow_pos hp.pos).ne'];exact Ksep.zero_mem
     algebraMap_mem':=by
      rintro ⟨_,y,rfl⟩
      change (y^p)^(p^k)∈Ksep
      rw[←pow_mul, ←pow_succ']
      exact hk y
     inv_mem':=fun {a} ha=>by
      change a⁻¹^(p^k)∈Ksep
      rw[inv_pow];exact Ksep.inv_mem ha }
  have hle:IntermediateField.adjoin Lp ({t}:Set L)≤pk_preimage:=by
   rw[IntermediateField.adjoin_le_iff]
   rintro _ rfl
   change (algebraMap F L t₀)^(p^k)∈Ksep
   exact Subalgebra.pow_mem Ksep.toSubalgebra (Ksep.algebraMap_mem t₀) (p^k)
  exact hle hxM
 have hall_sep:∀x:L,x^(p^0)∈Ksep:=by
  have htop:∀x:L,x^(p^Module.finrank F L)∈Ksep:=fun x=>
   mem_separableClosure_iff.mpr (k7x p hp x)
  suffices h:∀n:ℕ,(∀x:L,x^(p^n)∈Ksep)→ ∀x:L,x^(p^0)∈Ksep from
   h (Module.finrank F L) htop
  intro n
  induction n with
  | zero=>exact id
  | succ k ih=>intro hk;exact ih (hpow_down k hk)
 refine⟨fun x=> ?_⟩
 have hx:=mem_separableClosure_iff.mp (hall_sep x)
 simpa only[pow_zero,pow_one] using hx
lemma k7l
  {C L:Type*} [Field C][Field L][Algebra C L]
  (ψ₀ ψ:RatFunc C →ₐ[C] L)
  (hfin₀: @FiniteDimensional (RatFunc C) L _ _ ψ₀.toRingHom.toAlgebra.toModule):
  @FiniteDimensional (RatFunc C) L _ _ ψ.toRingHom.toAlgebra.toModule:=by
 classical
 let P:=Polynomial C
 let F:=RatFunc C
 let t:L:=ψ (k7W C)
 have ht_int₀: @IsIntegral F L _ _ ψ₀.toRingHom.toAlgebra t:=
  (@Algebra.IsIntegral.of_finite F L _ _ ψ₀.toRingHom.toAlgebra hfin₀).isIntegral t
 obtain⟨g₀,hg₀_mon,hg₀_eval⟩:=ht_int₀
 let:Algebra F L:=ψ.toRingHom.toAlgebra
 have ht₀_alg:IsIntegral F (ψ₀ (k7W C)):=by
  have hex_c:∀i:Fin (g₀.natDegree+1), ∃a s:P,s≠0∧g₀.coeff i.1=algebraMap P F a/algebraMap P F s:=by
   intro i
   obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors P) (g₀.coeff i.1)
   exact⟨a,s.1,nonZeroDivisors.ne_zero s.2,eq_div_of_mul_eq
    ((map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (nonZeroDivisors.ne_zero s.2)) hzs⟩
  choose ac sc hsc0 hgc using hex_c
  let D:P:= ∏i:Fin (g₀.natDegree+1),sc i
  have hD0:D≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hsc0 i
  let num_c:Fin (g₀.natDegree+1)→ P:=fun i=>ac i * ∏j∈Finset.univ.erase i,sc j
  let Mdeg:ℕ:=(Finset.univ.sup fun i:Fin (g₀.natDegree+1)=>(num_c i).natDegree)+1
  let H:Polynomial F:=
   ∑k∈Finset.range Mdeg,Polynomial.monomial k
    (algebraMap P F (∑i:Fin (g₀.natDegree+1),Polynomial.monomial i.1 ((num_c i).coeff k)))
  have hψ_poly:∀q:P,ψ (algebraMap P F q)=Polynomial.aeval t q:=fun q=>by
   induction q using Polynomial.induction_on' with
   | add q₁ q₂ h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
   | monomial n c=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
     Polynomial.aeval_mul,Polynomial.aeval_C,Polynomial.aeval_X_pow]
    have hC:ψ (algebraMap P F (Polynomial.C c))=algebraMap C L c:=ψ.commutes c
    rw[hC]
  have hH_eval:Polynomial.aeval (ψ₀ (k7W C)) H=0:=by
   have hH_top:Polynomial.aeval (ψ₀ (k7W C)) H =
     ∑k∈Finset.range Mdeg,
      ψ (algebraMap P F (∑i:Fin (g₀.natDegree+1),Polynomial.monomial i.1 ((num_c i).coeff k))) *
       (ψ₀ (k7W C))^k:=by
    dsimp only[H]
    rw[map_sum]
    refine Finset.sum_congr rfl fun k _=> ?_
    rw[Polynomial.aeval_monomial];rfl
   rw[hH_top]
   have h1:∀k∈Finset.range Mdeg,
     ψ (algebraMap P F (∑i:Fin (g₀.natDegree+1),Polynomial.monomial i.1 ((num_c i).coeff k))) *
      (ψ₀ (k7W C))^k =
     ∑i:Fin (g₀.natDegree+1),
      algebraMap C L ((num_c i).coeff k)*(ψ₀ (k7W C))^k*t^i.1:=by
    intro k _
    rw[hψ_poly,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _=> ?_
    rw[Polynomial.aeval_monomial];ring
   rw[Finset.sum_congr rfl h1,Finset.sum_comm]
   have h2:∀i:Fin (g₀.natDegree+1),
     ∑k∈Finset.range Mdeg,algebraMap C L ((num_c i).coeff k)*(ψ₀ (k7W C))^k*t^i.1 =
      ψ₀ (algebraMap P F (num_c i))*t^i.1:=by
    intro i
    rw[←Finset.sum_mul]
    congr 1
    have hle:(num_c i).natDegree+1≤Mdeg:=Nat.succ_le_succ
     (Finset.le_sup (f:=fun j:Fin (g₀.natDegree+1)=>(num_c j).natDegree) (Finset.mem_univ i))
    have hpoly_eq:num_c i= ∑k∈Finset.range Mdeg,Polynomial.monomial k ((num_c i).coeff k):=by
     ext k
     rw[show(∑j∈Finset.range Mdeg,Polynomial.monomial j ((num_c i).coeff j)).coeff k =
       ∑j∈Finset.range Mdeg,(Polynomial.monomial j ((num_c i).coeff j)).coeff k from
      map_sum (Polynomial.lcoeff C k) _ _]
     by_cases hk:k<Mdeg
     · rw[Finset.sum_eq_single k]
       · simp
       · intro j _ hjk;simp[Polynomial.coeff_monomial,hjk]
       · intro h;exact absurd (Finset.mem_range.mpr hk) h
     · rw[Finset.sum_eq_zero (fun j hj=>by
        have:j≠k:=by have:=Finset.mem_range.mp hj;omega
        simp[Polynomial.coeff_monomial,this])]
       exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    conv_rhs=>rw[hpoly_eq,map_sum,map_sum]
    refine Finset.sum_congr rfl fun k _=> ?_
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
    have hC:ψ₀ (algebraMap P F (Polynomial.C ((num_c i).coeff k)))=algebraMap C L ((num_c i).coeff k):=
     ψ₀.commutes _
    rw[hC]
   rw[Finset.sum_congr rfl fun i _=>h2 i]
   have hsum_g0: ∑i:Fin (g₀.natDegree+1),ψ₀ (g₀.coeff i.1)*t^i.1=0:=by
    have h:=hg₀_eval
    rw[Polynomial.eval₂_eq_sum_range] at h
    change ∑i∈Finset.range (g₀.natDegree+1),ψ₀ (g₀.coeff i)*t^i=0 at h
    rw[←Fin.sum_univ_eq_sum_range (fun i=>ψ₀ (g₀.coeff i)*t^i)] at h
    exact h
   have hmul:=congr_arg (ψ₀ (algebraMap P F D) * ·) hsum_g0
   simp only[mul_zero,Finset.mul_sum] at hmul
   rw[←hmul]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[←mul_assoc, ←map_mul,hgc i]
   congr 1;congr 1
   have hD_eq:D=sc i * ∏j∈Finset.univ.erase i,sc j:=
    (Finset.mul_prod_erase Finset.univ sc (Finset.mem_univ i)).symm
   have hsci0:algebraMap P F (sc i)≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (hsc0 i)
   rw[show num_c i=ac i * ∏j∈Finset.univ.erase i,sc j from rfl,hD_eq,map_mul,map_mul]
   field_simp [hsci0]
  have hH_ne0:H≠0:=by
   let i_top:Fin (g₀.natDegree+1):=⟨g₀.natDegree,Nat.lt_succ_self _⟩
   have hnum_top:num_c i_top=D:=by
    apply IsFractionRing.injective P F
    have hsci0:algebraMap P F (sc i_top)≠0:=
     (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (hsc0 i_top)
    have hg1:g₀.coeff i_top.1=1:=hg₀_mon
    have hgc1:=hgc i_top
    rw[hg1] at hgc1
    have hac_eq:ac i_top=sc i_top:=IsFractionRing.injective P F (by
     simpa using (div_eq_iff hsci0).mp hgc1.symm)
    have hD_eq:D=sc i_top * ∏j∈Finset.univ.erase i_top,sc j:=
     (Finset.mul_prod_erase Finset.univ sc (Finset.mem_univ i_top)).symm
    rw[show num_c i_top=ac i_top * ∏j∈Finset.univ.erase i_top,sc j from rfl,hac_eq,hD_eq]
   have hD_deg_lt:D.natDegree<Mdeg:=by
    have hle:(num_c i_top).natDegree≤Finset.univ.sup fun i:Fin (g₀.natDegree+1)=>(num_c i).natDegree:=
     Finset.le_sup (f:=fun i:Fin (g₀.natDegree+1)=>(num_c i).natDegree) (Finset.mem_univ i_top)
    rw[hnum_top] at hle;omega
   intro hH0
   have hcoeff:H.coeff D.natDegree=0:=by rw[hH0,Polynomial.coeff_zero]
   have hsum_coeff:H.coeff D.natDegree =
     ∑k∈Finset.range Mdeg,
      (Polynomial.monomial k (algebraMap P F (∑i:Fin (g₀.natDegree+1),
       Polynomial.monomial i.1 ((num_c i).coeff k)))).coeff D.natDegree:=
    map_sum (Polynomial.lcoeff F D.natDegree) _ _
   rw[hsum_coeff] at hcoeff
   rw[Finset.sum_eq_single D.natDegree (fun k _ hk=>by simp[Polynomial.coeff_monomial,hk])
    (fun h=>absurd (Finset.mem_range.mpr hD_deg_lt) h),Polynomial.coeff_monomial_same] at hcoeff
   have hpoly0: ∑i:Fin (g₀.natDegree+1),Polynomial.monomial i.1 ((num_c i).coeff D.natDegree)=0:=
    IsFractionRing.injective P F (hcoeff.trans (map_zero _).symm)
   have hci:(∑i:Fin (g₀.natDegree+1),Polynomial.monomial i.1 ((num_c i).coeff D.natDegree)).coeff i_top.1=0:=by
    rw[hpoly0,Polynomial.coeff_zero]
   rw[show(∑i:Fin (g₀.natDegree+1),Polynomial.monomial i.1 ((num_c i).coeff D.natDegree)).coeff i_top.1 =
     ∑i:Fin (g₀.natDegree+1),(Polynomial.monomial i.1 ((num_c i).coeff D.natDegree)).coeff i_top.1 from
    map_sum (Polynomial.lcoeff C i_top.1) _ _] at hci
   rw[Finset.sum_eq_single i_top (fun j _ hj=>by
    change (Polynomial.monomial j.1 ((num_c j).coeff D.natDegree)).coeff i_top.1=0
    simp[Polynomial.coeff_monomial,Fin.val_ne_of_ne hj])
    (fun h=>absurd (Finset.mem_univ i_top) h)] at hci
   change (Polynomial.monomial i_top.1 ((num_c i_top).coeff D.natDegree)).coeff i_top.1=0 at hci
   rw[Polynomial.coeff_monomial_same,hnum_top] at hci
   exact Polynomial.leadingCoeff_ne_zero.mpr hD0 hci
  exact⟨H*Polynomial.C (H.leadingCoeff)⁻¹,Polynomial.monic_mul_leadingCoeff_inv hH_ne0,by
   change Polynomial.aeval (ψ₀ (k7W C)) _=0
   rw[map_mul,hH_eval,zero_mul]⟩
 let K1:IntermediateField F L:=IntermediateField.adjoin F ({ψ₀ (k7W C)}:Set L)
 have:FiniteDimensional F K1:=IntermediateField.adjoin.finiteDimensional ht₀_alg
 have hψ₀_le_K1:∀z:F,ψ₀ z∈K1:=by
  intro z
  obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors P) z
  have hP_K1:∀q:P,ψ₀ (algebraMap P F q)∈K1:=fun q=>by
   induction q using Polynomial.induction_on' with
   | add q₁ q₂ h₁ h₂=>rw[map_add,map_add];exact K1.add_mem h₁ h₂
   | monomial n c=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
    have hC:ψ₀ (algebraMap P F (Polynomial.C c))=algebraMap F L (algebraMap C F c):=by
     change ψ₀ (algebraMap C F c)=ψ (algebraMap C F c)
     rw[ψ₀.commutes,ψ.commutes]
    refine K1.mul_mem (hC ▸ K1.algebraMap_mem _) ?_
    exact Subalgebra.pow_mem K1.toSubalgebra
     (IntermediateField.subset_adjoin F _ (Set.mem_singleton _)) n
  have hs0:ψ₀ (algebraMap P F s.1)≠0:=
   (map_ne_zero_iff ψ₀ ψ₀.injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (nonZeroDivisors.ne_zero s.2))
  have hz_eq:ψ₀ z=ψ₀ (algebraMap P F a)*(ψ₀ (algebraMap P F s.1))⁻¹:=by
   apply mul_right_cancel₀ hs0
   rw[mul_assoc,inv_mul_cancel₀ hs0,mul_one, ←map_mul,hzs]
  rw[hz_eq]
  exact K1.mul_mem (hP_K1 a) (K1.inv_mem (hP_K1 s.1))
 have hK1_L_fin:FiniteDimensional K1 L:=by
  obtain⟨S,hS⟩:= @Module.Finite.fg_top F L _ _ ψ₀.toRingHom.toAlgebra.toModule hfin₀
  refine Module.Finite.of_fg_top ⟨S, ?_⟩
  rw[eq_top_iff];intro x _
  have hx:x∈ @Submodule.span F L _ _ ψ₀.toRingHom.toAlgebra.toModule (S:Set L):=
   hS ▸ (@Submodule.mem_top F L _ _ ψ₀.toRingHom.toAlgebra.toModule x)
  refine @Submodule.span_induction F L _ _ ψ₀.toRingHom.toAlgebra.toModule (S:Set L)
   (fun y _=>y∈Submodule.span K1 (S:Set L))
   (fun _ hy=>Submodule.subset_span hy) (zero_mem _)
   (fun _ _ _ _ h₁ h₂=>add_mem h₁ h₂) ?_ x hx
  intro c y _ hy
  have hsc: @HSMul.hSMul F L L (@instHSMul F L ψ₀.toRingHom.toAlgebra.toSMul) c y =
    (⟨ψ₀ c,hψ₀_le_K1 c⟩:K1)•y:=rfl
  rw[hsc];exact Submodule.smul_mem _ _ hy
 exact Module.Finite.trans K1 L
lemma k7n
  {P₁ P₂ M₁ M₂:Type*} [CommRing P₁][IsNoetherianRing P₁][CommRing P₂]
  [AddCommGroup M₁][Module P₁ M₁][AddCommGroup M₂][Module P₂ M₂]
  (f:P₁ →+* P₂)(hf_fin:f.Finite)[Module.Finite P₂ M₂]
  (g:M₁ →+ M₂)(hg_inj:Function.Injective g)
  (hg_smul:∀(c:P₁)(x:M₁),g (c•x)=f c•g x):
  Module.Finite P₁ M₁:=by
 let:Algebra P₁ P₂:=f.toAlgebra
 let:Module P₁ M₂:=Module.compHom M₂ f
 have:IsScalarTower P₁ P₂ M₂:=IsScalarTower.of_algebraMap_smul fun _ _=>rfl
 have:Module.Finite P₁ P₂:=RingHom.finite_algebraMap.mp hf_fin
 have:Module.Finite P₁ M₂:=Module.Finite.trans P₂ M₂
 let gLin:M₁ →ₗ[P₁] M₂:={ toFun:=g,map_add':=g.map_add,map_smul':=hg_smul }
 exact Module.Finite.of_injective gLin hg_inj
theorem k7m
  {C R:Type*} [Field C][IsAlgClosed C][CommRing R][IsDomain R][Algebra C R]
  [Algebra.FiniteType C R]
  (hnot_field:∃m:Ideal R,m.IsPrime∧m≠ ⊥)
  (hdim1:∀p:Ideal R,p.IsPrime→p≠ ⊥ → p.IsMaximal):
  Module.Finite R (integralClosure R (FractionRing R)):=by
 classical
 obtain⟨φ,hφ_inj,hφ_fin⟩:=k7f (C:=C) hnot_field hdim1
 let P:=Polynomial C
 let F:=RatFunc C
 let L:=FractionRing R
 let:Algebra P R:=φ.toRingHom.toAlgebra
 have hPR_fin:Module.Finite P R:=RingHom.finite_algebraMap.mp hφ_fin
 have hPR_int:Algebra.IsIntegral P R:=Algebra.IsIntegral.of_finite P R
 let φ_L:P →+* L:=(algebraMap R L).comp φ.toRingHom
 have hφ_L_inj:Function.Injective φ_L:=(IsFractionRing.injective R L).comp hφ_inj
 let φ_FL:F →+* L:=IsLocalization.lift (M:=nonZeroDivisors P) (g:=φ_L)
  (fun s=>isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ_L hφ_L_inj).mpr (nonZeroDivisors.ne_zero s.2)))
 let:Algebra F L:=φ_FL.toAlgebra
 have:IsScalarTower P F L:=IsScalarTower.of_algebraMap_eq fun a=>by
  rw[IsScalarTower.algebraMap_apply P R L]
  change φ_L a=φ_FL (algebraMap P F a)
  exact(IsLocalization.lift_eq _ a).symm
 have:IsFractionRing P F:=inferInstance
 have hFL_fin:FiniteDimensional F L:=by
  obtain⟨S,hS⟩:=Module.Finite.fg_top (R:=P) (M:=R)
  refine Module.Finite.of_fg_top ⟨S.image (algebraMap R L), ?_⟩
  rw[eq_top_iff];intro z _
  obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors R) z
  have hs_int:IsIntegral P s.1:=hPR_int.isIntegral s.1
  let g:=minpoly P s.1
  have hg_mon:g.Monic:=minpoly.monic hs_int
  have hg_eval:Polynomial.aeval s.1 g=0:=minpoly.aeval P s.1
  have hc0_ne0:g.coeff 0≠0:=by
   intro hc0
   obtain⟨q,hq⟩:=Polynomial.X_dvd_iff.mpr hc0
   have hq_mon:q.Monic:=by
    have h1:(Polynomial.X*q).Monic:=hq ▸ hg_mon
    rwa[Polynomial.Monic,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_X,one_mul] at h1
   have hq_eval:Polynomial.aeval s.1 q=0:=by
    have h1:s.1*Polynomial.aeval s.1 q=0:=by
     have:=congr_arg (Polynomial.aeval s.1) hq
     rw[hg_eval,map_mul,Polynomial.aeval_X] at this;exact this.symm
    exact(mul_eq_zero.mp h1).resolve_left (nonZeroDivisors.ne_zero s.2)
   have hdeg_le:g.degree≤q.degree:=minpoly.min P s.1 hq_mon hq_eval
   rw[Polynomial.degree_eq_natDegree hg_mon.ne_zero,Polynomial.degree_eq_natDegree hq_mon.ne_zero] at hdeg_le
   have hnat_le:g.natDegree≤q.natDegree:=WithBot.coe_le_coe.mp hdeg_le
   have hdeg_eq:g.natDegree=q.natDegree+1:=by
    have hq':g=Polynomial.X*q:=hq
    rw[hq',Polynomial.natDegree_X_mul hq_mon.ne_zero]
   omega
  let t:R:= -(∑i∈Finset.range g.natDegree,algebraMap P R (g.coeff (i+1))*s.1^i)
  have hst:s.1*t=algebraMap P R (g.coeff 0):=by
   have h1:Polynomial.aeval s.1 g =
     ∑i∈Finset.range (g.natDegree+1),algebraMap P R (g.coeff i)*s.1^i:=by
    rw[Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _=>by rw[Algebra.smul_def]
   rw[hg_eval,Finset.sum_range_succ'] at h1
   have hmul:s.1*(-t)= ∑i∈Finset.range g.natDegree,algebraMap P R (g.coeff (i+1))*s.1^(i+1):=by
    simp only[t,neg_neg,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _=>by rw[pow_succ];ring
   have hsum0:algebraMap P R (g.coeff 0)+s.1*(-t)=0:=by
    rw[hmul];simpa[add_comm] using h1.symm
   linear_combination -hsum0
  have hz_eq:z=(algebraMap P F (g.coeff 0))⁻¹•algebraMap R L (a*t):=by
   have hc0F:algebraMap P F (g.coeff 0)≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr hc0_ne0
   have hc0L:algebraMap F L (algebraMap P F (g.coeff 0))≠0:=
    (map_ne_zero_iff _ (algebraMap F L).injective).mpr hc0F
   apply mul_right_cancel₀ hc0L
   rw[Algebra.smul_def,mul_assoc,mul_comm (algebraMap R L (a*t)), ←mul_assoc,
    ←map_mul,inv_mul_cancel₀ hc0F,map_one,one_mul]
   rw[←IsScalarTower.algebraMap_apply P F L,IsScalarTower.algebraMap_apply P R L,
    ←hst,map_mul,map_mul, ←mul_assoc,hzs]
  rw[hz_eq]
  refine Submodule.smul_mem _ _ ?_
  have hat:a*t∈Submodule.span P (S:Set R):=hS ▸ Submodule.mem_top
  refine Submodule.span_induction (p:=fun y _=>algebraMap R L y∈Submodule.span F _) ?_ ?_ ?_ ?_ hat
  · intro y hy;exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
  · rw[map_zero];exact zero_mem _
  · intro y₁ y₂ _ _ h₁ h₂;rw[map_add];exact add_mem h₁ h₂
  · intro c y _ hy
    have:algebraMap R L (c•y)=(algebraMap P F c)•algebraMap R L y:=by
     rw[Algebra.smul_def,map_mul,Algebra.smul_def, ←IsScalarTower.algebraMap_apply P R L,
      IsScalarTower.algebraMap_apply P F L]
    rw[this];exact Submodule.smul_mem _ _ hy
 suffices hfin_P:Module.Finite P (integralClosure P L) by
  have hmem_iff:∀x:L,x∈integralClosure R L↔x∈integralClosure P L:=fun x=>
   ⟨fun hx=>isIntegral_trans (R:=P) (A:=R) (x:=x) hx,fun hx=>hx.tower_top⟩
  obtain⟨S₀,hS₀⟩:=Module.Finite.fg_top (R:=P) (M:=integralClosure P L)
  refine Module.Finite.of_fg_top ⟨S₀.image fun y=>⟨y.1,(hmem_iff y.1).mpr y.2⟩, ?_⟩
  rw[eq_top_iff];rintro ⟨x,hx⟩ _
  have hx':(⟨x,(hmem_iff x).mp hx⟩:integralClosure P L)∈Submodule.span P (S₀:Set _):=
   hS₀ ▸ Submodule.mem_top
  refine Submodule.span_induction (p:=fun y _=>
    (⟨y.1,(hmem_iff y.1).mpr y.2⟩:integralClosure R L) ∈
     Submodule.span R ((S₀.image fun y=>(⟨y.1,(hmem_iff y.1).mpr y.2⟩:integralClosure R L)):
      Set (integralClosure R L))) ?_ ?_ ?_ ?_ hx'
  · intro y hy;exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
  · exact zero_mem _
  · intro y₁ y₂ _ _ h₁ h₂;exact add_mem h₁ h₂
  · intro c y _ hy
    have:(⟨(c•y).1,(hmem_iff (c•y).1).mpr (c•y).2⟩:integralClosure R L) =
      (algebraMap P R c)•⟨y.1,(hmem_iff y.1).mpr y.2⟩:=Subtype.ext (by
     simp only[Algebra.smul_def,Subalgebra.coe_mul]
     change algebraMap P L c*y.1=algebraMap R L (algebraMap P R c)*y.1
     rw[IsScalarTower.algebraMap_apply P R L])
    rw[this];exact Submodule.smul_mem _ _ hy
 have hchar_F:ringChar F=ringChar C:=by
  have hinj:Function.Injective ((algebraMap P F).comp Polynomial.C):=
   (IsFractionRing.injective P F).comp Polynomial.C_injective
  apply ringChar.eq_iff.mpr
  refine⟨fun n=> ?_⟩
  rw[←ringChar.spec C n]
  exact⟨fun h=>hinj (by simpa using h),fun h=>by have h1:=congr_arg ((algebraMap P F).comp Polynomial.C) h;simpa using h1⟩
 rcases CharP.char_is_prime_or_zero C (ringChar C) with hp | hc0
 · set p:=ringChar C
   have:CharP C p:=ringChar.charP C
   have:CharP P p:=inferInstance
   have:CharP F p:=hchar_F ▸ ringChar.charP F
   have:CharP L p:=charP_of_injective_algebraMap (algebraMap F L).injective p
   have:ExpChar C p:=ExpChar.prime hp
   have:ExpChar P p:=ExpChar.prime hp
   have:ExpChar F p:=ExpChar.prime hp
   have:ExpChar L p:=ExpChar.prime hp
   let d:=Module.finrank F L
   let q:=p^d
   have hq_pos:0<q:=Nat.pow_pos hp.pos
   let Ksep:IntermediateField F L:=separableClosure F L
   have:FiniteDimensional F Ksep:=FiniteDimensional.of_injective Ksep.val.toLinearMap Ksep.val.injective
   have:Algebra.IsSeparable F Ksep:=separableClosure.isSeparable F L
   let:Algebra P Ksep:=((algebraMap F Ksep).comp (algebraMap P F)).toAlgebra
   have:IsScalarTower P F Ksep:=IsScalarTower.of_algebraMap_eq fun _=>rfl
   have:Module.Finite P (integralClosure P Ksep):=
    IsIntegralClosure.finite P F Ksep (integralClosure P Ksep)
   let frobL:L →+* L:=iterateFrobenius L p d
   let frobP:P →+* P:=iterateFrobenius P p d
   have hfrob_compat:∀a:P,frobL (algebraMap P L a)=algebraMap P L (frobP a):=fun a=>by
    simp[frobL,frobP,iterateFrobenius_def,map_pow]
   have hfrobP_fin:frobP.Finite:=k7y C p d hp
   have hfrob_mem_Ksep:∀x:L,frobL x∈Ksep:=fun x=>by
    rw[mem_separableClosure_iff]
    change IsSeparable F (x^q)
    exact k7x p hp x
   have hfrob_int_Ksep:∀x:integralClosure P L,
     IsIntegral P (⟨frobL x.1,hfrob_mem_Ksep x.1⟩:Ksep):=fun x=>by
    obtain⟨f,hf_mon,hf_eval⟩:=x.2
    refine⟨f.map frobP,hf_mon.map _, ?_⟩
    apply Ksep.val.injective
    rw[map_zero,Polynomial.hom_eval₂,Polynomial.eval₂_map]
    have hcomp:Ksep.val.toRingHom.comp ((algebraMap P Ksep).comp frobP)=frobL.comp (algebraMap P L):=by
     apply RingHom.ext;intro a
     change algebraMap F L (algebraMap P F (frobP a))=frobL (algebraMap P L a)
     rw[←IsScalarTower.algebraMap_apply P F L,hfrob_compat]
    change Polynomial.eval₂ (Ksep.val.toRingHom.comp ((algebraMap P Ksep).comp frobP)) (frobL x.1) f=0
    rw[hcomp, ←Polynomial.hom_eval₂,hf_eval,map_zero]
   let gMap:integralClosure P L →+ integralClosure P Ksep:=
    { toFun:=fun x=>⟨⟨frobL x.1,hfrob_mem_Ksep x.1⟩,hfrob_int_Ksep x⟩
      map_zero':=Subtype.ext (Subtype.ext (map_zero frobL))
      map_add':=fun x y=>Subtype.ext (Subtype.ext (map_add frobL x.1 y.1)) }
   have hg_inj:Function.Injective gMap:=fun x y h=>
    Subtype.ext (frobL.injective (congr_arg (fun z:integralClosure P Ksep=>z.1.1) h))
   have hg_smul:∀(c:P) (x:integralClosure P L),gMap (c•x)=frobP c•gMap x:=fun c x=>by
    apply Subtype.ext;apply Subtype.ext
    change frobL ((c•x).1)=(frobP c•gMap x).1.1
    have hlhs:(c•x).1=algebraMap P L c*x.1:=by rw[Algebra.smul_def];rfl
    have hrhs:(frobP c•gMap x).1.1=algebraMap F L (algebraMap P F (frobP c))*frobL x.1:=by
     rw[Algebra.smul_def];rfl
    rw[hlhs,hrhs,map_mul,hfrob_compat, ←IsScalarTower.algebraMap_apply P F L]
   exact k7n frobP hfrobP_fin gMap hg_inj hg_smul
 · have:CharP F 0:=(hchar_F.trans hc0) ▸ ringChar.charP F
   have:CharZero F:=CharP.charP_to_charZero F
   have:Algebra.IsSeparable F L:=inferInstance
   exact IsIntegralClosure.finite P F L (integralClosure P L)
theorem k7i
  {C R:Type*} [Field C][IsAlgClosed C][CommRing R][IsDomain R][Algebra C R]
  [Algebra.FiniteType C R]
  (hnot_field:∃m:Ideal R,m.IsPrime∧m≠ ⊥)
  (hdim1:∀p:Ideal R,p.IsPrime→p≠ ⊥ → p.IsMaximal):
  ∃(ψ:RatFunc C →ₐ[C] FractionRing R),
   letI:Algebra (RatFunc C) (FractionRing R):=ψ.toRingHom.toAlgebra
   FiniteDimensional (RatFunc C) (FractionRing R) ∧
   Algebra.IsSeparable (RatFunc C) (FractionRing R):=by
 classical
 obtain⟨φ,hφ_inj,hφ_fin⟩:=k7f (C:=C) hnot_field hdim1
 let P:=Polynomial C
 let F:=RatFunc C
 let L:=FractionRing R
 let:Algebra P R:=φ.toRingHom.toAlgebra
 have hPR_fin:Module.Finite P R:=RingHom.finite_algebraMap.mp hφ_fin
 have hPR_int:Algebra.IsIntegral P R:=Algebra.IsIntegral.of_finite P R
 let φ_L:P →+* L:=(algebraMap R L).comp φ.toRingHom
 have hφ_L_inj:Function.Injective φ_L:=(IsFractionRing.injective R L).comp hφ_inj
 let φ_FL:F →+* L:=IsLocalization.lift (M:=nonZeroDivisors P) (g:=φ_L)
  (fun s=>isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ_L hφ_L_inj).mpr (nonZeroDivisors.ne_zero s.2)))
 let ψ₀:F →ₐ[C] L:=
  { φ_FL with
    commutes':=fun c=>by
     have h1:algebraMap C F c=algebraMap P F (Polynomial.C c):=rfl
     rw[h1]
     change φ_FL (algebraMap P F (Polynomial.C c))=algebraMap C L c
     rw[IsLocalization.lift_eq]
     change algebraMap R L (φ (Polynomial.C c))=algebraMap C L c
     rw[show Polynomial.C c=algebraMap C P c from rfl,φ.commutes,
      IsScalarTower.algebraMap_apply C R L] }
 let:Algebra F L:=ψ₀.toRingHom.toAlgebra
 have:IsScalarTower P F L:=IsScalarTower.of_algebraMap_eq fun a=>by
  rw[IsScalarTower.algebraMap_apply P R L]
  change φ_L a=φ_FL (algebraMap P F a)
  exact(IsLocalization.lift_eq _ a).symm
 have hFL_fin:FiniteDimensional F L:=by
  obtain⟨S,hS⟩:=Module.Finite.fg_top (R:=P) (M:=R)
  refine Module.Finite.of_fg_top ⟨S.image (algebraMap R L), ?_⟩
  rw[eq_top_iff];intro z _
  obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors R) z
  have hs_int:IsIntegral P s.1:=hPR_int.isIntegral s.1
  let g:=minpoly P s.1
  have hg_mon:g.Monic:=minpoly.monic hs_int
  have hg_eval:Polynomial.aeval s.1 g=0:=minpoly.aeval P s.1
  have hc0_ne0:g.coeff 0≠0:=by
   intro hc0
   obtain⟨q,hq⟩:=Polynomial.X_dvd_iff.mpr hc0
   have hq_mon:q.Monic:=by
    have h1:(Polynomial.X*q).Monic:=hq ▸ hg_mon
    rwa[Polynomial.Monic,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_X,one_mul] at h1
   have hq_eval:Polynomial.aeval s.1 q=0:=by
    have h1:s.1*Polynomial.aeval s.1 q=0:=by
     have:=congr_arg (Polynomial.aeval s.1) hq
     rw[hg_eval,map_mul,Polynomial.aeval_X] at this;exact this.symm
    exact(mul_eq_zero.mp h1).resolve_left (nonZeroDivisors.ne_zero s.2)
   have hdeg_le:g.degree≤q.degree:=minpoly.min P s.1 hq_mon hq_eval
   rw[Polynomial.degree_eq_natDegree hg_mon.ne_zero,Polynomial.degree_eq_natDegree hq_mon.ne_zero] at hdeg_le
   have hnat_le:g.natDegree≤q.natDegree:=WithBot.coe_le_coe.mp hdeg_le
   have hdeg_eq:g.natDegree=q.natDegree+1:=by
    have hq':g=Polynomial.X*q:=hq
    rw[hq',Polynomial.natDegree_X_mul hq_mon.ne_zero]
   omega
  let t:R:= -(∑i∈Finset.range g.natDegree,algebraMap P R (g.coeff (i+1))*s.1^i)
  have hst:s.1*t=algebraMap P R (g.coeff 0):=by
   have h1:Polynomial.aeval s.1 g =
     ∑i∈Finset.range (g.natDegree+1),algebraMap P R (g.coeff i)*s.1^i:=by
    rw[Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _=>by rw[Algebra.smul_def]
   rw[hg_eval,Finset.sum_range_succ'] at h1
   have hmul:s.1*(-t)= ∑i∈Finset.range g.natDegree,algebraMap P R (g.coeff (i+1))*s.1^(i+1):=by
    simp only[t,neg_neg,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _=>by rw[pow_succ];ring
   have hsum0:algebraMap P R (g.coeff 0)+s.1*(-t)=0:=by
    rw[hmul];simpa[add_comm] using h1.symm
   linear_combination -hsum0
  have hz_eq:z=(algebraMap P F (g.coeff 0))⁻¹•algebraMap R L (a*t):=by
   have hc0F:algebraMap P F (g.coeff 0)≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr hc0_ne0
   have hc0L:algebraMap F L (algebraMap P F (g.coeff 0))≠0:=
    (map_ne_zero_iff _ (algebraMap F L).injective).mpr hc0F
   apply mul_right_cancel₀ hc0L
   rw[Algebra.smul_def,mul_assoc,mul_comm (algebraMap R L (a*t)), ←mul_assoc,
    ←map_mul,inv_mul_cancel₀ hc0F,map_one,one_mul]
   rw[←IsScalarTower.algebraMap_apply P F L,IsScalarTower.algebraMap_apply P R L,
    ←hst,map_mul,map_mul, ←mul_assoc,hzs]
  rw[hz_eq]
  refine Submodule.smul_mem _ _ ?_
  have hat:a*t∈Submodule.span P (S:Set R):=hS ▸ Submodule.mem_top
  refine Submodule.span_induction (p:=fun y _=>algebraMap R L y∈Submodule.span F _) ?_ ?_ ?_ ?_ hat
  · intro y hy;exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
  · rw[map_zero];exact zero_mem _
  · intro y₁ y₂ _ _ h₁ h₂;rw[map_add];exact add_mem h₁ h₂
  · intro c y _ hy
    have:algebraMap R L (c•y)=(algebraMap P F c)•algebraMap R L y:=by
     rw[Algebra.smul_def,map_mul,Algebra.smul_def, ←IsScalarTower.algebraMap_apply P R L,
      IsScalarTower.algebraMap_apply P F L]
    rw[this];exact Submodule.smul_mem _ _ hy
 have hchar_F:ringChar F=ringChar C:=by
  have hinj:Function.Injective ((algebraMap P F).comp Polynomial.C):=
   (IsFractionRing.injective P F).comp Polynomial.C_injective
  apply ringChar.eq_iff.mpr
  refine⟨fun n=> ?_⟩
  rw[←ringChar.spec C n]
  exact⟨fun h=>hinj (by simpa using h),fun h=>by have h1:=congr_arg ((algebraMap P F).comp Polynomial.C) h;simpa using h1⟩
 rcases CharP.char_is_prime_or_zero C (ringChar C) with hp | hc0
 · set p:=ringChar C
   have:CharP C p:=ringChar.charP C
   have:CharP P p:=inferInstance
   have:CharP F p:=hchar_F ▸ ringChar.charP F
   have:CharP L p:=charP_of_injective_algebraMap (algebraMap F L).injective p
   have:ExpChar C p:=ExpChar.prime hp
   have:ExpChar P p:=ExpChar.prime hp
   have:ExpChar F p:=ExpChar.prime hp
   have:ExpChar L p:=ExpChar.prime hp
   let frobL:L →+* L:=frobenius L p
   let frobF:F →+* F:=frobenius F p
   let frobP:P →+* P:=frobenius P p
   let Lp:Subfield L:=frobL.fieldRange
   let Fp:Subfield F:=frobF.fieldRange
   have hFp_finrank:Module.finrank Fp F=p:=by
    let b:Fin p→F:=fun i=>(k7W C)^i.1
    have hlin:LinearIndependent Fp b:=by
     rw[Fintype.linearIndependent_iff]
     intro c hc
     have hex:∀i:Fin p, ∃a s:P,s≠0∧(c i).1=algebraMap P F (frobP a)/algebraMap P F (frobP s):=by
      intro i
      obtain⟨z,hz⟩:=(c i).2
      obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors P) z
      refine⟨a,s.1,nonZeroDivisors.ne_zero s.2, ?_⟩
      have hs0:algebraMap P F s.1≠0:=
       (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (nonZeroDivisors.ne_zero s.2)
      have h1:=congr_arg frobF hzs
      rw[map_mul,hz] at h1
      have hmap:∀u:P,frobF (algebraMap P F u)=algebraMap P F (frobP u):=fun u=>by
       simp[frobF,frobP,frobenius_def,map_pow]
      rw[hmap,hmap] at h1
      have hsp0:algebraMap P F (frobP s.1)≠0:=by
       rw[←hmap];exact(map_ne_zero_iff frobF frobF.injective).mpr hs0
      exact eq_div_of_mul_eq hsp0 h1
     choose a s hs0 hcs using hex
     let S_prod:P:= ∏j:Fin p,s j
     have hS0:S_prod≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>hs0 j
     let num:Fin p→ P:=fun i=>a i * ∏j∈Finset.univ.erase i,s j
     have hsum_P: ∑i:Fin p,frobP (num i)*Polynomial.X^i.1=0:=by
      apply IsFractionRing.injective P F
      rw[map_zero,map_sum]
      have hc': ∑i:Fin p,(c i).1*(k7W C)^i.1=0:=hc
      have hmul:=congr_arg (algebraMap P F (frobP S_prod) * ·) hc'
      simp only[mul_zero,Finset.mul_sum] at hmul
      rw[←hmul]
      refine Finset.sum_congr rfl fun i _=> ?_
      rw[map_mul,map_pow,hcs i]
      have hS_eq:S_prod=s i * ∏j∈Finset.univ.erase i,s j:=
       (Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i)).symm
      have hsi0:algebraMap P F (frobP (s i))≠0:=
       (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (pow_ne_zero p (hs0 i))
      have hnum_eq:frobP (num i)=frobP (a i)*frobP (∏j∈Finset.univ.erase i,s j):=
       map_mul frobP _ _
      rw[hnum_eq,map_mul,hS_eq,map_mul frobP,map_mul]
      field_simp [hsi0];rfl
     intro i
     apply Subtype.ext
     rw[hcs i]
     suffices ha0:a i=0 by simp[ha0]
     have hnum0:num i=0:=by
      ext k
      have hcoeff:((∑j:Fin p,frobP (num j)*Polynomial.X^j.1):Polynomial C).coeff (p*k+i.1)=0:=by
       rw[hsum_P,Polynomial.coeff_zero]
      rw[show((∑j:Fin p,frobP (num j)*Polynomial.X^j.1):Polynomial C).coeff (p*k+i.1) =
        ∑j:Fin p,((frobP (num j)*Polynomial.X^j.1):Polynomial C).coeff (p*k+i.1) from
       map_sum (Polynomial.lcoeff C (p*k+i.1)) _ _] at hcoeff
      have:Fact (Nat.Prime p):=⟨hp⟩
      have hcoeff_pow_p:∀(f:Polynomial C) (m:ℕ),
        (f^p).coeff m=if p∣m then (f.coeff (m/p))^p else 0:=by
       intro f;induction f using Polynomial.induction_on' with
       | add f₁ f₂ ih₁ ih₂=>
        intro m
        rw[add_pow_char,Polynomial.coeff_add,ih₁ m,ih₂ m,Polynomial.coeff_add]
        split_ifs
        · rw[add_pow_char]
        · simp
       | monomial r c=>
        intro m
        rw[Polynomial.monomial_pow,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
        by_cases h:r*p=m
        · subst h
          rw[ite_eq_left_iff.mpr (fun h'=>absurd (dvd_mul_left p r) h'),
           Nat.mul_div_cancel r hp.pos,Finsupp.single_eq_same,Finsupp.single_eq_same]
        · rw[Finsupp.single_eq_of_ne (Ne.symm h)]
          split_ifs with hdvd
          · by_cases hdiv:r=m/p
            · exact absurd (by rw[hdiv,Nat.div_mul_cancel hdvd]) h
            · rw[Finsupp.single_eq_of_ne (Ne.symm hdiv),zero_pow hp.ne_zero]
          · rfl
      have hsingle:∀j:Fin p,j≠i →
        ((frobP (num j)*Polynomial.X^j.1):Polynomial C).coeff (p*k+i.1)=0:=by
       intro j hji
       rw[Polynomial.coeff_mul_X_pow']
       split_ifs with hle
       · have hndvd:¬ p∣(p*k+i.1-j.1):=by
          intro hdvd
          have hmod:(p*k+i.1-j.1)%p=0:=Nat.mod_eq_zero_of_dvd hdvd
          have hlt1:i.1<p:=i.2
          have hlt2:j.1<p:=j.2
          have hne:i.1≠j.1:=fun h=>hji (Fin.ext h).symm
          by_cases hji_le:j.1≤ i.1
          · have heq:p*k+i.1-j.1=p*k+(i.1-j.1):=by omega
            rw[heq,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)] at hmod
            omega
          · have hk_pos:1≤k:=by
             by_contra hk0
             have hk0':k=0:=by omega
             rw[hk0',mul_zero,zero_add] at hle;omega
            have heq:p*k+i.1-j.1=p*(k-1)+(p+i.1-j.1):=by
             have hpk:p*k=p*(k-1)+p:=by
              conv_lhs=>rw[show k=(k-1)+1 from by omega,mul_add,mul_one]
             omega
            rw[heq,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)] at hmod
            omega
         change (num j^p).coeff (p*k+i.1-j.1)=0
         rw[hcoeff_pow_p,ite_eq_right_iff.mpr (fun h=>absurd h hndvd)]
       · rfl
      rw[Finset.sum_eq_single i (fun j _ hji=>hsingle j hji) (fun h=>absurd (Finset.mem_univ i) h)] at hcoeff
      rw[Polynomial.coeff_mul_X_pow] at hcoeff
      change (num i^p).coeff (p*k)=0 at hcoeff
      rw[hcoeff_pow_p,ite_eq_left_iff.mpr (fun h=>absurd (dvd_mul_right p k) h),
       Nat.mul_div_cancel_left k hp.pos] at hcoeff
      exact(pow_eq_zero_iff hp.ne_zero).mp hcoeff
     exact(mul_eq_zero.mp hnum0).resolve_right
      (Finset.prod_ne_zero_iff.mpr fun j hj=>hs0 j)
    have hspan:Submodule.span Fp (Set.range b)= ⊤ := by
     rw[eq_top_iff];intro z _
     obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors P) z
     have hs0:s.1≠0:=nonZeroDivisors.ne_zero s.2
     let num:P:=a*s.1^(p-1)
     have hnum_mem:algebraMap P F num∈Submodule.span Fp (Set.range b):=by
      induction num using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂=>rw[map_add];exact add_mem h₁ h₂
      | monomial n c=>
       obtain⟨r,hr⟩:=k7g hp.pos c
       have hmon:Polynomial.monomial n c =
         frobP (Polynomial.monomial (n/p) r)*Polynomial.X^(n%p):=by
        change Polynomial.monomial n c=(Polynomial.monomial (n/p) r)^p*Polynomial.X^(n%p)
        rw[Polynomial.monomial_pow,hr,Polynomial.monomial_mul_X_pow,
         mul_comm (n/p) p,Nat.div_add_mod]
       rw[hmon,map_mul,map_pow]
       have hcoef_mem:algebraMap P F (frobP (Polynomial.monomial (n/p) r))∈Fp:=
        ⟨algebraMap P F (Polynomial.monomial (n/p) r),by simp[frobF,frobP,frobenius_def,map_pow]⟩
       have hsm:algebraMap P F (frobP (Polynomial.monomial (n/p) r))*(algebraMap P F Polynomial.X)^(n%p) =
         (⟨algebraMap P F (frobP (Polynomial.monomial (n/p) r)),hcoef_mem⟩:Fp) •
          b ⟨n%p,Nat.mod_lt n hp.pos⟩:=rfl
       rw[hsm]
       exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n%p,Nat.mod_lt n hp.pos⟩,rfl⟩)
     have hs_mem:(algebraMap P F (frobP s.1))⁻¹∈Fp:=
      Fp.inv_mem ⟨algebraMap P F s.1,by simp[frobF,frobP,frobenius_def,map_pow]⟩
     have hz_eq:z=(⟨(algebraMap P F (frobP s.1))⁻¹,hs_mem⟩:Fp)•algebraMap P F num:=by
      have hsF0:algebraMap P F s.1≠0:=(map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr hs0
      have hspF0:algebraMap P F (frobP s.1)≠0:=by
       change algebraMap P F (s.1^p)≠0
       rw[map_pow];exact pow_ne_zero p hsF0
      apply mul_right_cancel₀ hspF0
      change z*algebraMap P F (frobP s.1)=(algebraMap P F (frobP s.1))⁻¹*algebraMap P F num*algebraMap P F (frobP s.1)
      rw[mul_comm ((algebraMap P F (frobP s.1))⁻¹),mul_assoc,inv_mul_cancel₀ hspF0,mul_one]
      change z*algebraMap P F (s.1^p)=algebraMap P F num
      rw[map_pow,show p=1+(p-1) from by have:=hp.pos;omega,
       pow_add,pow_one, ←mul_assoc,hzs,show num=a*s.1^(p-1) from rfl,map_mul,map_pow]
     rw[hz_eq]
     exact Submodule.smul_mem _ _ hnum_mem
    have hbasis:=Module.Basis.mk hlin (le_of_eq hspan.symm)
    rw[Module.finrank_eq_card_basis hbasis,Fintype.card_fin]
   have hLp_finrank:Module.finrank Lp L=p:=
    k7p p hp hFp_finrank
   have hne_top:Lp≠ ⊤ := fun htop=>by
    have h1':Module.finrank Lp L=1:=by
     let e:Lp ≃ₗ[Lp] L:=
      { toFun:=Subtype.val
        invFun:=fun x=>⟨x,htop ▸ trivial⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl
        map_add':=fun _ _=>rfl
        map_smul':=fun _ _=>rfl }
     rw[←e.finrank_eq,Module.finrank_self]
    have:=hp.two_le;omega
   obtain⟨t,ht_not_Lp⟩:∃t:L,t∉Lp:=by
    by_contra h;push Not at h
    exact hne_top (eq_top_iff.mpr fun x _=>h x)
   have ht_trans:Function.Injective (Polynomial.aeval (R:=C) t):=by
    rw[RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
    intro f hf
    rw[RingHom.mem_ker] at hf
    by_contra hf0
    rw[Ideal.mem_bot] at hf0
    have ht_int:IsIntegral C t:=⟨f*Polynomial.C (f.leadingCoeff)⁻¹,
     Polynomial.monic_mul_leadingCoeff_inv hf0,by
      change Polynomial.aeval t _=0
      rw[map_mul,hf,zero_mul]⟩
    have hmin_deg:(minpoly C t).natDegree=1:=
     Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible ht_int))
    have hmin_eq:minpoly C t=Polynomial.X+Polynomial.C ((minpoly C t).coeff 0):=by
     ext n;rcases n with _ | _ | n
     · simp
     · rw[Polynomial.coeff_add,Polynomial.coeff_X_one,Polynomial.coeff_C_succ,add_zero]
       have:(minpoly C t).coeff (minpoly C t).natDegree=1:=minpoly.monic ht_int
       rwa[hmin_deg] at this
     · simp only[Polynomial.coeff_add,Polynomial.coeff_X,Polynomial.coeff_C_succ,add_zero]
       rw[ite_eq_right_iff.mpr (by omega)]
       exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have heval:=minpoly.aeval C t
    rw[hmin_eq,map_add,Polynomial.aeval_X,Polynomial.aeval_C] at heval
    have ht_C:t=algebraMap C L (-((minpoly C t).coeff 0)):=by
     rw[map_neg];exact eq_neg_of_add_eq_zero_left heval
    obtain⟨a,ha⟩:=k7g hp.pos (-((minpoly C t).coeff 0))
    apply ht_not_Lp
    refine⟨algebraMap C L a, ?_⟩
    change (algebraMap C L a)^p=t
    rw[←map_pow,ha, ←ht_C]
   let evP:P →+* L:=(Polynomial.aeval (R:=C) t).toRingHom
   let ψ_ring:F →+* L:=IsLocalization.lift (M:=nonZeroDivisors P) (g:=evP)
    (fun s=>isUnit_iff_ne_zero.mpr ((map_ne_zero_iff evP ht_trans).mpr (nonZeroDivisors.ne_zero s.2)))
   let ψ:F →ₐ[C] L:=
    { ψ_ring with
      commutes':=fun c=>by
       change ψ_ring (algebraMap P F (Polynomial.C c))=algebraMap C L c
       rw[IsLocalization.lift_eq];exact Polynomial.aeval_C t c }
   have hψ_X:ψ (k7W C)=t:=by
    change ψ_ring (algebraMap P F Polynomial.X)=t
    rw[IsLocalization.lift_eq];exact Polynomial.aeval_X t
   have hL_fin_ψ: @FiniteDimensional F L _ _ ψ.toRingHom.toAlgebra.toModule:=
    k7l ψ₀ ψ hFL_fin
   refine⟨ψ,hL_fin_ψ, ?_⟩
   exact @k7w F L _ _ ψ.toRingHom.toAlgebra hL_fin_ψ
    p hp _ _ _ hLp_finrank (k7W C) (hψ_X.symm ▸ ht_not_Lp)
 ·
  refine⟨ψ₀,hFL_fin, ?_⟩
  have:CharP F 0:=(hchar_F.trans hc0) ▸ ringChar.charP F
  have:CharZero F:=CharP.charP_to_charZero F
  exact inferInstance
end SurfaceLocalHelpers
section ProjModelSection
open scoped Classical
lemma k7D{C K:Type*} [Field C][Field K][Algebra C K]
  {A:Subalgebra C K}{p q:Ideal A} [p.IsPrime] [q.IsPrime](h:p=q):
  k7A A p=k7A A q:=by
 subst h;rfl
lemma k7Z{C R₁ R₂:Type*} [Field C]
  [CommRing R₁][IsLocalRing R₁][Algebra C R₁]
  [CommRing R₂][IsLocalRing R₂][Algebra C R₂]
  (e:R₁ ≃ₐ[C] R₂)(c:C):
  IsLocalRing.ResidueField.mapEquiv e.toRingEquiv (algebraMap C (ResidueField R₁) c) =
   algebraMap C (ResidueField R₂) c:=by
 change IsLocalRing.ResidueField.mapEquiv e.toRingEquiv
  (IsLocalRing.residue R₁ (algebraMap C R₁ c)) =
  IsLocalRing.residue R₂ (algebraMap C R₂ c)
 rw[IsLocalRing.ResidueField.mapEquiv_apply,IsLocalRing.ResidueField.map_residue]
 congr 1;exact e.commutes c
noncomputable def k6R{R:Type*} [CommRing R][IsDomain R][IsDiscreteValuationRing R]
  (a:R):ℕ:=
 if ha:a=0 then 0
 else (IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha
  (IsDiscreteValuationRing.exists_irreducible R).choose_spec).choose
lemma k6X{R:Type*} [CommRing R][IsDomain R][IsDiscreteValuationRing R]
  {a:R}(ha:a≠0):
  ∃u:Rˣ,a=u*(IsDiscreteValuationRing.exists_irreducible R).choose^k6R a:=by
 unfold k6R
 split_ifs with h0
 · exact absurd h0 ha
 · exact(IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha
    (IsDiscreteValuationRing.exists_irreducible R).choose_spec).choose_spec
lemma k6S{R:Type*} [CommRing R][IsDomain R]
  [IsDiscreteValuationRing R]{a:R}(n:ℕ)(u:Rˣ)
  (h:a=u*(IsDiscreteValuationRing.exists_irreducible R).choose^n):
  k6R a=n:=by
 set ϖ:=(IsDiscreteValuationRing.exists_irreducible R).choose
 have hϖ:Irreducible ϖ:=(IsDiscreteValuationRing.exists_irreducible R).choose_spec
 have ha0:a≠0:=by rw[h];exact mul_ne_zero u.ne_zero (pow_ne_zero n hϖ.ne_zero)
 obtain⟨v,hv⟩:=k6X ha0
 have heq:(v:R)*ϖ^k6R a=(u:R)*ϖ^n:=hv.symm.trans h
 by_contra hne
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · have hsub:(v:R)=(u:R)*ϖ^(n-k6R a):=by
    apply mul_right_cancel₀ (pow_ne_zero (k6R a) hϖ.ne_zero)
    rw[heq,mul_assoc, ←pow_add,Nat.sub_add_cancel hlt.le]
   have hϖ_dvd:ϖ∣(v:R):=by
    rw[hsub,show n-k6R a=(n-k6R a-1)+1 from by omega,pow_succ]
    exact⟨(u:R)*ϖ^(n-k6R a-1),by ring⟩
   exact hϖ.not_isUnit (isUnit_of_dvd_unit hϖ_dvd v.isUnit)
 · have hsub:(u:R)=(v:R)*ϖ^(k6R a-n):=by
    apply mul_right_cancel₀ (pow_ne_zero n hϖ.ne_zero)
    rw[←heq,mul_assoc, ←pow_add,Nat.sub_add_cancel hgt.le]
   have hϖ_dvd:ϖ∣(u:R):=by
    rw[hsub,show k6R a-n=(k6R a-n-1)+1 from by omega,pow_succ]
    exact⟨(v:R)*ϖ^(k6R a-n-1),by ring⟩
   exact hϖ.not_isUnit (isUnit_of_dvd_unit hϖ_dvd u.isUnit)
lemma k6U{R:Type*} [CommRing R][IsDomain R][IsDiscreteValuationRing R]
  {a b:R}(ha:a≠0)(hb:b≠0):
  k6R (a*b)=k6R a+k6R b:=by
 obtain⟨u,hu⟩:=k6X ha
 obtain⟨v,hv⟩:=k6X hb
 refine k6S (k6R a+k6R b) (u*v) ?_
 conv_lhs=>rw[hu,hv]
 rw[Units.val_mul,pow_add];ring
lemma k6V{R:Type*} [CommRing R][IsDomain R][IsDiscreteValuationRing R]:
  k6R (1:R)=0:=
 k6S 0 1 (by simp)
lemma k6T{R:Type*} [CommRing R][IsDomain R]
  [IsDiscreteValuationRing R]{a:R}(ha:a≠0):
  k6R a=0↔IsUnit a:=by
 constructor
 · intro h0
   obtain⟨u,hu⟩:=k6X ha
   rw[h0,pow_zero,mul_one] at hu
   rw[hu];exact u.isUnit
 · intro hu
   exact k6S 0 hu.unit (by simp)
lemma k6W{R:Type*} [CommRing R][IsDomain R]
  [IsDiscreteValuationRing R]{a:R}(ha:a≠0):
  0<k6R a↔a∈maximalIdeal R:=by
 rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff, ←k6T ha]
 omega
noncomputable def k6Q{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K](f:K):ℤ:=
 if _hf:f=0 then 0
 else
  let p:=(IsLocalization.surj (nonZeroDivisors R) f).choose
  (k6R p.1:ℤ)-(k6R p.2.1:ℤ)
lemma k68{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]:
  k6Q R 0=0:=by simp[k6Q]
lemma k60{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]
  {a b:R}(ha:a≠0)(hb:b≠0):
  k6Q R (a.1/b.1)=(k6R a:ℤ)-(k6R b:ℤ):=by
 have ha1:a.1≠0:=fun h=>ha (Subtype.ext h)
 have hb1:b.1≠0:=fun h=>hb (Subtype.ext h)
 have hf:a.1/b.1≠0:=div_ne_zero ha1 hb1
 unfold k6Q
 rw[dite_eq_right_iff.mpr fun h=>absurd h hf]
 set p:=(IsLocalization.surj (nonZeroDivisors R) (a.1/b.1)).choose
 have hp:(a.1/b.1)*p.2.1.1=p.1.1:=
  (IsLocalization.surj (nonZeroDivisors R) (a.1/b.1)).choose_spec
 have hp2:p.2.1≠0:=nonZeroDivisors.ne_zero p.2.2
 have hp1:p.1≠0:=fun h0=>by
  have hp1':p.1.1=0:=congr_arg Subtype.val h0
  rw[hp1'] at hp
  exact mul_ne_zero hf (fun h=>hp2 (Subtype.ext h)) hp
 have heq:a*p.2.1=p.1*b:=Subtype.ext (by
  change a.1*p.2.1.1=p.1.1*b.1
  have h1:=congr_arg (· * b.1) hp
  rw[mul_right_comm,div_mul_cancel₀ _ hb1] at h1
  exact h1)
 have hord:=congr_arg k6R heq
 rw[k6U ha hp2,k6U hp1 hb] at hord
 dsimp only
 omega
lemma k65{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]
  {a:R}(ha:a≠0):
  k6Q R a.1=(k6R a:ℤ):=by
 have h:=k60 R ha (one_ne_zero:(1:R)≠0)
 simpa[k6V] using h
lemma k66{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]:
  k6Q R 1=0:=by
 have h:=k65 R (one_ne_zero:(1:R)≠0)
 simpa[k6V] using h
lemma k63{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]
  {f g:K}(hf:f≠0)(hg:g≠0):
  k6Q R (f*g)=k6Q R f+k6Q R g:=by
 obtain⟨⟨a₁,b₁⟩,h₁⟩:=IsLocalization.surj (nonZeroDivisors R) f
 obtain⟨⟨a₂,b₂⟩,h₂⟩:=IsLocalization.surj (nonZeroDivisors R) g
 have hb₁:b₁.1≠0:=nonZeroDivisors.ne_zero b₁.2
 have hb₂:b₂.1≠0:=nonZeroDivisors.ne_zero b₂.2
 have hf_eq:f=a₁.1/b₁.1:=eq_div_of_mul_eq (fun h=>hb₁ (Subtype.ext h)) h₁
 have hg_eq:g=a₂.1/b₂.1:=eq_div_of_mul_eq (fun h=>hb₂ (Subtype.ext h)) h₂
 have ha₁:a₁≠0:=fun h=>hf (by rw[hf_eq,show a₁.1=0 from congr_arg Subtype.val h,zero_div])
 have ha₂:a₂≠0:=fun h=>hg (by rw[hg_eq,show a₂.1=0 from congr_arg Subtype.val h,zero_div])
 have hfg:f*g=(a₁*a₂).1/(b₁.1*b₂.1).1:=by
  rw[hf_eq,hg_eq];push_cast;ring
 rw[hfg,k60 R (mul_ne_zero ha₁ ha₂) (mul_ne_zero hb₁ hb₂),
  hf_eq,hg_eq,k60 R ha₁ hb₁,k60 R ha₂ hb₂,
  k6U ha₁ ha₂,k6U hb₁ hb₂]
 push_cast;ring
lemma k62{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K](f:K):
  k6Q R f⁻¹= -k6Q R f:=by
 by_cases hf:f=0
 · subst hf;simp[k68]
 · have h:=k63 R hf (inv_ne_zero hf)
   rw[mul_inv_cancel₀ hf,k66] at h
   omega
lemma k6Z{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]
  {f g:K}(hf:f≠0)(hg:g≠0):
  k6Q R (f/g)=k6Q R f-k6Q R g:=by
 rw[div_eq_mul_inv,k63 R hf (inv_ne_zero hg),k62];ring
lemma k64{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]
  {f:K}(hf:f≠0):
  0≤k6Q R f↔f∈R:=by
 constructor
 · intro hnn
   obtain⟨⟨a,b⟩,hab⟩:=IsLocalization.surj (nonZeroDivisors R) f
   have hb:b.1≠0:=nonZeroDivisors.ne_zero b.2
   have hf_eq:f=a.1/b.1:=eq_div_of_mul_eq (fun h=>hb (Subtype.ext h)) hab
   have ha:a≠0:=fun h=>hf (by rw[hf_eq,show a.1=0 from congr_arg Subtype.val h,zero_div])
   rw[hf_eq,k60 R ha hb] at hnn
   have hle:k6R b.1≤k6R a:=by omega
   obtain⟨ua,hua⟩:=k6X ha
   obtain⟨ub,hub⟩:=k6X hb
   set ϖ:=(IsDiscreteValuationRing.exists_irreducible R).choose
   have hϖ:Irreducible ϖ:=(IsDiscreteValuationRing.exists_irreducible R).choose_spec
   let q:R:=(ua:R)*(ub⁻¹:Rˣ)*ϖ^(k6R a-k6R b.1)
   have hq_eq:f=q.1:=by
    have hb1:b.1.1≠0:=fun h=>hb (Subtype.ext h)
    have hab':f*b.1.1=a.1:=hab
    apply mul_right_cancel₀ hb1
    rw[hab']
    change a.1=(q*b.1).1
    congr 1
    rw[hua,hub]
    dsimp only[q]
    have hpow:ϖ^(k6R a-k6R b.1)*ϖ^k6R b.1=ϖ^k6R a:=by
     rw[←pow_add,Nat.sub_add_cancel hle]
    calc (ua:R)*ϖ^k6R a
      = (ua:R)*(ϖ^(k6R a-k6R b.1)*ϖ^k6R b.1):=by rw[hpow]
     _=(ua:R)*(ub⁻¹:Rˣ)*ϖ^(k6R a-k6R b.1)*((ub:R)*ϖ^k6R b.1):=by
      have:((ub⁻¹:Rˣ):R)*(ub:R)=1:=by
       rw[←Units.val_mul,inv_mul_cancel,Units.val_one]
      calc (ua:R)*(ϖ^(k6R a-k6R b.1)*ϖ^k6R b.1)
        = (ua:R)*1*ϖ^(k6R a-k6R b.1)*ϖ^k6R b.1:=by ring
       _=(ua:R)*(((ub⁻¹:Rˣ):R)*(ub:R))*ϖ^(k6R a-k6R b.1)*ϖ^k6R b.1:=by rw[this]
       _=_:=by ring
   exact hq_eq ▸ q.2
 · intro hfR
   have ha0:(⟨f,hfR⟩:R)≠0:=fun h=>hf (congr_arg Subtype.val h)
   rw[show f=(⟨f,hfR⟩:R).1 from rfl,k65 R ha0]
   exact Nat.cast_nonneg _
lemma k67{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]
  {f:K}(hf:f≠0):
  0<k6Q R f↔ ∃h:f∈R,(⟨f,h⟩:R)∈maximalIdeal R:=by
 constructor
 · intro hpos
   have hfR:f∈R:=(k64 R hf).mp hpos.le
   refine⟨hfR, ?_⟩
   have ha0:(⟨f,hfR⟩:R)≠0:=fun h=>hf (congr_arg Subtype.val h)
   rw[show f=(⟨f,hfR⟩:R).1 from rfl,k65 R ha0] at hpos
   exact(k6W ha0).mp (by omega)
 · rintro ⟨hfR,hmem⟩
   have ha0:(⟨f,hfR⟩:R)≠0:=fun h=>hf (congr_arg Subtype.val h)
   rw[show f=(⟨f,hfR⟩:R).1 from rfl,k65 R ha0]
   exact Nat.cast_pos.mpr ((k6W ha0).mpr hmem)
lemma k61{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]
  {f:K}(hf:f≠0):
  k6Q R f=0↔ ∃h:f∈R,IsUnit (⟨f,h⟩:R):=by
 constructor
 · intro h0
   have hfR:f∈R:=(k64 R hf).mp h0.ge
   refine⟨hfR, ?_⟩
   have ha0:(⟨f,hfR⟩:R)≠0:=fun h=>hf (congr_arg Subtype.val h)
   rw[show f=(⟨f,hfR⟩:R).1 from rfl,k65 R ha0] at h0
   exact(k6T ha0).mp (by omega)
 · rintro ⟨hfR,hu⟩
   have ha0:(⟨f,hfR⟩:R)≠0:=fun h=>hf (congr_arg Subtype.val h)
   rw[show f=(⟨f,hfR⟩:R).1 from rfl,k65 R ha0]
   exact_mod_cast (k6T ha0).mpr hu
lemma k6Y{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]
  {f g:K}(hf:f≠0)(hg:g≠0)(hfg:f+g≠0):
  min (k6Q R f) (k6Q R g)≤k6Q R (f+g):=by
 rcases le_total (k6Q R f) (k6Q R g) with hle | hle
 · rw[min_eq_left hle]
   have hdiv_mem:g/f∈R:=(k64 R (div_ne_zero hg hf)).mp (by
    rw[k6Z R hg hf];omega)
   have hsum_mem:1+g/f∈R:=R.add_mem R.one_mem hdiv_mem
   have hsum_ne:1+g/f≠0:=fun h0=>hfg (by
    have:=congr_arg (f * ·) h0
    rw[mul_add,mul_one,mul_div_cancel₀ _ hf,mul_zero] at this
    exact this)
   have hnn:=(k64 R hsum_ne).mpr hsum_mem
   have heq:f+g=f*(1+g/f):=by field_simp [hf]
   rw[heq,k63 R hf hsum_ne];omega
 · rw[min_eq_right hle]
   have hdiv_mem:f/g∈R:=(k64 R (div_ne_zero hf hg)).mp (by
    rw[k6Z R hf hg];omega)
   have hsum_mem:f/g+1∈R:=R.add_mem hdiv_mem R.one_mem
   have hsum_ne:f/g+1≠0:=fun h0=>hfg (by
    have:=congr_arg (· * g) h0
    rw[add_mul,one_mul,div_mul_cancel₀ _ hg,zero_mul] at this
    exact this)
   have hnn:=(k64 R hsum_ne).mpr hsum_mem
   have heq:f+g=(f/g+1)*g:=by field_simp [hg]
   rw[heq,k63 R hsum_ne hg];omega
def k69{C K:Type*} [Field C][Field K][Algebra C K]
  (R:Subalgebra C K)[IsDiscreteValuationRing R][IsFractionRing R K]:ValuationSubring K:=
 ValuationSubring.ofSubring R.toSubring fun x=>by
  by_cases hx:x=0
  · left;rw[hx];exact R.zero_mem
  · rcases le_total 0 (k6Q R x) with h | h
    · left;exact(k64 R hx).mp h
    · right;exact(k64 R (inv_ne_zero hx)).mp (by rw[k62];omega)
structure ProjModel(C K:Type*) [Field C] [Field K] [Algebra C K] where
 k7N:ℕ
 coords:Fin (k7N+1)→K
 k6P:∀i,coords i≠0
 k7u:
  IsFractionRing (Algebra.adjoin C (Set.range fun i=>coords i/coords 0)) K
namespace ProjModel
variable{C K:Type*} [Field C][Field K][Algebra C K]
def k6K(S:ProjModel C K)(j:Fin (S.k7N+1)):Subalgebra C K:=
 Algebra.adjoin C (Set.range fun i=>S.coords i/S.coords j)
lemma k7X(S:ProjModel C K)(i j:Fin (S.k7N+1)):
  S.coords i/S.coords j∈S.k6K j:=
 Algebra.subset_adjoin ⟨i,rfl⟩
lemma k6L(S:ProjModel C K)(j:Fin (S.k7N+1)):
  Algebra.FiniteType C (S.k6K j):=
 Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
lemma k6N(S:ProjModel C K)(j:Fin (S.k7N+1)):
  IsNoetherianRing (S.k6K j):=by
 have:Algebra.FiniteType C (S.k6K j):=S.k6L j
 exact Algebra.FiniteType.isNoetherianRing C (S.k6K j)
lemma k7h(S:ProjModel C K)
  (j₁ j₂:Fin (S.k7N+1)){y:K}(hy:y∈S.k6K j₁):
  ∃n:ℕ,(S.coords j₁/S.coords j₂)^n*y∈S.k6K j₂:=by
 refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
 · rintro _ ⟨i,rfl⟩
   refine⟨1, ?_⟩
   rw[pow_one,show S.coords j₁/S.coords j₂*(S.coords i/S.coords j₁) =
     S.coords i/S.coords j₂ from by field_simp [S.k6P j₁,S.k6P j₂]]
   exact S.k7X i j₂
 · intro c
   exact⟨0,by rw[pow_zero,one_mul];exact(S.k6K j₂).algebraMap_mem c⟩
 · rintro x y _ _ ⟨n₁,h₁⟩ ⟨n₂,h₂⟩
   refine⟨max n₁ n₂, ?_⟩
   rw[mul_add]
   have hstep:∀(m k:ℕ) (z:K),m≤k →
     (S.coords j₁/S.coords j₂)^m*z∈S.k6K j₂ →
     (S.coords j₁/S.coords j₂)^k*z∈S.k6K j₂:=by
    intro m k z hle hz
    have hpow:(S.coords j₁/S.coords j₂)^k*z =
      (S.coords j₁/S.coords j₂)^(k-m)*((S.coords j₁/S.coords j₂)^m*z):=by
     rw[←mul_assoc, ←pow_add,Nat.sub_add_cancel hle]
    rw[hpow]
    exact(S.k6K j₂).mul_mem
     ((S.k6K j₂).pow_mem (S.k7X j₁ j₂) _) hz
   exact(S.k6K j₂).add_mem (hstep n₁ _ x (le_max_left _ _) h₁)
    (hstep n₂ _ y (le_max_right _ _) h₂)
 · rintro x y _ _ ⟨n₁,h₁⟩ ⟨n₂,h₂⟩
   refine⟨n₁+n₂, ?_⟩
   have hmul:(S.coords j₁/S.coords j₂)^(n₁+n₂)*(x*y) =
     ((S.coords j₁/S.coords j₂)^n₁*x)*((S.coords j₁/S.coords j₂)^n₂*y):=by
    rw[pow_add];ring
   rw[hmul]
   exact(S.k6K j₂).mul_mem h₁ h₂
lemma k6M(S:ProjModel C K)(j:Fin (S.k7N+1)):
  IsFractionRing (S.k6K j) K:=by
 have:IsFractionRing (S.k6K 0) K:=S.k7u
 let t:K:=S.coords 0/S.coords j
 have ht0:t≠0:=div_ne_zero (S.k6P 0) (S.k6P j)
 have ht_mem:t∈S.k6K j:=S.k7X 0 j
 refine⟨⟨?_, ?_, ?_⟩⟩
 · intro s
   exact isUnit_iff_ne_zero.mpr fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
 · intro z
   obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors (S.k6K 0)) z
   obtain⟨n₁,hn₁⟩:=S.k7h 0 j a.2
   obtain⟨n₂,hn₂⟩:=S.k7h 0 j s.1.2
   set N:=max n₁ n₂
   have hstep:∀(m:ℕ) (y:K),m≤N→t^m*y∈S.k6K j →
     t^N*y∈S.k6K j:=fun m y hle hy=>by
    have:t^N*y=t^(N-m)*(t^m*y):=by
     rw[←mul_assoc, ←pow_add,Nat.sub_add_cancel hle]
    rw[this]
    exact(S.k6K j).mul_mem ((S.k6K j).pow_mem ht_mem _) hy
   have ha':t^N*a.1∈S.k6K j:=hstep n₁ a.1 (le_max_left _ _) hn₁
   have hs':t^N*s.1.1∈S.k6K j:=hstep n₂ s.1.1 (le_max_right _ _) hn₂
   have hs'_nzd:(⟨t^N*s.1.1,hs'⟩:S.k6K j)∈nonZeroDivisors (S.k6K j):=
    mem_nonZeroDivisors_of_ne_zero fun h0=>by
     have h1:t^N*s.1.1=0:=congr_arg Subtype.val h0
     have hs0:s.1.1≠0:=fun h=>nonZeroDivisors.ne_zero s.2 (Subtype.ext h)
     exact mul_ne_zero (pow_ne_zero N ht0) hs0 h1
   refine⟨(⟨t^N*a.1,ha'⟩,⟨⟨t^N*s.1.1,hs'⟩,hs'_nzd⟩), ?_⟩
   change z*(t^N*s.1.1)=t^N*a.1
   have hzs':z*s.1.1=a.1:=hzs
   calc z*(t^N*s.1.1)=t^N*(z*s.1.1):=by ring
    _=t^N*a.1:=by rw[hzs']
 · intro x y h
   exact⟨1,by simp[Subtype.ext h]⟩
lemma k7C(S:ProjModel C K)
  (j₁ j₂:Fin (S.k7N+1))(p₁:Ideal (S.k6K j₁)) [p₁.IsPrime]
  (hnot:(⟨S.coords j₂/S.coords j₁,S.k7X j₂ j₁⟩:S.k6K j₁)∉p₁):
  ∃(hle:S.k6K j₂≤k7A (S.k6K j₁) p₁),
   letI:IsLocalRing (k7A (S.k6K j₁) p₁):=
    k7G (S.k6K j₁) p₁
   let p₂:Ideal (S.k6K j₂):=
    (maximalIdeal (k7A (S.k6K j₁) p₁)).comap
     (Subalgebra.inclusion hle).toRingHom
   p₂.IsPrime∧k7A (S.k6K j₂) p₂=k7A (S.k6K j₁) p₁:=by
 let A₁:=S.k6K j₁
 let A₂:=S.k6K j₂
 let O₁:=k7A A₁ p₁
 have:IsLocalRing O₁:=k7G A₁ p₁
 have hle:A₂≤O₁:=by
  rw[show A₂=Algebra.adjoin C (Set.range fun i=>S.coords i/S.coords j₂) from rfl,
   Algebra.adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  refine⟨⟨S.coords i/S.coords j₁,S.k7X i j₁⟩,
   ⟨S.coords j₂/S.coords j₁,S.k7X j₂ j₁⟩,hnot, ?_⟩
  field_simp [S.k6P j₁,S.k6P j₂]
 let p₂:Ideal A₂:=(maximalIdeal O₁).comap (Subalgebra.inclusion hle).toRingHom
 have hp₂:p₂.IsPrime:=Ideal.IsPrime.comap _
 refine⟨hle,hp₂, ?_⟩
 apply le_antisymm
 · rintro x ⟨a,s,hs,rfl⟩
   have hs_unit:IsUnit (⟨s.1,hle s.2⟩:O₁):=by
    by_contra hnu
    exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
   obtain⟨u,hu⟩:=hs_unit
   have hinv:s.1⁻¹∈O₁:=by
    have hprod:s.1*(u⁻¹:O₁ˣ).1.1=1:=by
     have h1:(⟨s.1,hle s.2⟩:O₁)*(u⁻¹:O₁ˣ).1=1:=by
      rw[←hu];exact Units.mul_inv u
     exact congr_arg (fun z:O₁=>z.1) h1
    have hs0:s.1≠0:=fun h0=>by rw[h0,zero_mul] at hprod;exact zero_ne_one hprod
    have heq:s.1⁻¹=(u⁻¹:O₁ˣ).1.1:=by
     apply mul_left_cancel₀ hs0
     rw[mul_inv_cancel₀ hs0,hprod]
    exact heq ▸ (u⁻¹:O₁ˣ).1.2
   rw[div_eq_mul_inv]
   exact O₁.mul_mem (hle a.2) hinv
 ·
  have ht_not:(⟨S.coords j₁/S.coords j₂,S.k7X j₁ j₂⟩:A₂)∉p₂:=by
   intro ht_mem
   have hnu:¬ IsUnit (⟨S.coords j₁/S.coords j₂,hle (S.k7X j₁ j₂)⟩:O₁):=
    (IsLocalRing.mem_maximalIdeal _).mp ht_mem
   apply hnu
   refine isUnit_iff_exists_inv.mpr ⟨⟨S.coords j₂/S.coords j₁,
    k7z A₁ p₁ (S.k7X j₂ j₁)⟩,Subtype.ext ?_⟩
   change (S.coords j₁/S.coords j₂)*(S.coords j₂/S.coords j₁)=1
   field_simp [S.k6P j₁,S.k6P j₂]
  have hA₁_le:A₁≤k7A A₂ p₂:=by
   rw[show A₁=Algebra.adjoin C (Set.range fun i=>S.coords i/S.coords j₁) from rfl,
    Algebra.adjoin_le_iff]
   rintro _ ⟨i,rfl⟩
   refine⟨⟨S.coords i/S.coords j₂,S.k7X i j₂⟩,
    ⟨S.coords j₁/S.coords j₂,S.k7X j₁ j₂⟩,ht_not, ?_⟩
   field_simp [S.k6P j₁,S.k6P j₂]
  rintro x ⟨a,s,hs,rfl⟩
  obtain⟨n,hn⟩:=S.k7h j₁ j₂ s.2
  let tA₂:A₂:=⟨S.coords j₁/S.coords j₂,S.k7X j₁ j₂⟩
  let tsA₂:A₂:=⟨(S.coords j₁/S.coords j₂)^n*s.1,hn⟩
  have hts_not:tsA₂∉p₂:=by
   intro hmem
   have hnu:¬ IsUnit (⟨tsA₂.1,hle tsA₂.2⟩:O₁):=
    (IsLocalRing.mem_maximalIdeal _).mp hmem
   apply hnu
   have hs_u:IsUnit (⟨s.1,k7z A₁ p₁ s.2⟩:O₁):=by
    by_contra h
    exact hs ((k7L A₁ p₁ s).mpr h)
   have ht_u:IsUnit (⟨tA₂.1,hle tA₂.2⟩:O₁):=by
    by_contra h
    exact ht_not ((IsLocalRing.mem_maximalIdeal _).mpr h)
   have hprod_eq:(⟨tsA₂.1,hle tsA₂.2⟩:O₁) =
     (⟨tA₂.1,hle tA₂.2⟩:O₁)^n*⟨s.1,k7z A₁ p₁ s.2⟩:=
    Subtype.ext (by simp[tsA₂,tA₂])
   rw[hprod_eq]
   exact(ht_u.pow n).mul hs_u
  have hsinv:s.1⁻¹∈k7A A₂ p₂:=by
   refine⟨tA₂^n,tsA₂,hts_not, ?_⟩
   have ht0:S.coords j₁/S.coords j₂≠0:=
    div_ne_zero (S.k6P j₁) (S.k6P j₂)
   have hs0:s.1≠0:=fun h0=>hs (by
    have:s=0:=Subtype.ext h0;rw[this];exact p₁.zero_mem)
   change s.1⁻¹=(S.coords j₁/S.coords j₂)^n/((S.coords j₁/S.coords j₂)^n*s.1)
   field_simp [ht0,hs0]
  rw[div_eq_mul_inv]
  exact(k7A A₂ p₂).mul_mem (hA₁_le a.2) hsinv
def k6F(S:ProjModel C K)(O:Subalgebra C K):Prop:=
 ∃(j:Fin (S.k7N+1)) (m:Ideal (S.k6K j)) (hm:m.IsMaximal),
  O= @k7A C K _ _ _ (S.k6K j) m hm.isPrime
def k6E(S:ProjModel C K):Type _:=
 { O:Subalgebra C K // S.k6F O }
def k6H(S:ProjModel C K)(O:Subalgebra C K):Prop:=
 ∃(j:Fin (S.k7N+1)) (p:Ideal (S.k6K j)) (hp:p.IsPrime),
  p≠ ⊥ ∧ ¬ p.IsMaximal∧O= @k7A C K _ _ _ (S.k6K j) p hp
def gfg(S:ProjModel C K):Type _:=
 { O:Subalgebra C K // S.k6H O }
def k6E.k7O{S:ProjModel C K}(P:k6E S)(D:gfg S):Prop:=
 P.1≤D.1
instance k6E.instIsLocalRing {S:ProjModel C K} (P:k6E S):IsLocalRing P.1:=by
 obtain⟨j,m,hm,hO⟩:=P.2
 rw[hO]
 exact @k7G C K _ _ _ (S.k6K j) m hm.isPrime
instance k6E.instIsNoetherianRing {S:ProjModel C K} (P:k6E S):
  IsNoetherianRing P.1:=by
 obtain⟨j,m,hm,hO⟩:=P.2
 have:IsNoetherianRing (S.k6K j):=S.k6N j
 rw[hO]
 exact @k7I C K _ _ _ (S.k6K j) _ m hm.isPrime
instance k6E.instIsFractionRing {S:ProjModel C K} (P:k6E S):
  IsFractionRing P.1 K:=by
 obtain⟨j,m,hm,hO⟩:=P.2
 have:IsFractionRing (S.k6K j) K:=S.k6M j
 rw[hO]
 exact @k7F C K _ _ _ (S.k6K j) _ m hm.isPrime
instance gfg.instIsLocalRing {S:ProjModel C K} (D:gfg S):IsLocalRing D.1:=by
 obtain⟨j,p,hp,_,_,hO⟩:=D.2
 rw[hO]
 exact @k7G C K _ _ _ (S.k6K j) p hp
instance gfg.instIsNoetherianRing {S:ProjModel C K} (D:gfg S):
  IsNoetherianRing D.1:=by
 obtain⟨j,p,hp,_,_,hO⟩:=D.2
 have:IsNoetherianRing (S.k6K j):=S.k6N j
 rw[hO]
 exact @k7I C K _ _ _ (S.k6K j) _ p hp
instance gfg.instIsFractionRing {S:ProjModel C K} (D:gfg S):
  IsFractionRing D.1 K:=by
 obtain⟨j,p,hp,_,_,hO⟩:=D.2
 have:IsFractionRing (S.k6K j) K:=S.k6M j
 rw[hO]
 exact @k7F C K _ _ _ (S.k6K j) _ p hp
lemma k7v[IsAlgClosed C]
  (A:Subalgebra C K)[Algebra.FiniteType C A](p:Ideal A) [p.IsPrime]:
  letI:IsLocalRing (k7A A p):=k7G A p
  p.IsMaximal↔Function.Surjective (algebraMap C (ResidueField (k7A A p))):=by
 let O:=k7A A p
 let:IsLocalRing O:=k7G A p
 let:Algebra A O:=(Subalgebra.inclusion (k7z A p)).toRingHom.toAlgebra
 have hloc:IsLocalization.AtPrime O p:=k7H A p
 constructor
 · intro hmax
   have hbij:=k7Y (C:=C) (A:=A) p
   intro y
   obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
   obtain⟨⟨a,s⟩,hxs⟩:=IsLocalization.surj p.primeCompl x
   have hs_not:s.1∉p:=s.2
   obtain⟨ca,hca⟩:=hbij.2 (Ideal.Quotient.mk p a)
   obtain⟨cs,hcs⟩:=hbij.2 (Ideal.Quotient.mk p s.1)
   have hcs0:cs≠0:=by
    intro h0;rw[h0,map_zero] at hcs
    exact hs_not (Ideal.Quotient.eq_zero_iff_mem.mp hcs.symm)
   refine⟨ca/cs, ?_⟩
   have hker:∀b:A, ∀c:C,Ideal.Quotient.mk p (algebraMap C A c)=Ideal.Quotient.mk p b →
     IsLocalRing.residue O (algebraMap C O c) =
      IsLocalRing.residue O (⟨b.1,k7z A p b.2⟩:O):=by
    intro b c hbc
    have hdiff:algebraMap C A c-b∈p:=Ideal.Quotient.eq.mp hbc
    have hmem:(⟨(algebraMap C A c-b).1,k7z A p (algebraMap C A c-b).2⟩:O) ∈
      maximalIdeal O:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
     exact(k7L A p _).mp hdiff
    have hsub:algebraMap C O c-⟨b.1,k7z A p b.2⟩∈maximalIdeal O:=by
     have:algebraMap C O c-⟨b.1,k7z A p b.2⟩ =
       ⟨(algebraMap C A c-b).1,k7z A p (algebraMap C A c-b).2⟩:=Subtype.ext rfl
     rw[this];exact hmem
    exact Ideal.Quotient.eq.mpr hsub
   have h1:=hker a ca hca
   have h2:=hker s.1 cs hcs
   have hxs_res:IsLocalRing.residue O x *
     IsLocalRing.residue O (⟨s.1.1,k7z A p s.1.2⟩:O) =
     IsLocalRing.residue O (⟨a.1,k7z A p a.2⟩:O):=by
    rw[←map_mul];exact congr_arg (IsLocalRing.residue O) hxs
   rw[←h2, ←h1] at hxs_res
   have hcs_ne:IsLocalRing.residue O (algebraMap C O cs)≠0:=by
    intro h0
    have hmem:=Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hu:IsUnit (algebraMap C O cs):=(isUnit_iff_ne_zero.mpr hcs0).map (algebraMap C O)
    exact((IsLocalRing.mem_maximalIdeal _).mp hmem) hu
   apply mul_right_cancel₀ hcs_ne
   have hca_eq:algebraMap C (ResidueField O) (ca/cs) *
     IsLocalRing.residue O (algebraMap C O cs) =
     IsLocalRing.residue O (algebraMap C O ca):=by
    change IsLocalRing.residue O (algebraMap C O (ca/cs)) *
      IsLocalRing.residue O (algebraMap C O cs)=_
    rw[←map_mul, ←map_mul,div_mul_cancel₀ _ hcs0]
   exact hca_eq.trans hxs_res.symm
 · intro hsurj
   let f:A →+* ResidueField O:=
    (IsLocalRing.residue O).comp (Subalgebra.inclusion (k7z A p)).toRingHom
   have hker:RingHom.ker f=p:=by
    ext a
    change IsLocalRing.residue O (⟨a.1,k7z A p a.2⟩:O)=0↔a∈p
    rw[IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact(k7L A p a).symm
   let fbar:(A ⧸ p) →+* ResidueField O:=Ideal.Quotient.lift p f (fun a ha=>by
    rw[←hker] at ha;exact ha)
   have hfbar_inj:Function.Injective fbar:=by
    rw[injective_iff_map_eq_zero]
    intro x hx
    obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
    have ha:f a=0:=hx
    have hap:a∈p:=hker ▸ ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hap
   have hfbar_surj:Function.Surjective fbar:=fun y=>by
    obtain⟨c,hc⟩:=hsurj y
    refine⟨Ideal.Quotient.mk p (algebraMap C A c), ?_⟩
    exact hc
   let e:(A ⧸ p) ≃+* ResidueField O:=RingEquiv.ofBijective fbar ⟨hfbar_inj,hfbar_surj⟩
   have hfield:IsField (A ⧸ p):=e.toMulEquiv.isField (Field.toIsField (ResidueField O))
   exact Ideal.Quotient.maximal_ideal_iff_isField_quotient p |>.mpr hfield
noncomputable def k6E.ev[IsAlgClosed C]{S:ProjModel C K}(P:k6E S):P.1 →ₐ[C] C:=
 let hsurj:Function.Surjective (algebraMap C (ResidueField P.1)):=by
  obtain⟨j,m,hm,hO⟩:=P.2
  have:Algebra.FiniteType C (S.k6K j):=S.k6L j
  have:IsLocalRing (k7A (S.k6K j) m):=k7G _ m
  have h1:=(k7v (S.k6K j) m).mp hm
  let eO:P.1 ≃ₐ[C] k7A (S.k6K j) m:=Subalgebra.equivOfEq _ _ hO
  let eRes:ResidueField P.1 ≃+* ResidueField (k7A (S.k6K j) m):=
   IsLocalRing.ResidueField.mapEquiv eO.toRingEquiv
  intro y
  obtain⟨c,hc⟩:=h1 (eRes y)
  refine⟨c,eRes.injective ?_⟩
  rw[←hc]
  exact k7Z eO c
 let eC:C ≃ₐ[C] ResidueField P.1:=AlgEquiv.ofBijective (Algebra.ofId C (ResidueField P.1))
  ⟨(algebraMap C (ResidueField P.1)).injective,hsurj⟩
 (eC.symm.toAlgHom).comp (IsScalarTower.toAlgHom C P.1 (ResidueField P.1))
lemma k6E.k7c[IsAlgClosed C]{S:ProjModel C K}(P:k6E S)(x:P.1):
  P.ev x=0↔x∈maximalIdeal P.1:=by
 unfold k6E.ev
 dsimp only[AlgHom.comp_apply]
 change (AlgEquiv.ofBijective _ _).symm (IsLocalRing.residue P.1 x)=0↔x∈maximalIdeal P.1
 rw[map_eq_zero_iff _ (AlgEquiv.injective _),IsLocalRing.residue_eq_zero_iff]
lemma k6E.k7b[IsAlgClosed C]{S:ProjModel C K}(P:k6E S)(c:C):
  P.ev (algebraMap C P.1 c)=c:=
 P.ev.commutes c
lemma k6E.k72[IsAlgClosed C]{S:ProjModel C K}(P:k6E S)(x:P.1):
  x-algebraMap C P.1 (P.ev x)∈maximalIdeal P.1:=by
 rw[←k6E.k7c,map_sub,k6E.k7b,sub_self]
def k6G(O:Subalgebra C K)[IsLocalRing O](V:Subalgebra C K)[IsLocalRing V]:Prop:=
 ∃h:O≤V, ∀x:O,x∈maximalIdeal O→(⟨x.1,h x.2⟩:V)∈maximalIdeal V
lemma k7s(O:Subalgebra C K)[IsLocalRing O]
  (V:Subalgebra C K)[IsLocalRing V](h:O≤V):
  (∀x:O,x∈maximalIdeal O→(⟨x.1,h x.2⟩:V)∈maximalIdeal V)↔
  (∀x:O,x∈maximalIdeal O↔(⟨x.1,h x.2⟩:V)∈maximalIdeal V):=by
 constructor
 · intro hdom x
   refine⟨hdom x,fun hxV=> ?_⟩
   by_contra hxO
   have hu:IsUnit x:=by
    by_contra hnu;exact hxO ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
   have huV:IsUnit (⟨x.1,h x.2⟩:V):=hu.map (Subalgebra.inclusion h).toRingHom
   exact((IsLocalRing.mem_maximalIdeal _).mp hxV) huV
 · exact fun hiff x=>(hiff x).mp
lemma k6E.k7t[IsAlgClosed C]{S S':ProjModel C K}
  (P:k6E S)(P':k6E S')(hle:P.1≤P'.1):
  k6G P.1 P'.1:=by
 refine⟨hle,fun x hx=> ?_⟩
 rw[←k6E.k7c]
 by_contra hne
 let c:C:=P'.ev ⟨x.1,hle x.2⟩
 have hc0:c≠0:=hne
 have hsub:x-algebraMap C P.1 (P.ev x)∈maximalIdeal P.1:=P.k72 x
 have hx0:P.ev x=0:=(k6E.k7c P x).mpr hx
 have hxc_mP':(⟨x.1,hle x.2⟩:P'.1)-algebraMap C P'.1 c∈maximalIdeal P'.1:=
  P'.k72 ⟨x.1,hle x.2⟩
 have hxc_nu:¬ IsUnit (x-algebraMap C P.1 c):=by
  intro hu
  have hu':IsUnit ((Subalgebra.inclusion hle) (x-algebraMap C P.1 c)):=
   hu.map (Subalgebra.inclusion hle).toRingHom
  have heq:(Subalgebra.inclusion hle) (x-algebraMap C P.1 c) =
    (⟨x.1,hle x.2⟩:P'.1)-algebraMap C P'.1 c:=Subtype.ext (by simp)
  rw[heq] at hu'
  exact((IsLocalRing.mem_maximalIdeal _).mp hxc_mP') hu'
 have hxc_mP:x-algebraMap C P.1 c∈maximalIdeal P.1:=
  (IsLocalRing.mem_maximalIdeal _).mpr hxc_nu
 have hc_mP:algebraMap C P.1 c∈maximalIdeal P.1:=by
  have:=(maximalIdeal P.1).sub_mem hx hxc_mP
  simpa using this
 exact((IsLocalRing.mem_maximalIdeal _).mp hc_mP) ((isUnit_iff_ne_zero.mpr hc0).map (algebraMap C P.1))
lemma k6E.k7a[IsAlgClosed C]{S:ProjModel C K}
  (P:k6E S)(j:Fin (S.k7N+1))(hle:S.k6K j≤P.1):
  let m:Ideal (S.k6K j):=
   (maximalIdeal P.1).comap (Subalgebra.inclusion hle).toRingHom
  m.IsMaximal∧P.1=k7A (S.k6K j) m:=by
 obtain⟨j₁,m₁,hm₁,hO₁⟩:=P.2
 have ht_mem:S.coords j/S.coords j₁∈S.k6K j₁:=S.k7X j j₁
 have ht_inv_mem:S.coords j₁/S.coords j∈S.k6K j:=S.k7X j₁ j
 have ht_not:(⟨S.coords j/S.coords j₁,ht_mem⟩:S.k6K j₁)∉m₁:=by
  intro hmem
  have hnu:=(k7L (S.k6K j₁) m₁ _).mp hmem
  apply hnu
  have hinv_O₁:S.coords j₁/S.coords j∈k7A (S.k6K j₁) m₁:=
   hO₁ ▸ hle ht_inv_mem
  refine isUnit_iff_exists_inv.mpr ⟨⟨S.coords j₁/S.coords j,hinv_O₁⟩,Subtype.ext ?_⟩
  change (S.coords j/S.coords j₁)*(S.coords j₁/S.coords j)=1
  field_simp [S.k6P j,S.k6P j₁]
 obtain⟨hle',hp₂,heq⟩:=S.k7C j₁ j m₁ ht_not
 have hO_eq:P.1=k7A (S.k6K j)
   ((maximalIdeal P.1).comap (Subalgebra.inclusion hle).toRingHom):=by
  have hp_eq:(maximalIdeal P.1).comap (Subalgebra.inclusion hle).toRingHom =
    (@maximalIdeal (k7A (S.k6K j₁) m₁) _
     (k7G (S.k6K j₁) m₁)).comap
     (Subalgebra.inclusion hle').toRingHom:=by
   ext a
   change (⟨a.1,hle a.2⟩:P.1)∈maximalIdeal P.1↔
    (⟨a.1,hle' a.2⟩:k7A (S.k6K j₁) m₁) ∈
     @maximalIdeal _ _ (k7G (S.k6K j₁) m₁)
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    @IsLocalRing.mem_maximalIdeal _ _ (k7G (S.k6K j₁) m₁),mem_nonunits_iff]
   constructor
   · intro hnu hu
     apply hnu
     obtain⟨u,hu'⟩:=hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO₁.symm ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
     exact congr_arg (fun z:k7A (S.k6K j₁) m₁=>z.1)
      (show(⟨a.1,hle' a.2⟩:k7A (S.k6K j₁) m₁)*(u⁻¹:_).1=1 by
       rw[←hu'];exact Units.mul_inv u)
   · intro hnu hu
     apply hnu
     obtain⟨u,hu'⟩:=hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO₁ ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
     exact congr_arg (fun z:P.1=>z.1)
      (show(⟨a.1,hle a.2⟩:P.1)*(u⁻¹:_).1=1 by
       rw[←hu'];exact Units.mul_inv u)
  rw[k7D hp_eq,heq,hO₁]
 refine⟨?_,hO_eq⟩
 have hprime:((maximalIdeal P.1).comap (Subalgebra.inclusion hle).toRingHom).IsPrime:=
  Ideal.IsPrime.comap _
 have:Algebra.FiniteType C (S.k6K j):=S.k6L j
 have:IsLocalRing (k7A (S.k6K j)
   ((maximalIdeal P.1).comap (Subalgebra.inclusion hle).toRingHom)):=
  k7G _ _
 rw[k7v (S.k6K j)]
 intro y
 let eO:P.1 ≃ₐ[C] k7A (S.k6K j)
   ((maximalIdeal P.1).comap (Subalgebra.inclusion hle).toRingHom):=
  Subalgebra.equivOfEq _ _ hO_eq
 let eRes:=IsLocalRing.ResidueField.mapEquiv eO.toRingEquiv
 obtain⟨x,hx⟩:=Ideal.Quotient.mk_surjective (eRes.symm y)
 refine⟨P.ev x,eRes.symm.injective ?_⟩
 rw[←hx]
 have hdiff:algebraMap C P.1 (P.ev x)-x∈maximalIdeal P.1:=by
  have:=P.k72 x
  simpa[neg_sub] using (maximalIdeal P.1).neg_mem this
 have heq_res:IsLocalRing.residue P.1 (algebraMap C P.1 (P.ev x)) =
   IsLocalRing.residue P.1 x:=Ideal.Quotient.eq.mpr hdiff
 change eRes.symm (algebraMap C _ (P.ev x))=IsLocalRing.residue P.1 x
 rw[←heq_res]
 apply eRes.injective
 rw[RingEquiv.apply_symm_apply]
 exact(k7Z eO (P.ev x)).symm
lemma gfg.k7a[IsAlgClosed C]{S:ProjModel C K}
  (D:gfg S)(j:Fin (S.k7N+1))(hle:S.k6K j≤D.1):
  let p:Ideal (S.k6K j):=
   (maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom
  p.IsPrime∧p≠ ⊥ ∧ ¬ p.IsMaximal∧D.1=k7A (S.k6K j) p:=by
 obtain⟨j₁,p₁,hp₁,hp₁_bot,hp₁_nmax,hO₁⟩:=D.2
 have ht_mem:S.coords j/S.coords j₁∈S.k6K j₁:=S.k7X j j₁
 have ht_inv_mem:S.coords j₁/S.coords j∈S.k6K j:=S.k7X j₁ j
 have ht_not:(⟨S.coords j/S.coords j₁,ht_mem⟩:S.k6K j₁)∉p₁:=by
  intro hmem
  have hnu:=(k7L (S.k6K j₁) p₁ _).mp hmem
  apply hnu
  have hinv_O₁:S.coords j₁/S.coords j∈k7A (S.k6K j₁) p₁:=
   hO₁ ▸ hle ht_inv_mem
  refine isUnit_iff_exists_inv.mpr ⟨⟨S.coords j₁/S.coords j,hinv_O₁⟩,Subtype.ext ?_⟩
  change (S.coords j/S.coords j₁)*(S.coords j₁/S.coords j)=1
  field_simp [S.k6P j,S.k6P j₁]
 obtain⟨hle',hp₂,heq⟩:=S.k7C j₁ j p₁ ht_not
 let p:Ideal (S.k6K j):=(maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom
 have hp_prime:p.IsPrime:=Ideal.IsPrime.comap _
 have hO_eq:D.1=k7A (S.k6K j) p:=by
  have hp_eq:p =
    (@maximalIdeal (k7A (S.k6K j₁) p₁) _
     (k7G (S.k6K j₁) p₁)).comap
     (Subalgebra.inclusion hle').toRingHom:=by
   ext a
   change (⟨a.1,hle a.2⟩:D.1)∈maximalIdeal D.1↔
    (⟨a.1,hle' a.2⟩:k7A (S.k6K j₁) p₁) ∈
     @maximalIdeal _ _ (k7G (S.k6K j₁) p₁)
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    @IsLocalRing.mem_maximalIdeal _ _ (k7G (S.k6K j₁) p₁),mem_nonunits_iff]
   constructor
   · intro hnu hu
     apply hnu
     obtain⟨u,hu'⟩:=hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO₁.symm ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
     exact congr_arg (fun z:k7A (S.k6K j₁) p₁=>z.1)
      (show(⟨a.1,hle' a.2⟩:k7A (S.k6K j₁) p₁)*(u⁻¹:_).1=1 by
       rw[←hu'];exact Units.mul_inv u)
   · intro hnu hu
     apply hnu
     obtain⟨u,hu'⟩:=hu
     refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO₁ ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
     exact congr_arg (fun z:D.1=>z.1)
      (show(⟨a.1,hle a.2⟩:D.1)*(u⁻¹:_).1=1 by
       rw[←hu'];exact Units.mul_inv u)
  rw[k7D hp_eq,heq,hO₁]
 have hp_ne_bot:p≠ ⊥ := by
  intro hbot
  obtain⟨a,ha_mem,ha_ne0⟩:∃a∈p₁,a≠0:=by
   by_contra h;push Not at h
   exact hp₁_bot (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
  have ha1:a.1≠0:=fun h0=>ha_ne0 (Subtype.ext h0)
  have ha_inv_mem:a.1⁻¹∈k7A (S.k6K j) p:=by
   have:IsFractionRing (S.k6K j) K:=S.k6M j
   obtain⟨⟨num,den⟩,hnd⟩:=IsLocalization.surj (nonZeroDivisors (S.k6K j)) a.1⁻¹
   refine⟨num,den.1, ?_, ?_⟩
   · rw[hbot,Ideal.mem_bot];exact nonZeroDivisors.ne_zero den.2
   · exact eq_div_of_mul_eq (fun h0=>nonZeroDivisors.ne_zero den.2 (Subtype.ext h0)) hnd
  have ha_inv_O₁:a.1⁻¹∈k7A (S.k6K j₁) p₁:=by
   rw[←hO₁,hO_eq];exact ha_inv_mem
  have ha_u:IsUnit (⟨a.1,k7z (S.k6K j₁) p₁ a.2⟩:
    k7A (S.k6K j₁) p₁):=
   isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹,ha_inv_O₁⟩,Subtype.ext (mul_inv_cancel₀ ha1)⟩
  exact(k7L (S.k6K j₁) p₁ a).mp ha_mem ha_u
 have hp_nmax:¬ p.IsMaximal:=by
  intro hmax
  have:Algebra.FiniteType C (S.k6K j):=S.k6L j
  have:Algebra.FiniteType C (S.k6K j₁):=S.k6L j₁
  have:IsLocalRing (k7A (S.k6K j) p):=k7G _ p
  have:IsLocalRing (k7A (S.k6K j₁) p₁):=k7G _ p₁
  have hsurj:=(k7v (S.k6K j) p).mp hmax
  let eO:k7A (S.k6K j) p ≃ₐ[C] k7A (S.k6K j₁) p₁:=
   Subalgebra.equivOfEq _ _ (hO_eq.symm.trans hO₁)
  let eRes:=IsLocalRing.ResidueField.mapEquiv eO.toRingEquiv
  apply hp₁_nmax
  rw[k7v (S.k6K j₁) p₁]
  intro y
  obtain⟨c,hc⟩:=hsurj (eRes.symm y)
  refine⟨c,eRes.symm.injective ?_⟩
  rw[←hc]
  apply eRes.injective
  rw[RingEquiv.apply_symm_apply]
  exact(k7Z eO c).symm
 exact⟨hp_prime,hp_ne_bot,hp_nmax,hO_eq⟩
lemma gfg.k7e(S:ProjModel C K)(D:gfg S):
  ∃P:k6E S,P.k7O D:=by
 obtain⟨j,p,hp,_,_,hO⟩:=D.2
 obtain⟨m,hm,hpm⟩:=Ideal.exists_le_maximal p hp.ne_top
 refine⟨⟨k7A (S.k6K j) m,j,m,hm,rfl⟩, ?_⟩
 change k7A (S.k6K j) m≤D.1
 rw[hO]
 rintro x ⟨a,s,hs,rfl⟩
 exact⟨a,s,fun hsp=>hs (hpm hsp),rfl⟩
theorem k6O(S:ProjModel C K)
  (V:Subalgebra C K)[IsLocalRing V]
  (j₁ j₂:Fin (S.k7N+1))
  (p₁:Ideal (S.k6K j₁)) [p₁.IsPrime]
  (p₂:Ideal (S.k6K j₂)) [p₂.IsPrime]
  (hdom₁:letI:=k7G (S.k6K j₁) p₁
       k6G (k7A (S.k6K j₁) p₁) V)
  (hdom₂:letI:=k7G (S.k6K j₂) p₂
       k6G (k7A (S.k6K j₂) p₂) V):
  k7A (S.k6K j₁) p₁=k7A (S.k6K j₂) p₂:=by
 let:IsLocalRing (k7A (S.k6K j₁) p₁):=k7G _ p₁
 let:IsLocalRing (k7A (S.k6K j₂) p₂):=k7G _ p₂
 obtain⟨hle₁,hm₁⟩:=hdom₁
 obtain⟨hle₂,hm₂⟩:=hdom₂
 have ht_V:S.coords j₂/S.coords j₁∈V:=
  hle₁ (k7z _ p₁ (S.k7X j₂ j₁))
 have htinv_V:S.coords j₁/S.coords j₂∈V:=
  hle₂ (k7z _ p₂ (S.k7X j₁ j₂))
 have ht_unit_V:IsUnit (⟨S.coords j₂/S.coords j₁,ht_V⟩:V):=
  isUnit_iff_exists_inv.mpr ⟨⟨S.coords j₁/S.coords j₂,htinv_V⟩,Subtype.ext (by
   change (S.coords j₂/S.coords j₁)*(S.coords j₁/S.coords j₂)=1
   field_simp [S.k6P j₁,S.k6P j₂])⟩
 have ht_not:(⟨S.coords j₂/S.coords j₁,S.k7X j₂ j₁⟩:S.k6K j₁)∉p₁:=by
  intro hmem
  have hnu:=(k7L (S.k6K j₁) p₁ _).mp hmem
  have hmO:(⟨S.coords j₂/S.coords j₁,
    k7z (S.k6K j₁) p₁ (S.k7X j₂ j₁)⟩:
    k7A (S.k6K j₁) p₁)∈maximalIdeal _:=
   (IsLocalRing.mem_maximalIdeal _).mpr hnu
  exact((IsLocalRing.mem_maximalIdeal _).mp (hm₁ _ hmO)) ht_unit_V
 obtain⟨hle',hp₂',heq⟩:=S.k7C j₁ j₂ p₁ ht_not
 rw[←heq]
 apply k7D
 ext a
 change (⟨a.1,hle' a.2⟩:k7A (S.k6K j₁) p₁)∈maximalIdeal _↔a∈p₂
 have hiff₁:=(k7s (k7A (S.k6K j₁) p₁) V hle₁).mp hm₁
 have hiff₂:=(k7s (k7A (S.k6K j₂) p₂) V hle₂).mp hm₂
 have h1:(⟨a.1,hle' a.2⟩:k7A (S.k6K j₁) p₁)∈maximalIdeal _↔
   (⟨a.1,hle₁ (hle' a.2)⟩:V)∈maximalIdeal V:=hiff₁ _
 have h2:a∈p₂↔(⟨a.1,k7z (S.k6K j₂) p₂ a.2⟩:
   k7A (S.k6K j₂) p₂)∈maximalIdeal _:=by
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  exact k7L (S.k6K j₂) p₂ a
 have h3:(⟨a.1,k7z (S.k6K j₂) p₂ a.2⟩:
   k7A (S.k6K j₂) p₂)∈maximalIdeal _↔
   (⟨a.1,hle₂ (k7z (S.k6K j₂) p₂ a.2)⟩:V)∈maximalIdeal V:=hiff₂ _
 exact h1.trans (h3.symm.trans h2.symm)
theorem k7d(S:ProjModel C K)
  (V:ValuationSubring K)(hC:∀c:C,algebraMap C K c∈V):
  ∃j:Fin (S.k7N+1), ∀x∈S.k6K j,x∈V:=by
 obtain⟨j,_,hj_max⟩:=Finset.exists_max_image Finset.univ
  (fun i:Fin (S.k7N+1)=>V.valuation (S.coords i)) Finset.univ_nonempty
 refine⟨j,fun x hx=> ?_⟩
 refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
 · rintro _ ⟨i,rfl⟩
   rw[←ValuationSubring.valuation_le_one_iff]
   have hle:=hj_max i (Finset.mem_univ i)
   have hj0:V.valuation (S.coords j)≠0:=by
    intro h0
    exact S.k6P j ((Valuation.zero_iff V.valuation).mp h0)
   rw[map_div₀]
   exact(div_le_one₀ (zero_lt_iff.mpr hj0)).mpr hle
 · exact hC
 · intro a b _ _ ha hb;exact V.add_mem a b ha hb
 · intro a b _ _ ha hb;exact V.mul_mem a b ha hb
theorem k7k(S:ProjModel C K)
  (V:ValuationSubring K)(hC:∀c:C,algebraMap C K c∈V):
  let V_alg:Subalgebra C K:=
   { V.toSubring with algebraMap_mem':=hC }
  have:IsLocalRing V_alg:=by
   change IsLocalRing V;infer_instance
  ∃(j:Fin (S.k7N+1)) (p:Ideal (S.k6K j)) (_:p.IsPrime),
   (letI:=k7G (S.k6K j) p
    k6G (k7A (S.k6K j) p) V_alg) ∧
   (V≠ ⊤ → p≠ ⊥) ∧
   ∀(j':Fin (S.k7N+1)) (p':Ideal (S.k6K j')) [p'.IsPrime],
    (letI:=k7G (S.k6K j') p'
     k6G (k7A (S.k6K j') p') V_alg) →
    k7A (S.k6K j') p'=k7A (S.k6K j) p:=by
 let V_alg:Subalgebra C K:={ V.toSubring with algebraMap_mem':=hC }
 have:IsLocalRing V_alg:=show IsLocalRing V from inferInstance
 obtain⟨j,hj⟩:=S.k7d V hC
 have hleA:S.k6K j≤V_alg:=hj
 let p:Ideal (S.k6K j):=(maximalIdeal V_alg).comap (Subalgebra.inclusion hleA).toRingHom
 have hp:p.IsPrime:=Ideal.IsPrime.comap _
 let:IsLocalRing (k7A (S.k6K j) p):=k7G _ p
 have hleO:k7A (S.k6K j) p≤V_alg:=by
  rintro x ⟨a,s,hs,rfl⟩
  have hs_u:IsUnit (⟨s.1,hleA s.2⟩:V_alg):=by
   by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain⟨u,hu⟩:=hs_u
  have hsinv:s.1⁻¹∈V_alg:=by
   have h1:s.1*(u⁻¹:V_algˣ).1.1=1:=
    congr_arg (fun z:V_alg=>z.1)
     (show(⟨s.1,hleA s.2⟩:V_alg)*(u⁻¹:V_algˣ).1=1 by rw[←hu];exact Units.mul_inv u)
   have hs0:s.1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
   have heq:s.1⁻¹=(u⁻¹:V_algˣ).1.1:=by
    apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0,h1]
   exact heq ▸ (u⁻¹:V_algˣ).1.2
  rw[div_eq_mul_inv]
  exact V_alg.mul_mem (hleA a.2) hsinv
 have hdom:k6G (k7A (S.k6K j) p) V_alg:=by
  refine⟨hleO,fun x hx=> ?_⟩
  obtain⟨a,s,hs,hxe⟩:=x.2
  have ha_mem:a∈p:=by
   have hnu:¬ IsUnit x:=(IsLocalRing.mem_maximalIdeal _).mp hx
   have hs_u:IsUnit (⟨s.1,k7z (S.k6K j) p s.2⟩:
     k7A (S.k6K j) p):=by
    by_contra h;exact hs ((k7L _ p s).mpr h)
   have hxa:(⟨a.1,k7z (S.k6K j) p a.2⟩:
     k7A (S.k6K j) p) =
     x*⟨s.1,k7z (S.k6K j) p s.2⟩:=Subtype.ext (by
    have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact p.zero_mem)
    change a.1=x.1*s.1;rw[hxe,div_mul_cancel₀ _ hs0])
   rw[k7L,hxa]
   intro hu
   exact hnu (isUnit_of_mul_isUnit_left hu)
  have hsinv_V:s.1⁻¹∈V_alg:=by
   have h1:(⟨s.1,hleA s.2⟩:V_alg)∉maximalIdeal V_alg:=hs
   have hu:IsUnit (⟨s.1,hleA s.2⟩:V_alg):=by
    by_contra hnu;exact h1 ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
   obtain⟨u,hu'⟩:=hu
   have hprod:s.1*(u⁻¹:V_algˣ).1.1=1:=
    congr_arg (fun z:V_alg=>z.1)
     (show(⟨s.1,hleA s.2⟩:V_alg)*(u⁻¹:V_algˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
   have hs0:s.1≠0:=fun h0=>by rw[h0,zero_mul] at hprod;exact zero_ne_one hprod
   have heq:s.1⁻¹=(u⁻¹:V_algˣ).1.1:=by
    apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0,hprod]
   exact heq ▸ (u⁻¹:V_algˣ).1.2
  have hxeq:(⟨x.1,hleO x.2⟩:V_alg)=⟨a.1,hleA a.2⟩*⟨s.1⁻¹,hsinv_V⟩:=
   Subtype.ext (by change x.1=a.1*s.1⁻¹;rw[hxe,div_eq_mul_inv])
  rw[hxeq]
  exact(maximalIdeal V_alg).mul_mem_right _ ha_mem
 have hne_bot:V≠ ⊤ → p≠ ⊥ := by
  intro hne hbot
  apply hne
  ext z
  simp only[ValuationSubring.mem_top,iff_true]
  have:IsFractionRing (S.k6K j) K:=S.k6M j
  obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors (S.k6K j)) z
  have hs_not:s.1∉p:=by rw[hbot,Ideal.mem_bot];exact nonZeroDivisors.ne_zero s.2
  have hz_mem:z∈k7A (S.k6K j) p:=
   ⟨a,s.1,hs_not,eq_div_of_mul_eq (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)) hzs⟩
  exact hleO hz_mem
 refine⟨j,p,hp,hdom,hne_bot,fun j' p' _ hdom'=> ?_⟩
 exact S.k6O V_alg j' j p' p hdom' hdom
theorem k7j(S:ProjModel C K)
  (V:Subalgebra C K)[IsDiscreteValuationRing V][IsFractionRing V K]:
  (∃P:k6E S,k6G P.1 V)∨(∃D:gfg S,k6G D.1 V):=by
 let V_val:ValuationSubring K:=k69 V
 have hC:∀c:C,algebraMap C K c∈V_val:=fun c=>V.algebraMap_mem c
 have hne_top:V_val≠ ⊤ := by
  obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible V
  intro htop
  have hinv:(ϖ.1)⁻¹∈V:=by
   have:(ϖ.1)⁻¹∈V_val:=htop ▸ ValuationSubring.mem_top _
   exact this
  have hu:IsUnit ϖ:=isUnit_iff_exists_inv.mpr ⟨⟨(ϖ.1)⁻¹,hinv⟩,Subtype.ext (by
   change ϖ.1*(ϖ.1)⁻¹=1
   exact mul_inv_cancel₀ fun h0=>hϖ.ne_zero (Subtype.ext h0))⟩
  exact hϖ.not_isUnit hu
 obtain⟨j,p,hp,hdom,hne_bot,_⟩:=S.k7k V_val hC
 have hp_bot:p≠ ⊥ := hne_bot hne_top
 by_cases hmax:p.IsMaximal
 · left
   exact⟨⟨k7A (S.k6K j) p,j,p,hmax,rfl⟩,hdom⟩
 · right
   exact⟨⟨k7A (S.k6K j) p,j,p,hp,hp_bot,hmax,rfl⟩,hdom⟩
end ProjModel
structure k6J(C K:Type*) [Field C] [Field K] [Algebra C K]
  extends ProjModel C K where
 k71:∀P:toProjModel.k6E,k4t.k4s P.1
namespace k6J
variable{C K:Type*} [Field C][Field K][Algebra C K]
instance k7r (S:k6J C K) (P:S.toProjModel.k6E):
  k4t.k4s P.1:=
 S.k71 P
instance gfg.instIsDiscreteValuationRing (S:k6J C K)
  (D:S.toProjModel.gfg):IsDiscreteValuationRing D.1:=by
 obtain⟨j,p,hp,hp_bot,hp_nmax,hO⟩:=D.2
 obtain⟨m,hm,hpm⟩:=Ideal.exists_le_maximal p hp.ne_top
 let P:S.toProjModel.k6E:=⟨k7A (S.k6K j) m,j,m,hm,rfl⟩
 have:k4t.k4s P.1:=S.k71 P
 have hle:P.1≤D.1:=by
  rw[hO]
  rintro x ⟨a,s,hs,rfl⟩
  exact⟨a,s,fun h=>hs (hpm h),rfl⟩
 let q:Ideal P.1:=(maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom
 have hq_prime:q.IsPrime:=Ideal.IsPrime.comap _
 have hq_ne_bot:q≠ ⊥ := by
  obtain⟨a,ha_mem,ha_ne0⟩:∃a∈p,a≠0:=by
   by_contra h;push Not at h
   exact hp_bot (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
  intro hbot
  have ha_q:(⟨a.1,k7z (S.k6K j) m a.2⟩:P.1)∈q:=by
   show(⟨a.1,hle (k7z (S.k6K j) m a.2)⟩:D.1)∈maximalIdeal D.1
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   apply(k7L (S.k6K j) p a).mp ha_mem
   obtain⟨u,hu'⟩:=hu
   refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:D.1ˣ).1.1,hO ▸ (u⁻¹:D.1ˣ).1.2⟩,Subtype.ext ?_⟩
   exact congr_arg (fun z:D.1=>z.1)
    (show(⟨a.1,_⟩:D.1)*(u⁻¹:D.1ˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
  rw[hbot,Ideal.mem_bot] at ha_q
  exact ha_ne0 (Subtype.ext (congr_arg (fun z:P.1=>z.1) ha_q))
 have hq_ne_max:q≠maximalIdeal P.1:=by
  intro hmax
  apply hp_nmax
  have hm_eq:p=m:=le_antisymm hpm fun a ha=>by
   have ha_mP:(⟨a.1,k7z (S.k6K j) m a.2⟩:P.1)∈maximalIdeal P.1:=by
    rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact(k7L (S.k6K j) m a).mp ha
   rw[←hmax] at ha_mP
   rw[k7L (S.k6K j) p]
   intro hu
   apply(IsLocalRing.mem_maximalIdeal _).mp ha_mP
   obtain⟨u,hu'⟩:=hu
   refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO.symm ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
   exact congr_arg (fun z:k7A (S.k6K j) p=>z.1)
    (show(⟨a.1,_⟩:k7A (S.k6K j) p)*(u⁻¹:_).1=1 by
     rw[←hu'];exact Units.mul_inv u)
  rw[hm_eq];exact hm
 have hD_eq:D.1=k7A P.1 q:=by
  apply le_antisymm
  · rw[hO]
    rintro x ⟨a,s,hs,rfl⟩
    refine⟨⟨a.1,k7z _ m a.2⟩,⟨s.1,k7z _ m s.2⟩, ?_,rfl⟩
    intro hsq
    apply hs
    rw[k7L (S.k6K j) p]
    intro hu
    apply(IsLocalRing.mem_maximalIdeal _).mp hsq
    obtain⟨u,hu'⟩:=hu
    refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:_).1.1,hO.symm ▸ (u⁻¹:_).1.2⟩,Subtype.ext ?_⟩
    exact congr_arg (fun z:k7A (S.k6K j) p=>z.1)
     (show(⟨s.1,_⟩:k7A (S.k6K j) p)*(u⁻¹:_).1=1 by
      rw[←hu'];exact Units.mul_inv u)
  · rintro x ⟨a,s,hs,rfl⟩
    have hs_u:IsUnit (⟨s.1,hle s.2⟩:D.1):=by
     by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain⟨u,hu⟩:=hs_u
    have hsinv:s.1⁻¹∈D.1:=by
     have h1:s.1*(u⁻¹:D.1ˣ).1.1=1:=
      congr_arg (fun z:D.1=>z.1)
       (show(⟨s.1,hle s.2⟩:D.1)*(u⁻¹:D.1ˣ).1=1 by rw[←hu];exact Units.mul_inv u)
     have hs0:s.1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
     have heq:s.1⁻¹=(u⁻¹:D.1ˣ).1.1:=by
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0,h1]
     exact heq ▸ (u⁻¹:D.1ˣ).1.2
    rw[div_eq_mul_inv]
    exact D.1.mul_mem (hle a.2) hsinv
 have hq_ht:q.height=1:=
  (k4t.k4s.k4A q).mpr ⟨hq_ne_bot,hq_ne_max⟩
 have:IsDiscreteValuationRing (Localization.AtPrime q):=
  (k7J q hq_ht).1
 have e:Localization.AtPrime q ≃+* D.1:=
  (k7B P.1 q).trans (Subalgebra.equivOfEq _ _ hD_eq.symm).toRingEquiv
 exact k4t.k4s.k4u e
lemma gfg.k7M[IsAlgClosed C](S:k6J C K)
  (D:S.toProjModel.gfg)(j:Fin (S.k7N+1))(hle:S.k6K j≤D.1)
  {q:Ideal (S.k6K j)} [q.IsPrime](hq_bot:q≠ ⊥)
  (hq_le:q≤(maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom):
  q=(maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom:=by
 obtain⟨hp,_,hp_nmax,hD_eq⟩:=D.k7a j hle
 set p:=(maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom
 obtain⟨m,hm,hpm⟩:=Ideal.exists_le_maximal p hp.ne_top
 let P:S.toProjModel.k6E:=⟨k7A (S.k6K j) m,j,m,hm,rfl⟩
 have:k4t.k4s P.1:=S.k71 P
 let:Algebra (S.k6K j) P.1:=
  (Subalgebra.inclusion (k7z (S.k6K j) m)).toRingHom.toAlgebra
 have:IsLocalization.AtPrime P.1 m:=k7H (S.k6K j) m
 let q_m:Ideal P.1:=q.map (algebraMap (S.k6K j) P.1)
 let p_m:Ideal P.1:=p.map (algebraMap (S.k6K j) P.1)
 have hqm_disj:Disjoint (m.primeCompl:Set (S.k6K j)) (q:Set (S.k6K j)):=
  Set.disjoint_left.mpr fun a ha hq'=>ha (hpm (hq_le hq'))
 have hpm_disj:Disjoint (m.primeCompl:Set (S.k6K j)) (p:Set (S.k6K j)):=
  Set.disjoint_left.mpr fun a ha hp'=>ha (hpm hp')
 have hqm_prime:q_m.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl P.1 q ‹_› hqm_disj
 have hpm_prime:p_m.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl P.1 p hp hpm_disj
 have hqm_comap:q_m.comap (algebraMap (S.k6K j) P.1)=q:=
  IsLocalization.under_map_of_isPrime_disjoint m.primeCompl P.1 ‹_› hqm_disj
 have hpm_comap:p_m.comap (algebraMap (S.k6K j) P.1)=p:=
  IsLocalization.under_map_of_isPrime_disjoint m.primeCompl P.1 hp hpm_disj
 have hinj_AP:Function.Injective (algebraMap (S.k6K j) P.1):=
  fun _ _ h=>Subtype.ext (congr_arg (fun z:P.1=>z.1) h)
 have hqm_bot:q_m≠ ⊥ := fun h0=>hq_bot (by
  rw[←hqm_comap,h0];exact Ideal.comap_bot_of_injective _ hinj_AP)
 have hpm_lt_max:p_m< maximalIdeal P.1:=lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hpm_prime.ne_top) (fun h=>by
  apply hp_nmax
  have:p=m:=le_antisymm hpm fun a ha=>by
   have ha_mP:algebraMap (S.k6K j) P.1 a∈maximalIdeal P.1:=by
    rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact(k7L (S.k6K j) m a).mp ha
   rw[←h] at ha_mP
   exact hpm_comap ▸ ha_mP
  rw[this];exact hm)
 have hqm_le_pm:q_m≤p_m:=Ideal.map_mono hq_le
 rcases eq_or_lt_of_le hqm_le_pm with heq | hlt
 · rw[←hqm_comap, ←hpm_comap,heq]
 · exfalso
   exact hlt.ne (k4t.k4s.k4v hqm_bot hpm_lt_max hlt.le)
lemma gfg.k7V[IsAlgClosed C](S:k6J C K)
  (D:S.toProjModel.gfg)(j:Fin (S.k7N+1))(hle:S.k6K j≤D.1):
  ∀q:Ideal (S.k6K j ⧸ (maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom),
   q.IsPrime→ q≠ ⊥ → q.IsMaximal:=by
 obtain⟨hp,hp_bot,_,_⟩:=D.k7a j hle
 set p:=(maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom
 intro q hq hq_bot
 let Q:Ideal (S.k6K j):=q.comap (Ideal.Quotient.mk p)
 have hQ_prime:Q.IsPrime:=Ideal.IsPrime.comap _
 have hp_lt_Q:p<Q:=lt_of_le_of_ne (fun a ha=>by
  change Ideal.Quotient.mk p a∈q
  rw[Ideal.Quotient.eq_zero_iff_mem.mpr ha];exact q.zero_mem) (fun h=>by
  apply hq_bot
  rw[eq_bot_iff]
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  have ha:a∈Q:=hx
  rw[←h] at ha
  exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ha))
 obtain⟨m,hm,hQm⟩:=Ideal.exists_le_maximal Q hQ_prime.ne_top
 let P:S.toProjModel.k6E:=⟨k7A (S.k6K j) m,j,m,hm,rfl⟩
 have:k4t.k4s P.1:=S.k71 P
 let:Algebra (S.k6K j) P.1:=
  (Subalgebra.inclusion (k7z (S.k6K j) m)).toRingHom.toAlgebra
 have:IsLocalization.AtPrime P.1 m:=k7H (S.k6K j) m
 let p_m:Ideal P.1:=p.map (algebraMap (S.k6K j) P.1)
 let Q_m:Ideal P.1:=Q.map (algebraMap (S.k6K j) P.1)
 have hpm_disj:Disjoint (m.primeCompl:Set (S.k6K j)) (p:Set (S.k6K j)):=
  Set.disjoint_left.mpr fun a ha hp'=>ha (hQm (hp_lt_Q.le hp'))
 have hQm_disj:Disjoint (m.primeCompl:Set (S.k6K j)) (Q:Set (S.k6K j)):=
  Set.disjoint_left.mpr fun a ha hQ'=>ha (hQm hQ')
 have hpm_prime:p_m.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl P.1 p hp hpm_disj
 have hQm_prime:Q_m.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl P.1 Q hQ_prime hQm_disj
 have hpm_comap:p_m.comap (algebraMap (S.k6K j) P.1)=p:=
  IsLocalization.under_map_of_isPrime_disjoint m.primeCompl P.1 hp hpm_disj
 have hQm_comap:Q_m.comap (algebraMap (S.k6K j) P.1)=Q:=
  IsLocalization.under_map_of_isPrime_disjoint m.primeCompl P.1 hQ_prime hQm_disj
 have hinj_AP:Function.Injective (algebraMap (S.k6K j) P.1):=
  fun _ _ h=>Subtype.ext (congr_arg (fun z:P.1=>z.1) h)
 have hpm_bot:p_m≠ ⊥ := fun h0=>hp_bot (by
  rw[←hpm_comap,h0];exact Ideal.comap_bot_of_injective _ hinj_AP)
 have hpm_lt_Qm:p_m<Q_m:=lt_of_le_of_ne (Ideal.map_mono hp_lt_Q.le) fun heq=>
  hp_lt_Q.ne (by rw[←hpm_comap, ←hQm_comap,heq])
 have hQm_eq:Q_m=maximalIdeal P.1:=by
  by_contra hne
  exact hpm_lt_Qm.ne (k4t.k4s.k4v hpm_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hQm_prime.ne_top) hne) hpm_lt_Qm.le)
 have hQ_eq_m:Q=m:=le_antisymm hQm fun a ha=>by
  have ha_mP:algebraMap (S.k6K j) P.1 a∈maximalIdeal P.1:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   exact(k7L (S.k6K j) m a).mp ha
  rw[←hQm_eq] at ha_mP
  exact hQm_comap ▸ ha_mP
 have hQ_max:Q.IsMaximal:=hQ_eq_m ▸ hm
 refine Ideal.isMaximal_def.mpr ⟨hq.ne_top,fun I hqI=> ?_⟩
 have hQ_lt:Q<I.comap (Ideal.Quotient.mk p):=lt_of_le_of_ne
  (fun a ha=>hqI.le ha) (fun heq=>hqI.ne (le_antisymm hqI.le fun x hx=>by
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
   have ha:a∈I.comap (Ideal.Quotient.mk p):=hx
   rw[←heq] at ha;exact ha))
 have hI_top:I.comap (Ideal.Quotient.mk p)= ⊤ := (Ideal.isMaximal_def.mp hQ_max).2 _ hQ_lt
 have h1:(1:S.k6K j)∈I.comap (Ideal.Quotient.mk p):=hI_top ▸ trivial
 exact Ideal.eq_top_of_isUnit_mem I (by simpa using h1) isUnit_one
noncomputable def k7P(S:k6J C K)(D:S.toProjModel.gfg)(f:K):ℤ:=
 k6Q D.1 f
abbrev Div(S:k6J C K):Type _:=
 S.toProjModel.gfg →₀ ℤ
theorem k7R[IsAlgClosed C](S:k6J C K)
  {f:K}(hf:f≠0):
  { D:S.toProjModel.gfg | S.k7P D f≠0 }.Finite:=by
 classical
 have hchart_fin:∀j:Fin (S.k7N+1),
   { D:S.toProjModel.gfg | S.k6K j≤D.1∧S.k7P D f≠0 }.Finite:=by
  intro j
  have:IsFractionRing (S.k6K j) K:=S.k6M j
  have:IsNoetherianRing (S.k6K j):=S.k6N j
  obtain⟨⟨a,s⟩,hfs⟩:=IsLocalization.surj (nonZeroDivisors (S.k6K j)) f
  have hs0:s.1≠0:=nonZeroDivisors.ne_zero s.2
  have hf_eq:f=a.1/s.1.1:=eq_div_of_mul_eq (fun h0=>hs0 (Subtype.ext h0)) hfs
  have ha0:a≠0:=fun h0=>hf (by rw[hf_eq,show a.1=0 from congr_arg Subtype.val h0,zero_div])
  let Pset:Set (Ideal (S.k6K j)):=
   (Ideal.span ({a}:Set (S.k6K j))).minimalPrimes ∪
   (Ideal.span ({s.1}:Set (S.k6K j))).minimalPrimes
  have hPset_fin:Pset.Finite:=
   (Ideal.finite_minimalPrimes_of_isNoetherianRing (S.k6K j) _).union
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (S.k6K j) _)
  let g:{ D:S.toProjModel.gfg // S.k6K j≤D.1∧S.k7P D f≠0 } →
    Ideal (S.k6K j):=
   fun D=>(maximalIdeal D.1.1).comap (Subalgebra.inclusion D.2.1).toRingHom
  have k7q:∀D,g D∈Pset:=by
   rintro ⟨D,hle,hord⟩
   obtain⟨hp,hp_bot,_,hD_eq⟩:=D.k7a j hle
   set p:=(maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom
   have haD:(⟨a.1,hle a.2⟩:D.1)≠0:=fun h0=>ha0 (Subtype.ext (congr_arg (fun z:D.1=>z.1) h0))
   have hsD:(⟨s.1.1,hle s.1.2⟩:D.1)≠0:=fun h0=>hs0 (Subtype.ext (congr_arg (fun z:D.1=>z.1) h0))
   have hord_eq:S.k7P D f =
     (k6R (⟨a.1,hle a.2⟩:D.1):ℤ)-(k6R (⟨s.1.1,hle s.1.2⟩:D.1):ℤ):=by
    unfold k7P
    rw[hf_eq]
    exact k60 D.1 haD hsD
   have hor:a∈p∨s.1∈p:=by
    by_contra hneither;push Not at hneither
    have hau:IsUnit (⟨a.1,hle a.2⟩:D.1):=by
     by_contra hnu;exact hneither.1 ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hsu:IsUnit (⟨s.1.1,hle s.1.2⟩:D.1):=by
     by_contra hnu;exact hneither.2 ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    rw[hord_eq,(k6T haD).mpr hau,
     (k6T hsD).mpr hsu] at hord
    exact hord (by simp)
   rcases hor with hap | hsp
   · left
     refine⟨⟨hp,Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hap)⟩, ?_⟩
     intro q ⟨hq_prime,hq_a⟩ hqp
     have hq_bot:q≠ ⊥ := fun h0=>ha0 (by
      have:a∈q:=hq_a (Ideal.subset_span rfl)
      rwa[h0,Ideal.mem_bot] at this)
     exact(gfg.k7M S D j hle hq_bot hqp).ge
   · right
     refine⟨⟨hp,Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hsp)⟩, ?_⟩
     intro q ⟨hq_prime,hq_s⟩ hqp
     have hq_bot:q≠ ⊥ := fun h0=>hs0 (by
      have:s.1∈q:=hq_s (Ideal.subset_span rfl)
      rwa[h0,Ideal.mem_bot] at this)
     exact(gfg.k7M S D j hle hq_bot hqp).ge
  have hg_inj:Function.Injective g:=by
   rintro ⟨D₁,hle₁,_⟩ ⟨D₂,hle₂,_⟩ hEq
   obtain⟨hp₁,_,_,hD₁⟩:=D₁.k7a j hle₁
   obtain⟨hp₂,_,_,hD₂⟩:=D₂.k7a j hle₂
   apply Subtype.ext;apply Subtype.ext
   rw[hD₁,hD₂]
   exact k7D hEq
  have:Finite Pset:=hPset_fin.to_subtype
  have hsub_fin:Finite { D:S.toProjModel.gfg // S.k6K j≤D.1∧S.k7P D f≠0 }:=
   Finite.of_injective (fun D=>(⟨g D,k7q D⟩:Pset)) (fun D₁ D₂ h=>hg_inj (congr_arg Subtype.val h))
  exact Set.toFinite _
 have hcover:{ D:S.toProjModel.gfg | S.k7P D f≠0 } ⊆
   ⋃ j:Fin (S.k7N+1),{ D:S.toProjModel.gfg | S.k6K j≤D.1∧S.k7P D f≠0 }:=by
  intro D hord
  obtain⟨j,p,_,_,_,hO⟩:=D.2
  exact Set.mem_iUnion.mpr ⟨j,hO.symm ▸ k7z (S.k6K j) p,hord⟩
 exact(Set.finite_iUnion hchart_fin).subset hcover
noncomputable def k3D[IsAlgClosed C](S:k6J C K)(f:K):Div S:=
 if hf:f=0 then 0
 else Finsupp.onFinset (S.k7R hf).toFinset (fun D=>S.k7P D f)
  (fun _D hD=>(S.k7R hf).mem_toFinset.mpr hD)
lemma k7U[IsAlgClosed C](S:k6J C K):
  S.k3D 0=0:=by simp[k3D]
lemma k3E[IsAlgClosed C](S:k6J C K)
  {f:K}(hf:f≠0)(D:S.toProjModel.gfg):
  S.k3D f D=S.k7P D f:=by
 unfold k3D
 split_ifs with h0
 · exact absurd h0 hf
 · simp
lemma k7T[IsAlgClosed C](S:k6J C K)
  {f g:K}(hf:f≠0)(hg:g≠0):
  S.k3D (f*g)=S.k3D f+S.k3D g:=by
 ext D
 rw[k3E S (mul_ne_zero hf hg),Finsupp.add_apply,
  k3E S hf,k3E S hg,k7P,k7P,k7P,k63 D.1 hf hg]
lemma k7S[IsAlgClosed C](S:k6J C K)(f:K):
  S.k3D f⁻¹= -S.k3D f:=by
 by_cases hf:f=0
 · subst hf;simp[k7U]
 · ext D
   rw[k3E S (inv_ne_zero hf),Finsupp.neg_apply,k3E S hf,
    k7P,k7P,k62]
lemma k7Q[IsAlgClosed C](S:k6J C K)
  {f g:K}(hf:f≠0)(hg:g≠0):
  S.k3D (f/g)=S.k3D f-S.k3D g:=by
 rw[div_eq_mul_inv,k7T S hf (inv_ne_zero hg),k7S,sub_eq_add_neg]
end k6J
end ProjModelSection
end gfm
