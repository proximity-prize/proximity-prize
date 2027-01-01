import ProximityPrize.SubmissionLower.LegacyPart144
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
set_option autoImplicit false
namespace K1_13_7_6_1
noncomputable section
section
variable{R:Type*} [CommRing R]
theorem exists_prime_factor[IsNoetherianRing R]{J:Ideal R}(hJ:J≠ ⊤):
  ∃(a:R) (Q:Ideal R),a∉J∧Q.IsPrime∧ ∀x:R,x*a∈J↔x∈Q:=by
 let _:=Ideal.Quotient.nontrivial_iff.mpr hJ
 obtain⟨Q,hQ, -⟩:=exists_le_isAssociatedPrime_of_isNoetherianRing R
  (1:R ⧸ J) one_ne_zero
 obtain⟨hp,z,hz⟩:=isAssociatedPrime_iff.mp hQ
 obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective z
 have hann (x:R):x*a∈J↔x∈Q:=by
  rw[hz,Submodule.mem_colon_singleton,Submodule.mem_bot]
  change x*a∈J↔Ideal.Quotient.mk J (x*a)=0
  exact Ideal.Quotient.eq_zero_iff_mem.symm
 refine⟨a,Q,fun ha=>hp.ne_top (Q.eq_top_of_isUnit_mem (hann 1 |>.mp ?_) isUnit_one),
  hp,hann⟩
 simpa only[one_mul] using ha
variable{k:Type*} [CommRing k][Algebra k R]
def factorMul{J Q:Ideal R}{a:R}(ha:∀x:R,x*a∈J↔x∈Q):
  (R ⧸ Q) →ₗ[k] R ⧸ J:=
 (Q.restrictScalars k).liftQ
  ((Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ LinearMap.mulLeft k a) fun x hx=>by
   change Ideal.Quotient.mk J (a*x)=0
   rw[mul_comm]
   exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ha x).mpr hx)
@[simp]
theorem factorMul_mk{J Q:Ideal R}{a:R}(ha:∀x:R,x*a∈J↔x∈Q)(x:R):
  factorMul (k:=k) ha (Ideal.Quotient.mk Q x)=Ideal.Quotient.mk J (a*x):=rfl
theorem factorMul_injective{J Q:Ideal R}{a:R}(ha:∀x:R,x*a∈J↔x∈Q):
  Function.Injective (factorMul (k:=k) ha):=by
 refine(LinearMap.ker_eq_bot.mp ?_)
 ext z
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
 rw[LinearMap.mem_ker,factorMul_mk,Submodule.mem_bot,Ideal.Quotient.eq_zero_iff_mem,
  Ideal.Quotient.eq_zero_iff_mem,mul_comm,ha]
theorem factorMul_exact{J Q:Ideal R}{a:R}(ha:∀x:R,x*a∈J↔x∈Q):
  Function.Exact (factorMul (k:=k) ha)
   (Ideal.Quotient.factorₐ k (le_sup_left:J≤J⊔Ideal.span {a})).toLinearMap:=by
 intro z
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
 change Ideal.Quotient.mk (J⊔Ideal.span {a}) x=0↔
  Ideal.Quotient.mk J x∈LinearMap.range (factorMul (k:=k) ha)
 rw[Ideal.Quotient.eq_zero_iff_mem,sup_comm J,Ideal.mem_span_singleton_sup]
 constructor
 · rintro ⟨y,b,hb,rfl⟩
   exact⟨Ideal.Quotient.mk Q y,by simp[map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hb,mul_comm]⟩
 · rintro ⟨z,hz⟩
   obtain⟨y,rfl⟩:=Ideal.Quotient.mk_surjective z
   rw[factorMul_mk,mul_comm] at hz
   have hb:x-y*a∈J:=Ideal.Quotient.eq_zero_iff_mem.mp
    (by rw[map_sub,hz,sub_self])
   exact⟨y,x-y*a,hb,add_sub_cancel _ _⟩
theorem length_factor{J Q:Ideal R}{a:R}(ha:∀x:R,x*a∈J↔x∈Q):
  Module.length R (R ⧸ J) =
   Module.length R (R ⧸ Q)+Module.length R (R ⧸ (J⊔Ideal.span {a})):=
 Module.length_eq_add_of_exact _ _ (factorMul_injective (k:=R) ha)
  (Ideal.Quotient.factor_surjective le_sup_left) (factorMul_exact (k:=R) ha)
end
section
open Filter MvPolynomial Polynomial
variable{k σ:Type*} [Field k][Finite σ]
theorem hilbertFunction_step{J K Q:Ideal (MvPolynomial σ k)}{a:MvPolynomial σ k}
  (hJK:J≤K)(haK:a∈K)(ha:∀x,x*a∈J↔x∈Q)
  {N:ℕ}(hN:a.totalDegree≤N):
  affineHilbertFunction K N+affineHilbertFunction Q (N-a.totalDegree) ≤
   affineHilbertFunction J N:=by
 let π:=((Ideal.Quotient.factorₐ k hJK).toLinearMap.domRestrict (quotientDegreeLE J N)).codRestrict
  (quotientDegreeLE K N) fun x=>by
   obtain⟨p,hp,hpx⟩:=mem_quotientDegreeLE.mp x.2
   change Ideal.Quotient.factor hJK x∈quotientDegreeLE K N
   rw[←hpx,Ideal.Quotient.factor_mk]
   exact mk_mem_quotientDegreeLE hp
 have hsurj:Function.Surjective π:=by
  intro y
  obtain⟨p,hp,hpy⟩:=mem_quotientDegreeLE.mp y.2
  exact⟨⟨Ideal.Quotient.mk J p,mk_mem_quotientDegreeLE hp⟩,Subtype.ext hpy⟩
 let μ:=((factorMul (k:=k) ha).domRestrict (quotientDegreeLE Q (N-a.totalDegree))).codRestrict
  (quotientDegreeLE J N) fun x=>by
   obtain⟨p,hp,hpx⟩:=mem_quotientDegreeLE.mp x.2
   change factorMul ha x∈quotientDegreeLE J N
   rw[←hpx,factorMul_mk]
   exact mk_mem_quotientDegreeLE ((totalDegree_mul a p).trans (by omega))
 have hμ:∀x,μ x∈LinearMap.ker π:=by
  intro x
  obtain⟨p, -,hpx⟩:=mem_quotientDegreeLE.mp x.2
  rw[LinearMap.mem_ker]
  apply Subtype.ext
  change Ideal.Quotient.factor hJK (factorMul ha x)=0
  rw[←hpx,factorMul_mk,Ideal.Quotient.factor_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (K.mul_mem_right _ haK)
 have hinj:Function.Injective (μ.codRestrict (LinearMap.ker π) hμ):=fun x y hxy=>
  Subtype.ext (factorMul_injective ha (congrArg (fun z=>(z.val.val:MvPolynomial σ k ⧸ J)) hxy))
 have hker:=LinearMap.finrank_le_finrank_of_injective hinj
 have hrank:=π.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hsurj,finrank_top] at hrank
 unfold affineHilbertFunction
 omega
theorem hilbertCoeff_step{J K Q:Ideal (MvPolynomial σ k)}{a:MvPolynomial σ k}
  (hJK:J≤K)(haK:a∈K)(ha:∀x,x*a∈J↔x∈Q)
  {d:ℕ}(hd:(affineHilbertPolynomial J).natDegree≤d):
  (affineHilbertPolynomial K).coeff d+(affineHilbertPolynomial Q).coeff d ≤
   (affineHilbertPolynomial J).coeff d:=by
 have hJQ:J≤Q:=fun x hx=>(ha x).mp (J.mul_mem_right _ hx)
 have hKd:=(natDegree_affineHilbertPolynomial_le_of_le hJK).trans hd
 have hQd:=(natDegree_affineHilbertPolynomial_le_of_le hJQ).trans hd
 let b:=a.totalDegree
 let P:(Polynomial ℚ):=affineHilbertPolynomial K+taylor (-(b:ℚ)) (affineHilbertPolynomial Q)
 have hPd:P.natDegree≤d:=
  (natDegree_add_le_of_le hKd ((natDegree_taylor _ _).trans_le hQd)).trans (max_self d).le
 have hcoeff:P.coeff d =
   (affineHilbertPolynomial K).coeff d+(affineHilbertPolynomial Q).coeff d:=by
  simp only[P,coeff_add,coeff_taylor_of_natDegree_le _ hQd]
 rw[←hcoeff]
 refine coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hPd hd ?_
 obtain⟨T,hT⟩:=exists_eval_affineHilbertPolynomial Q
 filter_upwards [eventually_eval_affineHilbertPolynomial J,
  eventually_eval_affineHilbertPolynomial K,eventually_ge_atTop (T+b)] with N hJ hK hTN
 have hbN:b≤N:=by omega
 simp only[P,Polynomial.eval_add,taylor_eval]
 rw[hJ,hK, ←sub_eq_add_neg, ←Nat.cast_sub hbN,hT _ (by omega)]
 exact_mod_cast hilbertFunction_step hJK haK ha hbN
end
section
theorem factor_localizes{R S:Type*} [CommRing R][CommRing S][Algebra R S]
  (M:Submonoid R)[IsLocalization M S]{J Q:Ideal R}{a:R}
  (ha:∀x:R,x*a∈J↔x∈Q)(z:S):
  z*algebraMap R S a∈J.map (algebraMap R S)↔z∈Q.map (algebraMap R S):=by
 obtain⟨x,s,rfl⟩:=IsLocalization.exists_mk'_eq M z
 rw[←IsLocalization.mk'_one (M:=M) S a, ←IsLocalization.mk'_mul,
  IsLocalization.mk'_mem_map_algebraMap_iff,IsLocalization.mk'_mem_map_algebraMap_iff]
 simp only[←mul_assoc,ha]
end
end
end K1_13_7_6_1
section
namespace K1_13_6_2_4_2
noncomputable section
open K1_13_6 K1_13_6_2 K1_13_6_2_4 MvPolynomial
open scoped BigOperators
def c1:Prop:=
 ∀{σ:Type} [Finite σ] (J Q:Ideal (MvPolynomial σ GeoField))
  (a:MvPolynomial σ GeoField),
  (∀x,x*a∈J↔x∈Q) →
  ∀d:ℕ,(affineHilbertPolynomial J).natDegree≤d →
   (affineHilbertPolynomial J).coeff d ≤
    (affineHilbertPolynomial (J⊔Ideal.span {a})).coeff d +
     (affineHilbertPolynomial Q).coeff d
theorem dim_mono{J Q:Ideal GeoJets5}{d:ℕ}(hJQ:J≤Q)(hJ:DimLE J d):
  DimLE Q d:=
 (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hJQ)).trans hJ
end
end K1_13_6_2_4_2
end
section
namespace K1_14_3_4_4
noncomputable section
open K1_13_7_6_1
open scoped BigOperators
section Cyclic
variable{R S:Type*} [CommRing R][CommRing S][Algebra R S]
private theorem factor_flat[Module.Flat R S]{J D:Ideal R}{a:R}
  (ha:∀x:R,x*a∈J↔x∈D)(x:S):
  x*algebraMap R S a∈J.map (algebraMap R S)↔
   x∈D.map (algebraMap R S):=by
 let f:=factorMul (k:=R) ha
 have hf:Function.Injective (f.lTensor S):=
  Module.Flat.lTensor_preserves_injective_linearMap f (factorMul_injective ha)
 let eJ:=Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J
 let eD:=Algebra.TensorProduct.quotIdealMapEquivTensorQuot S D
 have he:f.lTensor S (eD (Ideal.Quotient.mk (D.map (algebraMap R S)) x)) =
   eJ (Ideal.Quotient.mk (J.map (algebraMap R S)) (x*algebraMap R S a)):=by
  simp only[eD,eJ,Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
   LinearMap.lTensor_tmul,f]
  have hS:x*algebraMap R S a=a•x:=by rw[Algebra.smul_def,mul_comm]
  rw[hS,TensorProduct.smul_tmul]
  congr 1
 rw[←Ideal.Quotient.eq_zero_iff_mem, ←Ideal.Quotient.eq_zero_iff_mem]
 constructor
 · intro hx
   apply eD.injective
   apply hf
   simp only[he,hx,map_zero]
 · intro hx
   apply eJ.injective
   simp only[←he,hx,map_zero]
end Cyclic
variable{R:Type*} [CommRing R]
def localColength(q:PrimeSpectrum R)(J:Ideal R):ℕ∞ :=
 let A:=Localization.AtPrime q.asIdeal
 Module.length A (A ⧸ J.map (algebraMap R A))
theorem localColength_eq_zero_of_not_le{q:PrimeSpectrum R}{J:Ideal R}
  (h:¬ J≤q.asIdeal):localColength q J=0:=by
 let A:=Localization.AtPrime q.asIdeal
 obtain⟨s,hs,hsq⟩:=Set.not_subset.mp h
 have htop:J.map (algebraMap R A)= ⊤ :=
  (J.map (algebraMap R A)).eq_top_of_isUnit_mem
   (Ideal.mem_map_of_mem (algebraMap R A) hs)
   (IsLocalization.map_units A (⟨s,hsq⟩:q.asIdeal.primeCompl))
 change Module.length A (A ⧸ J.map (algebraMap R A))=0
 rw[htop]
 exact Module.length_eq_zero
private theorem localColength_step{B J D:Ideal R}(hBJ:B≤J)
  {a:R}(hD:D.IsPrime)(ha:∀x:R,x*a∈J↔x∈D)
  {q:PrimeSpectrum R}(hq:q.asIdeal∈B.minimalPrimes):
  localColength q J=(if D=q.asIdeal then 1 else 0) +
   localColength q (J⊔Ideal.span {a}):=by
 classical
 let A:=Localization.AtPrime q.asIdeal
 let f:R →+* A:=algebraMap R A
 have hmul:=length_factor (factor_localizes (S:=A) q.asIdeal.primeCompl ha)
 change Module.length A (A ⧸ J.map f)=_ +
  Module.length A (A ⧸ (J⊔Ideal.span {a}).map f)
 rw[Ideal.map_sup,Ideal.map_span,Set.image_singleton,hmul]
 congr 1
 by_cases h:D=q.asIdeal
 · subst D
   rw[ite_eq_left rfl,show q.asIdeal.map f=IsLocalRing.maximalIdeal A from
    Localization.AtPrime.map_eq_maximalIdeal]
   have:IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A):=
    isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).1
   exact Module.length_eq_one A _
 · rw[ite_eq_right h]
   have hBD:B≤D:=fun x hx=>(ha x).mp (J.mul_mem_right _ (hBJ hx))
   have hn:¬ D≤q.asIdeal:=fun hle=>h (hle.antisymm (hq.2 ⟨hD,hBD⟩ hle))
   exact localColength_eq_zero_of_not_le hn
section Weighted
variable{S k:Type*} [CommRing S][Field k][Algebra R S][Algebra k S]
 [Module.Flat R S]
private def lengthAfter(I:Ideal R):ℕ∞ :=
 Module.length k (S ⧸ I.map (algebraMap R S))
private theorem lengthAfter_step{J D:Ideal R}{a:R}
  (ha:∀x:R,x*a∈J↔x∈D):
  lengthAfter (S:=S) (k:=k) J =
   lengthAfter (S:=S) (k:=k) D+lengthAfter (S:=S) (k:=k) (J⊔Ideal.span {a}):=by
 let f:R →+* S:=algebraMap R S
 let b:=f a
 let H:=J.map f
 let E:=D.map f
 have hb:∀x:S,x*b∈H↔x∈E:=factor_flat ha
 have h:=Module.length_eq_add_of_exact
  (factorMul (k:=k) hb)
  (Ideal.Quotient.factorₐ k (le_sup_left:H≤H⊔Ideal.span {b})).toLinearMap
  (factorMul_injective hb) (Ideal.Quotient.factor_surjective le_sup_left) (factorMul_exact hb)
 unfold lengthAfter
 rw[Ideal.map_sup,Ideal.map_span,Set.image_singleton]
 exact h
private theorem sum_indicator_le(D:Ideal R)(qs:Finset (PrimeSpectrum R))(d:ℕ∞):
  (∑q∈qs,if D=q.asIdeal then d else 0)≤d:=by
 classical
 by_cases he:∃q∈qs,D=(q:PrimeSpectrum R).asIdeal
 · obtain⟨q,hq,heq⟩:=he
   rw[Finset.sum_eq_single_of_mem q hq,ite_eq_left heq]
   intro r _ hr
   exact ite_eq_right (fun her=>hr (PrimeSpectrum.ext (her.symm.trans heq)))
 · rw[Finset.sum_eq_zero fun q hq=>ite_eq_right (fun h=>he ⟨q,hq,h⟩)]
   exact zero_le
theorem weighted_lengths[IsNoetherianRing R](B:Ideal R)
  (qs:Finset (PrimeSpectrum R))(hmin:∀q∈qs,q.asIdeal∈B.minimalPrimes)
  (J:Ideal R)(hBJ:B≤J):
  ∑q∈qs,localColength q J*Module.length k (S ⧸ q.asIdeal.map (algebraMap R S)) ≤
   Module.length k (S ⧸ J.map (algebraMap R S)):=by
 classical
 change ∑q∈qs,localColength q J*lengthAfter (S:=S) (k:=k) q.asIdeal ≤
  lengthAfter (S:=S) (k:=k) J
 revert hBJ
 induction J using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
 | h J ih=>
  intro hBJ
  by_cases hJ:J= ⊤
  · subst J
    have hz (q:PrimeSpectrum R):localColength q ⊤ = 0:=
     localColength_eq_zero_of_not_le fun h=>q.isPrime.ne_top (top_le_iff.mp h)
    simp[hz]
  obtain⟨a,D,haJ,hD,hann⟩:=exists_prime_factor hJ
  let T:=J⊔Ideal.span {a}
  have hJT:J≤T:=le_sup_left
  have haT:a∈T:=Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  have hlt:J<T:=lt_of_le_of_ne hJT fun he=>haJ (he ▸ haT)
  let d:=lengthAfter (S:=S) (k:=k) D
  have hterm (q:PrimeSpectrum R) (hq:q∈qs):
    localColength q J*lengthAfter (S:=S) (k:=k) q.asIdeal =
     localColength q T*lengthAfter (S:=S) (k:=k) q.asIdeal +
      (if D=q.asIdeal then d else 0):=by
   rw[localColength_step hBJ hD hann (hmin q hq),add_mul,add_comm]
   by_cases he:D=q.asIdeal
   · simp[he,d,T]
   · simp[he,T]
  calc
   _=(∑q∈qs,localColength q T*lengthAfter (S:=S) (k:=k) q.asIdeal) +
     (∑q∈qs,if D=q.asIdeal then d else 0):=by
    rw[←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
   _≤lengthAfter (S:=S) (k:=k) T+d:=
    add_le_add (ih T hlt (hBJ.trans hJT)) (sum_indicator_le D qs d)
   _=lengthAfter (S:=S) (k:=k) J:=by
    rw[lengthAfter_step hann,add_comm]
end Weighted
end
end K1_14_3_4_4
end
section
namespace K1_13_6_2_4_2_1
noncomputable section
open Filter MvPolynomial Polynomial
variable{σ k:Type*} [Field k][Finite σ]
private theorem bounded_multiplier(J:Ideal (MvPolynomial σ k))(a:MvPolynomial σ k):
  ∃C:ℕ, ∀p∈J⊔Ideal.span {a}, ∃b:MvPolynomial σ k,
   b.totalDegree≤p.totalDegree+C∧Ideal.Quotient.mk J p=Ideal.Quotient.mk J (a*b):=by
 classical
 let K:=J⊔Ideal.span {a}
 let _:=Fintype.ofFinite σ
 let _:LinearOrder σ:=LinearOrder.lift' _ (Fintype.equivFin σ).injective
 have:WellFoundedGT σ:=Finite.to_wellFoundedGT
 let m:MonomialOrder σ:=MonomialOrder.degLex
 obtain⟨B,hB⟩:=m.exists_finset_standardExponents_iff K
 have hchoose (e: ↥B):∃f∈K,f≠0∧m.degree f≤e.val:=by
  have he:e.val∉m.standardExponents K:=fun h=>(hB _).mp h _ e.property le_rfl
  simp only[MonomialOrder.standardExponents,Set.mem_ofPred_eq,not_forall,not_imp,
   not_not] at he
  obtain⟨p,hp,hp0,hle⟩:=he
  exact⟨p,hp,hp0,hle⟩
 choose f hf hf0 hfe using hchoose
 have hlift (e: ↥B):∃u:MvPolynomial σ k,
   Ideal.Quotient.mk J (f e)=Ideal.Quotient.mk J (a*u):=by
  have he:=hf e
  change f e∈J⊔Ideal.span {a} at he
  rw[sup_comm] at he
  obtain⟨u,v,hv,heq⟩:=Ideal.mem_span_singleton_sup.mp he
  exact⟨u,by rw[←heq,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hv,add_zero,mul_comm]⟩
 choose u hu using hlift
 obtain⟨C,hC⟩:=Finite.exists_le (fun e=>(u e).totalDegree)
 refine⟨C,fun p hp=> ?_⟩
 obtain⟨g,r,hpr,hd,hr⟩:=m.div (b:=f) (fun e=>m.isUnit_leadingCoeff.mpr (hf0 e)) p
 have heq:p=(∑e∈g.support,g e*f e)+r:=by
  simpa only[Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul] using hpr
 have hsum:(∑e∈g.support,g e*f e)∈K:=
  K.sum_mem (fun e _=>K.mul_mem_left _ (hf e))
 have hrK:r∈K:=by
  rw[←add_sub_cancel_left (∑e∈g.support,g e*f e) r, ←heq]
  exact K.sub_mem hp hsum
 have hrstd:r∈m.standardSpace K:=by
  intro c hc
  exact(hB c).mpr (fun e he hle=>hr c hc ⟨e,he⟩ ((hfe ⟨e,he⟩).trans hle))
 rw[m.eq_zero_of_mem_standardSpace_of_mem hrstd hrK,add_zero] at heq
 refine⟨∑e∈g.support,g e*u e, ?_, ?_⟩
 · rw[←mem_restrictTotalDegree]
   apply Submodule.sum_mem
   intro e he
   rw[mem_restrictTotalDegree]
   have hgd:(g e).totalDegree≤p.totalDegree:=by
    have hprod:=degLex_totalDegree_monotone (hd e)
    rw[totalDegree_mul_of_isDomain (hf0 e) (Finsupp.mem_support_iff.mp he)] at hprod
    omega
   exact(totalDegree_mul _ _).trans (Nat.add_le_add hgd (hC e))
 · rw[heq,Finset.mul_sum,map_sum,map_sum]
   exact Finset.sum_congr rfl (fun e _=>by simp only[map_mul,hu,mul_left_comm])
private theorem hilbertFunction_upper{J Q:Ideal (MvPolynomial σ k)}{a:MvPolynomial σ k}
  (ha:∀x,x*a∈J↔x∈Q):
  ∃C:ℕ, ∀N:ℕ,affineHilbertFunction J N ≤
   affineHilbertFunction (J⊔Ideal.span {a}) N+affineHilbertFunction Q (N+C):=by
 let K:=J⊔Ideal.span {a}
 have hJK:J≤K:=le_sup_left
 obtain⟨C,hC⟩:=bounded_multiplier J a
 refine⟨C,fun N=> ?_⟩
 let π:=((Ideal.Quotient.factorₐ k hJK).toLinearMap.domRestrict (quotientDegreeLE J N)).codRestrict
  (quotientDegreeLE K N) fun x=>by
   obtain⟨p,hp,hpx⟩:=mem_quotientDegreeLE.mp x.property
   change Ideal.Quotient.factor hJK x∈quotientDegreeLE K N
   rw[←hpx,Ideal.Quotient.factor_mk]
   exact mk_mem_quotientDegreeLE hp
 have hsurj:Function.Surjective π:=by
  intro y
  obtain⟨p,hp,hpy⟩:=mem_quotientDegreeLE.mp y.property
  exact⟨⟨Ideal.Quotient.mk J p,mk_mem_quotientDegreeLE hp⟩,Subtype.ext hpy⟩
 let μ:=(K1_13_7_6_1.factorMul (k:=k) ha).domRestrict (quotientDegreeLE Q (N+C))
 let ι:=(quotientDegreeLE J N).subtype.comp (LinearMap.ker π).subtype
 have him (z:LinearMap.ker π):ι z∈LinearMap.range μ:=by
  obtain⟨p,hp,hpz⟩:=mem_quotientDegreeLE.mp z.val.property
  have hz:π z.val=0:=LinearMap.mem_ker.mp z.property
  have hpK:p∈K:=Ideal.Quotient.eq_zero_iff_mem.mp (by
   have hz':=congrArg (fun w:quotientDegreeLE K N=>(w:MvPolynomial σ k ⧸ K)) hz
   change Ideal.Quotient.factor hJK (z.val:MvPolynomial σ k ⧸ J)=0 at hz'
   rwa[←hpz,Ideal.Quotient.factor_mk] at hz')
  obtain⟨b,hb,he⟩:=hC p hpK
  refine⟨⟨Ideal.Quotient.mk Q b,mk_mem_quotientDegreeLE (hb.trans (Nat.add_le_add_right hp C))⟩, ?_⟩
  change K1_13_7_6_1.factorMul ha (Ideal.Quotient.mk Q b)=(z.val:MvPolynomial σ k ⧸ J)
  rw[K1_13_7_6_1.factorMul_mk, ←he,hpz]
 have hinj:Function.Injective (ι.codRestrict (LinearMap.range μ) him):=by
  intro x y hxy
  have hxy':(x.val:MvPolynomial σ k ⧸ J)=(y.val:MvPolynomial σ k ⧸ J):=
   congrArg (fun w:LinearMap.range μ=>(w:MvPolynomial σ k ⧸ J)) hxy
  exact Subtype.ext (Subtype.ext hxy')
 have hdim:=(LinearMap.finrank_le_finrank_of_injective hinj).trans μ.finrank_range_le
 have hrank:=π.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hsurj,finrank_top] at hrank
 exact hrank.ge.trans (Nat.add_le_add_left hdim _)
theorem proof:K1_13_6_2_4_2.c1:=by
 intro σ _ J Q a ha d hd
 let K:=J⊔Ideal.span {a}
 have hJQ:J≤Q:=fun x hx=>(ha x).mp (J.mul_mem_right _ hx)
 have hKd:=(natDegree_affineHilbertPolynomial_le_of_le (show J≤K from le_sup_left)).trans hd
 have hQd:=(natDegree_affineHilbertPolynomial_le_of_le hJQ).trans hd
 obtain⟨C,hC⟩:=hilbertFunction_upper ha
 let P:(Polynomial ℚ):=affineHilbertPolynomial K+taylor (C:ℚ) (affineHilbertPolynomial Q)
 have hPd:P.natDegree≤d:=
  (natDegree_add_le_of_le hKd ((natDegree_taylor _ _).trans_le hQd)).trans (max_self d).le
 have hcoeff:P.coeff d =
   (affineHilbertPolynomial K).coeff d+(affineHilbertPolynomial Q).coeff d:=by
  simp only[P,coeff_add,coeff_taylor_of_natDegree_le _ hQd]
 change (affineHilbertPolynomial J).coeff d ≤
  (affineHilbertPolynomial K).coeff d+(affineHilbertPolynomial Q).coeff d
 rw[←hcoeff]
 refine coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hd hPd ?_
 have hshift:Tendsto (fun n:ℕ=>n+C) atTop atTop:=
  tendsto_atTop_mono (fun n=>Nat.le_add_right n C) tendsto_id
 filter_upwards [eventually_eval_affineHilbertPolynomial J,eventually_eval_affineHilbertPolynomial K,
  hshift.eventually (eventually_eval_affineHilbertPolynomial Q)] with N hJ hK hQ
 simp only[P,Polynomial.eval_add,taylor_eval]
 rw[←Nat.cast_add,hJ,hK,hQ]
 exact_mod_cast hC N
end
end K1_13_6_2_4_2_1
end
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
set_option autoImplicit true
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
theorem cancel_principal{R:Type*} [CommRing R]{M:Ideal R}{f a:R}{n:ℕ}
  (hM:M=Ideal.span {f})(hf:Function.Injective (fun x:R=>f*x))
  (h:f*a∈M^(n+1)):a∈M^n:=by
 rw[pow_succ',show M*M^n=Ideal.span {f}*M^n from congrArg (· * M^n) hM] at h
 obtain⟨b,hb,he⟩:=Ideal.mem_span_singleton_mul.mp h
 exact(hf he) ▸ hb
private theorem pow_le_factor_sup{R:Type*} [CommRing R]{M F T:Ideal R}
  (hM:M=F⊔T)(n:ℕ):M^(n+1)≤F*M^n⊔T^(n+1):=by
 induction n with
 | zero=>simpa using hM.le
 | succ n ih=>
  have hTM:T≤M:=hM ▸ le_sup_right
  calc
   M^(n+1+1)=(F⊔T)*M^(n+1):=by rw[pow_succ', ←hM]
   _=F*M^(n+1)⊔T*M^(n+1):=Ideal.sup_mul F T _
   _≤F*M^(n+1)⊔T*(F*M^n⊔T^(n+1)):=
    sup_le_sup_left (Ideal.mul_mono_right ih) _
   _≤F*M^(n+1)⊔T^(n+1+1):=by
    rw[Ideal.mul_sup, ←mul_assoc T F,mul_comm T F,mul_assoc, ←pow_succ' T]
    apply sup_le le_sup_left (sup_le ?_ le_sup_right)
    rw[pow_succ' M]
    exact(Ideal.mul_mono_right (Ideal.mul_mono_left hTM)).trans le_sup_left
theorem cancel_pair{R:Type*} [CommRing R][IsDomain R]{M:Ideal R}
  {f t a:R}{n:ℕ}(hf:Prime f)(hM:M=Ideal.span {f,t})
  (h:f*a∈M^(n+1)):a∈M^n:=by
 let F:Ideal R:=Ideal.span {f}
 let T:Ideal R:=Ideal.span {t}
 have hs:M=F⊔T:=hM.trans (Ideal.span_insert _ _)
 have hinj:Function.Injective (fun x:R=>f*x):=fun _ _ h=>mul_left_cancel₀ hf.ne_zero h
 by_cases ht:f∣t
 · have hTF:T≤F:=Ideal.span_singleton_le_span_singleton.mpr ht
   exact cancel_principal (hs.trans (sup_eq_left.mpr hTF)) hinj h
 have hparts:=pow_le_factor_sup hs n h
 obtain⟨b,hb,c,hc,he⟩:=Submodule.mem_sup.mp hparts
 obtain⟨x,hx,rfl⟩:=Ideal.mem_span_singleton_mul.mp hb
 change c∈(Ideal.span ({t}:Set R))^(n+1) at hc
 rw[Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hc
 obtain⟨y,rfl⟩:=hc
 have hdiv:f∣t^(n+1)*y:=⟨a-x,by
  rw[mul_sub, ←he,add_sub_cancel_left]⟩
 obtain⟨z,rfl⟩:=(hf.dvd_or_dvd hdiv).resolve_left (fun hd=>ht (hf.dvd_of_dvd_pow hd))
 have ha:x+t^(n+1)*z=a:=hinj (by
  change f*(x+t^(n+1)*z)=f*a
  rw[mul_add, ←mul_left_comm (t^(n+1)) f]
  exact he)
 have htM:t∈M:=hM ▸ Ideal.subset_span (by simp)
 rw[←ha]
 exact(M^n).add_mem hx ((M^n).mul_mem_right _
  (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow htM (n+1))))
theorem order_dual_iff(I:Ideal Ambient)[I.IsPrime](hd:dual I)(P:Jet)(n:ℕ):
  orderOn I P n↔parentLocalMap I (toJet P)∈(I.map (parentLocalMap I))^n:=by
 simp only[orderOn,ite_eq_left hd,sup_bot_eq]
 rw[←Ideal.map_pow,IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl (ParentLocal I)]
 rfl
theorem order_rankOne_iff(I:Ideal Ambient)[I.IsPrime](hd:¬ dual I)(P:Jet)(n:ℕ):
  orderOn I P n↔jetQuotientMap I (parentLocalMap I (toJet P)) ∈
   ((I.map (parentLocalMap I)).map (jetQuotientMap I))^n:=by
 simp only[orderOn,ite_eq_right hd]
 rw[←Ideal.map_pow (jetQuotientMap I) (I.map (parentLocalMap I)) n,
  Ideal.mem_quotient_iff_mem_sup, ←Ideal.map_pow, ←Ideal.map_sup,
  IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl (ParentLocal I)]
 rfl
theorem lower_order{I:Ideal Ambient}{P:Jet}{a b:ℕ}(hab:a≤b)
  (h:orderOn I P b):orderOn I P a:=by
 classical
 obtain⟨s,hs,h⟩:=h
 let J:Ideal Ambient:=if dual I then ⊥ else jetImageIdeal I
 have hle:I^b⊔J≤I^a⊔J:=sup_le_sup_right (Ideal.pow_le_pow_right hab) J
 exact⟨s,hs,hle h⟩
theorem cancel_unit{I:Ideal Ambient}(hp:I.IsPrime){g:Equation}{P:Jet}{m:ℕ}
  (hg:ordinaryIncl g∉I)(h:orderOn I (C g*P) m):orderOn I P m:=by
 obtain⟨a,ha,h⟩:=h
 refine⟨a*ordinaryIncl g,fun hz=>(hp.mem_or_mem hz).elim ha hg, ?_⟩
 simpa only[map_mul,ordinaryIncl_apply,mul_assoc] using h
theorem cancel_power{I:Ideal Ambient}{f:Equation}{P:Jet}{m r e:ℕ}
  (cancel:∀Q n,orderOn I (C f*Q) (n+1)→ orderOn I Q n)(he:e<r)
  (hm:r≤ m)(h:orderOn I (C (f^e)*P) m):orderOn I P (m+1-r):=by
 let n:=m+1-r
 have hne:n+e≤ m:=by omega
 have h':=lower_order hne h
 clear h hne he hm
 induction e with
 | zero=>simpa using h'
 | succ e ih=>
  apply ih
  apply cancel
  simpa only[pow_succ',map_mul,mul_assoc,Nat.add_assoc,Nat.succ_eq_add_one] using h'
end
end K1_14_2_2_4_3
end
section
namespace K1_13_6_2_4_1
noncomputable section
open K1_13_6 K1_13_6_3_6 MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem degree_slotWeight{σ:Type}(s:σ→Fin 5)(a:σ →₀ ℕ):
  (Finsupp.weight (slotWeight s) a).degree=a.degree:=by
 have h:Finsupp.degree.comp (Finsupp.weight (slotWeight s))=Finsupp.degree:=by
  ext j
  simp[Finsupp.weight_single,slotWeight,unitGrade]
 exact DFunLike.congr_fun h a
private theorem piece_fg{σ:Type} [Finite σ](s:σ→Fin 5)(t:Grade):
  (piece s t).FG:=by
 change (weightedHomogeneousSubmodule GeoField (slotWeight s) t).FG
 rw[weightedHomogeneousSubmodule_eq_finsupp_supported, ←Module.Finite.iff_fg]
 have hs:{a:σ →₀ ℕ | Finsupp.weight (slotWeight s) a=t}.Finite:=by
  refine(Finsupp.finite_of_degree_eq t.degree).subset ?_
  intro a ha
  change Finsupp.weight (slotWeight s) a=t at ha
  change a.degree=t.degree
  exact(degree_slotWeight s a).symm.trans (congrArg Finsupp.degree ha)
 have:=hs.to_subtype
 exact Module.Finite.of_basis
  (basisRestrictSupport GeoField {a:σ →₀ ℕ | Finsupp.weight (slotWeight s) a=t})
abbrev quotientPiece{σ:Type} (s:σ→Fin 5) (J:Ideal (MvPolynomial σ GeoField))
  (t:Grade):=
 (piece s t).map (Ideal.Quotient.mkₐ GeoField J).toLinearMap
instance {σ:Type} [Finite σ] (s:σ→Fin 5) (J:Ideal (MvPolynomial σ GeoField))
  (t:Grade):Module.Finite GeoField (quotientPiece s J t):=
 Module.Finite.iff_fg.mpr ((piece_fg s t).map _)
theorem homogeneous_cut_exact{σ:Type} [Finite σ](s:σ→Fin 5)
  (J:Ideal (MvPolynomial σ GeoField))(hJ:J.IsHomogeneous (piece s))
  (i:Fin 5)(g:MvPolynomial σ GeoField)(hg:g∈piece s (unitGrade i)):
  (J⊔Ideal.span {g}).IsHomogeneous (piece s) ∧
   ∀t:Grade,gradedHilbert s (J⊔Ideal.span {g}) (t+unitGrade i) +
    gradedHilbert s (J.colon {g}) t=gradedHilbert s J (t+unitGrade i):=by
 have hspan:(Ideal.span {g}).IsHomogeneous (piece s):=
  Ideal.homogeneous_span _ _ (by
   intro x hx
   obtain rfl:x=g:=hx
   exact⟨unitGrade i,hg⟩)
 refine⟨hJ.sup hspan, ?_⟩
 intro t
 let K:=J⊔Ideal.span {g}
 let A:=J.colon {g}
 let e:=unitGrade i
 let q:=Ideal.Quotient.factorₐ GeoField (show J≤K from le_sup_left)
 let cut:quotientPiece s J (t+e) →ₗ[GeoField] quotientPiece s K (t+e):=
  (q.toLinearMap.domRestrict _).codRestrict _ fun y=>by
   obtain⟨b,hb,hby⟩:=y.property
   exact⟨b,hb,by simpa[q] using congrArg q hby⟩
 have hsurj:Function.Surjective cut:=by
  intro y
  obtain⟨b,hb,hby⟩:=y.property
  exact⟨⟨Ideal.Quotient.mk J b,⟨b,hb,rfl⟩⟩,Subtype.ext (by simpa[cut,q] using hby)⟩
 let mu:=(quotientMul J g).restrictScalars GeoField
 let emb:quotientPiece s A t →ₗ[GeoField] quotientPiece s J (t+e):=
  (mu.domRestrict _).codRestrict _ fun y=>by
   obtain⟨b,hb,hby⟩:=y.property
   have hbg:b*g∈piece s (t+e):=
    IsWeightedHomogeneous.mul hb hg
   refine⟨b*g,hbg, ?_⟩
   change Ideal.Quotient.mk J (b*g)=mu y.val
   change Ideal.Quotient.mk A b=y.val at hby
   rw[←hby]
   exact(quotientMul_mk J g b).symm
 have hInj:Function.Injective emb:=fun y z h=>
  Subtype.ext (quotientMul_injective J g (congrArg Subtype.val h))
 have hker:LinearMap.ker cut=LinearMap.range emb:=by
  ext y
  obtain⟨b,hb,hby⟩:=y.property
  have hy:y=⟨Ideal.Quotient.mk J b,⟨b,hb,rfl⟩⟩:=Subtype.ext hby.symm
  rw[hy,LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hz
    have hkb:b∈K:=by
     apply Ideal.Quotient.eq_zero_iff_mem.mp
     simpa[cut,q] using congrArg Subtype.val hz
    obtain⟨a,ha,c,hc,hac⟩:=Submodule.mem_sup.mp hkb
    obtain⟨d,rfl⟩:=Ideal.mem_span_singleton'.mp hc
    let m:=weightedHomogeneousComponent (slotWeight s) t d
    have hm:m∈piece s t:=weightedHomogeneousComponent_mem _ _ _
    have ha':=weightedHomogeneousComponent_mem_of_mem _ _ hJ ha (t+e)
    have hb':b.IsWeightedHomogeneous (slotWeight s) (t+e):=hb
    have hdecomp:=congrArg (weightedHomogeneousComponent (slotWeight s) (t+e)) hac
    rw[map_add,component_mul_of_grade s hg,weightedHomogeneousComponent_eq_self hb'] at hdecomp
    refine⟨⟨Ideal.Quotient.mk A m,⟨m,hm,rfl⟩⟩,Subtype.ext ?_⟩
    change quotientMul J g (Ideal.Quotient.mk A m)=Ideal.Quotient.mk J b
    rw[quotientMul_mk, ←hdecomp,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha',zero_add]
  · rintro ⟨z,hz⟩
    obtain⟨a,_,haz⟩:=z.property
    apply Subtype.ext
    change Ideal.Quotient.mk K b=0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hm:a*g∈K:=
     Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a,rfl⟩)
    have he:=congrArg Subtype.val hz
    change mu z.val=Ideal.Quotient.mk J b at he
    rw[←haz] at he
    change quotientMul J g (Ideal.Quotient.mk A a)=Ideal.Quotient.mk J b at he
    rw[quotientMul_mk,Ideal.Quotient.eq] at he
    have hsub:a*g-(a*g-b)∈K:=K.sub_mem hm ((show J≤K from le_sup_left) he)
    rwa[sub_sub_cancel] at hsub
 have hrank:=cut.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hsurj,finrank_top,hker,LinearMap.finrank_range_of_inj hInj] at hrank
 exact hrank
end
end K1_13_6_2_4_1
end
end
section
set_option maxHeartbeats 350000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2
open IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev SeedChart:=MvPolynomial (Fin 2) Seeds
private abbrev seedVariables:Fin 4 ≃ Fin 2 ⊕ Fin 2:=
 finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
private def seedChart:Ambient ≃+* SeedChart:=
 ((MvPolynomial.renameEquiv FX seedVariables).trans
  (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
private theorem seedMap:
  mapGenericSeed=(algebraMap SeedChart FibreRing).comp seedChart.toRingHom:=by
 have hChart:
   (algebraMap SeedChart FibreRing).comp seedChart.toRingHom =
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
     (Sum.elim MvPolynomial.X (fun i=>MvPolynomial.C (generic i)) ∘ seedVariables):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[seedChart]
    rfl
  · intro i
    rw[RingHom.comp_apply,MvPolynomial.eval₂Hom_X',Function.comp_apply]
    change algebraMap SeedChart FibreRing
     (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
      (MvPolynomial.renameEquiv FX seedVariables (MvPolynomial.X i)))=_
    rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,MvPolynomial.algebraMap_def]
    cases seedVariables i<;>simp[generic]
 rw[hChart]
 apply MvPolynomial.ringHom_ext
 · intro c
   simp only[mapGenericSeed,MvPolynomial.eval₂Hom_C]
 · intro i
   simp only[mapGenericSeed,MvPolynomial.eval₂Hom_X',Function.comp_apply]
   fin_cases i<;>rfl
private theorem height_bivariate_maximal{F:Type*} [Field F]
  (J:Ideal (MvPolynomial (Fin 2) F))[J.IsMaximal]:J.height=2:=by
 let e:=(MvPolynomial.finSuccEquiv F 1).toRingEquiv
 let P:=J.map e.toRingHom
 let A:=MvPolynomial (Fin 1) F
 have hP:P.IsMaximal:=Ideal.map_isMaximal_of_equiv e
 let q:=P.comap (Polynomial.C:A →+* Polynomial A)
 have hq:q.IsMaximal:=Polynomial.isMaximal_comap_C_of_isJacobsonRing P
 have hdim:q.height=1:=by
  let e₁:=(MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingEquiv
  let q':=q.map e₁.toRingHom
  have hq':q'.IsMaximal:=Ideal.map_isMaximal_of_equiv e₁
  exact(e₁.height_map q).symm.trans
   (IsPrincipalIdealRing.height_eq_one_of_isMaximal q' (Polynomial.not_isField F))
 have hqP:P.LiesOver q:=⟨rfl⟩
 calc
  J.height=P.height:=(e.height_map J).symm
  _=q.height+1:=Polynomial.height_eq_height_add_one q P
  _=2:=by rw[hdim,one_add_one_eq_two]
private theorem localized_height{A F:Type*} [CommRing A][Field F]
  [Algebra A (MvPolynomial (Fin 2) F)](S:Submonoid A)
  [IsLocalization S (MvPolynomial (Fin 2) F)]
  (P:Ideal A)[P.IsPrime]
  (hproper:P.map (algebraMap A (MvPolynomial (Fin 2) F))≠ ⊤)
  (hfin:Module.Finite F
   (MvPolynomial (Fin 2) F ⧸ P.map (algebraMap A (MvPolynomial (Fin 2) F)))):
  P.height=2:=by
 let B:=MvPolynomial (Fin 2) F
 let Q:=P.map (algebraMap A B)
 have hd:=(IsLocalization.map_algebraMap_ne_top_iff_disjoint S B P).mp hproper
 have hQ:Q.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint S B P inferInstance hd
 let:Field (B ⧸ Q):=fieldOfFiniteDimensional F _
 have:Q.IsMaximal:=Ideal.Quotient.maximal_of_isField Q (Field.toIsField _)
 exact(IsLocalization.height_map_of_disjoint S P hd).symm.trans (height_bivariate_maximal Q)
theorem active_height{I:Ideal Ambient}(hI:Active I):I.height=2:=by
 let S:Submonoid SeedChart:=(nonZeroDivisors Seeds).map MvPolynomial.C
 let P:=I.map seedChart.toRingHom
 let J:=I.map mapGenericSeed
 have hJ:J=P.map (algebraMap SeedChart FibreRing):=by
  rw[Ideal.map_map, ←seedMap]
 have hP:P.IsPrime:=by
  change (I.map (seedChart:Ambient →+* SeedChart)).IsPrime
  rw[Ideal.map_comap_of_equiv seedChart]
  exact hI.prime.comap _
 have hproper:J≠ ⊤ := by
  intro ht
  let:Subsingleton (FibreRing ⧸ J):=Ideal.Quotient.subsingleton_iff.mpr ht
  exact hI.seed_size.1.ne' (Module.finrank_eq_zero_of_subsingleton SeedField (FibreRing ⧸ J))
 have hfin:Module.Finite SeedField (FibreRing ⧸ J):=hI.seed_finite
 have hproperP:P.map (algebraMap SeedChart FibreRing)≠ ⊤ := by
  rw[←hJ]
  exact hproper
 have hfinP:Module.Finite SeedField (FibreRing ⧸ P.map (algebraMap SeedChart FibreRing)):=by
  rw[←hJ]
  exact hfin
 have hlocal:IsLocalization S FibreRing:=
  MvPolynomial.isLocalization (nonZeroDivisors Seeds) SeedField
 have hPheight:P.height=2:=by
  exact localized_height (A:=SeedChart) (F:=SeedField) S P hproperP hfinP
 rw[←RingEquiv.height_map seedChart I]
 exact hPheight
theorem local_mem_of_order{I:Ideal Ambient} [I.IsPrime]
  {J:Ideal Ambient}{f:Ambient}{n:ℕ}
  (h:∃a:Ambient,a∉I∧a*f∈I^n⊔J):
  algebraMap Ambient (Localization.AtPrime I) f ∈
   (maximalIdeal (Localization.AtPrime I))^n ⊔
    J.map (algebraMap Ambient (Localization.AtPrime I)):=by
 let R:=Localization.AtPrime I
 let φ:=algebraMap Ambient R
 obtain⟨a,ha,haf⟩:=h
 have hb:=Ideal.mem_map_of_mem φ haf
 rw[Ideal.map_sup,Ideal.map_pow,IsLocalization.AtPrime.map_eq_maximalIdeal,map_mul] at hb
 let B:=(maximalIdeal R)^n⊔J.map φ
 have hu:IsUnit (φ a):=(IsLocalization.AtPrime.isUnit_to_map_iff R I a).mpr ha
 obtain⟨u,hu⟩:=hu
 change φ a*φ f∈B at hb
 rw[←hu] at hb
 simpa[←mul_assoc] using B.mul_mem_left (↑u⁻¹:R) hb
end
end K1_14_2_2_4_4
end
section
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4
open IsLocalRing
theorem proof:K1_14_2_2_4.c4:=by
 classical
 intro P Q I hI n hn hP hQ
 let:I.IsPrime:=hI.prime
 let R:=Localization.AtPrime I
 let:CommRing R:=inferInstanceAs (CommRing (Localization.AtPrime I))
 let φ:=algebraMap Ambient R
 have hdim:ringKrullDim R=2:=by
  rw[IsLocalization.AtPrime.ringKrullDim_eq_height I R,active_height hI]
  rfl
 change (↑(if dual I then n^2 else n:ℕ):ℕ∞) ≤
  Module.length R (R ⧸ ((Ideal.span {toJet P,toJet Q}).map φ:Submodule R R))
 rw[Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
 by_cases hD:dual I
 · rw[ite_eq_left hD]
   rw[orderOn,ite_eq_left hD] at hP hQ
   have hp:=local_mem_of_order hP
   have hq:=local_mem_of_order hQ
   have hbase:IsRegularRing FX:=inferInstance
   have hambient:IsRegularRing Ambient:=MvPolynomial.isRegularRing_of_isRegularRing FX
   have hregular:IsRegularLocalRing R:=
    IsRegularRing.isRegularLocalRing_localization (R:=Ambient) I
   have hfactor:UniqueFactorizationMonoid Ambient:=
    MvPolynomial.uniqueFactorizationMonoid (Fin 4)
   have hlocalFactor:UniqueFactorizationMonoid R:=
    UniqueFactorizationMonoid.of_isLocalization I.primeCompl R
   have hdomain:IsDomain R:=inferInstanceAs (IsDomain (Localization.AtPrime I))
   exact square_length_of_hilbert (maximalIdeal R) (regular_surface_hilbert (R:=R) hdim)
    hn (by simpa only[Ideal.map_bot,sup_bot_eq] using hp)
    (by simpa only[Ideal.map_bot,sup_bot_eq] using hq)
 · rw[ite_eq_right hD]
   rw[orderOn,ite_eq_right hD] at hP hQ
   obtain⟨G,_,hG⟩:=K1_14_2_2_5.jet_image_principal hI hD
   have hGI:jetPlaneIncl G∈I:=by
    change G∈I.comap jetPlaneIncl
    rw[hG]
    exact Ideal.mem_span_singleton_self G
   have hX:φ (jetPlaneIncl G)∈maximalIdeal R:=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R I _).mpr hGI
   have hM:1<(maximalIdeal R).height:=by
    have h:=maximalIdeal_height_eq_ringKrullDim (R:=R)
    rw[hdim] at h
    have he:(maximalIdeal R).height=2:=WithBot.coe_injective h
    rw[he]
    decide
   have hp:=local_mem_of_order hP
   have hq:=local_mem_of_order hQ
   simp only[hG,Ideal.map_span,Set.image_singleton] at hp hq
   exact linear_length hX hM hp hq
end
end K1_14_2_2_4_4
end
end
end
