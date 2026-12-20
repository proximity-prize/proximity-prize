import ProximityPrize.SubmissionLower.LocalRingGlue

/-!
Specialization of a native order along a regular chart.  In passing from
a surface to a curve the old denominator may vanish.  We factor at the
geometric chart, using all branches through the new prime, then reflect
the resulting ideal membership into its native local ring.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve13
noncomputable section
open Finset
open Part26 (NativeJets extendJets chartMap ChartRing contact tangent)
open K1_13_6 (GenericField GeoField GeoJets)
open MvPolynomial (C pderiv)
open scoped Classical TensorProduct

section Powers

variable {A:Type*} [CommRing A] [IsDomain A]

private theorem cancel_prime_pow {z x y:A} (hp:Prime z) (hx: ¬ z ∣ x)
    (n:ℕ) (h:z^n ∣ x*y):z^n ∣ y:=by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    have hd:= (dvd_pow_self z (Nat.succ_ne_zero n)).trans h
    obtain ⟨w,rfl⟩:= (hp.dvd_or_dvd hd).resolve_left hx
    obtain ⟨u,hu⟩:=h
    rw [pow_succ',mul_left_comm x z,mul_assoc] at hu
    obtain ⟨v,hv⟩:=ih (y:=w) ⟨u,mul_left_cancel₀ hp.ne_zero hu⟩
    exact ⟨v,by rw [hv,pow_succ',mul_assoc]⟩

private theorem cancel_power {J:Ideal A} (hp:J.IsPrime)
    (gen: ∃ z,J = Ideal.span {z}) {n:ℕ} {d q:A} (hd:d ∉ J)
    (hm:d*q ∈ J^n):q ∈ J^n:=by
  obtain ⟨z,hz⟩:=gen
  by_cases hn:n = 0
  · rw [hn,pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top
  by_cases h:z = 0
  · have hq:= (hp.mem_or_mem (Ideal.pow_le_self hn hm)).resolve_left hd
    rw [hz,h,Ideal.span_singleton_zero] at hq
    rw [Ideal.mem_bot.mp hq]
    exact Ideal.zero_mem _
  have hprime:Prime z:= (Ideal.span_singleton_prime h).mp (hz ▸ hp)
  rw [hz,Ideal.mem_span_singleton] at hd
  rw [hz,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm ⊢
  exact cancel_prime_pow hprime hd n hm

/-- Common divisibility at the incomparable principal primes is divisibility
by a power of one element lying on all of them. -/
private theorem common_factor {ι:Type*} (s:Finset ι) (J:ι → Ideal A)
    (spec: ∀ i ∈ s,(J i).IsPrime ∧ ∃ z,J i = Ideal.span {z})
    (apart: ∀ i ∈ s,∀ j ∈ s,i ≠ j → ¬ J i ≤ J j)
    {n:ℕ} {q:A} (h: ∀ i ∈ s,q ∈ J i ^ n) :
    ∃ z,(∀ i ∈ s,z ∈ J i) ∧ z^n ∣ q:=by
  induction s using Finset.induction_on generalizing q with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i s hi ih =>
    have mem (j) (hj:j ∈ s):j ∈ insert i s:=mem_insert_of_mem hj
    have hin:=mem_insert_self i s
    obtain ⟨u,hu⟩:= (spec i hin).2
    have hpow:=h i hin
    rw [hu,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hpow
    obtain ⟨v,hv⟩:=hpow
    have hrem (j) (hj:j ∈ s):v ∈ J j ^ n:=by
      have hp:=spec j (mem j hj)
      have hout:u ∉ J j:=fun hm =>
        apart i hin j (mem j hj) (fun e => hi (e.symm ▸ hj))
          (hu.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr hm))
      have hn:u ^ n ∉ J j:=fun hm => hout (hp.1.mem_of_pow_mem n hm)
      apply cancel_power hp.1 hp.2 hn
      rw [← hv]
      exact h j (mem j hj)
    obtain ⟨z,hz,hd⟩:=ih (q:=v) (fun j hj => spec j (mem j hj))
      (fun j hj k hk => apart j (mem j hj) k (mem k hk)) hrem
    refine ⟨u*z,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [hu]
        exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
      · exact (J j).mul_mem_left u (hz j hj)
    · rw [mul_pow,hv]
      exact mul_dvd_mul (dvd_refl _) hd

end Powers

section Branches

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem integral:Algebra.IsIntegral NativeJets GeoJets:=by
  constructor
  intro x
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨f,hm,hf⟩:=Algebra.IsIntegral.isIntegral (R:=GenericField) a
    refine ⟨f.map (C:GenericField →+* NativeJets),hm.map _,?_⟩
    have he: (algebraMap NativeJets GeoJets).comp (C:GenericField →+* NativeJets) =
        (C:GeoField →+* GeoJets).comp (algebraMap GenericField GeoField):=by
      exact RingHom.ext fun _ => MvPolynomial.map_C _ _
    rw [Polynomial.eval₂_map,he,← Polynomial.hom_eval₂,hf,map_zero]
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul_X p i h =>
    apply h.mul
    have he: (MvPolynomial.X i:GeoJets) =
        algebraMap NativeJets GeoJets (MvPolynomial.X i):=by
      rw [MvPolynomial.algebraMap_def,MvPolynomial.map_X]
    rw [he]
    exact isIntegral_algebraMap

private theorem cancel_flat {R S:Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {P:Ideal R} [P.IsPrime]
    {d:R} (hd:d ∉ P) {y:S}
    (h:algebraMap R S d * y ∈ P.map (algebraMap R S)) :
    y ∈ P.map (algebraMap R S):=by
  let J:=P.map (algebraMap R S)
  let e:=Algebra.TensorProduct.quotIdealMapEquivTensorQuot S P
  have he (z:S):e (Ideal.Quotient.mk J z) = z ⊗ₜ[R] (1:R ⧸ P):=e.commutes z
  let f: (R ⧸ P) →ₗ[R] R ⧸ P:=LinearMap.mulLeft R (Ideal.Quotient.mk P d)
  have hf:Function.Injective f:=
    mul_right_injective₀ (show Ideal.Quotient.mk P d ≠ 0 from
      fun a => hd (Ideal.Quotient.eq_zero_iff_mem.mp a))
  have hi:Function.Injective (f.baseChange S):=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  change y ∈ J
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply e.injective
  rw [map_zero,he]
  apply hi
  rw [map_zero,LinearMap.baseChange_tmul]
  change y ⊗ₜ[R] (algebraMap R (R ⧸ P) d * 1) = 0
  rw [← Algebra.smul_def,← TensorProduct.smul_tmul,Algebra.smul_def,
    ← he,Ideal.Quotient.eq_zero_iff_mem.mpr h,map_zero]

variable {P:Ideal NativeJets} {g q:NativeJets}

def branches (P:Ideal NativeJets):Finset (Ideal GeoJets):=
  (P.map extendJets).minimalPrimesFinset.filter fun B => B.comap extendJets = P

theorem branch_iff {B:Ideal GeoJets} (hp:P.IsPrime) :
    B ∈ branches P ↔ B.IsPrime ∧ B.comap extendJets = P:=by
  constructor
  · intro h
    obtain ⟨hm,he⟩:=mem_filter.mp h
    exact ⟨(Ideal.mem_minimalPrimesFinset.mp hm).isPrime,he⟩
  · rintro ⟨hb,he⟩
    have hm:P.IsMinimalPrime P:= ⟨⟨hp,le_rfl⟩,fun _ h _ => h.2⟩
    exact mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr (Part26.lift_minimal hm hb he),he⟩

/-- The tangent gives reduced generic fibres.  The colon of any element
outside the extended ideal then misses at least one geometric branch. -/
theorem mem_extension_iff (hm: (Ideal.span {g,q}).IsMinimalPrime P)
    (hr:IsRelPrime g q) (hs:pderiv 3 g ∉ P)
    (i:Fin 4) (hd: ∃ x ∈ P,tangent g i x ∉ P) (z:GeoJets) :
    z ∈ P.map extendJets ↔ ∀ B ∈ branches P,z ∈ B:=by
  letI:P.IsPrime:=hm.isPrime
  constructor
  · exact fun hz B hb => (Ideal.map_le_iff_le_comap.mpr
      ((branch_iff hm.isPrime).mp hb).2.ge) hz
  intro h
  letI:Algebra.IsIntegral NativeJets GeoJets:=integral
  letI:Module.Flat NativeJets GeoJets:=RingHom.flat_algebraMap_iff.mp
    (show (algebraMap NativeJets GeoJets).Flat from Join14.flat_extend)
  let J:= (P.map extendJets).colon {z}
  by_contra bad
  have hle:J.under NativeJets ≤ P:=by
    intro d hd'
    change extendJets d ∈ (P.map extendJets).colon {z} at hd'
    rw [Submodule.mem_colon_singleton,smul_eq_mul] at hd'
    by_contra hn
    exact bad (cancel_flat (S:=GeoJets) (P:=P) (y:=z) hn hd')
  obtain ⟨B,hB,hb,he⟩:=Ideal.exists_ideal_over_prime_of_isIntegral P J hle
  change B.comap extendJets = P at he
  obtain ⟨u,hu,hum⟩:=Part26.branch_local_eq hm hr hs i hd hb he z
    (h B ((branch_iff hm.isPrime).mpr ⟨hb,he⟩))
  apply hu
  apply hB
  change u ∈ (P.map extendJets).colon {z}
  rwa [Submodule.mem_colon_singleton,smul_eq_mul]

end Branches

section Chart

variable (M:Ideal GeoJets) [hM:M.IsPrime] (f:GeoJets)

/-- The domain needed by the geometric factoriality theorem at an arbitrary
prime on the regular locus, including a prime which is not a mark. -/
theorem regular_domain (hf:f ∈ M) (hs:pderiv 3 f ∉ M) :
    IsDomain (ChartRing M f):=by
  let L:=Localization.AtPrime M
  let j:=algebraMap GeoJets L
  let m:=IsLocalRing.maximalIdeal L
  letI:UniqueFactorizationMonoid L:=
    UniqueFactorizationMonoid.of_isLocalization M.primeCompl L
  have hfirst:j f ∉ m^2:=by
    change j f ∉ IsLocalRing.maximalIdeal L ^ 2
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M L,← Ideal.map_pow]
    intro h
    obtain ⟨s,hs',hprod⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
      M.primeCompl L (M^2) f).mp h
    have hd: ∀ z ∈ M^2,pderiv 3 z ∈ M:=by
      intro z hz
      rw [pow_two] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro a ha b hb
        rw [MvPolynomial.pderiv_mul]
        exact M.add_mem (M.mul_mem_left _ hb) (M.mul_mem_right _ ha)
      · intro a b ha hb
        rw [map_add]
        exact M.add_mem ha hb
    have h' :=hd _ hprod
    rw [MvPolynomial.pderiv_mul] at h'
    exact hs ((hM.mem_or_mem ((M.add_mem_iff_right (M.mul_mem_left _ hf)).mp h')).resolve_left hs')
  have hm:j f ∈ m:= (IsLocalization.AtPrime.to_map_mem_maximal_iff L M f).mpr hf
  have hn:j f ≠ 0:=fun he => hfirst (he.symm ▸ (m^2).zero_mem)
  have hi:Irreducible (j f):=by
    refine ⟨hm,fun a b he => ?_⟩
    by_contra! h
    apply hfirst
    rw [he,pow_two]
    exact Ideal.mul_mem_mul (show a ∈ m from h.1) (show b ∈ m from h.2)
  haveI: ((Ideal.span {f}).map j).IsPrime:=by
    rw [Ideal.map_span,Set.image_singleton]
    exact (Ideal.span_singleton_prime hn).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi)
  change IsDomain (L ⧸ (Ideal.span {f}).map j)
  infer_instance

private theorem chart_rep (x:ChartRing M f) :
    ∃ a b:GeoJets,b ∉ M ∧ x * chartMap M f b = chartMap M f a:=by
  let L:=Localization.AtPrime M
  let j:=algebraMap GeoJets L
  let π:=Ideal.Quotient.mk ((Ideal.span {f}).map j)
  obtain ⟨u,hu⟩:= (show Function.Surjective π from Ideal.Quotient.mk_surjective) x
  obtain ⟨⟨a,b⟩,he⟩:=IsLocalization.surj M.primeCompl u
  refine ⟨a,b.val,b.property,?_⟩
  change u * j b.val = j a at he
  change x * π (j b.val) = π (j a)
  rw [← hu,← map_mul,he]

private theorem chart_unit {b:GeoJets} (hb:b ∉ M):IsUnit (chartMap M f b):=
  ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime M) M b).mpr hb).map
    (Ideal.Quotient.mk ((Ideal.span {f}).map (algebraMap GeoJets (Localization.AtPrime M))))

/-- A branch which does not pass through M can be imposed by multiplying
the numerator by an element invertible at M. -/
private theorem avoid_others (T:Finset (Ideal GeoJets)) {a:GeoJets}
    (ha: ∀ B ∈ T,B ≤ M → a ∈ B) :
    ∃ u ∉ M,∀ B ∈ T,u*a ∈ B:=by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,fun h => hM.ne_top (M.eq_top_of_isUnit_mem h isUnit_one),by simp⟩
  | @insert B T hB ih =>
    obtain ⟨v,hv,hall⟩:=ih (fun D hD => ha D (mem_insert_of_mem hD))
    by_cases h:B ≤ M
    · refine ⟨v,hv,?_⟩
      intro D hD
      rcases mem_insert.mp hD with rfl | hm
      · exact Ideal.mul_mem_left _ _ (ha _ (mem_insert_self _ _) h)
      · exact hall _ hm
    obtain ⟨u,hu,hu'⟩:=Set.not_subset.mp
      (show ¬ (B:Set GeoJets) ⊆ (M:Set GeoJets) from h)
    refine ⟨u*v,fun hm => (hM.mem_or_mem hm).elim hu' hv,?_⟩
    intro D hD
    rw [mul_assoc]
    rcases mem_insert.mp hD with rfl | hm
    · exact Ideal.mul_mem_right _ _ hu
    · exact Ideal.mul_mem_left _ _ (hall _ hm)

/-- Localizing and dividing by f preserves the branch intersection here
because every branch contains f. -/
private theorem chart_intersection (T:Finset (Ideal GeoJets)) (I:Ideal GeoJets)
    (hI: ∀ z:GeoJets,z ∈ I ↔ ∀ B ∈ T,z ∈ B)
    (hp: ∀ B ∈ T,B.IsPrime) (hf:f ∈ I) (x:ChartRing M f)
    (hx: ∀ B ∈ T,B ≤ M → x ∈ B.map (chartMap M f)) :
    x ∈ I.map (chartMap M f):=by
  let φ:=chartMap M f
  obtain ⟨a,b,hb,he⟩:=chart_rep M f x
  have ha (B:Ideal GeoJets) (hB:B ∈ T) (hle:B ≤ M):a ∈ B:=by
    have back:= (Part26.chart_prime M f (hp B hB) hle ((hI f).mp hf B hB)).2
    rw [← back,Ideal.mem_comap,← he]
    exact (B.map φ).mul_mem_right _ (hx _ hB hle)
  obtain ⟨u,hu,ht⟩:=avoid_others M T ha
  have hy:=Ideal.mem_map_of_mem φ ((hI _).mpr ht)
  rw [map_mul] at hy
  have h' := (Ideal.unit_mul_mem_iff_mem _ (chart_unit M f hu)).mp hy
  change chartMap M f a ∈ I.map φ at h'
  rw [← he] at h'
  exact (Ideal.mul_unit_mem_iff_mem _ (chart_unit M f hb)).mp h'

/-- Cancel a common generic denominator at every local component.  This
gives a power of the *extended ideal*, before any change of base back to
the native field. -/
theorem chart_cancel (T:Finset (Ideal GeoJets)) (I:Ideal GeoJets)
    (hI: ∀ z:GeoJets,z ∈ I ↔ ∀ B ∈ T,z ∈ B)
    (hp: ∀ B ∈ T,B.IsPrime ∧ B.height ≤ 2)
    (apart: ∀ B ∈ T,∀ D ∈ T,B ≠ D → ¬ B ≤ D)
    (hf:f ∈ I) (hle:I ≤ M) (hs:pderiv 3 f ∉ M)
    {d x:GeoJets} {n:ℕ} (hd: ∀ B ∈ T,d ∉ B)
    (hx:d*x ∈ I^n ⊔ Ideal.span {f}) :
    chartMap M f x ∈ (I.map (chartMap M f))^n:=by
  letI:IsDomain (ChartRing M f):=regular_domain M f (hle hf) hs
  let φ:=chartMap M f
  let S:=T.filter fun B => B ≤ M
  have mem (B:Ideal GeoJets) (h:B ∈ S):B ∈ T:= (mem_filter.mp h).1
  have loc (B:Ideal GeoJets) (h:B ∈ S) :
      (B.map φ).IsPrime ∧ (B.map φ).comap φ = B:=
    Part26.chart_prime M f (hp _ (mem B h)).1 (mem_filter.mp h).2 ((hI f).mp hf B (mem B h))
  have gen (B:Ideal GeoJets) (h:B ∈ S): ∃ z,B.map φ = Ideal.span {z}:=
    Join14.chart_principal M f hs (hp _ (mem B h)).1 ((hI f).mp hf B (mem B h))
      (hp _ (mem B h)).2
  have distinct (B:Ideal GeoJets) (hB:B ∈ S) (D:Ideal GeoJets) (hD:D ∈ S)
      (hne:B ≠ D): ¬ B.map φ ≤ D.map φ:=by
    intro h
    exact apart B (mem B hB) D (mem D hD) hne
      ((loc B hB).2.symm.trans_le ((Ideal.comap_mono (f:=φ) h).trans_eq (loc D hD).2))
  have ham:φ d * φ x ∈ (I.map φ)^n:=by
    obtain ⟨r,hr,t,ht,e⟩:=Submodule.mem_sup.mp hx
    obtain ⟨v,rfl⟩:=Ideal.mem_span_singleton.mp ht
    rw [← map_mul,← e,map_add,map_mul,show φ f = 0 from Part26.chart_zero M f,
      zero_mul,add_zero,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hr
  have each (B:Ideal GeoJets) (hB:B ∈ S):φ x ∈ (B.map φ)^n:=by
    have hd' :φ d ∉ B.map φ:=by
      change d ∉ (B.map φ).comap φ
      rw [(loc B hB).2]
      exact hd _ (mem B hB)
    apply cancel_power (loc _ hB).1 (gen _ hB) hd'
    have hb:I ≤ B:=fun z hz => (hI z).mp hz B (mem B hB)
    exact Ideal.pow_right_mono (Ideal.map_mono (f:=φ) hb) n ham
  obtain ⟨z,hz,hdiv⟩:=common_factor S (fun B => B.map φ)
    (fun B hB => ⟨(loc _ hB).1,gen _ hB⟩) distinct each
  have hi:=chart_intersection M f T I hI (fun B hB => (hp B hB).1) hf z
    (fun B hB hle' => hz B (mem_filter.mpr ⟨hB,hle'⟩))
  exact Ideal.mem_of_dvd _ hdiv (Ideal.pow_mem_pow hi n)

end Chart

section Transfer

variable {P:Ideal NativeJets} {g q x:NativeJets} {M:Ideal GeoJets}

/-- Reflect an arbitrary ideal membership through the local homomorphism.
In particular we can reflect nonreduced ideals, not just prime ideals. -/
theorem descend {J:Ideal NativeJets} [hM:M.IsPrime]
    (hx:algebraMap GeoJets (Localization.AtPrime M) (extendJets x) ∈
      (J.map extendJets).map (algebraMap GeoJets (Localization.AtPrime M))) :
    ∃ s ∉ M.comap extendJets,s*x ∈ J:=by
  let P:=M.comap extendJets
  letI:P.IsPrime:=hM.comap extendJets
  let A:=Localization.AtPrime P
  let B:=Localization.AtPrime M
  let e:A →+* B:=Localization.localRingHom P M extendJets rfl
  letI:Algebra A B:=e.toAlgebra
  letI:Module.Flat A B:=Join14.flat_extend.localRingHom M P rfl
  letI:IsLocalHom (algebraMap A B):=Localization.isLocalHom_localRingHom P M extendJets rfl
  letI:Module.FaithfullyFlat A B:=Module.FaithfullyFlat.of_flat_of_isLocalHom
  have he (a:NativeJets):e (algebraMap NativeJets A a) = algebraMap GeoJets B (extendJets a):=
    Localization.localRingHom_to_map P M extendJets rfl a
  have hj: (J.map (algebraMap NativeJets A)).map e =
      (J.map extendJets).map (algebraMap GeoJets B):=by
    rw [Ideal.map_map,Ideal.map_map]
    exact congrArg (fun f => J.map f) (RingHom.ext he)
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A J x).mp
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B:=B) (J.map (algebraMap NativeJets A))]
  change e (algebraMap NativeJets A x) ∈ (J.map (algebraMap NativeJets A)).map e
  rw [he,hj]
  exact hx

private theorem chart_clear {A:Type*} [CommRing A] (M:Ideal A) [M.IsPrime]
    (f:A) (I:Ideal A) (z:A)
    (h:chartMap M f z ∈ I.map (chartMap M f)) :
    algebraMap A (Localization.AtPrime M) z ∈
      (I ⊔ Ideal.span {f}).map (algebraMap A (Localization.AtPrime M)):=by
  let L:=Localization.AtPrime M
  let j:=algebraMap A L
  let π:=Ideal.Quotient.mk ((Ideal.span {f}).map j)
  change π (j z) ∈ I.map (π.comp j) at h
  rw [← Ideal.map_map,← Ideal.mem_comap,Ideal.comap_map_of_surjective π
    Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,Ideal.mk_ker,
    ← Ideal.map_sup] at h
  exact h

/-- The denominator now avoids the *larger* prime, while the order still
uses the *smaller* ideal.  Neither the point order of q nor a nonsplitting
hypothesis is required. -/
theorem specialize_order (hm: (Ideal.span {g,q}).IsMinimalPrime P)
    (hr:IsRelPrime g q) (i:Fin 4) (hd: ∃ z ∈ P,tangent g i z ∉ P)
    (hp:M.IsPrime) (hle:P ≤ M.comap extendJets)
    (hs:pderiv 3 g ∉ M.comap extendJets)
    {n:ℕ} (hx: ∃ d ∉ P,d*x ∈ contact P g n) :
    ∃ u ∉ M.comap extendJets,u*x ∈ contact P g n:=by
  letI:M.IsPrime:=hp
  let I:=P.map extendJets
  have hg:g ∈ P:=hm.le (Ideal.subset_span (by simp))
  have hsg:pderiv 3 (extendJets g) ∉ M:=by
    rw [extendJets,MvPolynomial.pderiv_map]
    exact hs
  have hb (B:Ideal GeoJets) (hB:B ∈ branches P):B.IsPrime ∧ B.height ≤ 2:=by
    obtain ⟨p,he⟩:= (branch_iff hm.isPrime).mp hB
    have h:=Part26.lift_minimal hm p he
    rw [Join14.extend_span] at h
    have hc: ({extendJets g,extendJets q}:Set GeoJets).ncard ≤ 2:=
      (Set.ncard_insert_le _ _).trans (by simp)
    exact ⟨p,(Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) h).trans
      (by exact_mod_cast hc)⟩
  have apart (B:Ideal GeoJets) (hB:B ∈ branches P)
      (D:Ideal GeoJets) (hD:D ∈ branches P) (hne:B ≠ D): ¬ B ≤ D:=by
    obtain ⟨p,he⟩:= (branch_iff hm.isPrime).mp hB
    obtain ⟨p',he'⟩:= (branch_iff hm.isPrime).mp hD
    exact Part26.incomparable p p' (he.trans he'.symm) hne
  obtain ⟨d,hout,hprod⟩:=hx
  have hn (B:Ideal GeoJets) (hB:B ∈ branches P):extendJets d ∉ B:=
    fun h => hout (((branch_iff hm.isPrime).mp hB).2.le (show d ∈ B.comap extendJets from h))
  have him: (contact P g n).map extendJets = I^n ⊔ Ideal.span {extendJets g}:=by
    rw [contact,Ideal.map_sup,Ideal.map_pow,Ideal.map_span,Set.image_singleton]
  have hh:extendJets d * extendJets x ∈ I^n ⊔ Ideal.span {extendJets g}:=by
    rw [← him,← map_mul]
    exact Ideal.mem_map_of_mem _ hprod
  have hc:=chart_cancel M (extendJets g) (branches P) I
    (mem_extension_iff hm hr (fun h => hs (hle h)) i hd) hb apart
    (Ideal.mem_map_of_mem _ hg) (Ideal.map_le_iff_le_comap.mpr hle) hsg hn hh
  rw [← Ideal.map_pow] at hc
  apply descend (M:=M)
  rw [him]
  exact chart_clear _ _ _ _ hc

/-- Apply specialization to the actual leading parameter produced by the
length computation. The stated exponent can be any part of that length. -/
theorem contact_of_length (hm: (Ideal.span {g,q}).IsMinimalPrime P)
    (hr:IsRelPrime g q) (i:Fin 4) (hd: ∃ z ∈ P,tangent g i z ∉ P)
    (hp:M.IsPrime) (hle:P ≤ M.comap extendJets)
    (hs:pderiv 3 g ∉ M.comap extendJets)
    {n r:ℕ} (hlen:Part26.pairLength P hm.isPrime g q = (n:ℕ∞)) (hrn:r ≤ n) :
    ∃ d b:NativeJets,d ∉ M.comap extendJets ∧ d*q - b*g ∈ P^r:=by
  have hg:g ∈ P:=hm.le (Ideal.subset_span (by simp))
  have hq:q ∈ P:=hm.le (Ideal.subset_span (by simp))
  obtain ⟨t,ht,_,form⟩:=Part26.parameter_of_length hm.isPrime hg hq hr
    (fun h => hs (hle h)) hlen (tangent g i) (Part26.tangent_chart g i) hd
  obtain ⟨d,hd',hmul⟩:=specialize_order hm hr i hd hp hle hs (form.order ht)
  obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hmul
  obtain ⟨b,rfl⟩:=Ideal.mem_span_singleton.mp hv
  refine ⟨d,b,hd',?_⟩
  rw [← he,mul_comm b g,add_sub_cancel_right]
  exact Ideal.pow_le_pow_right hrn hu

end Transfer


end
end Koala6979.Solve13
