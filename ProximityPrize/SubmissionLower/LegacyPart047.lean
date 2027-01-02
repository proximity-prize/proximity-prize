-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart044
import ProximityPrize.SubmissionLower.LegacyPart046
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace gfs
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped Polynomial nonZeroDivisors
open k4t gfm gfn gfq gfo lfe lh1 ge0
section HorizontalPlaces
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (k74 C) K][IsScalarTower C (k74 C) K]
variable[FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
def toFX(C K:Type*)[Field C][Field K][Algebra (k74 C) K]:K ≃+* ge4 C K where
 toFun:=id
 invFun:=id
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
 map_add' _ _:=rfl
noncomputable def liv(C K:Type*)[Field C][Field K][Algebra (k74 C) K]:
  RatFunc C →+* K:=
 (toFX C K).symm.toRingHom.comp (algebraMap (RatFunc C) (ge4 C K))
noncomputable def ljj(C K:Type*)[Field C][Field K][Algebra (k74 C) K]:
  Polynomial (RatFunc C) →+* K:=
 (toFX C K).symm.toRingHom.comp (algebraMap (Polynomial (RatFunc C)) (ge4 C K))
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma toFX_polyHomX(q:Polynomial (RatFunc C)):
  toFX C K (ljj C K q)=algebraMap (Polynomial (RatFunc C)) (ge4 C K) q:=rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma ljk(r:RatFunc C):
  ljj C K (Polynomial.C r)=liv C K r:=by
 change (toFX C K).symm (algebraMap (Polynomial (RatFunc C)) (ge4 C K)
  (algebraMap (RatFunc C) (Polynomial (RatFunc C)) r))=_
 rw[←IsScalarTower.algebraMap_apply (RatFunc C) (Polynomial (RatFunc C)) (ge4 C K)];rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma ljl:
  ljj C K Polynomial.X=algebraMap (k74 C) K (k74.z0 C):=
 ge4.lgj C K
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma ljm:Function.Injective (ljj C K):=by
 have hcomp:algebraMap (Polynomial (RatFunc C)) (ge4 C K) =
   (algebraMap (RatFunc (RatFunc C)) (ge4 C K)).comp
    (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C))):=rfl
 exact(toFX C K).symm.injective.comp (by
  rw[hcomp]
  exact(algebraMap (RatFunc (RatFunc C)) (ge4 C K)).injective.comp
   (IsFractionRing.injective (Polynomial (RatFunc C)) (RatFunc (RatFunc C))))
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma toFX_symm_O_fin_poly(q:Polynomial (RatFunc C)):
  (toFX C K).symm (algebraMap (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)
   (algebraMap (Polynomial (RatFunc C)) (ge2.gfb (RatFunc C) (ge4 C K)) q)) =
   ljj C K q:=by
 rw[←IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
  (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)];rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma toFX_symm_O_fin_base(r:RatFunc C):
  (toFX C K).symm (algebraMap (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)
   (algebraMap (RatFunc C) (ge2.gfb (RatFunc C) (ge4 C K)) r)) =
   liv C K r:=by
 rw[←IsScalarTower.algebraMap_apply (RatFunc C)
  (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)];rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma toFX_symm_O_inf_base(r:RatFunc C):
  (toFX C K).symm (algebraMap (ge2.k1A (RatFunc C) (ge4 C K)) (ge4 C K)
   (algebraMap (RatFunc C) (ge2.k1A (RatFunc C) (ge4 C K)) r)) =
   liv C K r:=by
 rw[←IsScalarTower.algebraMap_apply (RatFunc C)
  (ge2.k1A (RatFunc C) (ge4 C K)) (ge4 C K)];rfl
def toFiberXValSubring(V:ValuationSubring K):ValuationSubring (ge4 C K):=
 { toSubring:=V.toSubring
   mem_or_inv_mem':=V.mem_or_inv_mem' }
def ljd(V:ValuationSubring (ge4 C K)):ValuationSubring K:=
 { toSubring:=V.toSubring
   mem_or_inv_mem':=V.mem_or_inv_mem' }
omit [IsAlgClosed C] [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
lemma liu:
  algebraMap (k74 C) K (k74.X0 C)∉Set.range (algebraMap C K):=by
 rintro ⟨c,hc⟩
 have h1:algebraMap (k74 C) K (algebraMap C (k74 C) c) =
   algebraMap (k74 C) K (k74.X0 C):=by
  rw[←IsScalarTower.algebraMap_apply C (k74 C) K,hc]
 have h2:algebraMap C (k74 C) c=k74.X0 C:=(algebraMap (k74 C) K).injective h1
 have h3:(RatFunc.X:RatFunc C)=algebraMap C (RatFunc C) c:=by
  apply(algebraMap (RatFunc C) (k74 C)).injective
  rw[←IsScalarTower.algebraMap_apply C (RatFunc C) (k74 C)]
  exact h2.symm
 exact lg7 (C:=C) (p:=1) one_pos ⟨c,by simpa using h3.symm⟩
omit [IsAlgClosed C] [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
lemma ljw:
  algebraMap (k74 C) K (k74.z0 C)∉Set.range (algebraMap C K):=by
 rintro ⟨c,hc⟩
 have h1:algebraMap (k74 C) K (algebraMap C (k74 C) c) =
   algebraMap (k74 C) K (k74.z0 C):=by
  rw[←IsScalarTower.algebraMap_apply C (k74 C) K,hc]
 have h2:algebraMap C (k74 C) c=k74.z0 C:=(algebraMap (k74 C) K).injective h1
 have h3:algebraMap C (k74 C) c=k74.X0 C:=by
  have:=congr_arg (lg9 C) h2
  rw[(lg9 C).commutes,lhd] at this;exact this
 exact liu (C:=C) (K:=K)
  ⟨c,by rw[IsScalarTower.algebraMap_apply C (k74 C) K,h3]⟩
omit [IsAlgClosed C] [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
private lemma ljg(S:k6J C K)(D:S.toProjModel.gfg)
  {π:D.1}(hπ:Irreducible π):S.k7P D π.1=1:=by
 change k6Q D.1 π.1=1
 rw[k65 D.1 hπ.ne_zero]
 obtain⟨u,hu⟩:=k6X hπ.ne_zero
 set ϖ₀:=(IsDiscreteValuationRing.exists_irreducible D.1).choose
 have hϖ₀:Irreducible ϖ₀:=(IsDiscreteValuationRing.exists_irreducible D.1).choose_spec
 have hnat:k6R π=1:=by
  rcases hd:k6R π with _ | n
  · rw[hd,pow_zero,mul_one] at hu
    exact absurd (hu ▸ u.isUnit:IsUnit π) hπ.not_isUnit
  · rcases n with _ | m
    · rfl
    · rw[hd] at hu
      have hfac:π=((u:D.1)*ϖ₀)*ϖ₀^(m+1):=by rw[hu,pow_succ'];ring
      rcases hπ.isUnit_or_isUnit hfac with h1 | h2
      · exact absurd (isUnit_of_mul_isUnit_right h1) hϖ₀.not_isUnit
      · exact absurd ((isUnit_pow_iff (by omega:m+1≠0)).mp h2) hϖ₀.not_isUnit
 exact_mod_cast hnat
omit [IsAlgClosed C] [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
private lemma ljh(S:k6J C K)(D:S.toProjModel.gfg)
  {x:K}(hx:x≠0)(m:ℤ):S.k7P D (x^m)=m*S.k7P D x:=by
 cases m with
 | ofNat n=>
  change S.k7P D (x^(n:ℤ))=(n:ℤ)*S.k7P D x
  rw[zpow_natCast,lcr S D hx n]
 | negSucc n=>
  rw[zpow_negSucc,lcj S D (pow_ne_zero (n+1) hx),lcr S D hx (n+1)]
  change -(((n+1:ℕ):ℤ)*S.k7P D x)= -(↑(n+1):ℤ)*S.k7P D x
  ring
private lemma ljc{R:Type*} [CommRing R][IsDomain R]
  [IsDiscreteValuationRing R]{π:R}(hπ:Irreducible π):
  maximalIdeal R=Ideal.span ({π}:Set R):=by
 apply le_antisymm
 · intro x hx
   rcases eq_or_ne x 0 with rfl | hx0
   · exact Ideal.zero_mem _
   · obtain⟨n,u,rfl⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
     cases n with
     | zero=>
      exact absurd (by simp) ((IsLocalRing.mem_maximalIdeal _).mp hx)
     | succ k=>
      exact Ideal.mem_span_singleton.mpr ⟨(u:R)*π^k,by rw[pow_succ];ring⟩
 · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit))
private lemma li6{A:Type*} [CommRing A][IsDedekindDomain A]
  (p_spec:IsDedekindDomain.HeightOneSpectrum A){p:A}(hp0:p≠0)
  (hp_gen:p_spec.asIdeal=Ideal.span ({p}:Set A)):
  p_spec.intValuation p=WithZero.exp (-1:ℤ):=by
 have hsp_ne:Ideal.span ({p}:Set A)≠ ⊥ := by rw[←hp_gen];exact p_spec.ne_bot
 rw[IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg p_spec hp0,
  Ideal.count_associates_factors_eq hsp_ne p_spec.isPrime p_spec.ne_bot,
  ←hp_gen,UniqueFactorizationMonoid.normalizedFactors_irreducible p_spec.prime.irreducible,
  normalize_eq,Multiset.count_singleton_self]
 simp
omit [IsAlgClosed C] [IsScalarTower C (k74 C) K] in
lemma lje(S:k6J C K)
  (D:S.toProjModel.gfg)(v:ge2.Place (RatFunc C) (ge4 C K))
  (hsub:k69 D.1 =
   ljd (ge2.Place.val (RatFunc C) (ge4 C K) v).valuationSubring)
  (x:K):
  S.k7P D x=ge2.Place.ord (RatFunc C) (ge4 C K) v (toFX C K x):=by
 let eFX:=toFX C K
 have hmem_iff:∀z:K,z∈D.1↔
   ge2.Place.val (RatFunc C) (ge4 C K) v (eFX z)≤1:=fun z=>
  show z∈k69 D.1↔_ by rw[hsub];rfl
 have hnn_iff:∀{z:K},z≠0 →
   (0≤S.k7P D z↔0≤ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX z)):=by
  intro z hz0
  have hzF:eFX z≠0:=(map_ne_zero_iff eFX eFX.injective).mpr hz0
  rw[show S.k7P D z=k6Q D.1 z from rfl,k64 D.1 hz0,hmem_iff z]
  have h1:=ge2.Place.k4j (RatFunc C) (ge4 C K) v hzF 0
  simp only[neg_zero,WithZero.exp_zero] at h1
  exact h1
 obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
 have hϖK:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
 have hϖF:eFX ϖ.1≠0:=(map_ne_zero_iff eFX eFX.injective).mpr hϖK
 have hϖ_ord:S.k7P D ϖ.1=1:=ljg S D hϖ
 obtain⟨π,hπ0,hπ_val⟩:=ge2.Place.k2j (RatFunc C) (ge4 C K) v
 let πK:K:=eFX.symm π
 have hπK_eq:eFX πK=π:=eFX.apply_symm_apply π
 have hπK:πK≠0:=(map_ne_zero_iff eFX.symm eFX.symm.injective).mpr hπ0
 have hπ_ord:ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX πK)=1:=by
  rw[hπK_eq];unfold ge2.Place.ord;rw[ite_eq_right hπ0,hπ_val,WithZero.log_exp];ring
 have hϖ_pos:1≤ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX ϖ.1):=by
  have hge0:0≤ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX ϖ.1):=
   (hnn_iff hϖK).mp (by omega)
  have hne0:ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX ϖ.1)≠0:=by
   intro h0
   have hinv:0≤S.k7P D ϖ.1⁻¹:=(hnn_iff (inv_ne_zero hϖK)).mpr (by
    rw[map_inv₀,ge2.Place.ord_inv (RatFunc C) (ge4 C K) v hϖF,h0,neg_zero])
   rw[lcj S D hϖK,hϖ_ord] at hinv;omega
  omega
 have hπ_pos:1≤S.k7P D πK:=by
  have hge0:0≤S.k7P D πK:=(hnn_iff hπK).mpr (by omega)
  have hne0:S.k7P D πK≠0:=by
   intro h0
   have hinv:0≤ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX πK⁻¹):=
    (hnn_iff (inv_ne_zero hπK)).mp (by rw[lcj S D hπK,h0,neg_zero])
   rw[map_inv₀,ge2.Place.ord_inv (RatFunc C) (ge4 C K) v (hπK_eq ▸ hπ0),hπ_ord] at hinv
   omega
  omega
 have hϖ_v1:ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX ϖ.1)=1:=by
  by_contra hne
  have hge2:2≤ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX ϖ.1):=by omega
  have hdiv_pos:0<ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX (ϖ.1/πK)):=by
   rw[map_div₀,ge2.Place.ord_div (RatFunc C) (ge4 C K) v hϖF (hπK_eq ▸ hπ0),hπ_ord]
   omega
  have hdiv_ne0:ϖ.1/πK≠0:=div_ne_zero hϖK hπK
  have hdiv_ge0:0≤S.k7P D (ϖ.1/πK):=(hnn_iff hdiv_ne0).mpr hdiv_pos.le
  rw[lci S D hϖK hπK,hϖ_ord] at hdiv_ge0
  have hne_zero_d:S.k7P D (ϖ.1/πK)≠0:=by
   intro h0
   have hinv:0≤ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX (ϖ.1/πK)⁻¹):=
    (hnn_iff (inv_ne_zero hdiv_ne0)).mp (by rw[lcj S D hdiv_ne0,h0,neg_zero])
   rw[map_inv₀,ge2.Place.ord_inv (RatFunc C) (ge4 C K) v
    ((map_ne_zero_iff eFX eFX.injective).mpr hdiv_ne0)] at hinv
   omega
  rw[lci S D hϖK hπK,hϖ_ord] at hne_zero_d
  omega
 have hϖ_zpow_v:∀m:ℤ,
   ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX (ϖ.1^m))=m:=fun m=>by
  have hnat:∀n:ℕ,
    ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX (ϖ.1^n))=(n:ℤ):=fun n=>by
   induction n with
   | zero=>rw[pow_zero,map_one];exact ge2.Place.ord_one (RatFunc C) (ge4 C K) v
   | succ k ih=>
    rw[pow_succ,map_mul,
     ge2.Place.ord_mul (RatFunc C) (ge4 C K) v
      ((map_ne_zero_iff eFX eFX.injective).mpr (pow_ne_zero k hϖK)) hϖF,ih,hϖ_v1]
    push_cast;ring
  cases m with
  | ofNat n=>
   change ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX (ϖ.1^(n:ℤ)))=(n:ℤ)
   rw[zpow_natCast];exact hnat n
  | negSucc n=>
   rw[zpow_negSucc,map_inv₀,
    ge2.Place.ord_inv (RatFunc C) (ge4 C K) v
     ((map_ne_zero_iff eFX eFX.injective).mpr (pow_ne_zero (n+1) hϖK)),hnat (n+1)]
   rfl
 rcases eq_or_ne x 0 with rfl | hx0
 · rw[map_zero]
   unfold k6J.k7P ge2.Place.ord
   rw[k68,ite_eq_left rfl]
 · set m:=S.k7P D x
   let u:K:=x*ϖ.1^(-m)
   have hu0:u≠0:=mul_ne_zero hx0 (zpow_ne_zero (-m) hϖK)
   have huF:eFX u≠0:=(map_ne_zero_iff eFX eFX.injective).mpr hu0
   have hu_d0:S.k7P D u=0:=by
    dsimp only[u]
    rw[lco S D hx0 (zpow_ne_zero (-m) hϖK),ljh S D hϖK (-m),hϖ_ord,mul_one]
    omega
   have hu_v0:ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX u)=0:=by
    have h1:0≤ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX u):=
     (hnn_iff hu0).mp hu_d0.ge
    have h2:0≤ge2.Place.ord (RatFunc C) (ge4 C K) v (eFX u⁻¹):=
     (hnn_iff (inv_ne_zero hu0)).mp (by rw[lcj S D hu0,hu_d0,neg_zero])
    rw[map_inv₀,ge2.Place.ord_inv (RatFunc C) (ge4 C K) v huF] at h2
    omega
   have hx_eq:x=u*ϖ.1^m:=by
    dsimp only[u];rw[mul_assoc, ←zpow_add₀ hϖK,neg_add_cancel,zpow_zero,mul_one]
   conv_rhs=>rw[hx_eq]
   rw[map_mul,ge2.Place.ord_mul (RatFunc C) (ge4 C K) v huF
     ((map_ne_zero_iff eFX eFX.injective).mpr (zpow_ne_zero m hϖK)),
    hu_v0,zero_add,hϖ_zpow_v m]
lemma liE {A L : Type*} [CommRing A] [IsDedekindDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    (v₀ : IsDedekindDomain.HeightOneSpectrum A) {z : L} (hz : v₀.valuation L z ≤ 1) :
    ∃ a b : A, b ∉ v₀.asIdeal ∧ z = algebraMap A L a / algebraMap A L b := by
  obtain ⟨a₀, b₀, hb₀, hab⟩ := IsFractionRing.div_surjective (A := A) z
  have hb₀_ne : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀
  have hba : v₀.intValuation a₀ ≤ v₀.intValuation b₀ := by
    have h1 : v₀.valuation L (algebraMap A L a₀ / algebraMap A L b₀) ≤ 1 := by rwa [hab]
    rw [map_div₀, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at h1
    exact (div_le_one₀ (WithZero.pos_iff_ne_zero.mpr (v₀.intValuation_ne_zero' ⟨b₀, hb₀⟩))).mp h1
  let Lw := Localization.AtPrime v₀.asIdeal
  let φLw : Lw →+* L := IsLocalization.lift (M := v₀.asIdeal.primeCompl) (g := algebraMap A L)
    (fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr
      (nonZeroDivisors.ne_zero (v₀.asIdeal.primeCompl_le_nonZeroDivisors s.2))))
  have hφLw : ∀ r : A, φLw (algebraMap A Lw r) = algebraMap A L r := fun r => IsLocalization.lift_eq _ r
  have : IsDiscreteValuationRing Lw :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A v₀.ne_bot Lw
  have ha_dvd : algebraMap A Lw b₀ ∣ algebraMap A Lw a₀ := by
    rw [← Ideal.span_singleton_le_span_singleton]
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Lw
    have hbL0 : algebraMap A Lw b₀ ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective Lw v₀.asIdeal.primeCompl_le_nonZeroDivisors)).mpr hb₀_ne
    rcases eq_or_ne a₀ 0 with rfl | ha₀_ne
    · simp
    have haL0 : algebraMap A Lw a₀ ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective Lw v₀.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ha₀_ne
    obtain ⟨na, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible haL0 hϖ
    obtain ⟨nb, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hbL0 hϖ
    have hle_n : nb ≤ na := by
      by_contra hlt; push Not at hlt
      have hmul_b : algebraMap A Lw b₀ =
          (ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) * algebraMap A Lw a₀ := by
        rw [hua, hub]
        have hpow : ϖ ^ (nb - na) * ϖ ^ na = ϖ ^ nb := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        calc (ub : Lw) * ϖ ^ nb = (ub : Lw) * (1 * (ϖ ^ (nb - na) * ϖ ^ na)) := by rw [one_mul, hpow]
          _ = (ub : Lw) * ((ua⁻¹ : Lwˣ) * (ua : Lw) * (ϖ ^ (nb - na) * ϖ ^ na)) := by simp
          _ = (ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) * ((ua : Lw) * ϖ ^ na) := by rw [Units.val_mul]; ring
      have hϖ_m : ϖ ∈ maximalIdeal Lw := (IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit
      have hmem_m : (ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) ∈ maximalIdeal Lw :=
        (maximalIdeal Lw).mul_mem_left _ (Ideal.pow_mem_of_mem (maximalIdeal Lw) hϖ_m (nb - na) (by omega))
      rw [← Localization.AtPrime.map_eq_maximalIdeal] at hmem_m
      obtain ⟨⟨⟨r, hr⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff v₀.asIdeal.primeCompl Lw).mp hmem_m
      have hEqL : algebraMap A L b₀ * algebraMap A L s.1 = algebraMap A L r * algebraMap A L a₀ := by
        have hLw : algebraMap A Lw b₀ * algebraMap A Lw s.1 = algebraMap A Lw r * algebraMap A Lw a₀ := by
          calc _ = ((ub * ua⁻¹ : Lwˣ).1 * ϖ ^ (nb - na) * algebraMap A Lw s.1) * algebraMap A Lw a₀ := by
                rw [hmul_b]; ring
            _ = algebraMap A Lw r * algebraMap A Lw a₀ := by rw [hs]
        have := congr_arg φLw hLw
        simpa only [map_mul, hφLw] using this
      have hv := congr_arg (v₀.valuation L) hEqL
      simp only [map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hv
      have hs1 : v₀.intValuation s.1 = 1 := v₀.intValuation_eq_one_iff.mpr s.2
      have hr_lt : v₀.intValuation r < 1 := (v₀.intValuation_lt_one_iff_mem r).mpr hr
      rw [hs1, mul_one] at hv
      have hlt2 : v₀.intValuation r * v₀.intValuation a₀ < v₀.intValuation b₀ := by
        rcases eq_or_ne (v₀.intValuation r) 0 with hr0 | hr0
        · rw [hr0, zero_mul]; exact WithZero.pos_iff_ne_zero.mpr (v₀.intValuation_ne_zero' ⟨b₀, hb₀⟩)
        · have ha0_v : v₀.intValuation a₀ ≠ 0 := v₀.intValuation_ne_zero' ⟨a₀, mem_nonZeroDivisors_of_ne_zero ha₀_ne⟩
          have hb0_v : v₀.intValuation b₀ ≠ 0 := v₀.intValuation_ne_zero' ⟨b₀, hb₀⟩
          obtain ⟨kr, hkr⟩ := WithZero.ne_zero_iff_exists.mp hr0
          obtain ⟨ka, hka⟩ := WithZero.ne_zero_iff_exists.mp ha0_v
          obtain ⟨kb, hkb⟩ := WithZero.ne_zero_iff_exists.mp hb0_v
          have hkr_e : v₀.intValuation r = WithZero.exp (Multiplicative.toAdd kr) := hkr.symm
          have hka_e : v₀.intValuation a₀ = WithZero.exp (Multiplicative.toAdd ka) := hka.symm
          have hkb_e : v₀.intValuation b₀ = WithZero.exp (Multiplicative.toAdd kb) := hkb.symm
          rw [hkr_e, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hr_lt
          rw [hka_e, hkb_e, WithZero.exp_le_exp] at hba
          rw [hkr_e, hka_e, hkb_e, ← WithZero.exp_add, WithZero.exp_lt_exp]
          omega
      rw [← hv] at hlt2
      exact lt_irrefl _ hlt2
    refine Ideal.span_singleton_le_span_singleton.mpr ⟨(ua * ub⁻¹ : Lwˣ).1 * ϖ ^ (na - nb), ?_⟩
    rw [hua, hub]
    have hpow : ϖ ^ nb * ϖ ^ (na - nb) = ϖ ^ na := by rw [← pow_add, Nat.add_sub_cancel' hle_n]
    calc (ua : Lw) * ϖ ^ na = (ua : Lw) * (1 * (ϖ ^ nb * ϖ ^ (na - nb))) := by rw [one_mul, hpow]
      _ = (ua : Lw) * ((ub⁻¹ : Lwˣ) * (ub : Lw) * (ϖ ^ nb * ϖ ^ (na - nb))) := by simp
      _ = (ub : Lw) * ϖ ^ nb * ((ua * ub⁻¹ : Lwˣ).1 * ϖ ^ (na - nb)) := by rw [Units.val_mul]; ring
  obtain ⟨q, hq⟩ := ha_dvd
  obtain ⟨⟨a, s⟩, hqs⟩ := IsLocalization.surj v₀.asIdeal.primeCompl q
  refine ⟨a, s.1, s.2, ?_⟩
  have hLw_eq : algebraMap A Lw a₀ * algebraMap A Lw s.1 = algebraMap A Lw b₀ * algebraMap A Lw a := by
    rw [hq, mul_assoc, hqs]
  have hL_eq : algebraMap A L a₀ * algebraMap A L s.1 = algebraMap A L b₀ * algebraMap A L a := by
    have := congr_arg φLw hLw_eq
    simpa only [map_mul, hφLw] using this
  have hb0L : algebraMap A L b₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₀_ne
  have hs0L : algebraMap A L s.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr (fun h0 => s.2 (by rw [h0]; exact v₀.asIdeal.zero_mem))
  rw [← hab, div_eq_div_iff hb0L hs0L]; rw [hL_eq]; ring
noncomputable def liB{C' L K' A:Type*}
  [Field C'][Field L][Field K'][Algebra C' K']
  [CommRing A][IsDedekindDomain A][Algebra A L][IsFractionRing A L]
  (v₀:IsDedekindDomain.HeightOneSpectrum A)
  (e:K' ≃+* L)
  (R:Subalgebra C' K')[IsDiscreteValuationRing R]
  (hsub:∀x:K',x∈R↔v₀.valuation L (e x)≤1):
  (A ⧸ v₀.asIdeal) ≃+* IsLocalRing.ResidueField R:=by
 have hmem:∀a:A,e.symm (algebraMap A L a)∈R:=fun a=>
  (hsub _).mpr (by rw[e.apply_symm_apply];exact v₀.valuation_le_one a)
 let φA:A →+* R:=(e.symm.toRingHom.comp (algebraMap A L)).codRestrict R.toSubring hmem
 have hker:∀a:A,a∈v₀.asIdeal→IsLocalRing.residue R (φA a)=0:=fun a ha=>by
  change Ideal.Quotient.mk (maximalIdeal R) (φA a)=0
  rw[Ideal.Quotient.eq_zero_iff_mem,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  rcases eq_or_ne a 0 with rfl | ha0
  · exact hu.ne_zero (map_zero φA)
  · have haK0:e.symm (algebraMap A L a)≠0:=
     (map_ne_zero_iff e.symm e.symm.injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr ha0)
    obtain⟨u,hu'⟩:=hu
    have hinv:(e.symm (algebraMap A L a))⁻¹∈R:=by
     have h1:e.symm (algebraMap A L a)*(u⁻¹:Rˣ).1.1=1:=
      congr_arg Subtype.val (show φA a*(u⁻¹:Rˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
     have heq:(e.symm (algebraMap A L a))⁻¹=(u⁻¹:Rˣ).1.1:=
      mul_left_cancel₀ haK0 (by rw[mul_inv_cancel₀ haK0,h1])
     exact heq ▸ (u⁻¹:Rˣ).1.2
    have hle:v₀.valuation L (algebraMap A L a)⁻¹≤1:=by
     have h1:=(hsub _).mp hinv
     rw[map_inv₀,e.apply_symm_apply] at h1;exact h1
    rw[map_inv₀,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hle
    have hlt:v₀.intValuation a<1:=(v₀.intValuation_lt_one_iff_mem a).mpr ha
    have hpos:0<(v₀.intValuation a)⁻¹:=
     WithZero.pos_iff_ne_zero.mpr (inv_ne_zero (v₀.intValuation_ne_zero' ⟨a,mem_nonZeroDivisors_of_ne_zero ha0⟩))
    have hge1:=inv_anti₀ hpos hle
    rw[inv_inv,inv_one] at hge1
    exact not_le_of_gt hlt hge1
 let f:(A ⧸ v₀.asIdeal) →+* IsLocalRing.ResidueField R:=
  Ideal.Quotient.lift v₀.asIdeal ((IsLocalRing.residue R).comp φA) hker
 have:v₀.asIdeal.IsMaximal:=v₀.isMaximal
 let:Field (A ⧸ v₀.asIdeal):=Ideal.Quotient.field v₀.asIdeal
 have hf_inj:Function.Injective f:=f.injective
 have hf_surj:Function.Surjective f:=by
  intro y
  obtain⟨r,rfl⟩:=Ideal.Quotient.mk_surjective y
  have hr_le:v₀.valuation L (e r.1)≤1:=(hsub r.1).mp r.2
  obtain⟨a,b,hb_not,hr_eq⟩:=liE v₀ hr_le
  have hb_q0:Ideal.Quotient.mk v₀.asIdeal b≠0:=mt Ideal.Quotient.eq_zero_iff_mem.mp hb_not
  refine⟨Ideal.Quotient.mk v₀.asIdeal a/Ideal.Quotient.mk v₀.asIdeal b, ?_⟩
  rw[map_div₀]
  change IsLocalRing.residue R (φA a)/IsLocalRing.residue R (φA b)=IsLocalRing.residue R r
  have hfb_ne0:IsLocalRing.residue R (φA b)≠0:=by
   change f (Ideal.Quotient.mk v₀.asIdeal b)≠0
   exact(map_ne_zero_iff f hf_inj).mpr hb_q0
  rw[div_eq_iff hfb_ne0, ←map_mul]
  congr 1;apply Subtype.ext
  have hbL0:algebraMap A L b≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr (fun h0=>hb_not (by rw[h0];exact v₀.asIdeal.zero_mem))
  change e.symm (algebraMap A L a)=r.1*e.symm (algebraMap A L b)
  apply e.injective
  rw[e.apply_symm_apply,map_mul,e.apply_symm_apply,hr_eq,div_mul_cancel₀ _ hbL0]
 exact RingEquiv.ofBijective f ⟨hf_inj,hf_surj⟩
lemma liC{C' L K' A:Type*}
  [Field C'][Field L][Field K'][Algebra C' K']
  [CommRing A][IsDedekindDomain A][Algebra A L][IsFractionRing A L]
  (v₀:IsDedekindDomain.HeightOneSpectrum A)
  (e:K' ≃+* L)
  (R:Subalgebra C' K')[IsDiscreteValuationRing R]
  (hsub:∀x:K',x∈R↔v₀.valuation L (e x)≤1)(a:A):
  liB v₀ e R hsub (Ideal.Quotient.mk v₀.asIdeal a) =
   IsLocalRing.residue R ⟨e.symm (algebraMap A L a),
    (hsub _).mpr (by rw[e.apply_symm_apply];exact v₀.valuation_le_one a)⟩:=
 rfl
lemma liD{C' L K' A:Type*}
  [Field C'][Field L][Field K'][Algebra C' K']
  [CommRing A][IsDedekindDomain A][Algebra A L][IsFractionRing A L]
  (v₀:IsDedekindDomain.HeightOneSpectrum A)
  (e:K' ≃+* L)
  (R:Subalgebra C' K')[IsDiscreteValuationRing R]
  (hsub:∀x:K',x∈R↔v₀.valuation L (e x)≤1)
  (a:A){x:K'}(hx:x∈R)(heq:e.symm (algebraMap A L a)=x):
  liB v₀ e R hsub (Ideal.Quotient.mk v₀.asIdeal a) =
   IsLocalRing.residue R ⟨x,hx⟩:=by
 rw[liC]
 congr 1;exact Subtype.ext heq
private lemma liX{F₁ F₂ M₁ M₂:Type*}
  [Field F₁][Field F₂][Field M₁][Field M₂][Algebra F₁ M₁][Algebra F₂ M₂]
  [FiniteDimensional F₁ M₁]
  (eF:F₁ ≃+* F₂)(eM:M₁ ≃+* M₂)
  (hsmul:∀(r:F₁)(m:M₁),eM (r•m)=eF r•eM m):
  ∃_:FiniteDimensional F₂ M₂,Module.finrank F₂ M₂=Module.finrank F₁ M₁:=by
 let b:=Module.finBasis F₁ M₁
 let b₂:Fin (Module.finrank F₁ M₁)→M₂:=fun i=>eM (b i)
 have hli:LinearIndependent F₂ b₂:=by
  rw[Fintype.linearIndependent_iff]
  intro g hg i
  have h0:eM (∑j,eF.symm (g j)•b j)=0:=by
   rw[map_sum eM]
   refine(Finset.sum_congr rfl fun j _=> ?_).trans hg
   rw[hsmul,eF.apply_symm_apply]
  have hsum0: ∑j,eF.symm (g j)•b j=0:=eM.injective (h0.trans eM.map_zero.symm)
  have hgi:=Fintype.linearIndependent_iff.mp b.linearIndependent (fun j=>eF.symm (g j)) hsum0 i
  exact eF.symm.injective (hgi.trans eF.symm.map_zero.symm)
 have hsp: ⊤ ≤ Submodule.span F₂ (Set.range b₂):=by
  intro y _
  have h1: ∑i,eM (b.repr (eM.symm y) i•b i)=y:=by
   rw[←map_sum eM,b.sum_repr,eM.apply_symm_apply]
  have hyR: ∑i,eF (b.repr (eM.symm y) i)•b₂ i=y:=
   (Finset.sum_congr rfl fun i _=>(hsmul _ _).symm).trans h1
  rw[←hyR]
  exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
 let B₂:=Module.Basis.mk hli hsp
 have hfin:FiniteDimensional F₂ M₂:=Module.Finite.of_basis B₂
 exact⟨hfin,by rw[Module.finrank_eq_card_basis B₂,Fintype.card_fin]⟩
def ge6(S:k6J C K)(D:S.toProjModel.gfg):Prop:=
 ∀r:RatFunc C,liv C K r∈D.1
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma lix:
  liv C K (RatFunc.X:RatFunc C)=algebraMap (k74 C) K (k74.X0 C):=
 ge4.lgi C K
omit [IsAlgClosed C] [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
lemma liw(c:C):
  liv C K (algebraMap C (RatFunc C) c)=algebraMap C K c:=by
 change algebraMap (k74 C) K (algebraMap (RatFunc C) (k74 C) (algebraMap C (RatFunc C) c))=_
 rw[←IsScalarTower.algebraMap_apply C (RatFunc C) (k74 C),
  ←IsScalarTower.algebraMap_apply C (k74 C) K]
omit [IsAlgClosed C] [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
lemma liy(p:C[X]):
  liv C K (algebraMap C[X] (RatFunc C) p) =
   Polynomial.aeval (R:=C) (algebraMap (k74 C) K (k74.X0 C)) p:=by
 induction p using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
   Polynomial.aeval_C,Polynomial.aeval_X,
   show liv C K (algebraMap C[X] (RatFunc C) (Polynomial.C c))=algebraMap C K c from liw c,
   show liv C K (algebraMap C[X] (RatFunc C) Polynomial.X) =
    algebraMap (k74 C) K (k74.X0 C) from lix]
omit [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
lemma ljb (S : k6J C K) (D : S.toProjModel.gfg) :
    ge6 S D ↔
      S.k7P D (algebraMap (k74 C) K (k74.X0 C)) = 0 ∧
      ∀ c : C, S.k7P D (algebraMap (k74 C) K (k74.X0 C) - algebraMap C K c) = 0 := by
  set Xk := algebraMap (k74 C) K (k74.X0 C)
  have hXk_nc : Xk ∉ Set.range (algebraMap C K) := liu
  have hXk0 : Xk ≠ 0 := fun h0 => hXk_nc ⟨0, by rw [map_zero, h0]⟩
  constructor
  · intro hD
    have hunit : ∀ r : RatFunc C, r ≠ 0 → S.k7P D (liv C K r) = 0 := by
      intro r hr0
      have hrK : liv C K r ≠ 0 :=
        (map_ne_zero_iff (liv C K) (liv C K).injective).mpr hr0
      have h1 : 0 ≤ S.k7P D (liv C K r) :=
        (k64 D.1 hrK).mpr (hD r)
      have h2 : 0 ≤ S.k7P D (liv C K r⁻¹) :=
        (k64 D.1 (by rw [map_inv₀]; exact inv_ne_zero hrK)).mpr (hD r⁻¹)
      rw [map_inv₀, lcj S D hrK] at h2
      omega
    refine ⟨?_, fun c => ?_⟩
    · have hX_eq : Xk = liv C K RatFunc.X := lix.symm
      rw [hX_eq]
      exact hunit RatFunc.X (fun h0 => hXk0 (by rw [hX_eq, h0, map_zero]))
    · have hrc : (RatFunc.X - algebraMap C (RatFunc C) c : RatFunc C) ≠ 0 := fun h0 =>
        hXk_nc ⟨c, by
          have := congr_arg (liv C K) h0
          rw [map_sub, map_zero, lix, liw] at this
          exact (sub_eq_zero.mp this).symm⟩
      have heq : liv C K (RatFunc.X - algebraMap C (RatFunc C) c) =
          Xk - algebraMap C K c := by
        rw [map_sub, lix, liw]
      rw [← heq]; exact hunit _ hrc
  · rintro ⟨hX0, hXc⟩ r
    have hXk_in : Xk ∈ D.1 := (k64 D.1 hXk0).mp hX0.ge
    have hpoly_in : ∀ p : C[X], Polynomial.aeval (R := C) Xk p ∈ D.1 := fun p => by
      induction p using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add]; exact D.1.add_mem hf hg
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hXk_in n)
    have hpoly_ord0 : ∀ n : ℕ, ∀ q : C[X], q.natDegree ≤ n → q ≠ 0 →
        S.k7P D (Polynomial.aeval (R := C) Xk q) = 0 := by
      intro n
      induction n with
      | zero =>
        intro q hdeg hq0
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hq0 ⊢
        rw [Polynomial.aeval_C]
        have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq0 (by rw [h0, map_zero])
        have hcK : algebraMap C K (q.coeff 0) ≠ 0 :=
          (map_ne_zero_iff (algebraMap C K) (algebraMap C K).injective).mpr hc0
        exact (k61 D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
          isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (q.coeff 0)⁻¹, D.1.algebraMap_mem _⟩,
            Subtype.ext (by change algebraMap C K (q.coeff 0) * algebraMap C K (q.coeff 0)⁻¹ = 1
                            rw [← map_mul, mul_inv_cancel₀ hc0, map_one])⟩⟩
      | succ m ih =>
        intro q hdeg hq0
        by_cases h0 : q.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq0 ⊢
          rw [Polynomial.aeval_C]
          have hc0 : q.coeff 0 ≠ 0 := fun h0' => hq0 (by rw [h0', map_zero])
          have hcK : algebraMap C K (q.coeff 0) ≠ 0 :=
            (map_ne_zero_iff (algebraMap C K) (algebraMap C K).injective).mpr hc0
          exact (k61 D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
            isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (q.coeff 0)⁻¹, D.1.algebraMap_mem _⟩,
              Subtype.ext (by change algebraMap C K (q.coeff 0) * algebraMap C K (q.coeff 0)⁻¹ = 1
                              rw [← map_mul, mul_inv_cancel₀ hc0, map_one])⟩⟩
        · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (fun hd0 =>
            h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd0.le))
          obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hc
          have hq₁0 : q₁ ≠ 0 := fun h => hq0 (by simp [hq₁, h])
          have hdeg₁ : q₁.natDegree ≤ m := by
            have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq₁0
            rw [← hq₁, Polynomial.natDegree_X_sub_C] at hmul; omega
          have hxc0 : Xk - algebraMap C K c ≠ 0 := fun h => hXk_nc ⟨c, (sub_eq_zero.mp h).symm⟩
          have hq₁K : Polynomial.aeval (R := C) Xk q₁ ≠ 0 := fun h =>
            hq₁0 (lgg hXk_nc (h.trans (map_zero _).symm))
          rw [hq₁, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            lco S D hxc0 hq₁K, hXc c, ih q₁ hdeg₁ hq₁0, zero_add]
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : Polynomial.aeval (R := C) Xk b ≠ 0 := fun h =>
      hb0 (lgg hXk_nc (h.trans (map_zero _).symm))
    have hbinv_in : (Polynomial.aeval (R := C) Xk b)⁻¹ ∈ D.1 := by
      have hord := hpoly_ord0 b.natDegree b le_rfl hb0
      refine (k64 D.1 (inv_ne_zero hbK)).mp ?_
      change 0 ≤ S.k7P D (Polynomial.aeval (R := C) Xk b)⁻¹
      rw [lcj S D hbK, hord, neg_zero]
    rw [map_div₀, liy a, liy b, div_eq_mul_inv]
    exact D.1.mul_mem (hpoly_in a) hbinv_in
omit [IsAlgClosed C] [IsScalarTower C (k74 C) K] in
private lemma liV(S:k6J C K)
  (D:{ D:S.toProjModel.gfg // ge6 S D }):
  ∃! v:ge2.Place (RatFunc C) (ge4 C K),
   (ge2.Place.val (RatFunc C) (ge4 C K) v).valuationSubring =
    toFiberXValSubring (k69 D.1.1):=by
 refine lal (C:=RatFunc C) (L:=ge4 C K)
  (toFiberXValSubring (k69 D.1.1)) (fun r=>D.2 r) ?_
 intro htop
 obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1.1
 have hmem:(toFX C K ϖ.1)⁻¹∈toFiberXValSubring (k69 D.1.1):=
  htop.symm ▸ ValuationSubring.mem_top (toFX C K ϖ.1)⁻¹
 have hinv:ϖ.1⁻¹∈D.1.1:=hmem
 have hu:IsUnit ϖ:=isUnit_iff_exists_inv.mpr ⟨⟨ϖ.1⁻¹,hinv⟩,Subtype.ext (by
  change ϖ.1*ϖ.1⁻¹=1;exact mul_inv_cancel₀ fun h0=>hϖ.ne_zero (Subtype.ext h0))⟩
 exact hϖ.not_isUnit hu
private def lju(V:ValuationSubring K)(hC:∀c:C,algebraMap C K c∈V):
  Subalgebra C K:=
 { V.toSubring with algebraMap_mem':=hC }
private instance ljv (V:ValuationSubring K)
  (hC:∀c:C,algebraMap C K c∈V):IsLocalRing (lju V hC):=
 show IsLocalRing V from inferInstance
omit [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
private lemma liA(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (V:ValuationSubring K)(hRF_V:∀r:RatFunc C,liv C K r∈V)
  (hC_V:∀c:C,algebraMap C K c∈V)
  (P:S.toProjModel.k6E)
  (hdomP:ProjModel.k6G P.1 (lju V hC_V)):False:=by
 set Xk:=algebraMap (k74 C) K (k74.X0 C)
 have hXk_nc:Xk∉Set.range (algebraMap C K):=liu
 let Vv_alg:Subalgebra C K:=lju V hC_V
 have hRF_unit:∀r:RatFunc C,r≠0 →
   (⟨liv C K r,hRF_V r⟩:Vv_alg)∉maximalIdeal Vv_alg:=by
  intro r hr0 hm
  have hu:IsUnit (⟨liv C K r,hRF_V r⟩:Vv_alg):=
   isUnit_iff_exists_inv.mpr ⟨⟨liv C K r⁻¹,hRF_V r⁻¹⟩,
    Subtype.ext (by
     change liv C K r*liv C K r⁻¹=1
     rw[←map_mul,mul_inv_cancel₀ hr0,map_one])⟩
  exact(IsLocalRing.mem_maximalIdeal _).mp hm hu
 rcases hnoX P with hXin | hXinv
 · let c:=P.ev ⟨Xk,hXin⟩
   have hsub_m:(⟨Xk-algebraMap C K c,P.1.sub_mem hXin (P.1.algebraMap_mem c)⟩:P.1) ∈
     maximalIdeal P.1:=P.k72 ⟨Xk,hXin⟩
   have hsub_V:(⟨Xk-algebraMap C K c,hdomP.1 (P.1.sub_mem hXin (P.1.algebraMap_mem c))⟩:Vv_alg) ∈
     maximalIdeal Vv_alg:=hdomP.2 _ hsub_m
   have hr0:(RatFunc.X-algebraMap C (RatFunc C) c:RatFunc C)≠0:=fun h0=>
    hXk_nc ⟨c,by
     have:=congr_arg (liv C K) h0
     rw[map_sub,map_zero,lix,liw] at this
     exact(sub_eq_zero.mp this).symm⟩
   have heq:(⟨liv C K (RatFunc.X-algebraMap C (RatFunc C) c),hRF_V _⟩:Vv_alg) =
     ⟨Xk-algebraMap C K c,hdomP.1 (P.1.sub_mem hXin (P.1.algebraMap_mem c))⟩:=
    Subtype.ext (show liv C K (RatFunc.X-algebraMap C (RatFunc C) c)=Xk-algebraMap C K c by
     rw[map_sub,lix,liw])
   exact hRF_unit _ hr0 (heq ▸ hsub_V)
 · let c:=P.ev ⟨Xk⁻¹,hXinv⟩
   have hsub_m:(⟨Xk⁻¹-algebraMap C K c,P.1.sub_mem hXinv (P.1.algebraMap_mem c)⟩:P.1) ∈
     maximalIdeal P.1:=P.k72 ⟨Xk⁻¹,hXinv⟩
   have hsub_V:(⟨Xk⁻¹-algebraMap C K c,hdomP.1 (P.1.sub_mem hXinv (P.1.algebraMap_mem c))⟩:Vv_alg) ∈
     maximalIdeal Vv_alg:=hdomP.2 _ hsub_m
   have hr0:((RatFunc.X:RatFunc C)⁻¹-algebraMap C (RatFunc C) c:RatFunc C)≠0:=by
    intro h0
    have h1:=congr_arg (liv C K) h0
    rw[map_sub,map_inv₀,map_zero,lix,liw] at h1
    have hXk0:Xk≠0:=fun h=>hXk_nc ⟨0,by rw[map_zero,h]⟩
    have h2:Xk⁻¹=algebraMap C K c:=sub_eq_zero.mp h1
    have hc0:c≠0:=fun h=>inv_ne_zero hXk0 (by rw[h2,h,map_zero])
    exact hXk_nc ⟨c⁻¹,by
     have h3:=congr_arg Inv.inv h2
     rw[inv_inv, ←map_inv₀] at h3;exact h3.symm⟩
   have heq:(⟨liv C K ((RatFunc.X:RatFunc C)⁻¹-algebraMap C (RatFunc C) c),hRF_V _⟩:Vv_alg) =
     ⟨Xk⁻¹-algebraMap C K c,hdomP.1 (P.1.sub_mem hXinv (P.1.algebraMap_mem c))⟩:=
    Subtype.ext (show liv C K ((RatFunc.X:RatFunc C)⁻¹-algebraMap C (RatFunc C) c)=Xk⁻¹-algebraMap C K c by
     rw[map_sub,map_inv₀,lix,liw])
   exact hRF_unit _ hr0 (heq ▸ hsub_V)
omit [IsAlgClosed C] [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
private lemma liQ(S:k6J C K)(D:S.toProjModel.gfg)
  (V:ValuationSubring K)(hC_V:∀c:C,algebraMap C K c∈V)
  (hdomD:ProjModel.k6G D.1 (lju V hC_V)):
  k69 D.1=V:=by
 let Vv_alg:Subalgebra C K:=lju V hC_V
 refine SetLike.ext fun x=>⟨fun hx=>hdomD.1 hx,fun hxV=> ?_⟩
 by_contra hxD
 have hx0:x≠0:=fun h0=>hxD (h0 ▸ D.1.zero_mem)
 have hx_neg:S.k7P D x<0:=by
  by_contra hnn;push Not at hnn
  exact hxD ((k64 D.1 hx0).mp hnn)
 have hinv_pos:0<S.k7P D x⁻¹:=by rw[lcj S D hx0];omega
 obtain⟨hinv_D,hinv_mD⟩:=(k67 D.1 (inv_ne_zero hx0)).mp hinv_pos
 have hinv_mV:(⟨x⁻¹,hdomD.1 hinv_D⟩:Vv_alg)∈maximalIdeal Vv_alg:=hdomD.2 _ hinv_mD
 have h1m:(1:Vv_alg)∈maximalIdeal Vv_alg:=by
  have heq1:(1:Vv_alg)=⟨x,hxV⟩*⟨x⁻¹,hdomD.1 hinv_D⟩:=
   Subtype.ext (mul_inv_cancel₀ hx0).symm
  rw[heq1];exact(maximalIdeal Vv_alg).mul_mem_left _ hinv_mV
 exact(IsLocalRing.maximalIdeal.isMaximal Vv_alg).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
private lemma liS(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (v:ge2.Place (RatFunc C) (ge4 C K)):
  ∃D:{ D:S.toProjModel.gfg // ge6 S D },
   k69 D.1.1 =
    ljd (ge2.Place.val (RatFunc C) (ge4 C K) v).valuationSubring:=by
 let Vv:ValuationSubring K:=
  ljd (ge2.Place.val (RatFunc C) (ge4 C K) v).valuationSubring
 have hRF_V:∀r:RatFunc C,liv C K r∈Vv:=fun r=>by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw[map_zero];exact Vv.zero_mem
  · change ge2.Place.val (RatFunc C) (ge4 C K) v
      (algebraMap (RatFunc C) (ge4 C K) r)≤1
    rw[ge2.Place.k4h (RatFunc C) (ge4 C K) v hr0]
 have hC_V:∀c:C,algebraMap C K c∈Vv:=fun c=>by
  rw[←liw c];exact hRF_V _
 have hVv_ne_top:Vv≠ ⊤ := by
  intro htop
  obtain⟨π,_,hπ⟩:=ge2.Place.k2j (RatFunc C) (ge4 C K) v
  have hmem:(toFX C K).symm π⁻¹∈Vv:=htop.symm ▸ ValuationSubring.mem_top ((toFX C K).symm π⁻¹)
  have hle:ge2.Place.val (RatFunc C) (ge4 C K) v π⁻¹≤1:=hmem
  rw[map_inv₀,hπ, ←WithZero.exp_zero, ←WithZero.exp_neg,neg_neg,WithZero.exp_le_exp] at hle
  omega
 obtain⟨j,p,hp,hdom,hne_bot,_⟩:=S.toProjModel.k7k Vv hC_V
 have:p.IsPrime:=hp
 have:IsLocalRing (k7A (S.k6K j) p):=k7G (S.k6K j) p
 have hp_bot:p≠ ⊥ := hne_bot hVv_ne_top
 have hp_nmax:¬ p.IsMaximal:=by
  intro hmax
  let P:S.toProjModel.k6E:=⟨k7A (S.k6K j) p,j,p,hmax,rfl⟩
  exact liA S hnoX Vv hRF_V hC_V P hdom
 let D:S.toProjModel.gfg:=⟨k7A (S.k6K j) p,j,p,hp,hp_bot,hp_nmax,rfl⟩
 have:IsFractionRing (S.k6K j) K:=S.k6M j
 have:IsFractionRing D.1 K:=k7F (S.k6K j) p
 have:IsDiscreteValuationRing D.1:=k6J.gfg.instIsDiscreteValuationRing S D
 have hEq_sub:k69 D.1=Vv:=liQ S D Vv hC_V hdom
 have hD_horiz:ge6 S D:=fun r=>by
  change liv C K r∈k69 D.1
  rw[hEq_sub];exact hRF_V r
 exact⟨⟨D,hD_horiz⟩,hEq_sub⟩
noncomputable def gfJ(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C))):
  { D:S.toProjModel.gfg // ge6 S D } ≃
    ge2.Place (RatFunc C) (ge4 C K) where
 toFun D:=(liV S D).choose
 invFun v:=(liS S hnoX v).choose
 left_inv D:=by
  let v:=(liV S D).choose
  let D':=(liS S hnoX v).choose
  have h1:(ge2.Place.val (RatFunc C) (ge4 C K) v).valuationSubring =
    toFiberXValSubring (k69 D.1.1):=
   (liV S D).choose_spec.1
  have h2:k69 D'.1.1 =
    ljd (ge2.Place.val (RatFunc C) (ge4 C K) v).valuationSubring:=
   (liS S hnoX v).choose_spec
  apply Subtype.ext;apply Subtype.ext
  refine SetLike.ext fun z=> ?_
  change z∈k69 D'.1.1↔z∈k69 D.1.1
  rw[h2]
  change toFX C K z∈(ge2.Place.val (RatFunc C) (ge4 C K) v).valuationSubring↔_
  rw[h1];rfl
 right_inv v:=by
  let D:=(liS S hnoX v).choose
  have h1:k69 D.1.1 =
    ljd (ge2.Place.val (RatFunc C) (ge4 C K) v).valuationSubring:=
   (liS S hnoX v).choose_spec
  have h2:(ge2.Place.val (RatFunc C) (ge4 C K) v).valuationSubring =
    toFiberXValSubring (k69 D.1.1):=SetLike.ext fun z=>by
   change _↔(toFX C K).symm z∈k69 D.1.1
   rw[h1];rfl
  exact(liV S D).unique
   (liV S D).choose_spec.1 h2
lemma liY(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:{ D:S.toProjModel.gfg // ge6 S D }):
  k69 D.1.1 =
   ljd
    (ge2.Place.val (RatFunc C) (ge4 C K) (gfJ S hnoX D)).valuationSubring:=by
 have h:(ge2.Place.val (RatFunc C) (ge4 C K) (gfJ S hnoX D)).valuationSubring =
   toFiberXValSubring (k69 D.1.1):=
  (liV S D).choose_spec.1
 refine SetLike.ext fun z=> ?_
 change z∈k69 D.1.1↔
  toFX C K z∈(ge2.Place.val (RatFunc C) (ge4 C K) (gfJ S hnoX D)).valuationSubring
 rw[h];rfl
lemma gfK(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:{ D:S.toProjModel.gfg // ge6 S D })(x:K):
  S.k7P D.1 x =
   ge2.Place.ord (RatFunc C) (ge4 C K) (gfJ S hnoX D) (toFX C K x):=
 lje S D.1 _ (liY S hnoX D) x
lemma gfL(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D):
  inter S (gf0 S) (Finsupp.single D 1) =
   (ge2.Place.deg (RatFunc C) (ge4 C K) (gfJ S hnoX ⟨D,hD⟩):ℤ):=by
 set Xk:=algebraMap (k74 C) K (k74.X0 C)
 have hXk_nc:Xk∉Set.range (algebraMap C K):=liu
 obtain⟨hX0,hXc⟩:=(ljb S D).mp hD
 obtain⟨hXbar_nc,_,hinter⟩:=lgO S hXk_nc hnoX hX0 hXc
 rw[←lgY S,hinter]
 congr 1
 set v:=gfJ S hnoX ⟨D,hD⟩
 have hsub:=liY S hnoX ⟨D,hD⟩
 set L:=IsLocalRing.ResidueField D.1
 have hXk_in:Xk∈D.1:=by dsimp only[Xk];rw[←lix (C:=C) (K:=K)];exact hD RatFunc.X
 set Xbar:L:=IsLocalRing.residue D.1 ⟨Xk,hXk_in⟩
 have hRF_agree:∀r:RatFunc C,
   lg4 hXbar_nc r=IsLocalRing.residue D.1 ⟨liv C K r,hD r⟩:=by
  intro r
  obtain⟨a,b,hb,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
  have hpoly:∀p:C[X],
    lg4 hXbar_nc (algebraMap C[X] (RatFunc C) p) =
     IsLocalRing.residue D.1 ⟨liv C K (algebraMap C[X] (RatFunc C) p),hD _⟩:=fun p=>by
   rw[lg6 hXbar_nc]
   induction p using Polynomial.induction_on' with
   | add f g hf hg=>
    rw[map_add,hf,hg, ←map_add]
    congr 1;apply Subtype.ext
    change liv C K (algebraMap C[X] (RatFunc C) f)+liv C K (algebraMap C[X] (RatFunc C) g) =
     liv C K (algebraMap C[X] (RatFunc C) (f+g))
    rw[map_add,map_add]
   | monomial n c=>
    rw[Polynomial.aeval_monomial]
    have h1:liv C K (algebraMap C[X] (RatFunc C) (Polynomial.monomial n c)) =
      algebraMap C K c*Xk^n:=by
     rw[liy,Polynomial.aeval_monomial]
    have hsub_eq:(⟨liv C K (algebraMap C[X] (RatFunc C) (Polynomial.monomial n c)),hD _⟩:D.1) =
      algebraMap C D.1 c*⟨Xk,hXk_in⟩^n:=Subtype.ext h1
    rw[hsub_eq,map_mul,map_pow];rfl
  have hb_ne0:(algebraMap C[X] (RatFunc C) b:RatFunc C)≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (nonZeroDivisors.ne_zero hb)
  have hfb_ne0:IsLocalRing.residue D.1 ⟨liv C K (algebraMap C[X] (RatFunc C) b),hD _⟩≠0:=by
   rw[←hpoly b]
   exact(map_ne_zero_iff (lg4 hXbar_nc) (lg4 hXbar_nc).injective).mpr hb_ne0
  rw[map_div₀,hpoly a,hpoly b,div_eq_iff hfb_ne0, ←map_mul]
  congr 1;apply Subtype.ext
  have hbK:liv C K (algebraMap C[X] (RatFunc C) b)≠0:=
   (map_ne_zero_iff (liv C K) (liv C K).injective).mpr hb_ne0
  change liv C K (algebraMap C[X] (RatFunc C) a) =
   liv C K (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b) *
    liv C K (algebraMap C[X] (RatFunc C) b)
  rw[map_div₀,div_mul_cancel₀ _ hbK]
 have hsub_iff:∀x:K,x∈D.1↔
   ge2.Place.val (RatFunc C) (ge4 C K) v (toFX C K x)≤1:=fun x=>by
  change x∈k69 D.1↔_
  rw[hsub];rfl
 cases hv:v with
 | inl v₀=>
  rw[hv] at hsub_iff
  let eR:=liB v₀ (toFX C K) D.1 hsub_iff
  let eLin:(ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal) ≃ₗ[RatFunc C] lgc hXbar_nc:=
   { toFun:=fun q=>(eR q:lgc hXbar_nc)
     invFun:=fun y=>eR.symm y
     left_inv:=eR.symm_apply_apply
     right_inv:=eR.apply_symm_apply
     map_add':=fun x y=>eR.map_add x y
     map_smul':=fun r q=>by
      obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
      rw[RingHom.id_apply,Algebra.smul_def]
      have h1:algebraMap (RatFunc C) (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal) r =
        Ideal.Quotient.mk v₀.asIdeal (algebraMap (RatFunc C) (ge2.gfb (RatFunc C) (ge4 C K)) r):=rfl
      rw[h1,eR.map_mul]
      have hmk:eR (Ideal.Quotient.mk v₀.asIdeal (algebraMap (RatFunc C) _ r)) =
        IsLocalRing.residue D.1 ⟨liv C K r,hD r⟩:=
       liD v₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_fin_base r)
      change eR (Ideal.Quotient.mk v₀.asIdeal (algebraMap (RatFunc C) _ r)) *
        (eR (Ideal.Quotient.mk v₀.asIdeal a):L) =
       lg4 hXbar_nc r*(eR (Ideal.Quotient.mk v₀.asIdeal a):L)
      rw[hmk,hRF_agree r] }
  exact eLin.finrank_eq.symm
 | inr w₀=>
  rw[hv] at hsub_iff
  let eR:=liB w₀ (toFX C K) D.1 hsub_iff
  let eLin:(ge2.k1A (RatFunc C) (ge4 C K) ⧸ w₀.asIdeal) ≃ₗ[RatFunc C] lgc hXbar_nc:=
   { toFun:=fun q=>(eR q:lgc hXbar_nc)
     invFun:=fun y=>eR.symm y
     left_inv:=eR.symm_apply_apply
     right_inv:=eR.apply_symm_apply
     map_add':=fun x y=>eR.map_add x y
     map_smul':=fun r q=>by
      obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
      rw[RingHom.id_apply,Algebra.smul_def]
      have h1:algebraMap (RatFunc C) (ge2.k1A (RatFunc C) (ge4 C K) ⧸ w₀.asIdeal) r =
        Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) (ge2.k1A (RatFunc C) (ge4 C K)) r):=rfl
      rw[h1,eR.map_mul]
      have hmk:eR (Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) _ r)) =
        IsLocalRing.residue D.1 ⟨liv C K r,hD r⟩:=
       liD w₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_inf_base r)
      change eR (Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) _ r)) *
        (eR (Ideal.Quotient.mk w₀.asIdeal a):L) =
       lg4 hXbar_nc r*(eR (Ideal.Quotient.mk w₀.asIdeal a):L)
      rw[hmk,hRF_agree r] }
  exact eLin.finrank_eq.symm
theorem li9(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (E:S.Div)(E_curve:ge2.Divisor (RatFunc C) (ge4 C K))
  (hmatch:∀(D:S.toProjModel.gfg)(hD:ge6 S D),
   E D=E_curve (gfJ S hnoX ⟨D,hD⟩)):
  inter S E (gf0 S)=ge2.Divisor.deg (RatFunc C) (ge4 C K) E_curve:=by
 classical
 set Xk:=algebraMap (k74 C) K (k74.X0 C)
 have hXk_nc:Xk∉Set.range (algebraMap C K):=liu
 let e:=gfJ S hnoX
 have hvert_zero:∀D:S.toProjModel.gfg, ¬ ge6 S D →
   inter S (gf0 S) (Finsupp.single D 1)=0:=by
  intro D hnot
  rw[ljb] at hnot
  rw[←lgY S]
  refine lgQ S hXk_nc hnoX ?_
  by_cases hX0:S.k7P D Xk=0
  · have hEx:∃c:C,S.k7P D (Xk-algebraMap C K c)≠0:=by
     by_contra hall;push Not at hall;exact hnot ⟨hX0,hall⟩
    obtain⟨c,hc⟩:=hEx
    right;refine⟨c, ?_⟩
    have hXk0:Xk≠0:=fun h0=>hXk_nc ⟨0,by rw[map_zero,h0]⟩
    have hsub0:Xk-algebraMap C K c≠0:=fun h0=>hXk_nc ⟨c,(sub_eq_zero.mp h0).symm⟩
    have hnn:0≤S.k7P D (Xk-algebraMap C K c):=
     (k64 D.1 hsub0).mpr (D.1.sub_mem ((k64 D.1 hXk0).mp hX0.ge) (D.1.algebraMap_mem c))
    omega
  · by_cases hlt:S.k7P D Xk<0
    · exact Or.inl hlt
    · right;refine⟨0, ?_⟩;simp only[map_zero,sub_zero];omega
 have hLHS:inter S E (gf0 S) =
   ∑D∈E.support,E D*inter S (gf0 S) (Finsupp.single D 1):=by
  conv_lhs=>rw[←Finsupp.sum_single E]
  rw[Finsupp.sum,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun D _=> ?_
  rw[show Finsupp.single D (E D)=(E D)•Finsupp.single D 1 by
   rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,LinearMap.smul_apply,smul_eq_mul,
   inter_comm]
 rw[hLHS]
 let S_horiz:Finset S.toProjModel.gfg:=E.support.filter (fun D=>ge6 S D)
 have hfilt: ∑D∈E.support,E D*inter S (gf0 S) (Finsupp.single D 1) =
   ∑D∈S_horiz,E D*inter S (gf0 S) (Finsupp.single D 1):=by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun D hD hnot=> ?_
  have hnH:¬ ge6 S D:=fun hH=>hnot (Finset.mem_filter.mpr ⟨hD,hH⟩)
  rw[hvert_zero D hnH,mul_zero]
 rw[hfilt]
 obtain⟨w_dummy⟩:=ge2.k2g (RatFunc C) (ge4 C K)
 have hbij: ∑D∈S_horiz,E D*inter S (gf0 S) (Finsupp.single D 1) =
   ∑v∈E_curve.support,E_curve v*(ge2.Place.deg (RatFunc C) (ge4 C K) v:ℤ):=by
  refine Finset.sum_nbij'
   (fun D=>if hD:ge6 S D then e ⟨D,hD⟩ else Sum.inr w_dummy)
   (fun v=>(e.symm v).1) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    have hH:ge6 S D:=(Finset.mem_filter.mp hD).2
    rw[dite_eq_left hH,Finsupp.mem_support_iff, ←hmatch D hH]
    exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hD).1
  · intro v hv
    refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,(e.symm v).2⟩
    rw[hmatch (e.symm v).1 (e.symm v).2,Equiv.apply_symm_apply]
    exact Finsupp.mem_support_iff.mp hv
  · intro D hD
    have hH:ge6 S D:=(Finset.mem_filter.mp hD).2
    rw[dite_eq_left hH,Equiv.symm_apply_apply]
  · intro v _
    rw[dite_eq_left (e.symm v).2,Equiv.apply_symm_apply]
  · intro D hD
    have hH:ge6 S D:=(Finset.mem_filter.mp hD).2
    rw[dite_eq_left hH,hmatch D hH,gfL S hnoX D hH]
 rw[hbij];rfl
theorem lja(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C))):
  inter S (gf0 S) (gf1 S)=(Module.finrank (k74 C) K:ℤ):=by
 rw[inter_comm,li9 S hnoX (gf1 S)
   (ge2.gf0 (RatFunc C) (ge4 C K))]
 · rw[ge2.k1W (RatFunc C) (ge4 C K),ge4.finrank_eq C K]
 · intro D hD
   have hord:=gfK S hnoX ⟨D,hD⟩ (algebraMap (k74 C) K (k74.z0 C))
   rw[lcv,hord]
   have hzk_eq:toFX C K (algebraMap (k74 C) K (k74.z0 C)) =
     algebraMap (RatFunc (RatFunc C)) (ge4 C K) (RatFunc.X:RatFunc (RatFunc C)):=
    (ge4.lgj C K).symm
   have hzk0:toFX C K (algebraMap (k74 C) K (k74.z0 C))≠0:=by
    rw[hzk_eq]
    exact(map_ne_zero_iff (algebraMap (RatFunc (RatFunc C)) (ge4 C K))
     (algebraMap (RatFunc (RatFunc C)) (ge4 C K)).injective).mpr RatFunc.X_ne_zero
   cases hv:gfJ S hnoX ⟨D,hD⟩ with
   | inl v₀=>
    rw[ge2.k3B (RatFunc C) (ge4 C K) v₀]
    have hle1:v₀.valuation (ge4 C K) (toFX C K (algebraMap (k74 C) K (k74.z0 C)))≤1:=by
     rw[hzk_eq]
     change v₀.valuation (ge4 C K)
      (algebraMap (Polynomial (RatFunc C)) (ge4 C K) Polynomial.X)≤1
     rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
      (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)]
     exact v₀.valuation_le_one _
    have hge0:0≤ge2.Place.ord (RatFunc C) (ge4 C K) (Sum.inl v₀)
      (toFX C K (algebraMap (k74 C) K (k74.z0 C))):=by
     have h1:=(ge2.Place.k4j (RatFunc C) (ge4 C K) (Sum.inl v₀) hzk0 0).mp
      (by simpa[ge2.Place.val] using hle1)
     omega
    exact max_eq_left (by omega)
   | inr w₀=>
    rw[ge2.k3C (RatFunc C) (ge4 C K) w₀]
    have:=ge2.k2M (RatFunc C) (ge4 C K) w₀
    have hval_inv:w₀.valuation (ge4 C K) (toFX C K (algebraMap (k74 C) K (k74.z0 C)))⁻¹ =
      WithZero.exp (-(w₀.asIdeal.ramificationIdx (ge2.k1y (RatFunc C)):ℤ)):=by
     have hxinv:(toFX C K (algebraMap (k74 C) K (k74.z0 C)))⁻¹ =
       algebraMap (ge2.k1y (RatFunc C)) (ge4 C K) (ge2.k39 (RatFunc C)):=by
      rw[hzk_eq,IsScalarTower.algebraMap_apply (ge2.k1y (RatFunc C))
       (RatFunc (RatFunc C)) (ge4 C K)]
      change (algebraMap (RatFunc (RatFunc C)) (ge4 C K) RatFunc.X)⁻¹ =
       algebraMap (RatFunc (RatFunc C)) (ge4 C K) (RatFunc.X:RatFunc (RatFunc C))⁻¹
      rw[map_inv₀]
     rw[hxinv,IsScalarTower.algebraMap_apply (ge2.k1y (RatFunc C))
       (RatFunc (RatFunc C)) (ge4 C K),
      ←IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
       (A:=ge2.k1y (RatFunc C)) (K:=RatFunc (RatFunc C)) (L:=ge4 C K)
       (ge2.k2K (RatFunc C)) w₀,
      ge2.k2L]
     change ge2.k2S (RatFunc C) (RatFunc.X:RatFunc (RatFunc C))⁻¹ ^
      w₀.asIdeal.ramificationIdx (ge2.k1y (RatFunc C))=_
     rw[ge2.k2W, ←WithZero.exp_nsmul];simp
    have hval_z:w₀.valuation (ge4 C K) (toFX C K (algebraMap (k74 C) K (k74.z0 C))) =
      WithZero.exp (w₀.asIdeal.ramificationIdx (ge2.k1y (RatFunc C)):ℤ):=by
     have h1:(w₀.valuation (ge4 C K) (toFX C K (algebraMap (k74 C) K (k74.z0 C))))⁻¹ =
       WithZero.exp (-(w₀.asIdeal.ramificationIdx (ge2.k1y (RatFunc C)):ℤ)):=by
      rw[←map_inv₀,hval_inv]
     have h2:=congr_arg Inv.inv h1
     rw[inv_inv, ←WithZero.exp_neg,neg_neg] at h2;exact h2
    have hord_z:ge2.Place.ord (RatFunc C) (ge4 C K) (Sum.inr w₀)
      (toFX C K (algebraMap (k74 C) K (k74.z0 C))) =
      -(w₀.asIdeal.ramificationIdx (ge2.k1y (RatFunc C)):ℤ):=by
     unfold ge2.Place.ord;rw[ite_eq_right hzk0]
     change -WithZero.log (w₀.valuation (ge4 C K) _)=_
     rw[hval_z,WithZero.log_exp]
    rw[hord_z,neg_neg];exact max_eq_right (Nat.cast_nonneg _)
end HorizontalPlaces
section HorizontalDifferent
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (k74 C) K][IsScalarTower C (k74 C) K]
variable[FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
omit [IsAlgClosed C] [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma liT(S:k6J C K)(D:S.toProjModel.gfg)
  (D_op:Derivation C K K):
  ∃M:ℤ, ∀y:D.1,D_op y.1≠0→M≤S.k7P D (D_op y.1):=by
 obtain⟨j,p,hp,_,_,hD_eq⟩:=D.2
 have:Algebra.FiniteType C (S.k6K j):=S.k6L j
 have:IsFractionRing (S.k6K j) K:=S.k6M j
 obtain⟨c,hc0,hc_pres,_⟩:=lbS (S.k6K j) D_op D_op
 have hcK:c.1≠0:=fun h0=>hc0 (Subtype.ext h0)
 refine⟨-S.k7P D c.1,fun y hDy0=> ?_⟩
 have hy_loc:y.1∈k7A (S.k6K j) p:=(SetLike.ext_iff.mp hD_eq y.1).mp y.2
 have hmem_loc:c.1*D_op y.1∈k7A (S.k6K j) p:=
  lch (p:=p) hc_pres hy_loc
 have hmem_D:c.1*D_op y.1∈D.1:=(SetLike.ext_iff.mp hD_eq _).mpr hmem_loc
 have hnn:0≤S.k7P D (c.1*D_op y.1):=
  (k64 D.1 (mul_ne_zero hcK hDy0)).mpr hmem_D
 rw[lco S D hcK hDy0] at hnn
 omega
lemma k3o{E L:Type*} [Field E][Field L][Algebra E L]
  [FiniteDimensional E L]
  (htame:ringChar E=0∨Module.finrank E L<ringChar E):
  Algebra.IsSeparable E L:=by
 refine⟨fun x=> ?_⟩
 have hint:IsIntegral E x:=Algebra.IsIntegral.isIntegral x
 let P:=minpoly E x
 have hP_irred:Irreducible P:=minpoly.irreducible hint
 have hP_mon:P.Monic:=minpoly.monic hint
 have hP_pos:0<P.natDegree:=minpoly.natDegree_pos hint
 have hP_deriv_ne0:P.derivative≠0:=by
  intro h0
  rcases htame with hchar0 | hlt
  · have:CharP E 0:=hchar0 ▸ ringChar.charP E
    have:CharZero E:=CharP.charP_to_charZero E
    have hdeg0:=Polynomial.derivative_eq_zero.mp h0
    omega
  · have hdeg_le:P.natDegree≤Module.finrank E L:=by
     have h1:Module.finrank E (IntermediateField.adjoin E ({x}:Set L))=P.natDegree:=by
      rw[IntermediateField.adjoin.finrank hint]
     rw[←h1]
     exact Submodule.finrank_le (IntermediateField.adjoin E ({x}:Set L)).toSubmodule
    have hlead_der:P.derivative.coeff (P.natDegree-1)=0:=by rw[h0,Polynomial.coeff_zero]
    rw[Polynomial.coeff_derivative] at hlead_der
    have hsub1:P.natDegree-1+1=P.natDegree:=Nat.sub_add_cancel hP_pos
    rw[hsub1] at hlead_der
    have hlead1:P.coeff P.natDegree=1:=hP_mon.leadingCoeff
    rw[hlead1,one_mul, ←Nat.cast_add_one,hsub1] at hlead_der
    have hdvd:ringChar E∣P.natDegree:=(CharP.cast_eq_zero_iff E (ringChar E) P.natDegree).mp hlead_der
    have hle_d:=Nat.le_of_dvd hP_pos hdvd
    omega
 have hnot_dvd:¬ (P∣P.derivative):=fun hdvd=>by
  have hle:=Polynomial.natDegree_le_of_dvd hdvd hP_deriv_ne0
  have hlt:=Polynomial.natDegree_derivative_lt (by omega:P.natDegree≠0)
  omega
 exact hP_irred.coprime_iff_not_dvd.mpr hnot_dvd
lemma lji
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)(hp_deriv:p.derivative=0):
  lcw (lbt C) p≠0:=by
 intro hpc0
 have hp_pos:0<p.natDegree:=by
  by_contra h0;push Not at h0
  have hdeg0:p.natDegree=0:=Nat.eq_zero_of_le_zero h0
  have hC:=Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0:p.coeff 0≠0:=fun hc=>hp_irred.ne_zero (by rw[hC,hc,map_zero])
  exact hp_irred.not_isUnit (by rw[hC];exact isUnit_iff_ne_zero.mpr hc0 |>.map Polynomial.C)
 have hchar_pos:ringChar C≠0:=by
  intro h0
  have:CharP C 0:=h0 ▸ ringChar.charP C
  have:CharZero C:=CharP.charP_to_charZero C
  have:CharZero (RatFunc C):=charZero_of_injective_algebraMap (algebraMap C (RatFunc C)).injective
  have hdeg0:=Polynomial.derivative_eq_zero.mp hp_deriv
  omega
 let q:=ringChar C
 have hq_pr:q.Prime:=(CharP.char_is_prime_or_zero C q).resolve_right hchar_pos
 have:Fact q.Prime:=⟨hq_pr⟩
 have:CharP C q:=ringChar.charP C
 have:CharP (RatFunc C) q:=
  (RingHom.charP_iff_charP (algebraMap C (RatFunc C)) q).mp (ringChar.charP C)
 have hcoeff_root:∀k:ℕ, ∃s:RatFunc C,s^q=p.coeff k:=fun k=>by
  have hdk:lbt C (p.coeff k)=0:=by
   rw[←lbq,hpc0,Polynomial.coeff_zero]
  exact(lgr hdk).2 q
 choose sr hsr using hcoeff_root
 have hdiv_k:∀k:ℕ, ¬ (q∣k)→p.coeff k=0:=fun k hk=>by
  cases k with
  | zero=>exact absurd (dvd_zero q) hk
  | succ m=>
   have h0:p.derivative.coeff m=0:=by rw[hp_deriv,Polynomial.coeff_zero]
   rw[Polynomial.coeff_derivative] at h0
   have hne:((m+1:ℕ):RatFunc C)≠0:=fun h=>
    hk ((CharP.cast_eq_zero_iff (RatFunc C) q (m+1)).mp h)
   exact(mul_eq_zero.mp (by simpa[Nat.cast_add,Nat.cast_one] using h0)).resolve_right hne
 let G:Polynomial (RatFunc C):=
  ∑j∈Finset.range (p.natDegree+1),Polynomial.monomial j (sr (q*j))
 have hGq:G^q=p:=by
  have hpow:G^q= ∑j∈Finset.range (p.natDegree+1),(Polynomial.monomial j (sr (q*j)))^q:=by
   change frobenius (Polynomial (RatFunc C)) q G=_
   dsimp only[G];rw[map_sum];rfl
  rw[hpow]
  ext k
  rw[show(∑j∈Finset.range (p.natDegree+1),(Polynomial.monomial j (sr (q*j)))^q).coeff k =
    ∑j∈Finset.range (p.natDegree+1),((Polynomial.monomial j (sr (q*j)))^q).coeff k from
   map_sum (Polynomial.lcoeff (RatFunc C) k) _ _]
  by_cases hqk:q∣k
  · obtain⟨j,rfl⟩:=hqk
    by_cases hj:j<p.natDegree+1
    · rw[Finset.sum_eq_single j]
      · rw[Polynomial.monomial_pow,hsr,mul_comm j q,Polynomial.coeff_monomial_same]
      · intro i _ hij
        rw[Polynomial.monomial_pow,Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne fun h=>hij (mul_left_cancel₀ hq_pr.ne_zero (by rw[mul_comm q i];exact h.symm))
      · intro h;exact absurd (Finset.mem_range.mpr hj) h
    · rw[Finset.sum_eq_zero]
      · have hgt:p.natDegree<q*j:=by have:=hq_pr.one_le;nlinarith
        exact(Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
      · intro i hi
        rw[Polynomial.monomial_pow,Polynomial.coeff_monomial]
        have hi_lt:i<p.natDegree+1:=Finset.mem_range.mp hi
        exact Finsupp.single_eq_of_ne fun h=>by
         have:i=j:=mul_left_cancel₀ hq_pr.ne_zero (by rw[mul_comm q i];exact h.symm)
         omega
  · rw[hdiv_k k hqk,Finset.sum_eq_zero]
    intro i _
    rw[Polynomial.monomial_pow,Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne fun (h:k=i*q)=>hqk ⟨i,by rw[mul_comm q i];exact h⟩
 have hG_not_unit:¬ IsUnit G:=fun hu=>hp_irred.not_isUnit (hGq ▸ hu.pow q)
 have hq2:2≤q:=hq_pr.two_le
 have hfac:p=G*G^(q-1):=by rw[←pow_succ',Nat.sub_add_cancel hq_pr.one_le,hGq]
 rcases hp_irred.isUnit_or_isUnit hfac with hu | hu
 · exact hG_not_unit hu
 · exact hG_not_unit ((isUnit_pow_iff (by omega:q-1≠0)).mp hu)
theorem ljf (S : k6J C K)
    {P : S.toProjModel.k6E} {D : S.toProjModel.gfg} (hPD : P.k7O D)
    {u₀ v₀ : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u₀, v₀} : Set P.1))
    (D₁ D₂ : Derivation C K K) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (hjac_eq : ∀ a b : K, D₁ a * D₂ b - D₂ a * D₁ b = ε * jac (C := C) a b)
    (E : Subfield K) (hC_E : ∀ c : C, algebraMap C K c ∈ E)
    (hE_D : ∀ a ∈ E, a ∈ D.1)
    (hD₂_E : ∀ a ∈ E, D₂ a = 0)
    (hD₁_E : ∀ a ∈ E, D₁ a ∈ E)
    (hx_E : ∃ x ∈ E, D₁ x = 1)
    (hsep_res :
      let _ : Algebra E (IsLocalRing.ResidueField D.1) :=
        ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x => hE_D x.1 x.2))).toAlgebra
      Algebra.IsSeparable E (IsLocalRing.ResidueField D.1))
    {π : D.1} (hπ : Irreducible π)
    {t₀ : D.1} {u : D.1ˣ} {e : ℕ} (he_pos : 1 ≤ e) (he_tame : ((e : ℕ) : K) ≠ 0)
    (ht₀_eq : t₀ = (u : D.1) * π ^ e)
    {k : ℤ} (hD₂_t₀_ne0 : D₂ t₀.1 ≠ 0) (hD₂_t₀_ord : S.k7P D (D₂ t₀.1) = k) :
    S.k7P D (jac (C := C) u₀.1 v₀.1) = k - ((e : ℤ) - 1) := by
  classical
  let ιED : E →+* D.1 := E.subtype.codRestrict D.1.toSubring (fun x => hE_D x.1 x.2)
  let : Algebra E D.1 := ιED.toAlgebra
  let : Algebra E (IsLocalRing.ResidueField D.1) := ((IsLocalRing.residue D.1).comp ιED).toAlgebra
  have : Algebra.IsSeparable E (IsLocalRing.ResidueField D.1) := hsep_res
  let : Algebra C E := ((algebraMap C K).codRestrict E.toSubring hC_E).toAlgebra
  have : IsScalarTower C E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπK : π.1 ≠ 0 := fun h0 => hπ0 (Subtype.ext h0)
  have hπ_ord : S.k7P D π.1 = 1 := ljg S D hπ
  have hmax_π : maximalIdeal D.1 = Ideal.span ({π} : Set D.1) := ljc hπ
  have hlift_minpoly : ∀ y : D.1, ∃ (q : Polynomial E) (w : D.1),
      Polynomial.aeval (R := E) y q = w * π ∧
      IsUnit (Polynomial.aeval (R := E) y q.derivative) := by
    intro y
    let ybar : IsLocalRing.ResidueField D.1 := IsLocalRing.residue D.1 y
    let q : Polynomial E := minpoly E ybar
    have hq_sep : q.Separable := Algebra.IsSeparable.isSeparable E ybar
    have hq_irred : Irreducible q := minpoly.irreducible (Algebra.IsIntegral.isIntegral ybar)
    have hq_ev_bar : IsLocalRing.residue D.1 (Polynomial.aeval (R := E) y q) = 0 := by
      have hcomm : IsLocalRing.residue D.1 (Polynomial.aeval (R := E) y q) =
          Polynomial.aeval (R := E) ybar q := by
        induction q using Polynomial.induction_on' with
        | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
        | monomial n a =>
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]; rfl
      rw [hcomm]; exact minpoly.aeval E ybar
    have hmem_m : Polynomial.aeval (R := E) y q ∈ Ideal.span ({π} : Set D.1) := by
      rw [← hmax_π]; exact Ideal.Quotient.eq_zero_iff_mem.mp hq_ev_bar
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem_m
    have hderiv_bar : IsLocalRing.residue D.1 (Polynomial.aeval (R := E) y q.derivative) ≠ 0 := by
      have hcomm : IsLocalRing.residue D.1 (Polynomial.aeval (R := E) y q.derivative) =
          Polynomial.aeval (R := E) ybar q.derivative := by
        induction q.derivative using Polynomial.induction_on' with
        | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
        | monomial n a =>
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]; rfl
      rw [hcomm]
      intro h0
      have hdvd : q ∣ q.derivative := minpoly.dvd E ybar h0
      obtain ⟨a, b, hab⟩ := hq_sep
      have hq1 : q ∣ 1 := by
        rw [← hab]; exact dvd_add (dvd_mul_left q a) (dvd_mul_of_dvd_right hdvd b)
      exact hq_irred.not_isUnit (isUnit_of_dvd_one hq1)
    have hderiv_unit : IsUnit (Polynomial.aeval (R := E) y q.derivative) := by
      by_contra hnu
      exact hderiv_bar (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    exact ⟨q, w, by rw [hw, mul_comm], hderiv_unit⟩
  have hadd_lt : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → S.k7P D a < S.k7P D b →
      a + b ≠ 0 ∧ S.k7P D (a + b) = S.k7P D a := by
    intro a b ha hb hlt
    have hab : a + b ≠ 0 := fun h0 => by
      have heq : a = -b := eq_neg_of_add_eq_zero_left h0
      rw [heq, lcp] at hlt; omega
    have hge : S.k7P D a ≤ S.k7P D (a + b) := by
      have := k6Y D.1 ha hb hab
      change min (S.k7P D a) (S.k7P D b) ≤ S.k7P D (a + b) at this
      rw [min_eq_left hlt.le] at this; exact this
    have hle : S.k7P D (a + b) ≤ S.k7P D a := by
      by_contra hgt; push Not at hgt
      have h1 := k6Y D.1 hab (neg_ne_zero.mpr hb) (by simp [ha])
      change min (S.k7P D (a + b)) (S.k7P D (-b)) ≤ S.k7P D (a + b + -b) at h1
      rw [lcp, add_neg_cancel_right] at h1
      have hmin : S.k7P D a < min (S.k7P D (a + b)) (S.k7P D b) := lt_min hgt hlt
      omega
    exact ⟨hab, le_antisymm hle hge⟩
  have hex_min : ∀ (D_op : Derivation C K K),
      (∃ M : ℤ, ∀ y : D.1, D_op y.1 ≠ 0 → M ≤ S.k7P D (D_op y.1)) →
      (∃ y : D.1, D_op y.1 ≠ 0) →
      ∃ y₀ : D.1, D_op y₀.1 ≠ 0 ∧ ∀ y : D.1, D_op y.1 ≠ 0 → S.k7P D (D_op y₀.1) ≤ S.k7P D (D_op y.1) := by
    intro D_op ⟨M, hM⟩ ⟨y₁, hy₁⟩
    let S_nat : Set ℕ := { n : ℕ | ∃ y : D.1, D_op y.1 ≠ 0 ∧ (S.k7P D (D_op y.1) - M).toNat = n }
    have hne : S_nat.Nonempty := ⟨(S.k7P D (D_op y₁.1) - M).toNat, y₁, hy₁, rfl⟩
    obtain ⟨y₀, hy₀, hmin_eq⟩ := Nat.sInf_mem hne
    refine ⟨y₀, hy₀, fun y hy => ?_⟩
    have hle_nat : sInf S_nat ≤ (S.k7P D (D_op y.1) - M).toNat :=
      Nat.sInf_le ⟨y, hy, rfl⟩
    have h1 := hM y₀ hy₀
    have h2 := hM y hy
    omega
  have hder_aeval_E : ∀ (D_op : Derivation C K K) (D_E : Derivation C E E),
      (∀ a : E, D_op a.1 = (D_E a).1) →
      ∀ (q : Polynomial E) (y : D.1),
        D_op (Polynomial.aeval (R := E) y q).1 =
          (Polynomial.aeval (R := E) y (lcw D_E q)).1 +
          (Polynomial.aeval (R := E) y q.derivative).1 * D_op y.1 := by
    intro D_op D_E hDE q y
    have h1 := lbH (C := C) (A := E) (B := K) D_E D_op hDE q y.1
    have hcomm : ∀ (f : Polynomial E), (Polynomial.aeval (R := E) y f).1 = Polynomial.aeval (R := E) y.1 f := fun f => by
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add, Subalgebra.coe_add, h₁, h₂]
      | monomial n a => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]; rfl
    rw [hcomm q, hcomm (lcw D_E q), hcomm q.derivative]
    exact h1
  obtain ⟨M₁, hM₁⟩ := liT S D D₁
  obtain ⟨M₂, hM₂⟩ := liT S D D₂
  obtain ⟨y₂, hy₂_ne0, hy₂_min⟩ := hex_min D₂ ⟨M₂, hM₂⟩ ⟨t₀, hD₂_t₀_ne0⟩
  set m : ℤ := S.k7P D (D₂ y₂.1)
  have hD₂_π : D₂ π.1 ≠ 0 ∧ S.k7P D (D₂ π.1) = m := by
    obtain ⟨q, w, hqw, hdu⟩ := hlift_minpoly y₂
    have hDE0 : ∀ a : E, D₂ a.1 = ((0 : Derivation C E E) a).1 := fun a => hD₂_E a.1 a.2
    have hrel := hder_aeval_E D₂ 0 hDE0 q y₂
    have hpc0 : lcw (0 : Derivation C E E) q = 0 := by ext i; rw [lbq]; rfl
    rw [hpc0, map_zero, Subalgebra.coe_zero, zero_add, hqw, Subalgebra.coe_mul,
      D₂.leibniz, smul_eq_mul, smul_eq_mul] at hrel
    set d_unit : D.1 := Polynomial.aeval (R := E) y₂ q.derivative
    have hd0 : d_unit.1 ≠ 0 := fun h0 => hdu.ne_zero (Subtype.ext h0)
    have hd_ord : S.k7P D d_unit.1 = 0 := (k61 D.1 hd0).mpr ⟨d_unit.2, hdu⟩
    have hRHS_ne0 : d_unit.1 * D₂ y₂.1 ≠ 0 := mul_ne_zero hd0 hy₂_ne0
    have hRHS_ord : S.k7P D (d_unit.1 * D₂ y₂.1) = m := by
      rw [lco S D hd0 hy₂_ne0, hd_ord, zero_add]
    have hterm2_big : D₂ w.1 = 0 ∨ m + 1 ≤ S.k7P D (π.1 * D₂ w.1) := by
      by_cases hw0 : D₂ w.1 = 0
      · exact Or.inl hw0
      · right; rw [lco S D hπK hw0, hπ_ord]; have := hy₂_min w hw0; omega
    have hwDπ_ne0 : w.1 * D₂ π.1 ≠ 0 := by
      intro h0
      rw [h0, zero_add] at hrel
      rcases hterm2_big with hw0 | hbig
      · rw [hw0, mul_zero] at hrel; exact hRHS_ne0 hrel.symm
      · rw [hrel, hRHS_ord] at hbig; omega
    have hDπ_ne0 : D₂ π.1 ≠ 0 := right_ne_zero_of_mul hwDπ_ne0
    have hw_ne0 : w.1 ≠ 0 := left_ne_zero_of_mul hwDπ_ne0
    have hwDπ_le : S.k7P D (w.1 * D₂ π.1) ≤ m := by
      by_contra hgt; push Not at hgt
      rcases hterm2_big with hw0 | hbig
      · rw [hw0, mul_zero, add_zero] at hrel; rw [hrel, hRHS_ord] at hgt; omega
      · have hπw0 : π.1 * D₂ w.1 ≠ 0 := mul_ne_zero hπK (fun h0 => by
          rw [h0, mul_zero, add_zero] at hrel; rw [hrel, hRHS_ord] at hgt; omega)
        have hge := k6Y D.1 hwDπ_ne0 hπw0 (hrel.symm ▸ hRHS_ne0)
        change min (S.k7P D (w.1 * D₂ π.1)) (S.k7P D (π.1 * D₂ w.1)) ≤
          S.k7P D (w.1 * D₂ π.1 + π.1 * D₂ w.1) at hge
        rw [hrel, hRHS_ord] at hge
        have hmin_gt : m < min (S.k7P D (w.1 * D₂ π.1)) (S.k7P D (π.1 * D₂ w.1)) :=
          lt_min hgt (by omega)
        omega
    have hw_nn : 0 ≤ S.k7P D w.1 := (k64 D.1 hw_ne0).mpr w.2
    rw [lco S D hw_ne0 hDπ_ne0] at hwDπ_le
    exact ⟨hDπ_ne0, le_antisymm (by omega) (hy₂_min π hDπ_ne0)⟩
  have hm_eq : m = k - ((e : ℤ) - 1) := by
    have hDt₀ : D₂ t₀.1 = (u : D.1).1 * ((e : K) * (π.1 ^ (e - 1) * D₂ π.1)) +
        π.1 ^ e * D₂ (u : D.1).1 := by
      have ht_val : t₀.1 = (u : D.1).1 * π.1 ^ e := by rw [ht₀_eq]; rfl
      rw [ht_val, D₂.leibniz, D₂.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    have huK : (u : D.1).1 ≠ 0 := fun h0 => u.isUnit.ne_zero (Subtype.ext h0)
    have hu_ord : S.k7P D (u : D.1).1 = 0 := (k61 D.1 huK).mpr ⟨(u : D.1).2, u.isUnit⟩
    have he_ord : S.k7P D ((e : ℕ) : K) = 0 := by
      have heC : ((e : ℕ) : C) ≠ 0 := fun h0 => he_tame (by
        have : algebraMap C K ((e : ℕ) : C) = ((e : ℕ) : K) := map_natCast _ _
        rw [← this, h0, map_zero])
      have h1 : ((e : ℕ) : K) = algebraMap C K ((e : ℕ) : C) := (map_natCast _ _).symm
      rw [h1]
      exact (k61 D.1 (h1 ▸ he_tame)).mpr ⟨D.1.algebraMap_mem _,
        isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K ((e : ℕ) : C)⁻¹, D.1.algebraMap_mem _⟩,
          Subtype.ext (by change algebraMap C K ((e : ℕ) : C) * algebraMap C K ((e : ℕ) : C)⁻¹ = 1
                          rw [← map_mul, mul_inv_cancel₀ heC, map_one])⟩⟩
    set T1 : K := (u : D.1).1 * ((e : K) * (π.1 ^ (e - 1) * D₂ π.1))
    have hT1_ne0 : T1 ≠ 0 := mul_ne_zero huK (mul_ne_zero he_tame (mul_ne_zero (pow_ne_zero _ hπK) hD₂_π.1))
    have hT1_ord : S.k7P D T1 = (e : ℤ) - 1 + m := by
      dsimp only [T1]
      rw [lco S D huK (mul_ne_zero he_tame (mul_ne_zero (pow_ne_zero _ hπK) hD₂_π.1)),
        lco S D he_tame (mul_ne_zero (pow_ne_zero _ hπK) hD₂_π.1),
        lco S D (pow_ne_zero _ hπK) hD₂_π.1, lcr S D hπK (e - 1),
        hu_ord, he_ord, hπ_ord, hD₂_π.2, mul_one, zero_add, zero_add]
      have : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := Nat.cast_sub he_pos
      omega
    have hord_eq : S.k7P D (D₂ t₀.1) = S.k7P D T1 := by
      rw [hDt₀]
      by_cases hDu : D₂ (u : D.1).1 = 0
      · rw [hDu, mul_zero, add_zero]
      · have hT2_ne0 : π.1 ^ e * D₂ (u : D.1).1 ≠ 0 := mul_ne_zero (pow_ne_zero e hπK) hDu
        have hT2_ord : (e : ℤ) + m ≤ S.k7P D (π.1 ^ e * D₂ (u : D.1).1) := by
          rw [lco S D (pow_ne_zero e hπK) hDu, lcr S D hπK e, hπ_ord, mul_one]
          have := hy₂_min (u : D.1) hDu; omega
        exact (hadd_lt hT1_ne0 hT2_ne0 (by omega)).2
    rw [hD₂_t₀_ord, hT1_ord] at hord_eq; omega
  let c₀ : K := D₁ π.1 / D₂ π.1
  let D₀ : Derivation C K K := D₁ - c₀ • D₂
  have hD₀_apply : ∀ z : K, D₀ z = D₁ z - c₀ * D₂ z := fun z => rfl
  have hD₀_π : D₀ π.1 = 0 := by
    rw [hD₀_apply]; dsimp only [c₀]; rw [div_mul_cancel₀ _ hD₂_π.1, sub_self]
  have hD₀_E : ∀ a ∈ E, D₀ a = D₁ a := fun a ha => by
    rw [hD₀_apply, hD₂_E a ha, mul_zero, sub_zero]
  let D₁_E : Derivation C E E :=
    { toFun := fun a => ⟨D₁ a.1, hD₁_E a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (D₁.map_add a.1 b.1)
      map_smul' := fun c a => Subtype.ext (by
        change D₁ (algebraMap C K c * a.1) = algebraMap C K c * D₁ a.1
        rw [← Algebra.smul_def, D₁.map_smul, Algebra.smul_def])
      map_one_eq_zero' := Subtype.ext D₁.map_one_eq_zero
      leibniz' := fun a b => Subtype.ext (by
        change D₁ (a.1 * b.1) = a.1 * D₁ b.1 + b.1 * D₁ a.1
        simp [D₁.leibniz a.1 b.1, smul_eq_mul]) }
  have hD₀_bdd : ∃ M₀ : ℤ, ∀ y : D.1, D₀ y.1 ≠ 0 → M₀ ≤ S.k7P D (D₀ y.1) := by
    refine ⟨min M₁ (S.k7P D c₀ + M₂), fun y hy0 => ?_⟩
    rw [hD₀_apply] at hy0 ⊢
    by_cases h1 : D₁ y.1 = 0
    · rw [h1, zero_sub] at hy0 ⊢
      have hc0 : c₀ ≠ 0 := left_ne_zero_of_mul (neg_ne_zero.mp hy0)
      have h2 : D₂ y.1 ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.mp hy0)
      rw [lcp, lco S D hc0 h2]
      have := hM₂ y h2; omega
    · by_cases h2 : c₀ * D₂ y.1 = 0
      · rw [h2, sub_zero]; exact le_trans (min_le_left _ _) (hM₁ y h1)
      · have hc0 : c₀ ≠ 0 := left_ne_zero_of_mul h2
        have h2' : D₂ y.1 ≠ 0 := right_ne_zero_of_mul h2
        have hge := k6Y D.1 h1 (neg_ne_zero.mpr h2) (by rwa [← sub_eq_add_neg])
        change min (S.k7P D (D₁ y.1)) (S.k7P D (-(c₀ * D₂ y.1))) ≤ S.k7P D (D₁ y.1 + -(c₀ * D₂ y.1)) at hge
        rw [← sub_eq_add_neg, lcp, lco S D hc0 h2'] at hge
        have hm1 := hM₁ y h1
        have hm2 := hM₂ y h2'
        omega
  have hD₀_mem : ∀ y : D.1, D₀ y.1 ∈ D.1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨y_bad, hy_bad⟩ := hnot
    have hy_bad_ne0 : D₀ y_bad.1 ≠ 0 := fun h0 => hy_bad (h0 ▸ D.1.zero_mem)
    obtain ⟨y₀, hy₀_ne0, hy₀_min⟩ := hex_min D₀ hD₀_bdd ⟨y_bad, hy_bad_ne0⟩
    have hm₀_neg : S.k7P D (D₀ y₀.1) < 0 := by
      have hbad_neg : S.k7P D (D₀ y_bad.1) < 0 := by
        by_contra hnn; push Not at hnn
        exact hy_bad ((k64 D.1 hy_bad_ne0).mp hnn)
      have := hy₀_min y_bad hy_bad_ne0; omega
    obtain ⟨q, w, hqw, hdu⟩ := hlift_minpoly y₀
    have hrel := hder_aeval_E D₀ D₁_E (fun a => hD₀_E a.1 a.2) q y₀
    rw [hqw, Subalgebra.coe_mul, D₀.leibniz, smul_eq_mul, smul_eq_mul, hD₀_π, mul_zero, zero_add] at hrel
    set d_unit : D.1 := Polynomial.aeval (R := E) y₀ q.derivative
    set coeff_term : D.1 := Polynomial.aeval (R := E) y₀ (lcw D₁_E q)
    have hd0 : d_unit.1 ≠ 0 := fun h0 => hdu.ne_zero (Subtype.ext h0)
    have hd_ord : S.k7P D d_unit.1 = 0 := (k61 D.1 hd0).mpr ⟨d_unit.2, hdu⟩
    have hT2_ne0 : d_unit.1 * D₀ y₀.1 ≠ 0 := mul_ne_zero hd0 hy₀_ne0
    have hT2_ord : S.k7P D (d_unit.1 * D₀ y₀.1) = S.k7P D (D₀ y₀.1) := by
      rw [lco S D hd0 hy₀_ne0, hd_ord, zero_add]
    have hLHS_ne0_ord : coeff_term.1 + d_unit.1 * D₀ y₀.1 ≠ 0 ∧
        S.k7P D (coeff_term.1 + d_unit.1 * D₀ y₀.1) = S.k7P D (D₀ y₀.1) := by
      by_cases hc0 : coeff_term.1 = 0
      · rw [hc0, zero_add]; exact ⟨hT2_ne0, hT2_ord⟩
      · have hc_nn : 0 ≤ S.k7P D coeff_term.1 := (k64 D.1 hc0).mpr coeff_term.2
        have := hadd_lt hT2_ne0 hc0 (by omega)
        rw [add_comm] at this; exact ⟨this.1, this.2.trans hT2_ord⟩
    by_cases hDw : D₀ w.1 = 0
    · rw [hDw, mul_zero] at hrel; exact hLHS_ne0_ord.1 hrel.symm
    · have hRHS_ord : S.k7P D (π.1 * D₀ w.1) = 1 + S.k7P D (D₀ w.1) := by
        rw [lco S D hπK hDw, hπ_ord]
      rw [hrel] at hRHS_ord
      have := hy₀_min w hDw
      omega
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ord : S.k7P D ε = 0 := by
    rcases hε with rfl | rfl
    · exact lcq S D
    · rw [lcp, lcq]
  have hjac_D₀ : ∀ a b : K, ε * jac (C := C) a b = D₀ a * D₂ b - D₂ a * D₀ b := fun a b => by
    rw [← hjac_eq a b, hD₀_apply a, hD₀_apply b]; ring
  have hjac_ne0 : jac (C := C) u₀.1 v₀.1 ≠ 0 := (lcd S P hmax).1
  have hπ_z : S.k7P D (π.1 ^ (-m)) = -m := by
    rw [ljh S D hπK (-m), hπ_ord, mul_one]
  have hlower : m ≤ S.k7P D (jac (C := C) u₀.1 v₀.1) := by
    have hu₀_D : u₀.1 ∈ D.1 := hPD u₀.2
    have hv₀_D : v₀.1 ∈ D.1 := hPD v₀.2
    have hscale : ∀ y : D.1, π.1 ^ (-m) * D₂ y.1 ∈ D.1 := fun y => by
      by_cases h0 : D₂ y.1 = 0
      · rw [h0, mul_zero]; exact D.1.zero_mem
      · refine (k64 D.1 (mul_ne_zero (zpow_ne_zero (-m) hπK) h0)).mp ?_
        change 0 ≤ S.k7P D (π.1 ^ (-m) * D₂ y.1)
        rw [lco S D (zpow_ne_zero (-m) hπK) h0, hπ_z]
        have := hy₂_min y h0; omega
    have hprod_in : π.1 ^ (-m) * (ε * jac (C := C) u₀.1 v₀.1) ∈ D.1 := by
      rw [hjac_D₀]
      have heq : π.1 ^ (-m) * (D₀ u₀.1 * D₂ v₀.1 - D₂ u₀.1 * D₀ v₀.1) =
          D₀ u₀.1 * (π.1 ^ (-m) * D₂ v₀.1) - (π.1 ^ (-m) * D₂ u₀.1) * D₀ v₀.1 := by ring
      rw [heq]
      exact D.1.sub_mem
        (D.1.mul_mem (hD₀_mem ⟨u₀.1, hu₀_D⟩) (hscale ⟨v₀.1, hv₀_D⟩))
        (D.1.mul_mem (hscale ⟨u₀.1, hu₀_D⟩) (hD₀_mem ⟨v₀.1, hv₀_D⟩))
    have hnn := (k64 D.1 (mul_ne_zero (zpow_ne_zero (-m) hπK) (mul_ne_zero hε0 hjac_ne0))).mpr hprod_in
    change 0 ≤ S.k7P D (π.1 ^ (-m) * (ε * jac (C := C) u₀.1 v₀.1)) at hnn
    rw [lco S D (zpow_ne_zero (-m) hπK) (mul_ne_zero hε0 hjac_ne0),
      lco S D hε0 hjac_ne0, hπ_z, hε_ord, zero_add] at hnn
    omega
  have hupper : S.k7P D (jac (C := C) u₀.1 v₀.1) ≤ m := by
    obtain ⟨x, hxE, hD₁x⟩ := hx_E
    have hD₂x : D₂ x = 0 := hD₂_E x hxE
    have hjac_xπ : ε * jac (C := C) x π.1 = D₂ π.1 := by
      rw [← hjac_eq x π.1, hD₁x, hD₂x, one_mul, zero_mul, sub_zero]
    have hne_xπ : jac (C := C) x π.1 ≠ 0 := fun h0 => hD₂_π.1 (by rw [← hjac_xπ, h0, mul_zero])
    have hle := lcl S hPD hmax (x := ⟨x, hE_D x hxE⟩) (y := π) hne_xπ
    dsimp only at hle
    have hord_xπ : S.k7P D (jac (C := C) x π.1) = m := by
      have h1 := congr_arg (S.k7P D) hjac_xπ
      rw [lco S D hε0 hne_xπ, hε_ord, zero_add, hD₂_π.2] at h1
      exact h1
    omega
  rw [le_antisymm hupper hlower, hm_eq]
omit [IsAlgClosed C] in
lemma liF(r:RatFunc C):
  lbv C K (liv C K r)=liv C K (lbt C r) ∧
  lbB C K (liv C K r)=0:=by
 have hpoly:∀p:C[X],
   lbv C K (liv C K (algebraMap C[X] (RatFunc C) p)) =
    liv C K (lbt C (algebraMap C[X] (RatFunc C) p)) ∧
   lbB C K (liv C K (algebraMap C[X] (RatFunc C) p))=0:=fun p=>by
  rw[liy p,lgq,liy]
  induction p using Polynomial.induction_on' with
  | add f g hf hg=>
   refine⟨?_, ?_⟩
   · rw[map_add,map_add,map_add,map_add,hf.1,hg.1]
   · rw[map_add,map_add,hf.2,hg.2,add_zero]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   refine⟨?_, ?_⟩
   · rw[Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
      Derivation.leibniz_pow,lbz]
     cases n with
     | zero=>simp
     | succ k=>
      rw[Nat.add_sub_cancel,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
       map_mul,map_natCast]
      simp only[nsmul_eq_mul,smul_eq_mul,mul_one];ring
   · rw[Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
      Derivation.leibniz_pow,lbF]
     simp
 obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 refine⟨?_, ?_⟩
 · rw[map_div₀,Derivation.leibniz_div,Derivation.leibniz_div,(hpoly a).1,(hpoly b).1]
   simp only[smul_eq_mul,map_mul,map_sub,map_pow,map_inv₀]
 · rw[map_div₀,Derivation.leibniz_div,(hpoly a).2,(hpoly b).2]
   simp
omit [IsAlgClosed C] in
lemma liI(q:Polynomial (RatFunc C)):
  lbB C K (ljj C K q)=ljj C K q.derivative:=by
 induction q using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,Polynomial.derivative_add,map_add,hf,hg]
 | monomial n r=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow,
   map_mul,map_pow,ljk,ljl,Derivation.leibniz,(liF r).2,
   smul_eq_mul,smul_eq_mul,mul_zero,add_zero,Derivation.leibniz_pow,lbG]
  cases n with
  | zero=>simp
  | succ k=>
   rw[Nat.add_sub_cancel,map_mul,map_pow,ljk,ljl,map_mul,map_natCast]
   simp only[nsmul_eq_mul,smul_eq_mul,mul_one];ring
omit [IsAlgClosed C] in
lemma liG(q:Polynomial (RatFunc C)):
  lbv C K (ljj C K q)=ljj C K (lcw (lbt C) q):=by
 induction q using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,map_add,hf,hg]
 | monomial n r=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial]
  have hpc:lcw (lbt C) (Polynomial.C r*Polynomial.X^n) =
    Polynomial.C (lbt C r)*Polynomial.X^n:=by
   rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_X_pow_eq_monomial]
   ext i;rw[lbq,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   by_cases h:n=i<;>simp[h]
  rw[hpc,map_mul (ljj C K),map_pow (ljj C K),map_mul (ljj C K),
   map_pow (ljj C K),ljk,ljk,ljl,
   Derivation.leibniz,Derivation.leibniz_pow,lbA,(liF r).1]
  simp[smul_eq_mul];ring
lemma liH(r:RatFunc C):
  lbB C K (lg4 (C:=C) (ljw (K:=K)) r) =
   lg4 (C:=C) (ljw (K:=K)) (lbt C r) ∧
  lbv C K (lg4 (C:=C) (ljw (K:=K)) r)=0:=by
 let φz:=lg4 (C:=C) (ljw (K:=K))
 have hpoly:∀p:C[X],
   lbB C K (φz (algebraMap C[X] (RatFunc C) p)) =
    φz (lbt C (algebraMap C[X] (RatFunc C) p)) ∧
   lbv C K (φz (algebraMap C[X] (RatFunc C) p))=0:=fun p=>by
  rw[lg6,lgq,lg6]
  induction p using Polynomial.induction_on' with
  | add f g hf hg=>
   refine⟨?_, ?_⟩
   · rw[map_add,map_add,map_add,map_add,hf.1,hg.1]
   · rw[map_add,map_add,hf.2,hg.2,add_zero]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   refine⟨?_, ?_⟩
   · rw[Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
      Derivation.leibniz_pow,lbG]
     cases n with
     | zero=>simp
     | succ k=>
      rw[Nat.add_sub_cancel,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
       map_mul,map_natCast]
      simp only[nsmul_eq_mul,smul_eq_mul,mul_one];ring
   · rw[Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
      Derivation.leibniz_pow,lbA]
     simp
 obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 refine⟨?_, ?_⟩
 · change lbB C K (φz (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b)) =
    φz (lbt C (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b))
   rw[map_div₀,Derivation.leibniz_div,Derivation.leibniz_div,(hpoly a).1,(hpoly b).1]
   simp only[smul_eq_mul,map_mul,map_sub,map_pow,map_inv₀]
 · change lbv C K (φz (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b))=0
   rw[map_div₀,Derivation.leibniz_div,(hpoly a).2,(hpoly b).2]
   simp
noncomputable def gfB(S:k6J C K):S.Div:=
 k1G S+(2:ℤ)•gf0 S+(2:ℤ)•gf1 S
lemma liJ(S:k6J C K)(D:S.toProjModel.gfg):
  gfB S D=k1G S D+2*gf0 S D+2*gf1 S D:=by
 simp[gfB,Finsupp.add_apply,Finsupp.smul_apply]
lemma liP(S:k6J C K):0≤gfB S:=
 lbM S
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (k74 C) K] in
private lemma ljn(v:ge2.Place (RatFunc C) (ge4 C K)):
  match v with
  | Sum.inl v₀=>
    v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C)) *
     v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))≤Module.finrank (k74 C) K
  | Sum.inr w₀=>
    w₀.asIdeal.ramificationIdx (ge2.k1y (RatFunc C)) *
     w₀.asIdeal.inertiaDeg (ge2.k1y (RatFunc C))≤Module.finrank (k74 C) K:=by
 classical
 cases v with
 | inl v₀=>
  have hunder_ne:v₀.asIdeal.under (Polynomial (RatFunc C))≠ ⊥ := by
   intro hbot
   have:Algebra.IsIntegral (Polynomial (RatFunc C)) (ge2.gfb (RatFunc C) (ge4 C K)):=
    IsIntegralClosure.isIntegral_algebra (Polynomial (RatFunc C)) (ge4 C K)
   exact v₀.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
  let p:IsDedekindDomain.HeightOneSpectrum (Polynomial (RatFunc C)):=
   ⟨v₀.asIdeal.under (Polynomial (RatFunc C)),inferInstance,hunder_ne⟩
  have:v₀.asIdeal.LiesOver p.asIdeal:=⟨rfl⟩
  let:Fintype (p.asIdeal.primesOver (ge2.gfb (RatFunc C) (ge4 C K))):=Fintype.ofFinite _
  rw[←ge4.finrank_eq C K, ←ge2.k2t (RatFunc C) (ge4 C K),
   ←Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (ge2.gfb (RatFunc C) (ge4 C K))]
  exact Finset.single_le_sum
   (f:=fun Q:p.asIdeal.primesOver (ge2.gfb (RatFunc C) (ge4 C K))=>
    Q.1.ramificationIdx (Polynomial (RatFunc C))*Q.1.inertiaDeg (Polynomial (RatFunc C)))
   (fun _ _=>Nat.zero_le _) (Finset.mem_univ ⟨v₀.asIdeal,v₀.isPrime,inferInstance⟩)
 | inr w₀=>
  have:=ge2.k2M (RatFunc C) (ge4 C K) w₀
  let:Fintype ((ge2.k2K (RatFunc C)).asIdeal.primesOver
   (ge2.k1A (RatFunc C) (ge4 C K))):=Fintype.ofFinite _
  rw[←ge4.finrank_eq C K, ←ge2.k2u (RatFunc C) (ge4 C K),
   ←Ideal.sum_ramification_inertia_eq_finrank (ge2.k2K (RatFunc C)).asIdeal
    (ge2.k1A (RatFunc C) (ge4 C K))]
  exact Finset.single_le_sum
   (f:=fun Q:(ge2.k2K (RatFunc C)).asIdeal.primesOver
     (ge2.k1A (RatFunc C) (ge4 C K))=>
    Q.1.ramificationIdx (ge2.k1y (RatFunc C)) *
     Q.1.inertiaDeg (ge2.k1y (RatFunc C)))
   (fun _ _=>Nat.zero_le _) (Finset.mem_univ ⟨w₀.asIdeal,w₀.isPrime,inferInstance⟩)
omit [IsAlgClosed C] [IsScalarTower C (k74 C) K] [FiniteDimensional (k74 C) K]
 [Algebra.IsSeparable (k74 C) K] in
private lemma liz
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  {e:ℕ}(he_pos:1≤e)(he_le:e≤Module.finrank (k74 C) K):
  ((e:ℕ):K)≠0:=by
 intro h0
 have hcharK:CharP K (ringChar C):=
  (RingHom.charP_iff_charP (algebraMap C K) (ringChar C)).mp (ringChar.charP C)
 rcases htame with hchar0 | hlt
 · have:CharP K 0:=hchar0 ▸ hcharK
   have:CharZero K:=CharP.charP_to_charZero K
   exact absurd (Nat.cast_eq_zero.mp h0) (by omega)
 · have hdvd:ringChar C∣e:=(CharP.cast_eq_zero_iff K (ringChar C) e).mp h0
   have hle_d:=Nat.le_of_dvd he_pos hdvd
   omega
omit [IsAlgClosed C] [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
private lemma liW(S:k6J C K)(D:S.toProjModel.gfg)
  {π:D.1}(hπ:Irreducible π){t₀:D.1}{e:ℕ}
  (ht₀0:t₀≠0)(hord:S.k7P D t₀.1=(e:ℤ)):
  ∃u:D.1ˣ,t₀=(u:D.1)*π^e:=by
 obtain⟨m,u,hu⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht₀0 hπ
 have hπ_ord:S.k7P D π.1=1:=ljg S D hπ
 have huK:(u:D.1).1≠0:=fun h0=>u.isUnit.ne_zero (Subtype.ext h0)
 have hπK:π.1≠0:=fun h0=>hπ.ne_zero (Subtype.ext h0)
 have hu_ord:S.k7P D (u:D.1).1=0:=(k61 D.1 huK).mpr ⟨(u:D.1).2,u.isUnit⟩
 have hm_eq:S.k7P D t₀.1=(m:ℤ):=by
  have ht_val:t₀.1=(u:D.1).1*π.1^m:=by rw[hu];rfl
  rw[ht_val,lco S D huK (pow_ne_zero m hπK),hu_ord,
   lcr S D hπK m,hπ_ord,mul_one,zero_add]
 have hme:m=e:=by omega
 subst hme
 exact⟨u,hu⟩
private lemma liO(S:k6J C K)
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D)
  (w₀:IsDedekindDomain.HeightOneSpectrum (ge2.k1A (RatFunc C) (ge4 C K)))
  (hv:gfJ S hnoX ⟨D,hD⟩=Sum.inr w₀):
  gfB S D=(ge2.Place.ramificationIdx (RatFunc C) (ge4 C K) (Sum.inr w₀):ℤ)-1:=by
 let E:Subfield K:=(liv C K).fieldRange
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>
  ⟨algebraMap C (RatFunc C) c,liw c⟩
 have hE_D:∀a∈E,a∈D.1:=by rintro _ ⟨r,rfl⟩;exact hD r
 have hD₂_E:∀a∈E,lbB C K a=0:=by rintro _ ⟨r,rfl⟩;exact(liF r).2
 have hD₁_E:∀a∈E,lbv C K a∈E:=by
  rintro _ ⟨r,rfl⟩;exact⟨lbt C r,(liF r).1.symm⟩
 have hx_E:∃x∈E,lbv C K x=1:=
  ⟨algebraMap (k74 C) K (k74.X0 C),⟨RatFunc.X,lix⟩,lbz⟩
 have hsub:=liY S hnoX ⟨D,hD⟩
 rw[hv] at hsub
 have hef_le:=ljn (C:=C) (K:=K) (Sum.inr w₀)
 dsimp only at hef_le
 set e:=w₀.asIdeal.ramificationIdx (ge2.k1y (RatFunc C))
 set f:=w₀.asIdeal.inertiaDeg (ge2.k1y (RatFunc C))
 have he_pos:1≤e:=ge2.Place.ramificationIdx_pos (RatFunc C) (ge4 C K) (Sum.inr w₀)
 have hf_pos:1≤f:=Ideal.inertiaDeg_pos w₀.asIdeal (ge2.k1y (RatFunc C))
 have he_le:e≤Module.finrank (k74 C) K:=le_trans (Nat.le_mul_of_pos_right e hf_pos) hef_le
 have hf_le:f≤Module.finrank (k74 C) K:=le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
 have hsep_res:
   let _:Algebra E (IsLocalRing.ResidueField D.1):=
    ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
   Algebra.IsSeparable E (IsLocalRing.ResidueField D.1):=by
  let:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  have hsub_iff:∀z:K,z∈D.1↔w₀.valuation (ge4 C K) (toFX C K z)≤1:=fun z=>by
   change z∈k69 D.1↔_;rw[hsub];rfl
  let eQ:=liB w₀ (toFX C K) D.1 hsub_iff
  let eRF:RatFunc C ≃+* E:=RingEquiv.ofBijective
   ((liv C K).codRestrict E.toSubring (fun r=>⟨r,rfl⟩))
   ⟨fun r₁ r₂ h=>(liv C K).injective (congr_arg Subtype.val h),
    fun ⟨_,⟨r,hr⟩⟩=>⟨r,Subtype.ext hr⟩⟩
  have:FiniteDimensional (RatFunc C) (ge2.k1A (RatFunc C) (ge4 C K) ⧸ w₀.asIdeal):=
   ge2.Place.k2n (RatFunc C) (ge4 C K) (Sum.inr w₀)
  have hdeg_f:Module.finrank (RatFunc C) (ge2.k1A (RatFunc C) (ge4 C K) ⧸ w₀.asIdeal)=f:=
   ge2.Place.k1U (RatFunc C) (ge4 C K) w₀
  have:w₀.asIdeal.IsMaximal:=w₀.isMaximal
  let:Field (ge2.k1A (RatFunc C) (ge4 C K) ⧸ w₀.asIdeal):=Ideal.Quotient.field w₀.asIdeal
  have heQ_smul:∀(r:RatFunc C) (q:ge2.k1A (RatFunc C) (ge4 C K) ⧸ w₀.asIdeal),
    eQ (r•q)=(eRF r)•(eQ q):=fun r q=>by
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
   rw[Algebra.smul_def,Algebra.smul_def]
   change eQ (Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) _ r)*Ideal.Quotient.mk w₀.asIdeal a) =
    IsLocalRing.residue D.1 ⟨liv C K r,hD r⟩*eQ (Ideal.Quotient.mk w₀.asIdeal a)
   rw[eQ.map_mul]
   exact congr_arg (· * eQ (Ideal.Quotient.mk w₀.asIdeal a))
    (liD w₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_inf_base r))
  obtain⟨hfinE,hfin_eq⟩:=liX eRF eQ heQ_smul
  rw[hdeg_f] at hfin_eq
  have hcharE:ringChar E=ringChar C:=by
   have:CharP E (ringChar C):=
    (RingHom.charP_iff_charP ((algebraMap C K).codRestrict E.toSubring hC_E) (ringChar C)).mp (ringChar.charP C)
   exact ringChar.eq E (ringChar C)
  exact k3o (by rw[hcharE,hfin_eq];rcases htame with h0 | hlt;exact Or.inl h0;exact Or.inr (lt_of_le_of_lt hf_le hlt))
 set zk:=algebraMap (k74 C) K (k74.z0 C)
 have hzk0:zk≠0:=fun h0=>ljw (C:=C) (K:=K) ⟨0,by rw[map_zero];exact h0.symm⟩
 have hord_zinv:S.k7P D zk⁻¹=(e:ℤ):=by
  rw[gfK S hnoX ⟨D,hD⟩ zk⁻¹,hv]
  have:=ge2.k2M (RatFunc C) (ge4 C K) w₀
  have hzk_eq:toFX C K zk=algebraMap (RatFunc (RatFunc C)) (ge4 C K) RatFunc.X:=
   (ge4.lgj C K).symm
  have hval_inv:w₀.valuation (ge4 C K) (toFX C K zk⁻¹)=WithZero.exp (-(e:ℤ)):=by
   have hxinv:toFX C K zk⁻¹ =
     algebraMap (ge2.k1y (RatFunc C)) (ge4 C K) (ge2.k39 (RatFunc C)):=by
    rw[map_inv₀,hzk_eq,IsScalarTower.algebraMap_apply (ge2.k1y (RatFunc C))
     (RatFunc (RatFunc C)) (ge4 C K)]
    change (algebraMap (RatFunc (RatFunc C)) (ge4 C K) RatFunc.X)⁻¹ =
     algebraMap (RatFunc (RatFunc C)) (ge4 C K) (RatFunc.X:RatFunc (RatFunc C))⁻¹
    rw[map_inv₀]
   rw[hxinv,IsScalarTower.algebraMap_apply (ge2.k1y (RatFunc C))
     (RatFunc (RatFunc C)) (ge4 C K),
    ←IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
     (A:=ge2.k1y (RatFunc C)) (K:=RatFunc (RatFunc C)) (L:=ge4 C K)
     (ge2.k2K (RatFunc C)) w₀,
    ge2.k2L]
   change ge2.k2S (RatFunc C) (RatFunc.X:RatFunc (RatFunc C))⁻¹^e=_
   rw[ge2.k2W, ←WithZero.exp_nsmul];simp
  have hzinvF:toFX C K zk⁻¹≠0:=
   (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr (inv_ne_zero hzk0)
  unfold ge2.Place.ord;rw[ite_eq_right hzinvF]
  change -WithZero.log (w₀.valuation (ge4 C K) (toFX C K zk⁻¹))=_
  rw[hval_inv,WithZero.log_exp,neg_neg]
 have hzinv_in:zk⁻¹∈D.1:=(k64 D.1 (inv_ne_zero hzk0)).mp (by
  change 0≤S.k7P D zk⁻¹;omega)
 let t₀:D.1:=⟨zk⁻¹,hzinv_in⟩
 have ht₀0:t₀≠0:=fun h0=>inv_ne_zero hzk0 (congr_arg Subtype.val h0)
 obtain⟨π,hπ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
 obtain⟨u,hu_eq⟩:=liW S D hπ ht₀0 hord_zinv
 have hD₂_t₀:lbB C K t₀.1= -(zk⁻¹^2):=by
  change lbB C K zk⁻¹=_
  rw[Derivation.leibniz_inv,lbG,smul_eq_mul,mul_one]
 have hD₂_t₀_ne0:lbB C K t₀.1≠0:=by rw[hD₂_t₀];exact neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hzk0))
 have hD₂_t₀_ord:S.k7P D (lbB C K t₀.1)=2*(e:ℤ):=by
  rw[hD₂_t₀,lcp,lcr S D (inv_ne_zero hzk0) 2,hord_zinv];ring
 obtain⟨P,hPD⟩:=D.k7e
 obtain⟨u₀,v₀,_,hmax,_,_⟩:=k4s.k4w (R:=P.1)
 have hjac:=ljf S hPD hmax (lbv C K) (lbB C K) 1 (Or.inl rfl)
  (fun a b=>by unfold jac;ring) E hC_E hE_D hD₂_E hD₁_E hx_E hsep_res hπ
  he_pos (liz htame he_pos he_le) hu_eq hD₂_t₀_ne0 hD₂_t₀_ord
 have hX0:=((ljb S D).mp hD).1
 rw[liJ,lbo S hPD hmax,hjac,
  lct,hX0,neg_zero,max_self,lcv]
 have hord_z:S.k7P D zk= -(e:ℤ):=by
  have:=lcj S D hzk0;omega
 rw[hord_z,neg_neg,max_eq_right (Nat.cast_nonneg e)]
 change -(2*(e:ℤ)-((e:ℤ)-1))+2*0+2*(e:ℤ)=(e:ℤ)-1
 ring
private lemma liN(S:k6J C K)
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (ge2.gfb (RatFunc C) (ge4 C K)))
  (hv:gfJ S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hp_deriv:p.derivative≠0):
  gfB S D=(ge2.Place.ramificationIdx (RatFunc C) (ge4 C K) (Sum.inl v₀):ℤ)-1:=by
 let E:Subfield K:=(liv C K).fieldRange
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>⟨algebraMap C (RatFunc C) c,liw c⟩
 have hE_D:∀a∈E,a∈D.1:=by rintro _ ⟨r,rfl⟩;exact hD r
 have hD₂_E:∀a∈E,lbB C K a=0:=by rintro _ ⟨r,rfl⟩;exact(liF r).2
 have hD₁_E:∀a∈E,lbv C K a∈E:=by
  rintro _ ⟨r,rfl⟩;exact⟨lbt C r,(liF r).1.symm⟩
 have hx_E:∃x∈E,lbv C K x=1:=
  ⟨algebraMap (k74 C) K (k74.X0 C),⟨RatFunc.X,lix⟩,lbz⟩
 have hsub:=liY S hnoX ⟨D,hD⟩
 rw[hv] at hsub
 have hef_le:=ljn (C:=C) (K:=K) (Sum.inl v₀)
 dsimp only at hef_le
 set e:=v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C))
 set f:=v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))
 have he_pos:1≤e:=ge2.Place.ramificationIdx_pos (RatFunc C) (ge4 C K) (Sum.inl v₀)
 have hf_pos:1≤f:=Ideal.inertiaDeg_pos v₀.asIdeal (Polynomial (RatFunc C))
 have he_le:e≤Module.finrank (k74 C) K:=le_trans (Nat.le_mul_of_pos_right e hf_pos) hef_le
 have hf_le:f≤Module.finrank (k74 C) K:=le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
 have hsep_res:
   let _:Algebra E (IsLocalRing.ResidueField D.1):=
    ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
   Algebra.IsSeparable E (IsLocalRing.ResidueField D.1):=by
  let:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (ge4 C K) (toFX C K z)≤1:=fun z=>by
   change z∈k69 D.1↔_;rw[hsub];rfl
  let eQ:=liB v₀ (toFX C K) D.1 hsub_iff
  let eRF:RatFunc C ≃+* E:=RingEquiv.ofBijective
   ((liv C K).codRestrict E.toSubring (fun r=>⟨r,rfl⟩))
   ⟨fun r₁ r₂ h=>(liv C K).injective (congr_arg Subtype.val h),
    fun ⟨_,⟨r,hr⟩⟩=>⟨r,Subtype.ext hr⟩⟩
  have hp_sep:p.Separable:=by
   refine hp_irred.coprime_iff_not_dvd.mpr fun hdvd=> ?_
   have hle:=Polynomial.natDegree_le_of_dvd hdvd hp_deriv
   have hpos:0<p.natDegree:=by
    by_contra h0;push Not at h0
    have hC:=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
    exact hp_deriv (by rw[hC,Polynomial.derivative_C])
   have hlt:=Polynomial.natDegree_derivative_lt (by omega:p.natDegree≠0)
   omega
  have hsep_RF:Algebra.IsSeparable (RatFunc C)
    (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal):=by
   let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
   have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
   have:v₀.asIdeal.IsMaximal:=v₀.isMaximal
   have:v₀.asIdeal.LiesOver pI:=⟨rfl⟩
   let:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
   let:Field (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal):=Ideal.Quotient.field v₀.asIdeal
   let:Algebra (Polynomial (RatFunc C) ⧸ pI)
     (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal):=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.LiesOver.over (p:=pI)).le
   have:IsScalarTower (RatFunc C) (Polynomial (RatFunc C) ⧸ pI)
     (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal):=
    IsScalarTower.of_algebraMap_eq fun _=>rfl
   have hsep_base:Algebra.IsSeparable (RatFunc C) (Polynomial (RatFunc C) ⧸ pI):=by
    let eAdj:AdjoinRoot p ≃ₐ[RatFunc C] (Polynomial (RatFunc C) ⧸ pI):=
     Ideal.quotientEquivAlgOfEq (RatFunc C) hp_gen.symm
    have:Fact (Irreducible p):=⟨hp_irred⟩
    have hroot_sep:IsSeparable (RatFunc C) (AdjoinRoot.root p):=
     hp_sep.of_dvd (minpoly.dvd (RatFunc C) (AdjoinRoot.root p) (by
      rw[AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]))
    have htop_eq:IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p))= ⊤ := by
     have hq_mem:∀q:Polynomial (RatFunc C),
       Polynomial.aeval (AdjoinRoot.root p) q ∈
        IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p)):=fun q=>by
      induction q using Polynomial.induction_on' with
      | add f g hf hg=>rw[map_add];exact IntermediateField.add_mem _ hf hg
      | monomial n r=>
       rw[Polynomial.aeval_monomial]
       exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ r)
        ((IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p))).toSubring.pow_mem
         (IntermediateField.subset_adjoin _ _ rfl) n)
     rw[eq_top_iff];intro y _
     obtain⟨q,rfl⟩:=AdjoinRoot.mk_surjective y
     rw[←AdjoinRoot.aeval_eq]
     exact hq_mem q
    have hsep_adj:Algebra.IsSeparable (RatFunc C) (AdjoinRoot p):=by
     have hsep_K:=(IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc C) (AdjoinRoot p)).mpr hroot_sep
     refine⟨fun y=> ?_⟩
     have hy:y∈IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p)):=
      htop_eq.symm ▸ trivial
     have h1:(minpoly (RatFunc C) (⟨y,hy⟩:IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p)))).Separable:=
      hsep_K.1 ⟨y,hy⟩
     have hev:Polynomial.aeval (R:=RatFunc C) y
       (minpoly (RatFunc C) (⟨y,hy⟩:IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p))))=0:=by
      have:=congr_arg (IntermediateField.val _) (minpoly.aeval (RatFunc C)
       (⟨y,hy⟩:IntermediateField.adjoin (RatFunc C) ({AdjoinRoot.root p}:Set (AdjoinRoot p))))
      rw[map_zero, ←Polynomial.aeval_algHom_apply] at this;exact this
     exact h1.of_dvd (minpoly.dvd (RatFunc C) y hev)
    refine⟨fun y=> ?_⟩
    have h1:(minpoly (RatFunc C) (eAdj.symm y)).Separable:=hsep_adj.1 (eAdj.symm y)
    have hev:Polynomial.aeval (R:=RatFunc C) y (minpoly (RatFunc C) (eAdj.symm y))=0:=by
     have:=congr_arg eAdj (minpoly.aeval (RatFunc C) (eAdj.symm y))
     rw[map_zero,Polynomial.aeval_algHom_apply,eAdj.apply_symm_apply] at this;exact this
    exact h1.of_dvd (minpoly.dvd (RatFunc C) y hev)
   have hfin_top:FiniteDimensional (Polynomial (RatFunc C) ⧸ pI)
     (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal):=
    Module.Finite.of_restrictScalars_finite (Polynomial (RatFunc C)) _ _
   have hrank_f:Module.finrank (Polynomial (RatFunc C) ⧸ pI)
     (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal)=f:=
    (Ideal.inertiaDeg_eq_of_isMaximal pI v₀.asIdeal).symm
   have hchar_pI:ringChar (Polynomial (RatFunc C) ⧸ pI)=ringChar C:=by
    have:CharP (RatFunc C) (ringChar C):=
     (RingHom.charP_iff_charP (algebraMap C (RatFunc C)) (ringChar C)).mp (ringChar.charP C)
    have:CharP (Polynomial (RatFunc C) ⧸ pI) (ringChar C):=
     (RingHom.charP_iff_charP (algebraMap (RatFunc C) (Polynomial (RatFunc C) ⧸ pI)) (ringChar C)).mp this
    exact ringChar.eq _ (ringChar C)
   have hsep_top:Algebra.IsSeparable (Polynomial (RatFunc C) ⧸ pI)
     (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal):=
    k3o (by
     rw[hchar_pI,hrank_f]
     rcases htame with h0 | hlt
     · exact Or.inl h0
     · exact Or.inr (lt_of_le_of_lt hf_le hlt))
   exact Algebra.IsSeparable.trans (RatFunc C) (Polynomial (RatFunc C) ⧸ pI) _
  refine⟨fun y=> ?_⟩
  have hsep_y:(minpoly (RatFunc C) (eQ.symm y)).Separable:=hsep_RF.1 (eQ.symm y)
  let Q_E:Polynomial E:=(minpoly (RatFunc C) (eQ.symm y)).map eRF.toRingHom
  have hQ_sep:Q_E.Separable:=Polynomial.Separable.map hsep_y
  have hQ_ev:Polynomial.aeval (R:=E) y Q_E=0:=by
   have h1:=congr_arg eQ (minpoly.aeval (RatFunc C) (eQ.symm y))
   rw[map_zero] at h1
   have hcomm:∀g:Polynomial (RatFunc C),
     eQ (Polynomial.aeval (R:=RatFunc C) (eQ.symm y) g) =
      Polynomial.aeval (R:=E) y (g.map eRF.toRingHom):=fun g=>by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂=>rw[Polynomial.map_add,map_add,eQ.map_add,map_add,h₁,h₂]
    | monomial n r=>
     rw[Polynomial.aeval_monomial,Polynomial.map_monomial,Polynomial.aeval_monomial,
      eQ.map_mul,eQ.map_pow,eQ.apply_symm_apply]
     exact congr_arg (· * y^n)
      (liD v₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_fin_base r))
   rw[←hcomm,h1]
  exact hQ_sep.of_dvd (minpoly.dvd E y hQ_ev)
 have hp_mem_D:ljj C K p∈D.1:=by
  change ljj C K p∈k69 D.1
  rw[hsub]
  change v₀.valuation (ge4 C K) (algebraMap (Polynomial (RatFunc C)) (ge4 C K) p)≤1
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
   (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)]
  exact v₀.valuation_le_one _
 let t₀:D.1:=⟨ljj C K p,hp_mem_D⟩
 have hord_t₀:S.k7P D t₀.1=(e:ℤ):=by
  rw[gfK S hnoX ⟨D,hD⟩ t₀.1,hv]
  let p_spec:IsDedekindDomain.HeightOneSpectrum (Polynomial (RatFunc C)):=
   ⟨v₀.asIdeal.under (Polynomial (RatFunc C)),inferInstance,by
    rw[hp_gen];intro h0;exact hp_irred.ne_zero (Ideal.span_singleton_eq_bot.mp h0)⟩
  have:v₀.asIdeal.LiesOver p_spec.asIdeal:=⟨rfl⟩
  have hval_p:p_spec.intValuation p=WithZero.exp (-1:ℤ):=
   li6 p_spec hp_irred.ne_zero hp_gen
  have hval_t₀:v₀.valuation (ge4 C K) (toFX C K t₀.1)=WithZero.exp (-(e:ℤ)):=by
   change v₀.valuation (ge4 C K) (algebraMap (Polynomial (RatFunc C)) (ge4 C K) p)=_
   rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) (ge4 C K),
    ←IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
     (A:=Polynomial (RatFunc C)) (K:=RatFunc (RatFunc C)) (L:=ge4 C K) p_spec v₀,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,hval_p, ←WithZero.exp_nsmul]
   simp[e]
  have ht₀F:toFX C K t₀.1≠0:=by
   intro h0
   rw[h0,map_zero] at hval_t₀
   exact WithZero.zero_ne_coe hval_t₀
  unfold ge2.Place.ord;rw[ite_eq_right ht₀F]
  change -WithZero.log (v₀.valuation (ge4 C K) (toFX C K t₀.1))=_
  rw[hval_t₀,WithZero.log_exp,neg_neg]
 have ht₀0:t₀≠0:=fun h0=>by
  have h1:S.k7P D t₀.1=0:=by
   rw[show t₀.1=0 from congr_arg Subtype.val h0];unfold k6J.k7P;exact k68 D.1
  omega
 obtain⟨π,hπ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
 obtain⟨u,hu_eq⟩:=liW S D hπ ht₀0 hord_t₀
 have hD₂_t₀:lbB C K t₀.1=ljj C K p.derivative:=liI p
 have hD₂_t₀_ne0:lbB C K t₀.1≠0:=by
  rw[hD₂_t₀]
  exact(map_ne_zero_iff (ljj C K) ljm).mpr hp_deriv
 have hD₂_t₀_ord:S.k7P D (lbB C K t₀.1)=0:=by
  rw[gfK S hnoX ⟨D,hD⟩ (lbB C K t₀.1),hv]
  have hnot_mem:p.derivative∉v₀.asIdeal.under (Polynomial (RatFunc C)):=by
   rw[hp_gen,Ideal.mem_span_singleton]
   intro hdvd
   have hle:=Polynomial.natDegree_le_of_dvd hdvd hp_deriv
   have hpos:0<p.natDegree:=by
    by_contra h0;push Not at h0
    exact hp_deriv (by rw[Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0),Polynomial.derivative_C])
   have hlt:=Polynomial.natDegree_derivative_lt (by omega:p.natDegree≠0)
   omega
  have hnot_Ofin:algebraMap (Polynomial (RatFunc C)) (ge2.gfb (RatFunc C) (ge4 C K)) p.derivative ∉
    v₀.asIdeal:=hnot_mem
  have hval1:v₀.valuation (ge4 C K) (toFX C K (lbB C K t₀.1))=1:=by
   rw[hD₂_t₀,toFX_polyHomX]
   rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
    (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
   exact v₀.intValuation_eq_one_iff.mpr hnot_Ofin
  have hDF:toFX C K (lbB C K t₀.1)≠0:=
   (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr hD₂_t₀_ne0
  unfold ge2.Place.ord;rw[ite_eq_right hDF]
  change -WithZero.log (v₀.valuation (ge4 C K) (toFX C K (lbB C K t₀.1)))=0
  rw[hval1, ←WithZero.exp_zero,WithZero.log_exp,neg_zero]
 obtain⟨P,hPD⟩:=D.k7e
 obtain⟨u₀,v₀_p,_,hmax,_,_⟩:=k4s.k4w (R:=P.1)
 have hjac:=ljf S hPD hmax (lbv C K) (lbB C K) 1 (Or.inl rfl)
  (fun a b=>by unfold jac;ring) E hC_E hE_D hD₂_E hD₁_E hx_E hsep_res hπ
  he_pos (liz htame he_pos he_le) hu_eq hD₂_t₀_ne0 hD₂_t₀_ord
 have hX0:=((ljb S D).mp hD).1
 have hz_nn:0≤S.k7P D (algebraMap (k74 C) K (k74.z0 C)):=by
  have hzk0:algebraMap (k74 C) K (k74.z0 C)≠0:=
   fun h0=>ljw (C:=C) (K:=K) ⟨0,by rw[map_zero,h0]⟩
  refine(k64 D.1 hzk0).mpr ?_
  change algebraMap (k74 C) K (k74.z0 C)∈k69 D.1
  rw[hsub]
  change v₀.valuation (ge4 C K) (toFX C K (algebraMap (k74 C) K (k74.z0 C)))≤1
  rw[show toFX C K (algebraMap (k74 C) K (k74.z0 C)) =
   algebraMap (Polynomial (RatFunc C)) (ge4 C K) Polynomial.X from (ge4.lgj C K).symm,
   IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)]
  exact v₀.valuation_le_one _
 rw[liJ,lbo S hPD hmax,hjac,
  lct,hX0,neg_zero,max_self,lcv,max_eq_left (by omega)]
 change -(0-((e:ℤ)-1))+2*0+2*0=(e:ℤ)-1
 ring
private lemma ljo{C:Type*} [Field C](F:Polynomial (Polynomial C)):
  (lhe C F).derivative=lhe C (lcw (lcA (C:=C)) F):=by
 induction F using Polynomial.induction_on' with
 | add f g hf hg=>simp only[map_add,hf,hg]
 | monomial n f=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial]
  have hpc:lcw (lcA (C:=C)) (Polynomial.C f*Polynomial.X^n) =
    Polynomial.C f.derivative*Polynomial.X^n:=by
   rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_X_pow_eq_monomial]
   ext k;rw[lbq,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   by_cases h:n=k<;>simp[h,lcA]
  rw[hpc,map_mul (lhe C),map_pow (lhe C),lhg,
   map_mul (lhe C),map_pow (lhe C),lhg,
   Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.derivative_C,
   mul_zero,mul_zero,add_zero]
  refine congr_arg (· * Polynomial.C Polynomial.X^n) ?_
  clear hpc
  induction f using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂=>simp only[map_add,h₁,h₂]
  | monomial m c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    Polynomial.derivative_pow,Polynomial.derivative_X,mul_one,
    Polynomial.C_mul,Polynomial.C_mul,Polynomial.C_pow,Polynomial.C_mul,Polynomial.C_pow,
    map_mul (lhe C),map_mul (lhe C),map_pow (lhe C),
    map_mul (lhe C),map_pow (lhe C),lhf]
   have hcc:lhe C (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=
    (lhe C).commutes c
   have hcm:lhe C (Polynomial.C (Polynomial.C (m:C)))=Polynomial.C (Polynomial.C (m:C)):=
    (lhe C).commutes (m:C)
   rw[hcc,hcm,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    Polynomial.derivative_pow,Polynomial.derivative_X,mul_one]
   have hcm_eq:(Polynomial.C (m:C[X]):Polynomial (Polynomial C))=Polynomial.C (Polynomial.C (m:C)):=by
    rw[←map_natCast Polynomial.C m]
   rw[hcm_eq]
private lemma liR{C L:Type*} [Field C][Field L][Algebra C L]
  (u v:L)(F:Polynomial (Polynomial C)):
  k8l v u (lhe C F)=k8l u v F:=by
 induction F using Polynomial.induction_on' with
 | add f₁ f₂ h₁ h₂=>simp only[map_add,h₁,h₂]
 | monomial i g=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul (lhe C),map_pow (lhe C),
   lhg,map_mul (k8l v u),map_pow (k8l v u),k8n,
   map_mul (k8l u v),map_pow (k8l u v),k8m,k8o]
  refine congr_arg (· * v^i) ?_
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂=>simp only[map_add,h₁,h₂]
  | monomial m c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul,Polynomial.C_pow,
    map_mul (lhe C),map_pow (lhe C),lhf,
    map_mul (k8l v u),map_pow (k8l v u),k8o,
    map_mul (Polynomial.aeval (R:=C) u),map_pow (Polynomial.aeval (R:=C) u),
    Polynomial.aeval_C,Polynomial.aeval_X]
   have hcc:lhe C (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=
    (lhe C).commutes c
   rw[hcc,k8m,Polynomial.aeval_C]
private noncomputable def liZ(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (ge2.gfb (RatFunc C) (ge4 C K)))
  (hv:gfJ S hnoX ⟨D,hD⟩=Sum.inl v₀):
  (Polynomial (RatFunc C) ⧸ v₀.asIdeal.under (Polynomial (RatFunc C))) →+*
   IsLocalRing.ResidueField D.1:=
 have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (ge4 C K) (toFX C K z)≤1:=fun z=>by
  have hsub:=liY S hnoX ⟨D,hD⟩
  rw[hv] at hsub;change z∈k69 D.1↔_;rw[hsub];rfl
 (liB v₀ (toFX C K) D.1 hsub_iff).toRingHom.comp
  (Ideal.Quotient.lift (v₀.asIdeal.under (Polynomial (RatFunc C)))
   ((Ideal.Quotient.mk v₀.asIdeal).comp
    (algebraMap (Polynomial (RatFunc C)) (ge2.gfb (RatFunc C) (ge4 C K))))
   (fun _ ha=>Ideal.Quotient.eq_zero_iff_mem.mpr ha))
private lemma li0(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (ge2.gfb (RatFunc C) (ge4 C K)))
  (hv:gfJ S hnoX ⟨D,hD⟩=Sum.inl v₀)
  (q:Polynomial (RatFunc C)){x:K}(hx:x∈D.1)(heq:ljj C K q=x):
  liZ S hnoX D hD v₀ hv (Ideal.Quotient.mk _ q)=IsLocalRing.residue D.1 ⟨x,hx⟩:=by
 have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (ge4 C K) (toFX C K z)≤1:=fun z=>by
  have hsub:=liY S hnoX ⟨D,hD⟩
  rw[hv] at hsub;change z∈k69 D.1↔_;rw[hsub];rfl
 unfold liZ
 exact liD v₀ (toFX C K) D.1 hsub_iff _ hx
  ((toFX_symm_O_fin_poly q).trans heq)
private lemma li1(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (ge2.gfb (RatFunc C) (ge4 C K)))
  (hv:gfJ S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hE_D:∀a∈(lg4 (C:=C) (ljw (K:=K))).toRingHom.fieldRange,a∈D.1):
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  ∀(a:(lg4 (C:=C) (ljw (K:=K))).toRingHom.fieldRange),
   IsLocalRing.residue D.1 ⟨a.1,hE_D a.1 a.2⟩∈(liZ S hnoX D hD v₀ hv).fieldRange:=by
 intro pI hpI_max _ a
 let φz:=lg4 (C:=C) (ljw (K:=K))
 set zk:=algebraMap (k74 C) K (k74.z0 C)
 have hzk_nc:zk∉Set.range (algebraMap C K):=ljw
 have hzk_in:zk∈D.1:=hE_D zk ⟨RatFunc.X,lg5 hzk_nc⟩
 let ι₀:=liZ S hnoX D hD v₀ hv
 obtain⟨r,hr⟩:=a.2
 obtain⟨u,w,hw,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 have hpoly_in:∀g:C[X],IsLocalRing.residue D.1
   ⟨Polynomial.aeval (R:=C) zk g,by
    rw[←lg6 hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩∈ι₀.fieldRange:=by
  intro g
  refine⟨Ideal.Quotient.mk pI (g.map (algebraMap C (RatFunc C))), ?_⟩
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂=>
   rw[Polynomial.map_add,map_add,map_add,h₁,h₂, ←map_add]
   congr 1;apply Subtype.ext;simp[map_add]
  | monomial n c=>
   rw[Polynomial.map_monomial, ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
    map_mul,map_pow]
   rw[li0 S hnoX D hD v₀ hv _ (D.1.algebraMap_mem c) (by rw[ljk,liw]),
    li0 S hnoX D hD v₀ hv _ hzk_in ljl, ←map_pow, ←map_mul]
   congr 1;apply Subtype.ext
   exact(Polynomial.aeval_monomial (R:=C) zk).symm
 have hmem:IsLocalRing.residue D.1 ⟨a.1,hE_D a.1 a.2⟩ =
   IsLocalRing.residue D.1 ⟨Polynomial.aeval (R:=C) zk u,by
    rw[←lg6 hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩ /
   IsLocalRing.residue D.1 ⟨Polynomial.aeval (R:=C) zk w,by
    rw[←lg6 hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩:=by
  have hw0:w≠0:=nonZeroDivisors.ne_zero hw
  have hwK:Polynomial.aeval (R:=C) zk w≠0:=fun h=>
   hw0 (lgg hzk_nc (h.trans (map_zero _).symm))
  have hw_ne0:IsLocalRing.residue D.1 ⟨Polynomial.aeval (R:=C) zk w,by
    rw[←lg6 hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩≠0:=by
   intro h0
   have hm:(⟨Polynomial.aeval (R:=C) zk w,by
     rw[←lg6 hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩:D.1) ∈
     maximalIdeal D.1:=Ideal.Quotient.eq_zero_iff_mem.mp h0
   have hinv:(Polynomial.aeval (R:=C) zk w)⁻¹∈D.1:=by
    have h1:(Polynomial.aeval (R:=C) zk w)⁻¹=φz ((algebraMap C[X] (RatFunc C) w)⁻¹):=by
     rw[map_inv₀,lg6]
    rw[h1];exact hE_D _ ⟨_,rfl⟩
   exact(IsLocalRing.mem_maximalIdeal _).mp hm
    (isUnit_iff_exists_inv.mpr ⟨⟨_,hinv⟩,Subtype.ext (mul_inv_cancel₀ hwK)⟩)
  rw[eq_div_iff hw_ne0, ←map_mul];congr 1;apply Subtype.ext
  change a.1*Polynomial.aeval (R:=C) zk w=Polynomial.aeval (R:=C) zk u
  rw[←hr,map_div₀]
  change φz (algebraMap C[X] (RatFunc C) u)/φz (algebraMap C[X] (RatFunc C) w) *
   Polynomial.aeval (R:=C) zk w=Polynomial.aeval (R:=C) zk u
  rw[lg6,lg6,div_mul_cancel₀ _ hwK]
 rw[hmem];exact ι₀.fieldRange.div_mem (hpoly_in u) (hpoly_in w)
private lemma li3(S:k6J C K)
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (ge2.gfb (RatFunc C) (ge4 C K)))
  (hv:gfJ S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hE_D:∀a∈(lg4 (C:=C) (ljw (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(lg4 (C:=C) (ljw (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
   { (liZ S hnoX D hD v₀ hv).fieldRange with
     algebraMap_mem':=li1 S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
  Algebra.IsSeparable L₀ (IsLocalRing.ResidueField D.1):=by
 intro E _ pI hpI_max _ L₀
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>
  ⟨algebraMap C (RatFunc C) c,(lg4 (C:=C) (ljw (K:=K))).commutes c⟩
 have hsub:=liY S hnoX ⟨D,hD⟩
 rw[hv] at hsub
 have hef_le:=ljn (C:=C) (K:=K) (Sum.inl v₀)
 dsimp only at hef_le
 set e:=v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C))
 set f:=v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))
 have he_pos:1≤e:=ge2.Place.ramificationIdx_pos (RatFunc C) (ge4 C K) (Sum.inl v₀)
 have hf_le:f≤Module.finrank (k74 C) K:=le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
 have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (ge4 C K) (toFX C K z)≤1:=fun z=>by
  change z∈k69 D.1↔_;rw[hsub];rfl
 let eQ:=liB v₀ (toFX C K) D.1 hsub_iff
 have:v₀.asIdeal.IsMaximal:=v₀.isMaximal
 have:v₀.asIdeal.LiesOver pI:=⟨rfl⟩
 let:Field (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal):=Ideal.Quotient.field v₀.asIdeal
 let:Algebra (Polynomial (RatFunc C) ⧸ pI)
   (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal):=
  Ideal.Quotient.algebraQuotientOfLEComap (Ideal.LiesOver.over (p:=pI)).le
 have:FiniteDimensional (Polynomial (RatFunc C) ⧸ pI)
   (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal):=
  Module.Finite.of_restrictScalars_finite (Polynomial (RatFunc C)) _ _
 have hrank_f:Module.finrank (Polynomial (RatFunc C) ⧸ pI)
   (ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal)=f:=
  (Ideal.inertiaDeg_eq_of_isMaximal pI v₀.asIdeal).symm
 let ι₀:=liZ S hnoX D hD v₀ hv
 let eL₀:(Polynomial (RatFunc C) ⧸ pI) ≃+* L₀:=RingEquiv.ofBijective
  (ι₀.codRestrict L₀.toSubring (fun q=>⟨q,rfl⟩))
  ⟨fun q₁ q₂ h=>ι₀.injective (congr_arg Subtype.val h),
   fun ⟨_,⟨q,hq⟩⟩=>⟨q,Subtype.ext hq⟩⟩
 have heQ_smul:∀(q:Polynomial (RatFunc C) ⧸ pI)
   (y:ge2.gfb (RatFunc C) (ge4 C K) ⧸ v₀.asIdeal),
   eQ (q•y)=(eL₀ q)•(eQ y):=fun q y=>by
  obtain⟨g,rfl⟩:=Ideal.Quotient.mk_surjective q
  rw[Algebra.smul_def,Algebra.smul_def,map_mul]
  rfl
 obtain⟨_,hfin_eq⟩:=liX eL₀ eQ heQ_smul
 rw[hrank_f] at hfin_eq
 have hcharL₀:ringChar L₀=ringChar C:=by
  have:CharP E (ringChar C):=
   (RingHom.charP_iff_charP ((algebraMap C K).codRestrict E.toSubring hC_E) (ringChar C)).mp (ringChar.charP C)
  have:CharP L₀ (ringChar C):=
   (RingHom.charP_iff_charP (algebraMap E L₀) (ringChar C)).mp this
  exact ringChar.eq L₀ (ringChar C)
 exact k3o (by
  rw[hcharL₀,hfin_eq]
  rcases htame with h0 | hlt
  · exact Or.inl h0
  · exact Or.inr (lt_of_le_of_lt hf_le hlt))
private lemma li2(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (ge2.gfb (RatFunc C) (ge4 C K)))
  (hv:gfJ S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hE_D:∀a∈(lg4 (C:=C) (ljw (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(lg4 (C:=C) (ljw (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
   { (liZ S hnoX D hD v₀ hv).fieldRange with
     algebraMap_mem':=li1 S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
  have hXk_in:algebraMap (k74 C) K (k74.X0 C)∈D.1:=by
   rw[←lix (C:=C) (K:=K)];exact hD RatFunc.X
  have hXbar_L₀:IsLocalRing.residue D.1 ⟨algebraMap (k74 C) K (k74.X0 C),hXk_in⟩∈L₀:=
   ⟨Ideal.Quotient.mk pI (Polynomial.C (RatFunc.X:RatFunc C)),
    li0 S hnoX D hD v₀ hv _ hXk_in (by rw[ljk,lix])⟩
  let Xbar:L₀:=⟨IsLocalRing.residue D.1 ⟨algebraMap (k74 C) K (k74.X0 C),hXk_in⟩,hXbar_L₀⟩
  IntermediateField.adjoin E ({Xbar}:Set L₀)= ⊤ := by
 intro E _ pI hpI_max _ L₀ hXk_in hXbar_L₀ Xbar
 let ι₀:=liZ S hnoX D hD v₀ hv
 set zk:=algebraMap (k74 C) K (k74.z0 C)
 have hzk_nc:zk∉Set.range (algebraMap C K):=ljw
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>
  ⟨algebraMap C (RatFunc C) c,(lg4 (C:=C) hzk_nc).commutes c⟩
 have hzk_in:zk∈D.1:=hE_D zk ⟨RatFunc.X,lg5 hzk_nc⟩
 let A_adj:=IntermediateField.adjoin E ({Xbar}:Set L₀)
 have hC_in_adj:∀c:C,(⟨IsLocalRing.residue D.1 ⟨algebraMap C K c,D.1.algebraMap_mem c⟩,
   L₀.algebraMap_mem ⟨algebraMap C K c,hC_E c⟩⟩:L₀)∈A_adj:=fun c=>
  A_adj.algebraMap_mem ⟨algebraMap C K c,hC_E c⟩
 have hpolyX_in_adj:∀f:C[X],
   (⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f))),
    ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f)),rfl⟩⟩:L₀)∈A_adj:=by
  intro f
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>
   have heq:(⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (f₁+f₂)))),
     ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (f₁+f₂))),rfl⟩⟩:L₀) =
     ⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₁))),
      ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₁)),rfl⟩⟩ +
     ⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₂))),
      ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₂)),rfl⟩⟩:=
    Subtype.ext (show ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (f₁+f₂)))) =
     ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₁))) +
     ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) f₂))) by
     rw[map_add,map_add,map_add,map_add])
   rw[heq];exact A_adj.add_mem h₁ h₂
  | monomial n c=>
   have heq:(⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C)
     (Polynomial.monomial n c)))),
     ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C)
      (Polynomial.monomial n c))),rfl⟩⟩:L₀) =
     (⟨IsLocalRing.residue D.1 ⟨algebraMap C K c,D.1.algebraMap_mem c⟩,
      L₀.algebraMap_mem ⟨algebraMap C K c,hC_E c⟩⟩:L₀)*Xbar^n:=by
    apply Subtype.ext
    change ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (Polynomial.monomial n c)))) =
     IsLocalRing.residue D.1 ⟨algebraMap C K c,D.1.algebraMap_mem c⟩ *
      IsLocalRing.residue D.1 ⟨algebraMap (k74 C) K (k74.X0 C),hXk_in⟩^n
    rw[←map_pow, ←map_mul]
    exact li0 S hnoX D hD v₀ hv _
     (D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hXk_in n))
     (by rw[ljk,liy,Polynomial.aeval_monomial])
   rw[heq]
   exact A_adj.mul_mem (hC_in_adj c)
    (A_adj.toSubring.pow_mem (IntermediateField.subset_adjoin E {Xbar} rfl) n)
 have hRF_in_adj:∀r:RatFunc C,
   (⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C r)),
    ⟨Ideal.Quotient.mk pI (Polynomial.C r),rfl⟩⟩:L₀)∈A_adj:=by
  intro r
  obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
  have heq:(⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a /
    algebraMap C[X] (RatFunc C) b))),
    ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a /
     algebraMap C[X] (RatFunc C) b)),rfl⟩⟩:L₀) =
    ⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a))),
     ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a)),rfl⟩⟩ /
    ⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) b))),
     ⟨Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) b)),rfl⟩⟩:=by
   apply Subtype.ext
   change ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a /
    algebraMap C[X] (RatFunc C) b))) =
    ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a))) /
    ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) b)))
   have h1:Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a /
     algebraMap C[X] (RatFunc C) b)) =
     Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) a)) /
     Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) b)):=
    map_div₀ ((Ideal.Quotient.mk pI).comp Polynomial.C) _ _
   rw[h1,map_div₀]
  rw[heq];exact A_adj.div_mem (hpolyX_in_adj a) (hpolyX_in_adj b)
 have hzbar_in_adj:(⟨ι₀ (Ideal.Quotient.mk pI Polynomial.X),
   ⟨Ideal.Quotient.mk pI Polynomial.X,rfl⟩⟩:L₀)∈A_adj:=by
  have heq:(⟨ι₀ (Ideal.Quotient.mk pI Polynomial.X),
    ⟨Ideal.Quotient.mk pI Polynomial.X,rfl⟩⟩:L₀) =
    algebraMap E L₀ ⟨zk,⟨RatFunc.X,lg5 hzk_nc⟩⟩:=by
   apply Subtype.ext
   exact li0 S hnoX D hD v₀ hv _ hzk_in ljl
  rw[heq];exact A_adj.algebraMap_mem _
 rw[eq_top_iff]
 rintro ⟨y,⟨q,rfl⟩⟩ -
 obtain⟨g,rfl⟩:=Ideal.Quotient.mk_surjective q
 induction g using Polynomial.induction_on' with
 | add g₁ g₂ h₁ h₂=>
  have heq:(⟨ι₀ (Ideal.Quotient.mk pI (g₁+g₂)),⟨Ideal.Quotient.mk pI (g₁+g₂),rfl⟩⟩:L₀) =
    ⟨ι₀ (Ideal.Quotient.mk pI g₁),⟨Ideal.Quotient.mk pI g₁,rfl⟩⟩ +
    ⟨ι₀ (Ideal.Quotient.mk pI g₂),⟨Ideal.Quotient.mk pI g₂,rfl⟩⟩:=
   Subtype.ext (show ι₀ (Ideal.Quotient.mk pI (g₁+g₂)) =
    ι₀ (Ideal.Quotient.mk pI g₁)+ι₀ (Ideal.Quotient.mk pI g₂) by rw[map_add,map_add])
  rw[heq];exact A_adj.add_mem h₁ h₂
 | monomial n r=>
  have heq:(⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.monomial n r)),
    ⟨Ideal.Quotient.mk pI (Polynomial.monomial n r),rfl⟩⟩:L₀) =
    ⟨ι₀ (Ideal.Quotient.mk pI (Polynomial.C r)),⟨Ideal.Quotient.mk pI (Polynomial.C r),rfl⟩⟩ *
     ⟨ι₀ (Ideal.Quotient.mk pI Polynomial.X),⟨Ideal.Quotient.mk pI Polynomial.X,rfl⟩⟩^n:=by
   apply Subtype.ext
   change ι₀ (Ideal.Quotient.mk pI (Polynomial.monomial n r)) =
    ι₀ (Ideal.Quotient.mk pI (Polynomial.C r))*ι₀ (Ideal.Quotient.mk pI Polynomial.X)^n
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul (Ideal.Quotient.mk pI),
    map_pow (Ideal.Quotient.mk pI),map_mul ι₀,map_pow ι₀]
  rw[heq]
  exact A_adj.mul_mem (hRF_in_adj r) (A_adj.toSubring.pow_mem hzbar_in_adj n)
private lemma li4(S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (ge2.gfb (RatFunc C) (ge4 C K)))
  (hv:gfJ S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hpc_not_mem:lcw (lbt C) p∉v₀.asIdeal.under (Polynomial (RatFunc C)))
  (hE_D:∀a∈(lg4 (C:=C) (ljw (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(lg4 (C:=C) (ljw (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
   { (liZ S hnoX D hD v₀ hv).fieldRange with
     algebraMap_mem':=li1 S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
  have hXk_in:algebraMap (k74 C) K (k74.X0 C)∈D.1:=by
   rw[←lix (C:=C) (K:=K)];exact hD RatFunc.X
  have hXbar_L₀:IsLocalRing.residue D.1 ⟨algebraMap (k74 C) K (k74.X0 C),hXk_in⟩∈L₀:=
   ⟨Ideal.Quotient.mk pI (Polynomial.C (RatFunc.X:RatFunc C)),
    li0 S hnoX D hD v₀ hv _ hXk_in (by rw[ljk,lix])⟩
  let Xbar:L₀:=⟨IsLocalRing.residue D.1 ⟨algebraMap (k74 C) K (k74.X0 C),hXk_in⟩,hXbar_L₀⟩
  IsSeparable E Xbar:=by
 intro E _ pI hpI_max _ L₀ hXk_in hXbar_L₀ Xbar
 let φz:=lg4 (C:=C) (ljw (K:=K))
 let ι₀:=liZ S hnoX D hD v₀ hv
 set zk:=algebraMap (k74 C) K (k74.z0 C)
 have hzk_nc:zk∉Set.range (algebraMap C K):=ljw
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>⟨algebraMap C (RatFunc C) c,φz.commutes c⟩
 have hzk_in:zk∈D.1:=hE_D zk ⟨RatFunc.X,lg5 hzk_nc⟩
 have hclear:∀i:ℕ, ∃a b:C[X],b≠0 ∧
   p.coeff i=algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b:=fun i=>by
  obtain⟨a,b,hb,h⟩:=IsFractionRing.div_surjective (A:=C[X]) (p.coeff i)
  exact⟨a,b,nonZeroDivisors.ne_zero hb,h.symm⟩
 choose ca cb hcb hcab using hclear
 let B_den:C[X]:= ∏i∈Finset.range (p.natDegree+1),cb i
 have hB0:B_den≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hcb i
 have ad4:∀i∈Finset.range (p.natDegree+1), ∃q:C[X],
   algebraMap C[X] (RatFunc C) B_den*p.coeff i=algebraMap C[X] (RatFunc C) q:=fun i hi=>by
  obtain⟨rem,hrem⟩:=Finset.dvd_prod_of_mem cb hi
  refine⟨ca i*rem, ?_⟩
  dsimp only[B_den];rw[hcab i,hrem,map_mul,map_mul]
  have hcbK:algebraMap C[X] (RatFunc C) (cb i)≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcb i)
  field_simp [hcbK]
 let cq:ℕ→ C[X]:=fun i=>
  if hi:i∈Finset.range (p.natDegree+1) then (ad4 i hi).choose else 0
 have hcq:∀i:ℕ,
   algebraMap C[X] (RatFunc C) B_den*p.coeff i=algebraMap C[X] (RatFunc C) (cq i):=fun i=>by
  dsimp only[cq]
  by_cases hi:i∈Finset.range (p.natDegree+1)
  · rw[dite_eq_left hi];exact(ad4 i hi).choose_spec
  · rw[dite_eq_right hi,Polynomial.coeff_eq_zero_of_natDegree_lt (by
     simp only[Finset.mem_range] at hi;omega),mul_zero,map_zero]
 let Q:Polynomial (Polynomial C):=
  ∑i∈Finset.range (p.natDegree+1),Polynomial.monomial i (cq i)
 have hQ_map:Q.map (algebraMap C[X] (RatFunc C)) =
   Polynomial.C (algebraMap C[X] (RatFunc C) B_den)*p:=by
  ext i
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul,
   show Q.coeff i= ∑j∈Finset.range (p.natDegree+1),(Polynomial.monomial j (cq j)).coeff i from
    map_sum (Polynomial.lcoeff C[X] i) _ _]
  by_cases hi:i<p.natDegree+1
  · rw[Finset.sum_eq_single i (fun j _ hj=>by simp[Polynomial.coeff_monomial,hj])
     (fun h=>absurd (Finset.mem_range.mpr hi) h),Polynomial.coeff_monomial_same,hcq i]
  · rw[Finset.sum_eq_zero (fun j hj=>by
      have:=Finset.mem_range.mp hj;simp[Polynomial.coeff_monomial,show j≠i by omega]),
     map_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
 let Qs:Polynomial (Polynomial C):=lhe C Q
 let φz_poly:C[X] →+* E:=
  (φz.toRingHom.comp (algebraMap C[X] (RatFunc C))).codRestrict E.toSubring (fun f=>⟨_,rfl⟩)
 let P_X:Polynomial E:=Qs.map φz_poly
 let:Algebra C L₀:=((algebraMap E L₀).comp ((algebraMap C K).codRestrict E.toSubring hC_E)).toAlgebra
 let zbar:L₀:=algebraMap E L₀ ⟨zk,⟨RatFunc.X,lg5 hzk_nc⟩⟩
 have hzbar_val:(zbar:IsLocalRing.ResidueField D.1)=ι₀ (Ideal.Quotient.mk pI Polynomial.X):=
  (li0 S hnoX D hD v₀ hv _ hzk_in ljl).symm
 have hφz_L₀:∀f:C[X],algebraMap E L₀ (φz_poly f)=Polynomial.aeval (R:=C) zbar f:=fun f=>by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>simp only[map_add,h₁,h₂]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   refine congr_arg₂ (· * ·) ?_ (congr_arg (· ^ n) ?_)
   · apply Subtype.ext
     change IsLocalRing.residue D.1 ⟨φz (algebraMap C[X] (RatFunc C) (Polynomial.C c)),_⟩ =
      IsLocalRing.residue D.1 ⟨algebraMap C K c,D.1.algebraMap_mem c⟩
     refine congr_arg (IsLocalRing.residue D.1) (Subtype.ext ?_)
     change φz (algebraMap C[X] (RatFunc C) (Polynomial.C c))=algebraMap C K c
     rw[lg6,Polynomial.aeval_C]
   · apply Subtype.ext
     change IsLocalRing.residue D.1 ⟨φz (algebraMap C[X] (RatFunc C) Polynomial.X),_⟩ =
      IsLocalRing.residue D.1 ⟨zk,hzk_in⟩
     refine congr_arg (IsLocalRing.residue D.1) (Subtype.ext ?_)
     change φz (algebraMap C[X] (RatFunc C) Polynomial.X)=zk
     rw[lg6,Polynomial.aeval_X]
 have hEval_Qs:∀F:Polynomial (Polynomial C),
   Polynomial.aeval (R:=E) Xbar ((lhe C F).map φz_poly)=k8l Xbar zbar F:=fun F=>by
  have h1:∀G:Polynomial (Polynomial C),
    Polynomial.aeval (R:=E) Xbar (G.map φz_poly)=k8l zbar Xbar G:=fun G=>by
   induction G using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>simp only[Polynomial.map_add,map_add,h₁,h₂]
   | monomial n f=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
     Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,Polynomial.aeval_C,
     Polynomial.aeval_X,hφz_L₀ f,map_mul,map_pow,k8m,k8o]
  rw[h1 (lhe C F),liR Xbar zbar F]
 have hEval_ι₀:∀F:Polynomial (Polynomial C),
   (k8l Xbar zbar F:IsLocalRing.ResidueField D.1) =
    ι₀ (Ideal.Quotient.mk pI (F.map (algebraMap C[X] (RatFunc C)))):=fun F=>by
  induction F using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>
   rw[map_add,Polynomial.map_add,map_add,map_add]
   exact congr_arg₂ (· + ·) h₁ h₂
  | monomial n g=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,k8m,k8o,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    map_mul,map_pow,map_mul,map_pow]
   change (Polynomial.aeval (R:=C) Xbar g:IsLocalRing.ResidueField D.1) *
     (zbar:IsLocalRing.ResidueField D.1)^n=_
   rw[hzbar_val]
   refine congr_arg (· * ι₀ (Ideal.Quotient.mk pI Polynomial.X)^n) ?_
   induction g using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>
    rw[map_add,map_add,Polynomial.C_add,map_add,map_add]
    exact congr_arg₂ (· + ·) h₁ h₂
   | monomial m c=>
    rw[Polynomial.aeval_monomial]
    change IsLocalRing.residue D.1 ⟨algebraMap C K c,D.1.algebraMap_mem c⟩ *
      IsLocalRing.residue D.1 ⟨algebraMap (k74 C) K (k74.X0 C),hXk_in⟩^m =
     ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (Polynomial.monomial m c))))
    rw[←map_pow, ←map_mul]
    exact(li0 S hnoX D hD v₀ hv _
     (D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hXk_in m))
     (by rw[ljk,liy,Polynomial.aeval_monomial])).symm
 have hPX_ev0:Polynomial.aeval (R:=E) Xbar P_X=0:=by
  apply Subtype.ext
  change (Polynomial.aeval (R:=E) Xbar ((lhe C Q).map φz_poly):IsLocalRing.ResidueField D.1)=0
  rw[hEval_Qs Q,hEval_ι₀ Q,hQ_map,map_mul,map_mul]
  have hp0:Ideal.Quotient.mk pI p=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr (by
    change p∈v₀.asIdeal.under (Polynomial (RatFunc C));rw[hp_gen];exact Ideal.subset_span rfl)
  rw[hp0,map_zero,mul_zero]
 have hPX_deriv_ne0:Polynomial.aeval (R:=E) Xbar P_X.derivative≠0:=by
  intro h0
  have hval0:(Polynomial.aeval (R:=E) Xbar P_X.derivative:IsLocalRing.ResidueField D.1)=0:=
   congr_arg Subtype.val h0
  have hd_map:P_X.derivative=(lhe C (lcw (lcA (C:=C)) Q)).map φz_poly:=by
   dsimp only[P_X,Qs];rw[Polynomial.derivative_map,ljo Q]
  rw[hd_map,hEval_Qs,hEval_ι₀] at hval0
  have hQ_der_map:(lcw (lcA (C:=C)) Q).map (algebraMap C[X] (RatFunc C)) =
    lcw (lbt C) (Q.map (algebraMap C[X] (RatFunc C))):=by
   ext k
   rw[Polynomial.coeff_map,lbq,lbq,Polynomial.coeff_map]
   exact(lgq C (Q.coeff k)).symm
  rw[hQ_der_map,hQ_map] at hval0
  have hprod_der:lcw (lbt C) (Polynomial.C (algebraMap C[X] (RatFunc C) B_den)*p) =
    Polynomial.C (lbt C (algebraMap C[X] (RatFunc C) B_den))*p +
    Polynomial.C (algebraMap C[X] (RatFunc C) B_den)*lcw (lbt C) p:=by
   ext k
   rw[lbq,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,lbq,Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring
  rw[hprod_der,map_add,map_add,map_mul,map_mul,map_mul,map_mul] at hval0
  have hp0:Ideal.Quotient.mk pI p=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr (by
    change p∈v₀.asIdeal.under (Polynomial (RatFunc C));rw[hp_gen];exact Ideal.subset_span rfl)
  rw[hp0,map_zero,mul_zero,zero_add] at hval0
  have hB_ne0:ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) B_den)))≠0:=by
   intro hb0
   have h1:Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) B_den))=0:=
    ι₀.injective (hb0.trans ι₀.map_zero.symm)
   have h2:algebraMap C[X] (RatFunc C) B_den=0:=
    ((Ideal.Quotient.mk pI).comp Polynomial.C).injective (h1.trans (map_zero _).symm)
   exact hB0 (IsFractionRing.injective C[X] (RatFunc C) (h2.trans (map_zero _).symm))
  have hpc_q0:ι₀ (Ideal.Quotient.mk pI (lcw (lbt C) p))=0:=
   (mul_eq_zero.mp hval0).resolve_left hB_ne0
  have hpc_mk0:Ideal.Quotient.mk pI (lcw (lbt C) p)=0:=
   ι₀.injective (hpc_q0.trans ι₀.map_zero.symm)
  exact hpc_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp hpc_mk0)
 have hPX_ne0:P_X≠0:=fun h0=>hPX_deriv_ne0 (by rw[h0,Polynomial.derivative_zero,map_zero])
 have hXbar_int:IsIntegral E Xbar:=IsAlgebraic.isIntegral ⟨P_X,hPX_ne0,hPX_ev0⟩
 let M:=minpoly E Xbar
 have hM_irred:Irreducible M:=minpoly.irreducible hXbar_int
 obtain⟨R,hR⟩:=minpoly.dvd E Xbar hPX_ev0
 have hM_deriv_ne0:M.derivative≠0:=by
  intro hd0
  have hder:=congr_arg Polynomial.derivative hR
  rw[Polynomial.derivative_mul,hd0,zero_mul,zero_add] at hder
  have hev:=congr_arg (Polynomial.aeval (R:=E) Xbar) hder
  rw[map_mul,minpoly.aeval E Xbar,zero_mul] at hev
  exact hPX_deriv_ne0 hev
 exact(Polynomial.separable_iff_derivative_ne_zero hM_irred).mpr hM_deriv_ne0
private lemma li5(S:k6J C K)
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (ge2.gfb (RatFunc C) (ge4 C K)))
  (hv:gfJ S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hpc_not_mem:lcw (lbt C) p∉v₀.asIdeal.under (Polynomial (RatFunc C)))
  (hE_D:∀a∈(lg4 (C:=C) (ljw (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(lg4 (C:=C) (ljw (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  Algebra.IsSeparable E (IsLocalRing.ResidueField D.1):=by
 intro E _
 let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
 have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
 let:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
 let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
  { (liZ S hnoX D hD v₀ hv).fieldRange with
    algebraMap_mem':=li1 S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
 have hsep_top:Algebra.IsSeparable L₀ (IsLocalRing.ResidueField D.1):=
  li3 S htame hnoX D hD v₀ hv hp_irred hp_gen hE_D
 have hXk_in:algebraMap (k74 C) K (k74.X0 C)∈D.1:=by
  rw[←lix (C:=C) (K:=K)];exact hD RatFunc.X
 have hXbar_L₀:IsLocalRing.residue D.1 ⟨algebraMap (k74 C) K (k74.X0 C),hXk_in⟩∈L₀:=
  ⟨Ideal.Quotient.mk pI (Polynomial.C (RatFunc.X:RatFunc C)),
   li0 S hnoX D hD v₀ hv _ hXk_in (by rw[ljk,lix])⟩
 let Xbar:L₀:=⟨IsLocalRing.residue D.1 ⟨algebraMap (k74 C) K (k74.X0 C),hXk_in⟩,hXbar_L₀⟩
 have hL₀_eq_adj:IntermediateField.adjoin E ({Xbar}:Set L₀)= ⊤ :=
  li2 S hnoX D hD v₀ hv hp_irred hp_gen hE_D
 have hsep_Xbar:IsSeparable E Xbar:=
  li4 S hnoX D hD v₀ hv hp_irred hp_gen hpc_not_mem hE_D
 have hsep_base:Algebra.IsSeparable E L₀:=by
  have hsep_adj:=(IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E L₀).mpr hsep_Xbar
  refine⟨fun y=> ?_⟩
  have hy:y∈IntermediateField.adjoin E ({Xbar}:Set L₀):=hL₀_eq_adj.symm ▸ trivial
  exact IntermediateField.isSeparable_of_mem_isSeparable E L₀ hy
 exact Algebra.IsSeparable.trans E L₀ (IsLocalRing.ResidueField D.1)
private lemma liL (S : k6J C K)
    (htame : ringChar C = 0 ∨ Module.finrank (k74 C) K < ringChar C)
    (hnoX : lgd S (algebraMap (k74 C) K (k74.X0 C)))
    (D : S.toProjModel.gfg) (hD : ge6 S D)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (ge2.gfb (RatFunc C) (ge4 C K)))
    (hv : gfJ S hnoX ⟨D, hD⟩ = Sum.inl v₀)
    {p : Polynomial (RatFunc C)} (hp_mon : p.Monic) (hp_irred : Irreducible p)
    (hp_gen : v₀.asIdeal.under (Polynomial (RatFunc C)) = Ideal.span ({p} : Set (Polynomial (RatFunc C))))
    (hp_deriv0 : p.derivative = 0) :
    gfB S D = (ge2.Place.ramificationIdx (RatFunc C) (ge4 C K) (Sum.inl v₀) : ℤ) - 1 := by
  have hsub := liY S hnoX ⟨D, hD⟩
  rw [hv] at hsub
  have hef_le := ljn (C := C) (K := K) (Sum.inl v₀)
  dsimp only at hef_le
  set e := v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C))
  set f := v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))
  have he_pos : 1 ≤ e := ge2.Place.ramificationIdx_pos (RatFunc C) (ge4 C K) (Sum.inl v₀)
  have hf_pos : 1 ≤ f := Ideal.inertiaDeg_pos v₀.asIdeal (Polynomial (RatFunc C))
  have he_le : e ≤ Module.finrank (k74 C) K := le_trans (Nat.le_mul_of_pos_right e hf_pos) hef_le
  have hf_le : f ≤ Module.finrank (k74 C) K := le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
  have hpc_ne0 : lcw (lbt C) p ≠ 0 :=
    lji hp_irred hp_deriv0
  have hpc_lt : (lcw (lbt C) p).natDegree < p.natDegree := by
    apply lt_of_le_of_ne
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [lbq, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
    · intro heq
      have hlead := Polynomial.leadingCoeff_ne_zero.mpr hpc_ne0
      rw [Polynomial.leadingCoeff, heq, lbq] at hlead
      have h1 : p.coeff p.natDegree = 1 := hp_mon.leadingCoeff
      rw [h1, Derivation.map_one_eq_zero] at hlead
      exact hlead rfl
  have hpc_not_mem : lcw (lbt C) p ∉ v₀.asIdeal.under (Polynomial (RatFunc C)) := by
    rw [hp_gen, Ideal.mem_span_singleton]
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hpc_ne0
    omega
  let φz := lg4 (C := C) (ljw (K := K))
  let E : Subfield K := φz.toRingHom.fieldRange
  set zk := algebraMap (k74 C) K (k74.z0 C)
  have hzk_nc : zk ∉ Set.range (algebraMap C K) := ljw
  have hzk_in : zk ∈ D.1 := by
    change zk ∈ k69 D.1
    rw [hsub]
    change v₀.valuation (ge4 C K) (toFX C K zk) ≤ 1
    rw [show toFX C K zk = algebraMap (Polynomial (RatFunc C)) (ge4 C K) Polynomial.X from
      (ge4.lgj C K).symm,
      IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)]
    exact v₀.valuation_le_one _
  have hzk_sub_ord0 : ∀ c : C, S.k7P D (zk - algebraMap C K c) = 0 := by
    intro c
    have hne0 : zk - algebraMap C K c ≠ 0 := fun h0 => hzk_nc ⟨c, (sub_eq_zero.mp h0).symm⟩
    have hnn : 0 ≤ S.k7P D (zk - algebraMap C K c) :=
      (k64 D.1 hne0).mpr (D.1.sub_mem hzk_in (D.1.algebraMap_mem c))
    by_contra hne_ord
    have hpos : 0 < S.k7P D (zk - algebraMap C K c) := by omega
    rw [gfK S hnoX ⟨D, hD⟩ (zk - algebraMap C K c), hv] at hpos
    let lin : Polynomial (RatFunc C) := Polynomial.X - Polynomial.C (algebraMap C (RatFunc C) c)
    have hlin_eq : ljj C K lin = zk - algebraMap C K c := by
      dsimp only [lin]
      rw [map_sub, ljl, ljk, liw]
    have hlin_mem : lin ∈ v₀.asIdeal.under (Polynomial (RatFunc C)) := by
      change algebraMap (Polynomial (RatFunc C)) (ge2.gfb (RatFunc C) (ge4 C K)) lin ∈ v₀.asIdeal
      rw [← v₀.intValuation_lt_one_iff_mem]
      rw [← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := ge4 C K)]
      change v₀.valuation (ge4 C K)
        (algebraMap (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)
          (algebraMap (Polynomial (RatFunc C)) (ge2.gfb (RatFunc C) (ge4 C K)) lin)) < 1
      rw [← IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
        (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)]
      have hneF : toFX C K (zk - algebraMap C K c) ≠ 0 :=
        (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr hne0
      have hval := ge2.Place.ggk (RatFunc C) (ge4 C K) (Sum.inl v₀) hneF
      change v₀.valuation (ge4 C K) (toFX C K (zk - algebraMap C K c)) = _ at hval
      rw [← toFX_polyHomX lin, hlin_eq, hval, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    rw [hp_gen, Ideal.mem_span_singleton] at hlin_mem
    obtain ⟨q, hq⟩ := hlin_mem
    have hq_unit : IsUnit q := by
      have hlin_irred : Irreducible lin := Polynomial.irreducible_X_sub_C _
      exact (hlin_irred.isUnit_or_isUnit hq).resolve_left hp_irred.not_isUnit
    have hq_deg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
    have hder := congr_arg Polynomial.derivative hq
    rw [hqC, Polynomial.derivative_mul, hp_deriv0, Polynomial.derivative_C, zero_mul, mul_zero, add_zero] at hder
    have hder_lin : lin.derivative = 1 := by simp [lin]
    rw [hder_lin] at hder
    exact one_ne_zero hder
  have hE_D : ∀ a ∈ E, a ∈ D.1 := by
    rintro _ ⟨r, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
    have hpoly_in : ∀ q : C[X], Polynomial.aeval (R := C) zk q ∈ D.1 := fun q => by
      induction q using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add]; exact D.1.add_mem hf hg
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hzk_in n)
    have hpoly_ord0 : ∀ n : ℕ, ∀ q : C[X], q.natDegree ≤ n → q ≠ 0 →
        S.k7P D (Polynomial.aeval (R := C) zk q) = 0 := by
      intro n; induction n with
      | zero =>
        intro q hdeg hq0
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hq0 ⊢
        rw [Polynomial.aeval_C]
        have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq0 (by rw [h0, map_zero])
        have hcK : algebraMap C K (q.coeff 0) ≠ 0 :=
          (map_ne_zero_iff (algebraMap C K) (algebraMap C K).injective).mpr hc0
        exact (k61 D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
          isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (q.coeff 0)⁻¹, D.1.algebraMap_mem _⟩,
            Subtype.ext (by change algebraMap C K (q.coeff 0) * algebraMap C K (q.coeff 0)⁻¹ = 1
                            rw [← map_mul, mul_inv_cancel₀ hc0, map_one])⟩⟩
      | succ m ih =>
        intro q hdeg hq0
        by_cases h0 : q.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq0 ⊢
          rw [Polynomial.aeval_C]
          have hc0 : q.coeff 0 ≠ 0 := fun h0' => hq0 (by rw [h0', map_zero])
          have hcK : algebraMap C K (q.coeff 0) ≠ 0 :=
            (map_ne_zero_iff (algebraMap C K) (algebraMap C K).injective).mpr hc0
          exact (k61 D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
            isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (q.coeff 0)⁻¹, D.1.algebraMap_mem _⟩,
              Subtype.ext (by change algebraMap C K (q.coeff 0) * algebraMap C K (q.coeff 0)⁻¹ = 1
                              rw [← map_mul, mul_inv_cancel₀ hc0, map_one])⟩⟩
        · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (fun hd0 =>
            h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd0.le))
          obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hc
          have hq₁0 : q₁ ≠ 0 := fun h => hq0 (by simp [hq₁, h])
          have hdeg₁ : q₁.natDegree ≤ m := by
            have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq₁0
            rw [← hq₁, Polynomial.natDegree_X_sub_C] at hmul; omega
          have hzc0 : zk - algebraMap C K c ≠ 0 := fun h => hzk_nc ⟨c, (sub_eq_zero.mp h).symm⟩
          have hq₁K : Polynomial.aeval (R := C) zk q₁ ≠ 0 := fun h =>
            hq₁0 (lgg hzk_nc (h.trans (map_zero _).symm))
          rw [hq₁, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            lco S D hzc0 hq₁K, hzk_sub_ord0 c, ih q₁ hdeg₁ hq₁0, zero_add]
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : Polynomial.aeval (R := C) zk b ≠ 0 := fun h =>
      hb0 (lgg hzk_nc (h.trans (map_zero _).symm))
    have hbinv : (Polynomial.aeval (R := C) zk b)⁻¹ ∈ D.1 :=
      (k64 D.1 (inv_ne_zero hbK)).mp (by
        change 0 ≤ S.k7P D (Polynomial.aeval (R := C) zk b)⁻¹
        rw [lcj S D hbK, hpoly_ord0 b.natDegree b le_rfl hb0, neg_zero])
    change φz (algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b) ∈ D.1
    rw [map_div₀, lg6, lg6, div_eq_mul_inv]
    exact D.1.mul_mem (hpoly_in a) hbinv
  have hC_E : ∀ c : C, algebraMap C K c ∈ E := fun c => ⟨algebraMap C (RatFunc C) c, φz.commutes c⟩
  have hD₂_E : ∀ a ∈ E, lbv C K a = 0 := by rintro _ ⟨r, rfl⟩; exact (liH r).2
  have hD₁_E : ∀ a ∈ E, lbB C K a ∈ E := by
    rintro _ ⟨r, rfl⟩; exact ⟨lbt C r, (liH r).1.symm⟩
  have hx_E : ∃ x ∈ E, lbB C K x = 1 :=
    ⟨zk, ⟨RatFunc.X, lg5 hzk_nc⟩, lbG⟩
  have hsep_res :
      let _ : Algebra E (IsLocalRing.ResidueField D.1) :=
        ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x => hE_D x.1 x.2))).toAlgebra
      Algebra.IsSeparable E (IsLocalRing.ResidueField D.1) :=
    li5 S htame hnoX D hD v₀ hv hp_irred hp_gen hpc_not_mem hE_D
  have hp_mem_D : ljj C K p ∈ D.1 := by
    change ljj C K p ∈ k69 D.1
    rw [hsub]
    change v₀.valuation (ge4 C K) (algebraMap (Polynomial (RatFunc C)) (ge4 C K) p) ≤ 1
    rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
      (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K)]
    exact v₀.valuation_le_one _
  let t₀ : D.1 := ⟨ljj C K p, hp_mem_D⟩
  have hord_t₀ : S.k7P D t₀.1 = (e : ℤ) := by
    rw [gfK S hnoX ⟨D, hD⟩ t₀.1, hv]
    let p_spec : IsDedekindDomain.HeightOneSpectrum (Polynomial (RatFunc C)) :=
      ⟨v₀.asIdeal.under (Polynomial (RatFunc C)), inferInstance, by
        rw [hp_gen]; intro h0; exact hp_irred.ne_zero (Ideal.span_singleton_eq_bot.mp h0)⟩
    have : v₀.asIdeal.LiesOver p_spec.asIdeal := ⟨rfl⟩
    have hval_p : p_spec.intValuation p = WithZero.exp (-1 : ℤ) :=
      li6 p_spec hp_irred.ne_zero hp_gen
    have hval_t₀ : v₀.valuation (ge4 C K) (toFX C K t₀.1) = WithZero.exp (-(e : ℤ)) := by
      change v₀.valuation (ge4 C K) (algebraMap (Polynomial (RatFunc C)) (ge4 C K) p) = _
      rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) (ge4 C K),
        ← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
          (A := Polynomial (RatFunc C)) (K := RatFunc (RatFunc C)) (L := ge4 C K) p_spec v₀,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hval_p, ← WithZero.exp_nsmul]
      simp [e]
    have ht₀F : toFX C K t₀.1 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hval_t₀; exact WithZero.zero_ne_coe hval_t₀
    unfold ge2.Place.ord; rw [ite_eq_right ht₀F]
    change -WithZero.log (v₀.valuation (ge4 C K) (toFX C K t₀.1)) = _
    rw [hval_t₀, WithZero.log_exp, neg_neg]
  have ht₀0 : t₀ ≠ 0 := fun h0 => by
    have h1 : S.k7P D t₀.1 = 0 := by
      rw [show t₀.1 = 0 from congr_arg Subtype.val h0]; unfold k6J.k7P; exact k68 D.1
    omega
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.1
  obtain ⟨u, hu_eq⟩ := liW S D hπ ht₀0 hord_t₀
  have hD₂_t₀ : lbv C K t₀.1 = ljj C K (lcw (lbt C) p) := liG p
  have hD₂_t₀_ne0 : lbv C K t₀.1 ≠ 0 := by
    rw [hD₂_t₀]
    exact (map_ne_zero_iff (ljj C K) ljm).mpr hpc_ne0
  have hD₂_t₀_ord : S.k7P D (lbv C K t₀.1) = 0 := by
    rw [gfK S hnoX ⟨D, hD⟩ (lbv C K t₀.1), hv]
    have hnot_Ofin : algebraMap (Polynomial (RatFunc C)) (ge2.gfb (RatFunc C) (ge4 C K))
        (lcw (lbt C) p) ∉ v₀.asIdeal := hpc_not_mem
    have hval1 : v₀.valuation (ge4 C K) (toFX C K (lbv C K t₀.1)) = 1 := by
      rw [hD₂_t₀, toFX_polyHomX]
      rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
        (ge2.gfb (RatFunc C) (ge4 C K)) (ge4 C K),
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact v₀.intValuation_eq_one_iff.mpr hnot_Ofin
    have hDF : toFX C K (lbv C K t₀.1) ≠ 0 :=
      (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr hD₂_t₀_ne0
    unfold ge2.Place.ord; rw [ite_eq_right hDF]
    change -WithZero.log (v₀.valuation (ge4 C K) (toFX C K (lbv C K t₀.1))) = 0
    rw [hval1, ← WithZero.exp_zero, WithZero.log_exp, neg_zero]
  obtain ⟨P, hPD⟩ := D.k7e
  obtain ⟨u₀, v₀_p, _, hmax, _, _⟩ := k4s.k4w (R := P.1)
  have hjac := ljf S hPD hmax (lbB C K) (lbv C K) (-1) (Or.inr rfl)
    (fun a b => by unfold jac; ring) E hC_E hE_D hD₂_E hD₁_E hx_E hsep_res hπ
    he_pos (liz htame he_pos he_le) hu_eq hD₂_t₀_ne0 hD₂_t₀_ord
  have hX0 := ((ljb S D).mp hD).1
  have hz_nn : 0 ≤ S.k7P D (algebraMap (k74 C) K (k74.z0 C)) :=
    (k64 D.1 (fun h0 => hzk_nc ⟨0, by rw [map_zero]; exact h0.symm⟩)).mpr hzk_in
  rw [liJ, lbo S hPD hmax, hjac,
    lct, hX0, neg_zero, max_self, lcv, max_eq_left (by omega)]
  change -(0 - ((e : ℤ) - 1)) + 2 * 0 + 2 * 0 = (e : ℤ) - 1
  ring
theorem liK(S:k6J C K)
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (D:S.toProjModel.gfg)(hD:ge6 S D):
  gfB S D =
   ge2.gfz (RatFunc C) (ge4 C K) (gfJ S hnoX ⟨D,hD⟩):=by
 have htame_rf:ringChar (RatFunc C)=0 ∨
   Module.finrank (RatFunc (RatFunc C)) (ge4 C K)<ringChar (RatFunc C):=by
  rw[ge4.lg8 C,ge4.finrank_eq C K];exact htame
 rw[ge2.k4a (RatFunc C) (ge4 C K) htame_rf]
 cases hv:gfJ S hnoX ⟨D,hD⟩ with
 | inr w₀=>exact liO S htame hnoX D hD w₀ hv
 | inl v₀=>
  have hunder_ne:v₀.asIdeal.under (Polynomial (RatFunc C))≠ ⊥ := by
   intro hbot
   have:Algebra.IsIntegral (Polynomial (RatFunc C)) (ge2.gfb (RatFunc C) (ge4 C K)):=
    IsIntegralClosure.isIntegral_algebra (Polynomial (RatFunc C)) (ge4 C K)
   exact v₀.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
  obtain⟨g,hg⟩:=IsPrincipalIdealRing.principal (v₀.asIdeal.under (Polynomial (RatFunc C)))
  have hg_span:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({g}:Set (Polynomial (RatFunc C))):=by
   simpa[Ideal.submodule_span_eq] using hg
  have hg0:g≠0:=fun h0=>hunder_ne (by rw[hg_span,h0,Ideal.span_singleton_zero])
  let p:Polynomial (RatFunc C):=Polynomial.C (g.leadingCoeff)⁻¹*g
  have hp_mon:p.Monic:=Polynomial.monic_mul_leadingCoeff_inv hg0 |> fun h=>by
   dsimp only[p];rwa[mul_comm]
  have hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))):=by
   rw[hg_span]
   apply le_antisymm
   · rw[Ideal.span_singleton_le_span_singleton]
     refine⟨Polynomial.C g.leadingCoeff, ?_⟩
     dsimp only[p]
     rw[mul_comm (Polynomial.C (g.leadingCoeff)⁻¹*g), ←mul_assoc, ←Polynomial.C_mul,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0),map_one,one_mul]
   · rw[Ideal.span_singleton_le_span_singleton]
     exact⟨Polynomial.C (g.leadingCoeff)⁻¹,by dsimp only[p];ring⟩
  have hp_irred:Irreducible p:=by
   have hp_prime:Prime p:=by
    rw[←Ideal.span_singleton_prime hp_mon.ne_zero, ←hp_gen];infer_instance
   exact hp_prime.irreducible
  by_cases hder:p.derivative≠0
  · exact liN S htame hnoX D hD v₀ hv hp_irred hp_gen hder
  · push Not at hder
    exact liL S htame hnoX D hD v₀ hv hp_mon hp_irred hp_gen hder
theorem li7(S:k6J C K)
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C))):
  inter S (gfB S) (gf0 S) =
   ge2.Divisor.deg (RatFunc C) (ge4 C K)
    (ge2.gfz (RatFunc C) (ge4 C K)):=
 li9 S hnoX (gfB S)
  (ge2.gfz (RatFunc C) (ge4 C K))
  (fun D hD=>liK S htame hnoX D hD)
theorem li8(S:k6J C K)
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnoZ:lgd S (algebraMap (k74 C) K (k74.z0 C))):
  inter S (gfB S) (gf1 S) =
   ge2.Divisor.deg (RatFunc C) (ge5 C K)
    (ge2.gfz (RatFunc C) (ge5 C K)):=by
 have htame_sw:ringChar C=0∨Module.finrank (k74 C) (gfr C K)<ringChar C:=by
  rw[(gfr.finrank_eq C K).2];exact htame
 have hnoX_sw:lgd (gfr.toSwap S) (algebraMap (k74 C) (gfr C K) (k74.X0 C)):=by
  intro P
  rw[gfr.lgh C K]
  exact hnoZ P
 have h:=li7 (C:=C) (K:=gfr C K) (gfr.toSwap S) htame_sw hnoX_sw
 have hdiff_sw:gfB (gfr.toSwap S)=gfB S:=by
  unfold gfB
  rw[gfr.lgl C K S,gfr.lgW C K S,gfr.lgX C K S]
  abel
 have hpx_sw:gf0 (gfr.toSwap S)=gf1 S:=gfr.lgW C K S
 rw[hdiff_sw,hpx_sw] at h
 exact h
end HorizontalDifferent
section MasterTheorem
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (k74 C) K][IsScalarTower C (k74 C) K]
variable[FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
theorem liU
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C):
  ∃S:k6J C K,
   let A:=gf0 S
   let B:=gf1 S
   let R:=gfB S
   (0≤R) ∧
   (inter S A A=0) ∧
   (inter S B B=0) ∧
   (inter S A B=(Module.finrank (k74 C) K:ℤ)) ∧
   (∀D:S.toProjModel.gfg,0≤ inter S A (Finsupp.single D 1)) ∧
   (∀D:S.toProjModel.gfg,0≤ inter S B (Finsupp.single D 1)) ∧
   (inter S R A =
    ge2.Divisor.deg (RatFunc C) (ge4 C K)
     (ge2.gfz (RatFunc C) (ge4 C K))) ∧
   (inter S R B =
    ge2.Divisor.deg (RatFunc C) (ge5 C K)
     (ge2.gfz (RatFunc C) (ge5 C K))) ∧
   lgd S (algebraMap (k74 C) K (k74.X0 C)) ∧
   lgd S (algebraMap (k74 C) K (k74.z0 C)):=by
 obtain⟨Y,hdomY,S,hdomS⟩:=lh7 (C:=C) (K:=K) htame
 obtain⟨hnoX,hnoZ⟩:=lgS hdomY hdomS
 have hXk_nc:algebraMap (k74 C) K (k74.X0 C)∉Set.range (algebraMap C K):=liu
 have hzk_nc:algebraMap (k74 C) K (k74.z0 C)∉Set.range (algebraMap C K):=ljw
 have hXk0:algebraMap (k74 C) K (k74.X0 C)≠0:=fun h0=>hXk_nc ⟨0,by rw[map_zero,h0]⟩
 have hzk0:algebraMap (k74 C) K (k74.z0 C)≠0:=fun h0=>hzk_nc ⟨0,by rw[map_zero,h0]⟩
 refine⟨S,liP S, ?_, ?_,lja S hnoX, ?_, ?_,
  li7 S htame hnoX,li8 S htame hnoZ,hnoX,hnoZ⟩
 · rw[←lgY S];exact lgN S hXk0 hnoX
 · rw[←lg1 S];exact lgN S hzk0 hnoZ
 · intro D;rw[←lgY S];exact lgP S hXk_nc D
 · intro D;rw[←lg1 S];exact lgP S hzk_nc D
end MasterTheorem
end gfs
