import ProximityPrize.SubmissionLower.LegacyPart044
import ProximityPrize.SubmissionLower.LegacyPart046
import ProximityPrize.SubmissionLower.LegacyPart169
import ProximityPrize.SubmissionLower.LegacyPart068
set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace TameJung7000
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped Polynomial nonZeroDivisors
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000 SurfaceCanonical7000 SurfaceCover7000 JungResolve7000 CurveFiberDeg7000
section HorizontalPlaces
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
def toFX(C K:Type*)[Field C][Field K][Algebra (K0Field C) K]:K ≃+* FiberX C K where
 toFun:=id
 invFun:=id
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
 map_add' _ _:=rfl
noncomputable def baseHomX(C K:Type*)[Field C][Field K][Algebra (K0Field C) K]:
  RatFunc C →+* K:=
 (toFX C K).symm.toRingHom.comp (algebraMap (RatFunc C) (FiberX C K))
noncomputable def polyHomX(C K:Type*)[Field C][Field K][Algebra (K0Field C) K]:
  Polynomial (RatFunc C) →+* K:=
 (toFX C K).symm.toRingHom.comp (algebraMap (Polynomial (RatFunc C)) (FiberX C K))
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma toFX_polyHomX(q:Polynomial (RatFunc C)):
  toFX C K (polyHomX C K q)=algebraMap (Polynomial (RatFunc C)) (FiberX C K) q:=rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma polyHomX_C(r:RatFunc C):
  polyHomX C K (Polynomial.C r)=baseHomX C K r:=by
 change (toFX C K).symm (algebraMap (Polynomial (RatFunc C)) (FiberX C K)
  (algebraMap (RatFunc C) (Polynomial (RatFunc C)) r))=_
 rw[←IsScalarTower.algebraMap_apply (RatFunc C) (Polynomial (RatFunc C)) (FiberX C K)];rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma polyHomX_X:
  polyHomX C K Polynomial.X=algebraMap (K0Field C) K (K0Field.z0 C):=
 FiberX.algebraMap_curve_X C K
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma polyHomX_injective:Function.Injective (polyHomX C K):=by
 have hcomp:algebraMap (Polynomial (RatFunc C)) (FiberX C K) =
   (algebraMap (RatFunc (RatFunc C)) (FiberX C K)).comp
    (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C))):=rfl
 exact(toFX C K).symm.injective.comp (by
  rw[hcomp]
  exact(algebraMap (RatFunc (RatFunc C)) (FiberX C K)).injective.comp
   (IsFractionRing.injective (Polynomial (RatFunc C)) (RatFunc (RatFunc C))))
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma toFX_symm_O_fin_poly(q:Polynomial (RatFunc C)):
  (toFX C K).symm (algebraMap (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)
   (algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) q)) =
   polyHomX C K q:=by
 rw[←IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
  (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)];rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma toFX_symm_O_fin_base(r:RatFunc C):
  (toFX C K).symm (algebraMap (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)
   (algebraMap (RatFunc C) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) r)) =
   baseHomX C K r:=by
 rw[←IsScalarTower.algebraMap_apply (RatFunc C)
  (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)];rfl
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma toFX_symm_O_inf_base(r:RatFunc C):
  (toFX C K).symm (algebraMap (CurveRR7000.O_inf (RatFunc C) (FiberX C K)) (FiberX C K)
   (algebraMap (RatFunc C) (CurveRR7000.O_inf (RatFunc C) (FiberX C K)) r)) =
   baseHomX C K r:=by
 rw[←IsScalarTower.algebraMap_apply (RatFunc C)
  (CurveRR7000.O_inf (RatFunc C) (FiberX C K)) (FiberX C K)];rfl
def toFiberXValSubring(V:ValuationSubring K):ValuationSubring (FiberX C K):=
 { toSubring:=V.toSubring
   mem_or_inv_mem':=V.mem_or_inv_mem' }
def ofFiberXValSubring(V:ValuationSubring (FiberX C K)):ValuationSubring K:=
 { toSubring:=V.toSubring
   mem_or_inv_mem':=V.mem_or_inv_mem' }
omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma Xk_notMem_range:
  algebraMap (K0Field C) K (K0Field.X0 C)∉Set.range (algebraMap C K):=by
 rintro ⟨c,hc⟩
 have h1:algebraMap (K0Field C) K (algebraMap C (K0Field C) c) =
   algebraMap (K0Field C) K (K0Field.X0 C):=by
  rw[←IsScalarTower.algebraMap_apply C (K0Field C) K,hc]
 have h2:algebraMap C (K0Field C) c=K0Field.X0 C:=(algebraMap (K0Field C) K).injective h1
 have h3:(RatFunc.X:RatFunc C)=algebraMap C (RatFunc C) c:=by
  apply(algebraMap (RatFunc C) (K0Field C)).injective
  rw[←IsScalarTower.algebraMap_apply C (RatFunc C) (K0Field C)]
  exact h2.symm
 exact ratFunc_X_pow_notMem_range (C:=C) (p:=1) one_pos ⟨c,by simpa using h3.symm⟩
omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma zk_notMem_range:
  algebraMap (K0Field C) K (K0Field.z0 C)∉Set.range (algebraMap C K):=by
 rintro ⟨c,hc⟩
 have h1:algebraMap (K0Field C) K (algebraMap C (K0Field C) c) =
   algebraMap (K0Field C) K (K0Field.z0 C):=by
  rw[←IsScalarTower.algebraMap_apply C (K0Field C) K,hc]
 have h2:algebraMap C (K0Field C) c=K0Field.z0 C:=(algebraMap (K0Field C) K).injective h1
 have h3:algebraMap C (K0Field C) c=K0Field.X0 C:=by
  have:=congr_arg (swapK0 C) h2
  rw[(swapK0 C).commutes,nb5R] at this;exact this
 exact Xk_notMem_range (C:=C) (K:=K)
  ⟨c,by rw[IsScalarTower.algebraMap_apply C (K0Field C) K,h3]⟩
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma ordVal_of_irreducible(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {π:D.1}(hπ:Irreducible π):S.ordVal D π.1=1:=by
 change dvrOrd D.1 π.1=1
 rw[dvrOrd_of_mem D.1 hπ.ne_zero]
 obtain⟨u,hu⟩:=dvrOrdNat_spec hπ.ne_zero
 set ϖ₀:=(IsDiscreteValuationRing.exists_irreducible D.1).choose
 have hϖ₀:Irreducible ϖ₀:=(IsDiscreteValuationRing.exists_irreducible D.1).choose_spec
 have hnat:dvrOrdNat π=1:=by
  rcases hd:dvrOrdNat π with _ | n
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
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma ordVal_zpow(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {x:K}(hx:x≠0)(m:ℤ):S.ordVal D (x^m)=m*S.ordVal D x:=by
 cases m with
 | ofNat n=>
  change S.ordVal D (x^(n:ℤ))=(n:ℤ)*S.ordVal D x
  rw[zpow_natCast,ordVal_pow S D hx n]
 | negSucc n=>
  rw[zpow_negSucc,ordVal_inv S D (pow_ne_zero (n+1) hx),ordVal_pow S D hx (n+1)]
  change -(((n+1:ℕ):ℤ)*S.ordVal D x)= -(↑(n+1):ℤ)*S.ordVal D x
  ring
private lemma maximalIdeal_eq_span_irreducible{R:Type*} [CommRing R][IsDomain R]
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
private lemma intValuation_prime_gen{A:Type*} [CommRing A][IsDedekindDomain A]
  (p_spec:IsDedekindDomain.HeightOneSpectrum A){p:A}(hp0:p≠0)
  (hp_gen:p_spec.asIdeal=Ideal.span ({p}:Set A)):
  p_spec.intValuation p=WithZero.exp (-1:ℤ):=by
 have hsp_ne:Ideal.span ({p}:Set A)≠ ⊥ := by rw[←hp_gen];exact p_spec.ne_bot
 rw[IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg p_spec hp0,
  Ideal.count_associates_factors_eq hsp_ne p_spec.isPrime p_spec.ne_bot,
  ←hp_gen,UniqueFactorizationMonoid.normalizedFactors_irreducible p_spec.prime.irreducible,
  normalize_eq,Multiset.count_singleton_self]
 simp
omit [IsAlgClosed C] [IsScalarTower C (K0Field C) K] in
lemma ordVal_eq_place_ord_of_subring_eq(S:SmoothProjSurface C K)
  (D:S.toProjModel.PrimeDiv)(v:CurveRR7000.Place (RatFunc C) (FiberX C K))
  (hsub:dvrValuationSubring D.1 =
   ofFiberXValSubring (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring)
  (x:K):
  S.ordVal D x=CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (toFX C K x):=by
 let eFX:=toFX C K
 have hmem_iff:∀z:K,z∈D.1↔
   CurveRR7000.Place.val (RatFunc C) (FiberX C K) v (eFX z)≤1:=fun z=>
  show z∈dvrValuationSubring D.1↔_ by rw[hsub];rfl
 have hnn_iff:∀{z:K},z≠0 →
   (0≤S.ordVal D z↔0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX z)):=by
  intro z hz0
  have hzF:eFX z≠0:=(map_ne_zero_iff eFX eFX.injective).mpr hz0
  rw[show S.ordVal D z=dvrOrd D.1 z from rfl,dvrOrd_nonneg_iff D.1 hz0,hmem_iff z]
  have h1:=CurveRR7000.Place.val_le_exp_iff (RatFunc C) (FiberX C K) v hzF 0
  simp only[neg_zero,WithZero.exp_zero] at h1
  exact h1
 obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
 have hϖK:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
 have hϖF:eFX ϖ.1≠0:=(map_ne_zero_iff eFX eFX.injective).mpr hϖK
 have hϖ_ord:S.ordVal D ϖ.1=1:=ordVal_of_irreducible S D hϖ
 obtain⟨π,hπ0,hπ_val⟩:=CurveRR7000.Place.exists_uniformizer (RatFunc C) (FiberX C K) v
 let πK:K:=eFX.symm π
 have hπK_eq:eFX πK=π:=eFX.apply_symm_apply π
 have hπK:πK≠0:=(map_ne_zero_iff eFX.symm eFX.symm.injective).mpr hπ0
 have hπ_ord:CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX πK)=1:=by
  rw[hπK_eq];unfold CurveRR7000.Place.ord;rw[ite_eq_right hπ0,hπ_val,WithZero.log_exp];ring
 have hϖ_pos:1≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX ϖ.1):=by
  have hge0:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX ϖ.1):=
   (hnn_iff hϖK).mp (by omega)
  have hne0:CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX ϖ.1)≠0:=by
   intro h0
   have hinv:0≤S.ordVal D ϖ.1⁻¹:=(hnn_iff (inv_ne_zero hϖK)).mpr (by
    rw[map_inv₀,CurveRR7000.Place.ord_inv (RatFunc C) (FiberX C K) v hϖF,h0,neg_zero])
   rw[ordVal_inv S D hϖK,hϖ_ord] at hinv;omega
  omega
 have hπ_pos:1≤S.ordVal D πK:=by
  have hge0:0≤S.ordVal D πK:=(hnn_iff hπK).mpr (by omega)
  have hne0:S.ordVal D πK≠0:=by
   intro h0
   have hinv:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX πK⁻¹):=
    (hnn_iff (inv_ne_zero hπK)).mp (by rw[ordVal_inv S D hπK,h0,neg_zero])
   rw[map_inv₀,CurveRR7000.Place.ord_inv (RatFunc C) (FiberX C K) v (hπK_eq ▸ hπ0),hπ_ord] at hinv
   omega
  omega
 have hϖ_v1:CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX ϖ.1)=1:=by
  by_contra hne
  have hge2:2≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX ϖ.1):=by omega
  have hdiv_pos:0<CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX (ϖ.1/πK)):=by
   rw[map_div₀,CurveRR7000.Place.ord_div (RatFunc C) (FiberX C K) v hϖF (hπK_eq ▸ hπ0),hπ_ord]
   omega
  have hdiv_ne0:ϖ.1/πK≠0:=div_ne_zero hϖK hπK
  have hdiv_ge0:0≤S.ordVal D (ϖ.1/πK):=(hnn_iff hdiv_ne0).mpr hdiv_pos.le
  rw[ordVal_div S D hϖK hπK,hϖ_ord] at hdiv_ge0
  have hne_zero_d:S.ordVal D (ϖ.1/πK)≠0:=by
   intro h0
   have hinv:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX (ϖ.1/πK)⁻¹):=
    (hnn_iff (inv_ne_zero hdiv_ne0)).mp (by rw[ordVal_inv S D hdiv_ne0,h0,neg_zero])
   rw[map_inv₀,CurveRR7000.Place.ord_inv (RatFunc C) (FiberX C K) v
    ((map_ne_zero_iff eFX eFX.injective).mpr hdiv_ne0)] at hinv
   omega
  rw[ordVal_div S D hϖK hπK,hϖ_ord] at hne_zero_d
  omega
 have hϖ_zpow_v:∀m:ℤ,
   CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX (ϖ.1^m))=m:=fun m=>by
  have hnat:∀n:ℕ,
    CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX (ϖ.1^n))=(n:ℤ):=fun n=>by
   induction n with
   | zero=>rw[pow_zero,map_one];exact CurveRR7000.Place.ord_one (RatFunc C) (FiberX C K) v
   | succ k ih=>
    rw[pow_succ,map_mul,
     CurveRR7000.Place.ord_mul (RatFunc C) (FiberX C K) v
      ((map_ne_zero_iff eFX eFX.injective).mpr (pow_ne_zero k hϖK)) hϖF,ih,hϖ_v1]
    push_cast;ring
  cases m with
  | ofNat n=>
   change CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX (ϖ.1^(n:ℤ)))=(n:ℤ)
   rw[zpow_natCast];exact hnat n
  | negSucc n=>
   rw[zpow_negSucc,map_inv₀,
    CurveRR7000.Place.ord_inv (RatFunc C) (FiberX C K) v
     ((map_ne_zero_iff eFX eFX.injective).mpr (pow_ne_zero (n+1) hϖK)),hnat (n+1)]
   rfl
 rcases eq_or_ne x 0 with rfl | hx0
 · rw[map_zero]
   unfold SmoothProjSurface.ordVal CurveRR7000.Place.ord
   rw[dvrOrd_zero,ite_eq_left rfl]
 · set m:=S.ordVal D x
   let u:K:=x*ϖ.1^(-m)
   have hu0:u≠0:=mul_ne_zero hx0 (zpow_ne_zero (-m) hϖK)
   have huF:eFX u≠0:=(map_ne_zero_iff eFX eFX.injective).mpr hu0
   have hu_d0:S.ordVal D u=0:=by
    dsimp only[u]
    rw[ordVal_mul S D hx0 (zpow_ne_zero (-m) hϖK),ordVal_zpow S D hϖK (-m),hϖ_ord,mul_one]
    omega
   have hu_v0:CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX u)=0:=by
    have h1:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX u):=
     (hnn_iff hu0).mp hu_d0.ge
    have h2:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) v (eFX u⁻¹):=
     (hnn_iff (inv_ne_zero hu0)).mp (by rw[ordVal_inv S D hu0,hu_d0,neg_zero])
    rw[map_inv₀,CurveRR7000.Place.ord_inv (RatFunc C) (FiberX C K) v huF] at h2
    omega
   have hx_eq:x=u*ϖ.1^m:=by
    dsimp only[u];rw[mul_assoc, ←zpow_add₀ hϖK,neg_add_cancel,zpow_zero,mul_one]
   conv_rhs=>rw[hx_eq]
   rw[map_mul,CurveRR7000.Place.ord_mul (RatFunc C) (FiberX C K) v huF
     ((map_ne_zero_iff eFX eFX.injective).mpr (zpow_ne_zero m hϖK)),
    hu_v0,zero_add,hϖ_zpow_v m]
lemma dedekind_local_quotient_surj {A L : Type*} [CommRing A] [IsDedekindDomain A]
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
noncomputable def dedekindQuotientEquivDvrResidue{C' L K' A:Type*}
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
  obtain⟨a,b,hb_not,hr_eq⟩:=dedekind_local_quotient_surj v₀ hr_le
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
lemma dedekindQuotientEquivDvrResidue_mk{C' L K' A:Type*}
  [Field C'][Field L][Field K'][Algebra C' K']
  [CommRing A][IsDedekindDomain A][Algebra A L][IsFractionRing A L]
  (v₀:IsDedekindDomain.HeightOneSpectrum A)
  (e:K' ≃+* L)
  (R:Subalgebra C' K')[IsDiscreteValuationRing R]
  (hsub:∀x:K',x∈R↔v₀.valuation L (e x)≤1)(a:A):
  dedekindQuotientEquivDvrResidue v₀ e R hsub (Ideal.Quotient.mk v₀.asIdeal a) =
   IsLocalRing.residue R ⟨e.symm (algebraMap A L a),
    (hsub _).mpr (by rw[e.apply_symm_apply];exact v₀.valuation_le_one a)⟩:=
 rfl
lemma dedekindQuotientEquivDvrResidue_mk_eq{C' L K' A:Type*}
  [Field C'][Field L][Field K'][Algebra C' K']
  [CommRing A][IsDedekindDomain A][Algebra A L][IsFractionRing A L]
  (v₀:IsDedekindDomain.HeightOneSpectrum A)
  (e:K' ≃+* L)
  (R:Subalgebra C' K')[IsDiscreteValuationRing R]
  (hsub:∀x:K',x∈R↔v₀.valuation L (e x)≤1)
  (a:A){x:K'}(hx:x∈R)(heq:e.symm (algebraMap A L a)=x):
  dedekindQuotientEquivDvrResidue v₀ e R hsub (Ideal.Quotient.mk v₀.asIdeal a) =
   IsLocalRing.residue R ⟨x,hx⟩:=by
 rw[dedekindQuotientEquivDvrResidue_mk]
 congr 1;exact Subtype.ext heq
private lemma finrank_eq_of_semilinear_ringEquiv{F₁ F₂ M₁ M₂:Type*}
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
def IsHorizX(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):Prop:=
 ∀r:RatFunc C,baseHomX C K r∈D.1
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma baseHomX_X:
  baseHomX C K (RatFunc.X:RatFunc C)=algebraMap (K0Field C) K (K0Field.X0 C):=
 FiberX.algebraMap_base_X C K
omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma baseHomX_C(c:C):
  baseHomX C K (algebraMap C (RatFunc C) c)=algebraMap C K c:=by
 change algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) (algebraMap C (RatFunc C) c))=_
 rw[←IsScalarTower.algebraMap_apply C (RatFunc C) (K0Field C),
  ←IsScalarTower.algebraMap_apply C (K0Field C) K]
omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma baseHomX_poly(p:C[X]):
  baseHomX C K (algebraMap C[X] (RatFunc C) p) =
   Polynomial.aeval (R:=C) (algebraMap (K0Field C) K (K0Field.X0 C)) p:=by
 induction p using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
   Polynomial.aeval_C,Polynomial.aeval_X,
   show baseHomX C K (algebraMap C[X] (RatFunc C) (Polynomial.C c))=algebraMap C K c from baseHomX_C c,
   show baseHomX C K (algebraMap C[X] (RatFunc C) Polynomial.X) =
    algebraMap (K0Field C) K (K0Field.X0 C) from baseHomX_X]
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma isHorizX_iff (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    IsHorizX S D ↔
      S.ordVal D (algebraMap (K0Field C) K (K0Field.X0 C)) = 0 ∧
      ∀ c : C, S.ordVal D (algebraMap (K0Field C) K (K0Field.X0 C) - algebraMap C K c) = 0 := by
  set Xk := algebraMap (K0Field C) K (K0Field.X0 C)
  have hXk_nc : Xk ∉ Set.range (algebraMap C K) := Xk_notMem_range
  have hXk0 : Xk ≠ 0 := fun h0 => hXk_nc ⟨0, by rw [map_zero, h0]⟩
  constructor
  · intro hD
    have hunit : ∀ r : RatFunc C, r ≠ 0 → S.ordVal D (baseHomX C K r) = 0 := by
      intro r hr0
      have hrK : baseHomX C K r ≠ 0 :=
        (map_ne_zero_iff (baseHomX C K) (baseHomX C K).injective).mpr hr0
      have h1 : 0 ≤ S.ordVal D (baseHomX C K r) :=
        (dvrOrd_nonneg_iff D.1 hrK).mpr (hD r)
      have h2 : 0 ≤ S.ordVal D (baseHomX C K r⁻¹) :=
        (dvrOrd_nonneg_iff D.1 (by rw [map_inv₀]; exact inv_ne_zero hrK)).mpr (hD r⁻¹)
      rw [map_inv₀, ordVal_inv S D hrK] at h2
      omega
    refine ⟨?_, fun c => ?_⟩
    · have hX_eq : Xk = baseHomX C K RatFunc.X := baseHomX_X.symm
      rw [hX_eq]
      exact hunit RatFunc.X (fun h0 => hXk0 (by rw [hX_eq, h0, map_zero]))
    · have hrc : (RatFunc.X - algebraMap C (RatFunc C) c : RatFunc C) ≠ 0 := fun h0 =>
        hXk_nc ⟨c, by
          have := congr_arg (baseHomX C K) h0
          rw [map_sub, map_zero, baseHomX_X, baseHomX_C] at this
          exact (sub_eq_zero.mp this).symm⟩
      have heq : baseHomX C K (RatFunc.X - algebraMap C (RatFunc C) c) =
          Xk - algebraMap C K c := by
        rw [map_sub, baseHomX_X, baseHomX_C]
      rw [← heq]; exact hunit _ hrc
  · rintro ⟨hX0, hXc⟩ r
    have hXk_in : Xk ∈ D.1 := (dvrOrd_nonneg_iff D.1 hXk0).mp hX0.ge
    have hpoly_in : ∀ p : C[X], Polynomial.aeval (R := C) Xk p ∈ D.1 := fun p => by
      induction p using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add]; exact D.1.add_mem hf hg
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hXk_in n)
    have hpoly_ord0 : ∀ n : ℕ, ∀ q : C[X], q.natDegree ≤ n → q ≠ 0 →
        S.ordVal D (Polynomial.aeval (R := C) Xk q) = 0 := by
      intro n
      induction n with
      | zero =>
        intro q hdeg hq0
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hq0 ⊢
        rw [Polynomial.aeval_C]
        have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq0 (by rw [h0, map_zero])
        have hcK : algebraMap C K (q.coeff 0) ≠ 0 :=
          (map_ne_zero_iff (algebraMap C K) (algebraMap C K).injective).mpr hc0
        exact (dvrOrd_eq_zero_iff_unit D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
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
          exact (dvrOrd_eq_zero_iff_unit D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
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
            hq₁0 (aeval_injective_of_notMem_range hXk_nc (h.trans (map_zero _).symm))
          rw [hq₁, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            ordVal_mul S D hxc0 hq₁K, hXc c, ih q₁ hdeg₁ hq₁0, zero_add]
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : Polynomial.aeval (R := C) Xk b ≠ 0 := fun h =>
      hb0 (aeval_injective_of_notMem_range hXk_nc (h.trans (map_zero _).symm))
    have hbinv_in : (Polynomial.aeval (R := C) Xk b)⁻¹ ∈ D.1 := by
      have hord := hpoly_ord0 b.natDegree b le_rfl hb0
      refine (dvrOrd_nonneg_iff D.1 (inv_ne_zero hbK)).mp ?_
      change 0 ≤ S.ordVal D (Polynomial.aeval (R := C) Xk b)⁻¹
      rw [ordVal_inv S D hbK, hord, neg_zero]
    rw [map_div₀, baseHomX_poly a, baseHomX_poly b, div_eq_mul_inv]
    exact D.1.mul_mem (hpoly_in a) hbinv_in
omit [IsAlgClosed C] [IsScalarTower C (K0Field C) K] in
private lemma exists_unique_place_of_horiz(S:SmoothProjSurface C K)
  (D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D }):
  ∃! v:CurveRR7000.Place (RatFunc C) (FiberX C K),
   (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring =
    toFiberXValSubring (dvrValuationSubring D.1.1):=by
 refine exists_unique_place_of_valuationSubring (C:=RatFunc C) (L:=FiberX C K)
  (toFiberXValSubring (dvrValuationSubring D.1.1)) (fun r=>D.2 r) ?_
 intro htop
 obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1.1
 have hmem:(toFX C K ϖ.1)⁻¹∈toFiberXValSubring (dvrValuationSubring D.1.1):=
  htop.symm ▸ ValuationSubring.mem_top (toFX C K ϖ.1)⁻¹
 have hinv:ϖ.1⁻¹∈D.1.1:=hmem
 have hu:IsUnit ϖ:=isUnit_iff_exists_inv.mpr ⟨⟨ϖ.1⁻¹,hinv⟩,Subtype.ext (by
  change ϖ.1*ϖ.1⁻¹=1;exact mul_inv_cancel₀ fun h0=>hϖ.ne_zero (Subtype.ext h0))⟩
 exact hϖ.not_isUnit hu
private def valSubringAlg(V:ValuationSubring K)(hC:∀c:C,algebraMap C K c∈V):
  Subalgebra C K:=
 { V.toSubring with algebraMap_mem':=hC }
private instance valSubringAlg_isLocalRing (V:ValuationSubring K)
  (hC:∀c:C,algebraMap C K c∈V):IsLocalRing (valSubringAlg V hC):=
 show IsLocalRing V from inferInstance
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma closedPt_not_dom_of_noBasePt_X(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (V:ValuationSubring K)(hRF_V:∀r:RatFunc C,baseHomX C K r∈V)
  (hC_V:∀c:C,algebraMap C K c∈V)
  (P:S.toProjModel.ClosedPt)
  (hdomP:ProjModel.IsDominatedBy P.1 (valSubringAlg V hC_V)):False:=by
 set Xk:=algebraMap (K0Field C) K (K0Field.X0 C)
 have hXk_nc:Xk∉Set.range (algebraMap C K):=Xk_notMem_range
 let Vv_alg:Subalgebra C K:=valSubringAlg V hC_V
 have hRF_unit:∀r:RatFunc C,r≠0 →
   (⟨baseHomX C K r,hRF_V r⟩:Vv_alg)∉maximalIdeal Vv_alg:=by
  intro r hr0 hm
  have hu:IsUnit (⟨baseHomX C K r,hRF_V r⟩:Vv_alg):=
   isUnit_iff_exists_inv.mpr ⟨⟨baseHomX C K r⁻¹,hRF_V r⁻¹⟩,
    Subtype.ext (by
     change baseHomX C K r*baseHomX C K r⁻¹=1
     rw[←map_mul,mul_inv_cancel₀ hr0,map_one])⟩
  exact(IsLocalRing.mem_maximalIdeal _).mp hm hu
 rcases hnoX P with hXin | hXinv
 · let c:=P.ev ⟨Xk,hXin⟩
   have hsub_m:(⟨Xk-algebraMap C K c,P.1.sub_mem hXin (P.1.algebraMap_mem c)⟩:P.1) ∈
     maximalIdeal P.1:=P.sub_ev_mem_maximalIdeal ⟨Xk,hXin⟩
   have hsub_V:(⟨Xk-algebraMap C K c,hdomP.1 (P.1.sub_mem hXin (P.1.algebraMap_mem c))⟩:Vv_alg) ∈
     maximalIdeal Vv_alg:=hdomP.2 _ hsub_m
   have hr0:(RatFunc.X-algebraMap C (RatFunc C) c:RatFunc C)≠0:=fun h0=>
    hXk_nc ⟨c,by
     have:=congr_arg (baseHomX C K) h0
     rw[map_sub,map_zero,baseHomX_X,baseHomX_C] at this
     exact(sub_eq_zero.mp this).symm⟩
   have heq:(⟨baseHomX C K (RatFunc.X-algebraMap C (RatFunc C) c),hRF_V _⟩:Vv_alg) =
     ⟨Xk-algebraMap C K c,hdomP.1 (P.1.sub_mem hXin (P.1.algebraMap_mem c))⟩:=
    Subtype.ext (show baseHomX C K (RatFunc.X-algebraMap C (RatFunc C) c)=Xk-algebraMap C K c by
     rw[map_sub,baseHomX_X,baseHomX_C])
   exact hRF_unit _ hr0 (heq ▸ hsub_V)
 · let c:=P.ev ⟨Xk⁻¹,hXinv⟩
   have hsub_m:(⟨Xk⁻¹-algebraMap C K c,P.1.sub_mem hXinv (P.1.algebraMap_mem c)⟩:P.1) ∈
     maximalIdeal P.1:=P.sub_ev_mem_maximalIdeal ⟨Xk⁻¹,hXinv⟩
   have hsub_V:(⟨Xk⁻¹-algebraMap C K c,hdomP.1 (P.1.sub_mem hXinv (P.1.algebraMap_mem c))⟩:Vv_alg) ∈
     maximalIdeal Vv_alg:=hdomP.2 _ hsub_m
   have hr0:((RatFunc.X:RatFunc C)⁻¹-algebraMap C (RatFunc C) c:RatFunc C)≠0:=by
    intro h0
    have h1:=congr_arg (baseHomX C K) h0
    rw[map_sub,map_inv₀,map_zero,baseHomX_X,baseHomX_C] at h1
    have hXk0:Xk≠0:=fun h=>hXk_nc ⟨0,by rw[map_zero,h]⟩
    have h2:Xk⁻¹=algebraMap C K c:=sub_eq_zero.mp h1
    have hc0:c≠0:=fun h=>inv_ne_zero hXk0 (by rw[h2,h,map_zero])
    exact hXk_nc ⟨c⁻¹,by
     have h3:=congr_arg Inv.inv h2
     rw[inv_inv, ←map_inv₀] at h3;exact h3.symm⟩
   have heq:(⟨baseHomX C K ((RatFunc.X:RatFunc C)⁻¹-algebraMap C (RatFunc C) c),hRF_V _⟩:Vv_alg) =
     ⟨Xk⁻¹-algebraMap C K c,hdomP.1 (P.1.sub_mem hXinv (P.1.algebraMap_mem c))⟩:=
    Subtype.ext (show baseHomX C K ((RatFunc.X:RatFunc C)⁻¹-algebraMap C (RatFunc C) c)=Xk⁻¹-algebraMap C K c by
     rw[map_sub,map_inv₀,baseHomX_X,baseHomX_C])
   exact hRF_unit _ hr0 (heq ▸ hsub_V)
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma dvr_maximal_for_domination(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  (V:ValuationSubring K)(hC_V:∀c:C,algebraMap C K c∈V)
  (hdomD:ProjModel.IsDominatedBy D.1 (valSubringAlg V hC_V)):
  dvrValuationSubring D.1=V:=by
 let Vv_alg:Subalgebra C K:=valSubringAlg V hC_V
 refine SetLike.ext fun x=>⟨fun hx=>hdomD.1 hx,fun hxV=> ?_⟩
 by_contra hxD
 have hx0:x≠0:=fun h0=>hxD (h0 ▸ D.1.zero_mem)
 have hx_neg:S.ordVal D x<0:=by
  by_contra hnn;push Not at hnn
  exact hxD ((dvrOrd_nonneg_iff D.1 hx0).mp hnn)
 have hinv_pos:0<S.ordVal D x⁻¹:=by rw[ordVal_inv S D hx0];omega
 obtain⟨hinv_D,hinv_mD⟩:=(dvrOrd_pos_iff D.1 (inv_ne_zero hx0)).mp hinv_pos
 have hinv_mV:(⟨x⁻¹,hdomD.1 hinv_D⟩:Vv_alg)∈maximalIdeal Vv_alg:=hdomD.2 _ hinv_mD
 have h1m:(1:Vv_alg)∈maximalIdeal Vv_alg:=by
  have heq1:(1:Vv_alg)=⟨x,hxV⟩*⟨x⁻¹,hdomD.1 hinv_D⟩:=
   Subtype.ext (mul_inv_cancel₀ hx0).symm
  rw[heq1];exact(maximalIdeal Vv_alg).mul_mem_left _ hinv_mV
 exact(IsLocalRing.maximalIdeal.isMaximal Vv_alg).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
private lemma exists_horiz_of_place(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (v:CurveRR7000.Place (RatFunc C) (FiberX C K)):
  ∃D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D },
   dvrValuationSubring D.1.1 =
    ofFiberXValSubring (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring:=by
 let Vv:ValuationSubring K:=
  ofFiberXValSubring (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring
 have hRF_V:∀r:RatFunc C,baseHomX C K r∈Vv:=fun r=>by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw[map_zero];exact Vv.zero_mem
  · change CurveRR7000.Place.val (RatFunc C) (FiberX C K) v
      (algebraMap (RatFunc C) (FiberX C K) r)≤1
    rw[CurveRR7000.Place.val_algebraMap_F (RatFunc C) (FiberX C K) v hr0]
 have hC_V:∀c:C,algebraMap C K c∈Vv:=fun c=>by
  rw[←baseHomX_C c];exact hRF_V _
 have hVv_ne_top:Vv≠ ⊤ := by
  intro htop
  obtain⟨π,_,hπ⟩:=CurveRR7000.Place.exists_uniformizer (RatFunc C) (FiberX C K) v
  have hmem:(toFX C K).symm π⁻¹∈Vv:=htop.symm ▸ ValuationSubring.mem_top ((toFX C K).symm π⁻¹)
  have hle:CurveRR7000.Place.val (RatFunc C) (FiberX C K) v π⁻¹≤1:=hmem
  rw[map_inv₀,hπ, ←WithZero.exp_zero, ←WithZero.exp_neg,neg_neg,WithZero.exp_le_exp] at hle
  omega
 obtain⟨j,p,hp,hdom,hne_bot,_⟩:=S.toProjModel.exists_unique_center_of_valuationSubring Vv hC_V
 have:p.IsPrime:=hp
 have:IsLocalRing (locSubalgebra (S.affineChart j) p):=locSubalgebra_isLocalRing (S.affineChart j) p
 have hp_bot:p≠ ⊥ := hne_bot hVv_ne_top
 have hp_nmax:¬ p.IsMaximal:=by
  intro hmax
  let P:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart j) p,j,p,hmax,rfl⟩
  exact closedPt_not_dom_of_noBasePt_X S hnoX Vv hRF_V hC_V P hdom
 let D:S.toProjModel.PrimeDiv:=⟨locSubalgebra (S.affineChart j) p,j,p,hp,hp_bot,hp_nmax,rfl⟩
 have:IsFractionRing (S.affineChart j) K:=S.affineChart_isFractionRing j
 have:IsFractionRing D.1 K:=locSubalgebra_isFractionRing (S.affineChart j) p
 have:IsDiscreteValuationRing D.1:=SmoothProjSurface.PrimeDiv.instIsDiscreteValuationRing S D
 have hEq_sub:dvrValuationSubring D.1=Vv:=dvr_maximal_for_domination S D Vv hC_V hdom
 have hD_horiz:IsHorizX S D:=fun r=>by
  change baseHomX C K r∈dvrValuationSubring D.1
  rw[hEq_sub];exact hRF_V r
 exact⟨⟨D,hD_horiz⟩,hEq_sub⟩
noncomputable def horizPrimeDivEquivPlace(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C))):
  { D:S.toProjModel.PrimeDiv // IsHorizX S D } ≃
    CurveRR7000.Place (RatFunc C) (FiberX C K) where
 toFun D:=(exists_unique_place_of_horiz S D).choose
 invFun v:=(exists_horiz_of_place S hnoX v).choose
 left_inv D:=by
  let v:=(exists_unique_place_of_horiz S D).choose
  let D':=(exists_horiz_of_place S hnoX v).choose
  have h1:(CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring =
    toFiberXValSubring (dvrValuationSubring D.1.1):=
   (exists_unique_place_of_horiz S D).choose_spec.1
  have h2:dvrValuationSubring D'.1.1 =
    ofFiberXValSubring (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring:=
   (exists_horiz_of_place S hnoX v).choose_spec
  apply Subtype.ext;apply Subtype.ext
  refine SetLike.ext fun z=> ?_
  change z∈dvrValuationSubring D'.1.1↔z∈dvrValuationSubring D.1.1
  rw[h2]
  change toFX C K z∈(CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring↔_
  rw[h1];rfl
 right_inv v:=by
  let D:=(exists_horiz_of_place S hnoX v).choose
  have h1:dvrValuationSubring D.1.1 =
    ofFiberXValSubring (CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring:=
   (exists_horiz_of_place S hnoX v).choose_spec
  have h2:(CurveRR7000.Place.val (RatFunc C) (FiberX C K) v).valuationSubring =
    toFiberXValSubring (dvrValuationSubring D.1.1):=SetLike.ext fun z=>by
   change _↔(toFX C K).symm z∈dvrValuationSubring D.1.1
   rw[h1];rfl
  exact(exists_unique_place_of_horiz S D).unique
   (exists_unique_place_of_horiz S D).choose_spec.1 h2
lemma horizPrimeDivEquivPlace_subring(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D }):
  dvrValuationSubring D.1.1 =
   ofFiberXValSubring
    (CurveRR7000.Place.val (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX D)).valuationSubring:=by
 have h:(CurveRR7000.Place.val (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX D)).valuationSubring =
   toFiberXValSubring (dvrValuationSubring D.1.1):=
  (exists_unique_place_of_horiz S D).choose_spec.1
 refine SetLike.ext fun z=> ?_
 change z∈dvrValuationSubring D.1.1↔
  toFX C K z∈(CurveRR7000.Place.val (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX D)).valuationSubring
 rw[h];rfl
lemma horizPrimeDivEquivPlace_ord(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:{ D:S.toProjModel.PrimeDiv // IsHorizX S D })(x:K):
  S.ordVal D.1 x =
   CurveRR7000.Place.ord (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX D) (toFX C K x):=
 ordVal_eq_place_ord_of_subring_eq S D.1 _ (horizPrimeDivEquivPlace_subring S hnoX D) x
lemma inter_poleDivX_single_horiz_eq_place_deg(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D):
  inter S (poleDivX S) (Finsupp.single D 1) =
   (CurveRR7000.Place.deg (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩):ℤ):=by
 set Xk:=algebraMap (K0Field C) K (K0Field.X0 C)
 have hXk_nc:Xk∉Set.range (algebraMap C K):=Xk_notMem_range
 obtain⟨hX0,hXc⟩:=(isHorizX_iff S D).mp hD
 obtain⟨hXbar_nc,_,hinter⟩:=inter_poleDiv_single_horiz_eq_finrank S hXk_nc hnoX hX0 hXc
 rw[←poleDiv_X0_eq S,hinter]
 congr 1
 set v:=horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩
 have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
 set L:=IsLocalRing.ResidueField D.1
 have hXk_in:Xk∈D.1:=by dsimp only[Xk];rw[←baseHomX_X (C:=C) (K:=K)];exact hD RatFunc.X
 set Xbar:L:=IsLocalRing.residue D.1 ⟨Xk,hXk_in⟩
 have hRF_agree:∀r:RatFunc C,
   ratFuncHomOfTrans hXbar_nc r=IsLocalRing.residue D.1 ⟨baseHomX C K r,hD r⟩:=by
  intro r
  obtain⟨a,b,hb,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
  have hpoly:∀p:C[X],
    ratFuncHomOfTrans hXbar_nc (algebraMap C[X] (RatFunc C) p) =
     IsLocalRing.residue D.1 ⟨baseHomX C K (algebraMap C[X] (RatFunc C) p),hD _⟩:=fun p=>by
   rw[ratFuncHomOfTrans_algebraMap_poly hXbar_nc]
   induction p using Polynomial.induction_on' with
   | add f g hf hg=>
    rw[map_add,hf,hg, ←map_add]
    congr 1;apply Subtype.ext
    change baseHomX C K (algebraMap C[X] (RatFunc C) f)+baseHomX C K (algebraMap C[X] (RatFunc C) g) =
     baseHomX C K (algebraMap C[X] (RatFunc C) (f+g))
    rw[map_add,map_add]
   | monomial n c=>
    rw[Polynomial.aeval_monomial]
    have h1:baseHomX C K (algebraMap C[X] (RatFunc C) (Polynomial.monomial n c)) =
      algebraMap C K c*Xk^n:=by
     rw[baseHomX_poly,Polynomial.aeval_monomial]
    have hsub_eq:(⟨baseHomX C K (algebraMap C[X] (RatFunc C) (Polynomial.monomial n c)),hD _⟩:D.1) =
      algebraMap C D.1 c*⟨Xk,hXk_in⟩^n:=Subtype.ext h1
    rw[hsub_eq,map_mul,map_pow];rfl
  have hb_ne0:(algebraMap C[X] (RatFunc C) b:RatFunc C)≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (nonZeroDivisors.ne_zero hb)
  have hfb_ne0:IsLocalRing.residue D.1 ⟨baseHomX C K (algebraMap C[X] (RatFunc C) b),hD _⟩≠0:=by
   rw[←hpoly b]
   exact(map_ne_zero_iff (ratFuncHomOfTrans hXbar_nc) (ratFuncHomOfTrans hXbar_nc).injective).mpr hb_ne0
  rw[map_div₀,hpoly a,hpoly b,div_eq_iff hfb_ne0, ←map_mul]
  congr 1;apply Subtype.ext
  have hbK:baseHomX C K (algebraMap C[X] (RatFunc C) b)≠0:=
   (map_ne_zero_iff (baseHomX C K) (baseHomX C K).injective).mpr hb_ne0
  change baseHomX C K (algebraMap C[X] (RatFunc C) a) =
   baseHomX C K (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b) *
    baseHomX C K (algebraMap C[X] (RatFunc C) b)
  rw[map_div₀,div_mul_cancel₀ _ hbK]
 have hsub_iff:∀x:K,x∈D.1↔
   CurveRR7000.Place.val (RatFunc C) (FiberX C K) v (toFX C K x)≤1:=fun x=>by
  change x∈dvrValuationSubring D.1↔_
  rw[hsub];rfl
 cases hv:v with
 | inl v₀=>
  rw[hv] at hsub_iff
  let eR:=dedekindQuotientEquivDvrResidue v₀ (toFX C K) D.1 hsub_iff
  let eLin:(CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal) ≃ₗ[RatFunc C] LxOf hXbar_nc:=
   { toFun:=fun q=>(eR q:LxOf hXbar_nc)
     invFun:=fun y=>eR.symm y
     left_inv:=eR.symm_apply_apply
     right_inv:=eR.apply_symm_apply
     map_add':=fun x y=>eR.map_add x y
     map_smul':=fun r q=>by
      obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
      rw[RingHom.id_apply,Algebra.smul_def]
      have h1:algebraMap (RatFunc C) (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal) r =
        Ideal.Quotient.mk v₀.asIdeal (algebraMap (RatFunc C) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) r):=rfl
      rw[h1,eR.map_mul]
      have hmk:eR (Ideal.Quotient.mk v₀.asIdeal (algebraMap (RatFunc C) _ r)) =
        IsLocalRing.residue D.1 ⟨baseHomX C K r,hD r⟩:=
       dedekindQuotientEquivDvrResidue_mk_eq v₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_fin_base r)
      change eR (Ideal.Quotient.mk v₀.asIdeal (algebraMap (RatFunc C) _ r)) *
        (eR (Ideal.Quotient.mk v₀.asIdeal a):L) =
       ratFuncHomOfTrans hXbar_nc r*(eR (Ideal.Quotient.mk v₀.asIdeal a):L)
      rw[hmk,hRF_agree r] }
  exact eLin.finrank_eq.symm
 | inr w₀=>
  rw[hv] at hsub_iff
  let eR:=dedekindQuotientEquivDvrResidue w₀ (toFX C K) D.1 hsub_iff
  let eLin:(CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal) ≃ₗ[RatFunc C] LxOf hXbar_nc:=
   { toFun:=fun q=>(eR q:LxOf hXbar_nc)
     invFun:=fun y=>eR.symm y
     left_inv:=eR.symm_apply_apply
     right_inv:=eR.apply_symm_apply
     map_add':=fun x y=>eR.map_add x y
     map_smul':=fun r q=>by
      obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
      rw[RingHom.id_apply,Algebra.smul_def]
      have h1:algebraMap (RatFunc C) (CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal) r =
        Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) (CurveRR7000.O_inf (RatFunc C) (FiberX C K)) r):=rfl
      rw[h1,eR.map_mul]
      have hmk:eR (Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) _ r)) =
        IsLocalRing.residue D.1 ⟨baseHomX C K r,hD r⟩:=
       dedekindQuotientEquivDvrResidue_mk_eq w₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_inf_base r)
      change eR (Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) _ r)) *
        (eR (Ideal.Quotient.mk w₀.asIdeal a):L) =
       ratFuncHomOfTrans hXbar_nc r*(eR (Ideal.Quotient.mk w₀.asIdeal a):L)
      rw[hmk,hRF_agree r] }
  exact eLin.finrank_eq.symm
theorem inter_div_poleDivX_eq_curve_deg(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (E:S.Div)(E_curve:CurveRR7000.Divisor (RatFunc C) (FiberX C K))
  (hmatch:∀(D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D),
   E D=E_curve (horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩)):
  inter S E (poleDivX S)=CurveRR7000.Divisor.deg (RatFunc C) (FiberX C K) E_curve:=by
 classical
 set Xk:=algebraMap (K0Field C) K (K0Field.X0 C)
 have hXk_nc:Xk∉Set.range (algebraMap C K):=Xk_notMem_range
 let e:=horizPrimeDivEquivPlace S hnoX
 have hvert_zero:∀D:S.toProjModel.PrimeDiv, ¬ IsHorizX S D →
   inter S (poleDivX S) (Finsupp.single D 1)=0:=by
  intro D hnot
  rw[isHorizX_iff] at hnot
  rw[←poleDiv_X0_eq S]
  refine inter_poleDiv_single_vertical_eq_zero S hXk_nc hnoX ?_
  by_cases hX0:S.ordVal D Xk=0
  · have hEx:∃c:C,S.ordVal D (Xk-algebraMap C K c)≠0:=by
     by_contra hall;push Not at hall;exact hnot ⟨hX0,hall⟩
    obtain⟨c,hc⟩:=hEx
    right;refine⟨c, ?_⟩
    have hXk0:Xk≠0:=fun h0=>hXk_nc ⟨0,by rw[map_zero,h0]⟩
    have hsub0:Xk-algebraMap C K c≠0:=fun h0=>hXk_nc ⟨c,(sub_eq_zero.mp h0).symm⟩
    have hnn:0≤S.ordVal D (Xk-algebraMap C K c):=
     (dvrOrd_nonneg_iff D.1 hsub0).mpr (D.1.sub_mem ((dvrOrd_nonneg_iff D.1 hXk0).mp hX0.ge) (D.1.algebraMap_mem c))
    omega
  · by_cases hlt:S.ordVal D Xk<0
    · exact Or.inl hlt
    · right;refine⟨0, ?_⟩;simp only[map_zero,sub_zero];omega
 have hLHS:inter S E (poleDivX S) =
   ∑D∈E.support,E D*inter S (poleDivX S) (Finsupp.single D 1):=by
  conv_lhs=>rw[←Finsupp.sum_single E]
  rw[Finsupp.sum,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun D _=> ?_
  rw[show Finsupp.single D (E D)=(E D)•Finsupp.single D 1 by
   rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,LinearMap.smul_apply,smul_eq_mul,
   inter_comm]
 rw[hLHS]
 let S_horiz:Finset S.toProjModel.PrimeDiv:=E.support.filter (fun D=>IsHorizX S D)
 have hfilt: ∑D∈E.support,E D*inter S (poleDivX S) (Finsupp.single D 1) =
   ∑D∈S_horiz,E D*inter S (poleDivX S) (Finsupp.single D 1):=by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun D hD hnot=> ?_
  have hnH:¬ IsHorizX S D:=fun hH=>hnot (Finset.mem_filter.mpr ⟨hD,hH⟩)
  rw[hvert_zero D hnH,mul_zero]
 rw[hfilt]
 obtain⟨w_dummy⟩:=CurveRR7000.exists_inftyPlace (RatFunc C) (FiberX C K)
 have hbij: ∑D∈S_horiz,E D*inter S (poleDivX S) (Finsupp.single D 1) =
   ∑v∈E_curve.support,E_curve v*(CurveRR7000.Place.deg (RatFunc C) (FiberX C K) v:ℤ):=by
  refine Finset.sum_nbij'
   (fun D=>if hD:IsHorizX S D then e ⟨D,hD⟩ else Sum.inr w_dummy)
   (fun v=>(e.symm v).1) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    have hH:IsHorizX S D:=(Finset.mem_filter.mp hD).2
    rw[dite_eq_left hH,Finsupp.mem_support_iff, ←hmatch D hH]
    exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hD).1
  · intro v hv
    refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,(e.symm v).2⟩
    rw[hmatch (e.symm v).1 (e.symm v).2,Equiv.apply_symm_apply]
    exact Finsupp.mem_support_iff.mp hv
  · intro D hD
    have hH:IsHorizX S D:=(Finset.mem_filter.mp hD).2
    rw[dite_eq_left hH,Equiv.symm_apply_apply]
  · intro v _
    rw[dite_eq_left (e.symm v).2,Equiv.apply_symm_apply]
  · intro D hD
    have hH:IsHorizX S D:=(Finset.mem_filter.mp hD).2
    rw[dite_eq_left hH,hmatch D hH,inter_poleDivX_single_horiz_eq_place_deg S hnoX D hH]
 rw[hbij];rfl
theorem inter_poleDivX_poleDivZ(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C))):
  inter S (poleDivX S) (poleDivZ S)=(Module.finrank (K0Field C) K:ℤ):=by
 rw[inter_comm,inter_div_poleDivX_eq_curve_deg S hnoX (poleDivZ S)
   (CurveRR7000.poleDivX (RatFunc C) (FiberX C K))]
 · rw[CurveRR7000.deg_poleDivX (RatFunc C) (FiberX C K),FiberX.finrank_eq C K]
 · intro D hD
   have hord:=horizPrimeDivEquivPlace_ord S hnoX ⟨D,hD⟩ (algebraMap (K0Field C) K (K0Field.z0 C))
   rw[poleDivZ_apply,hord]
   have hzk_eq:toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)) =
     algebraMap (RatFunc (RatFunc C)) (FiberX C K) (RatFunc.X:RatFunc (RatFunc C)):=
    (FiberX.algebraMap_curve_X C K).symm
   have hzk0:toFX C K (algebraMap (K0Field C) K (K0Field.z0 C))≠0:=by
    rw[hzk_eq]
    exact(map_ne_zero_iff (algebraMap (RatFunc (RatFunc C)) (FiberX C K))
     (algebraMap (RatFunc (RatFunc C)) (FiberX C K)).injective).mpr RatFunc.X_ne_zero
   cases hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩ with
   | inl v₀=>
    rw[CurveRR7000.poleDivX_inl (RatFunc C) (FiberX C K) v₀]
    have hle1:v₀.valuation (FiberX C K) (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)))≤1:=by
     rw[hzk_eq]
     change v₀.valuation (FiberX C K)
      (algebraMap (Polynomial (RatFunc C)) (FiberX C K) Polynomial.X)≤1
     rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
      (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
     exact v₀.valuation_le_one _
    have hge0:0≤CurveRR7000.Place.ord (RatFunc C) (FiberX C K) (Sum.inl v₀)
      (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C))):=by
     have h1:=(CurveRR7000.Place.val_le_exp_iff (RatFunc C) (FiberX C K) (Sum.inl v₀) hzk0 0).mp
      (by simpa[CurveRR7000.Place.val] using hle1)
     omega
    exact max_eq_left (by omega)
   | inr w₀=>
    rw[CurveRR7000.poleDivX_inr (RatFunc C) (FiberX C K) w₀]
    have:=CurveRR7000.inftyPlace_liesOver (RatFunc C) (FiberX C K) w₀
    have hval_inv:w₀.valuation (FiberX C K) (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)))⁻¹ =
      WithZero.exp (-(w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)):ℤ)):=by
     have hxinv:(toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)))⁻¹ =
       algebraMap (CurveRR7000.InftyRing (RatFunc C)) (FiberX C K) (CurveRR7000.tInv (RatFunc C)):=by
      rw[hzk_eq,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing (RatFunc C))
       (RatFunc (RatFunc C)) (FiberX C K)]
      change (algebraMap (RatFunc (RatFunc C)) (FiberX C K) RatFunc.X)⁻¹ =
       algebraMap (RatFunc (RatFunc C)) (FiberX C K) (RatFunc.X:RatFunc (RatFunc C))⁻¹
      rw[map_inv₀]
     rw[hxinv,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing (RatFunc C))
       (RatFunc (RatFunc C)) (FiberX C K),
      ←IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
       (A:=CurveRR7000.InftyRing (RatFunc C)) (K:=RatFunc (RatFunc C)) (L:=FiberX C K)
       (CurveRR7000.inftyMaxIdeal (RatFunc C)) w₀,
      CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal]
     change CurveRR7000.inftyVal (RatFunc C) (RatFunc.X:RatFunc (RatFunc C))⁻¹ ^
      w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C))=_
     rw[CurveRR7000.inftyVal_X_inv, ←WithZero.exp_nsmul];simp
    have hval_z:w₀.valuation (FiberX C K) (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C))) =
      WithZero.exp (w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)):ℤ):=by
     have h1:(w₀.valuation (FiberX C K) (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C))))⁻¹ =
       WithZero.exp (-(w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)):ℤ)):=by
      rw[←map_inv₀,hval_inv]
     have h2:=congr_arg Inv.inv h1
     rw[inv_inv, ←WithZero.exp_neg,neg_neg] at h2;exact h2
    have hord_z:CurveRR7000.Place.ord (RatFunc C) (FiberX C K) (Sum.inr w₀)
      (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C))) =
      -(w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)):ℤ):=by
     unfold CurveRR7000.Place.ord;rw[ite_eq_right hzk0]
     change -WithZero.log (w₀.valuation (FiberX C K) _)=_
     rw[hval_z,WithZero.log_exp]
    rw[hord_z,neg_neg];exact max_eq_right (Nat.cast_nonneg _)
end HorizontalPlaces
section HorizontalDifferent
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma exists_ordVal_der_lower_bound(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  (D_op:Derivation C K K):
  ∃M:ℤ, ∀y:D.1,D_op y.1≠0→M≤S.ordVal D (D_op y.1):=by
 obtain⟨j,p,hp,_,_,hD_eq⟩:=D.2
 have:Algebra.FiniteType C (S.affineChart j):=S.affineChart_finiteType j
 have:IsFractionRing (S.affineChart j) K:=S.affineChart_isFractionRing j
 obtain⟨c,hc0,hc_pres,_⟩:=exists_chart_der_denom (S.affineChart j) D_op D_op
 have hcK:c.1≠0:=fun h0=>hc0 (Subtype.ext h0)
 refine⟨-S.ordVal D c.1,fun y hDy0=> ?_⟩
 have hy_loc:y.1∈locSubalgebra (S.affineChart j) p:=(SetLike.ext_iff.mp hD_eq y.1).mp y.2
 have hmem_loc:c.1*D_op y.1∈locSubalgebra (S.affineChart j) p:=
  mul_der_mem_locSubalgebra (p:=p) hc_pres hy_loc
 have hmem_D:c.1*D_op y.1∈D.1:=(SetLike.ext_iff.mp hD_eq _).mpr hmem_loc
 have hnn:0≤S.ordVal D (c.1*D_op y.1):=
  (dvrOrd_nonneg_iff D.1 (mul_ne_zero hcK hDy0)).mpr hmem_D
 rw[ordVal_mul S D hcK hDy0] at hnn
 omega
lemma isSeparable_of_finrank_lt_char{E L:Type*} [Field E][Field L][Algebra E L]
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
lemma polyCoeffDer_ne_zero_of_irreducible_of_derivative_eq_zero
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)(hp_deriv:p.derivative=0):
  polyCoeffDer (derRatFuncX C) p≠0:=by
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
  have hdk:derRatFuncX C (p.coeff k)=0:=by
   rw[←coeff_polyCoeffDer,hpc0,Polynomial.coeff_zero]
  exact(derRatFuncX_eq_zero_dichotomy hdk).2 q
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
theorem ordVal_jac_of_tame_dvr (S : SmoothProjSurface C K)
    {P : S.toProjModel.ClosedPt} {D : S.toProjModel.PrimeDiv} (hPD : P.onDiv D)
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
    {k : ℤ} (hD₂_t₀_ne0 : D₂ t₀.1 ≠ 0) (hD₂_t₀_ord : S.ordVal D (D₂ t₀.1) = k) :
    S.ordVal D (jac (C := C) u₀.1 v₀.1) = k - ((e : ℤ) - 1) := by
  classical
  let ιED : E →+* D.1 := E.subtype.codRestrict D.1.toSubring (fun x => hE_D x.1 x.2)
  let : Algebra E D.1 := ιED.toAlgebra
  let : Algebra E (IsLocalRing.ResidueField D.1) := ((IsLocalRing.residue D.1).comp ιED).toAlgebra
  have : Algebra.IsSeparable E (IsLocalRing.ResidueField D.1) := hsep_res
  let : Algebra C E := ((algebraMap C K).codRestrict E.toSubring hC_E).toAlgebra
  have : IsScalarTower C E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπK : π.1 ≠ 0 := fun h0 => hπ0 (Subtype.ext h0)
  have hπ_ord : S.ordVal D π.1 = 1 := ordVal_of_irreducible S D hπ
  have hmax_π : maximalIdeal D.1 = Ideal.span ({π} : Set D.1) := maximalIdeal_eq_span_irreducible hπ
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
  have hadd_lt : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → S.ordVal D a < S.ordVal D b →
      a + b ≠ 0 ∧ S.ordVal D (a + b) = S.ordVal D a := by
    intro a b ha hb hlt
    have hab : a + b ≠ 0 := fun h0 => by
      have heq : a = -b := eq_neg_of_add_eq_zero_left h0
      rw [heq, ordVal_neg] at hlt; omega
    have hge : S.ordVal D a ≤ S.ordVal D (a + b) := by
      have := dvrOrd_add_ge_min D.1 ha hb hab
      change min (S.ordVal D a) (S.ordVal D b) ≤ S.ordVal D (a + b) at this
      rw [min_eq_left hlt.le] at this; exact this
    have hle : S.ordVal D (a + b) ≤ S.ordVal D a := by
      by_contra hgt; push Not at hgt
      have h1 := dvrOrd_add_ge_min D.1 hab (neg_ne_zero.mpr hb) (by simp [ha])
      change min (S.ordVal D (a + b)) (S.ordVal D (-b)) ≤ S.ordVal D (a + b + -b) at h1
      rw [ordVal_neg, add_neg_cancel_right] at h1
      have hmin : S.ordVal D a < min (S.ordVal D (a + b)) (S.ordVal D b) := lt_min hgt hlt
      omega
    exact ⟨hab, le_antisymm hle hge⟩
  have hex_min : ∀ (D_op : Derivation C K K),
      (∃ M : ℤ, ∀ y : D.1, D_op y.1 ≠ 0 → M ≤ S.ordVal D (D_op y.1)) →
      (∃ y : D.1, D_op y.1 ≠ 0) →
      ∃ y₀ : D.1, D_op y₀.1 ≠ 0 ∧ ∀ y : D.1, D_op y.1 ≠ 0 → S.ordVal D (D_op y₀.1) ≤ S.ordVal D (D_op y.1) := by
    intro D_op ⟨M, hM⟩ ⟨y₁, hy₁⟩
    let S_nat : Set ℕ := { n : ℕ | ∃ y : D.1, D_op y.1 ≠ 0 ∧ (S.ordVal D (D_op y.1) - M).toNat = n }
    have hne : S_nat.Nonempty := ⟨(S.ordVal D (D_op y₁.1) - M).toNat, y₁, hy₁, rfl⟩
    obtain ⟨y₀, hy₀, hmin_eq⟩ := Nat.sInf_mem hne
    refine ⟨y₀, hy₀, fun y hy => ?_⟩
    have hle_nat : sInf S_nat ≤ (S.ordVal D (D_op y.1) - M).toNat :=
      Nat.sInf_le ⟨y, hy, rfl⟩
    have h1 := hM y₀ hy₀
    have h2 := hM y hy
    omega
  have hder_aeval_E : ∀ (D_op : Derivation C K K) (D_E : Derivation C E E),
      (∀ a : E, D_op a.1 = (D_E a).1) →
      ∀ (q : Polynomial E) (y : D.1),
        D_op (Polynomial.aeval (R := E) y q).1 =
          (Polynomial.aeval (R := E) y (polyCoeffDer D_E q)).1 +
          (Polynomial.aeval (R := E) y q.derivative).1 * D_op y.1 := by
    intro D_op D_E hDE q y
    have h1 := derivation_aeval_eq (C := C) (A := E) (B := K) D_E D_op hDE q y.1
    have hcomm : ∀ (f : Polynomial E), (Polynomial.aeval (R := E) y f).1 = Polynomial.aeval (R := E) y.1 f := fun f => by
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add, Subalgebra.coe_add, h₁, h₂]
      | monomial n a => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]; rfl
    rw [hcomm q, hcomm (polyCoeffDer D_E q), hcomm q.derivative]
    exact h1
  obtain ⟨M₁, hM₁⟩ := exists_ordVal_der_lower_bound S D D₁
  obtain ⟨M₂, hM₂⟩ := exists_ordVal_der_lower_bound S D D₂
  obtain ⟨y₂, hy₂_ne0, hy₂_min⟩ := hex_min D₂ ⟨M₂, hM₂⟩ ⟨t₀, hD₂_t₀_ne0⟩
  set m : ℤ := S.ordVal D (D₂ y₂.1)
  have hD₂_π : D₂ π.1 ≠ 0 ∧ S.ordVal D (D₂ π.1) = m := by
    obtain ⟨q, w, hqw, hdu⟩ := hlift_minpoly y₂
    have hDE0 : ∀ a : E, D₂ a.1 = ((0 : Derivation C E E) a).1 := fun a => hD₂_E a.1 a.2
    have hrel := hder_aeval_E D₂ 0 hDE0 q y₂
    have hpc0 : polyCoeffDer (0 : Derivation C E E) q = 0 := by ext i; rw [coeff_polyCoeffDer]; rfl
    rw [hpc0, map_zero, Subalgebra.coe_zero, zero_add, hqw, Subalgebra.coe_mul,
      D₂.leibniz, smul_eq_mul, smul_eq_mul] at hrel
    set d_unit : D.1 := Polynomial.aeval (R := E) y₂ q.derivative
    have hd0 : d_unit.1 ≠ 0 := fun h0 => hdu.ne_zero (Subtype.ext h0)
    have hd_ord : S.ordVal D d_unit.1 = 0 := (dvrOrd_eq_zero_iff_unit D.1 hd0).mpr ⟨d_unit.2, hdu⟩
    have hRHS_ne0 : d_unit.1 * D₂ y₂.1 ≠ 0 := mul_ne_zero hd0 hy₂_ne0
    have hRHS_ord : S.ordVal D (d_unit.1 * D₂ y₂.1) = m := by
      rw [ordVal_mul S D hd0 hy₂_ne0, hd_ord, zero_add]
    have hterm2_big : D₂ w.1 = 0 ∨ m + 1 ≤ S.ordVal D (π.1 * D₂ w.1) := by
      by_cases hw0 : D₂ w.1 = 0
      · exact Or.inl hw0
      · right; rw [ordVal_mul S D hπK hw0, hπ_ord]; have := hy₂_min w hw0; omega
    have hwDπ_ne0 : w.1 * D₂ π.1 ≠ 0 := by
      intro h0
      rw [h0, zero_add] at hrel
      rcases hterm2_big with hw0 | hbig
      · rw [hw0, mul_zero] at hrel; exact hRHS_ne0 hrel.symm
      · rw [hrel, hRHS_ord] at hbig; omega
    have hDπ_ne0 : D₂ π.1 ≠ 0 := right_ne_zero_of_mul hwDπ_ne0
    have hw_ne0 : w.1 ≠ 0 := left_ne_zero_of_mul hwDπ_ne0
    have hwDπ_le : S.ordVal D (w.1 * D₂ π.1) ≤ m := by
      by_contra hgt; push Not at hgt
      rcases hterm2_big with hw0 | hbig
      · rw [hw0, mul_zero, add_zero] at hrel; rw [hrel, hRHS_ord] at hgt; omega
      · have hπw0 : π.1 * D₂ w.1 ≠ 0 := mul_ne_zero hπK (fun h0 => by
          rw [h0, mul_zero, add_zero] at hrel; rw [hrel, hRHS_ord] at hgt; omega)
        have hge := dvrOrd_add_ge_min D.1 hwDπ_ne0 hπw0 (hrel.symm ▸ hRHS_ne0)
        change min (S.ordVal D (w.1 * D₂ π.1)) (S.ordVal D (π.1 * D₂ w.1)) ≤
          S.ordVal D (w.1 * D₂ π.1 + π.1 * D₂ w.1) at hge
        rw [hrel, hRHS_ord] at hge
        have hmin_gt : m < min (S.ordVal D (w.1 * D₂ π.1)) (S.ordVal D (π.1 * D₂ w.1)) :=
          lt_min hgt (by omega)
        omega
    have hw_nn : 0 ≤ S.ordVal D w.1 := (dvrOrd_nonneg_iff D.1 hw_ne0).mpr w.2
    rw [ordVal_mul S D hw_ne0 hDπ_ne0] at hwDπ_le
    exact ⟨hDπ_ne0, le_antisymm (by omega) (hy₂_min π hDπ_ne0)⟩
  have hm_eq : m = k - ((e : ℤ) - 1) := by
    have hDt₀ : D₂ t₀.1 = (u : D.1).1 * ((e : K) * (π.1 ^ (e - 1) * D₂ π.1)) +
        π.1 ^ e * D₂ (u : D.1).1 := by
      have ht_val : t₀.1 = (u : D.1).1 * π.1 ^ e := by rw [ht₀_eq]; rfl
      rw [ht_val, D₂.leibniz, D₂.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    have huK : (u : D.1).1 ≠ 0 := fun h0 => u.isUnit.ne_zero (Subtype.ext h0)
    have hu_ord : S.ordVal D (u : D.1).1 = 0 := (dvrOrd_eq_zero_iff_unit D.1 huK).mpr ⟨(u : D.1).2, u.isUnit⟩
    have he_ord : S.ordVal D ((e : ℕ) : K) = 0 := by
      have heC : ((e : ℕ) : C) ≠ 0 := fun h0 => he_tame (by
        have : algebraMap C K ((e : ℕ) : C) = ((e : ℕ) : K) := map_natCast _ _
        rw [← this, h0, map_zero])
      have h1 : ((e : ℕ) : K) = algebraMap C K ((e : ℕ) : C) := (map_natCast _ _).symm
      rw [h1]
      exact (dvrOrd_eq_zero_iff_unit D.1 (h1 ▸ he_tame)).mpr ⟨D.1.algebraMap_mem _,
        isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K ((e : ℕ) : C)⁻¹, D.1.algebraMap_mem _⟩,
          Subtype.ext (by change algebraMap C K ((e : ℕ) : C) * algebraMap C K ((e : ℕ) : C)⁻¹ = 1
                          rw [← map_mul, mul_inv_cancel₀ heC, map_one])⟩⟩
    set T1 : K := (u : D.1).1 * ((e : K) * (π.1 ^ (e - 1) * D₂ π.1))
    have hT1_ne0 : T1 ≠ 0 := mul_ne_zero huK (mul_ne_zero he_tame (mul_ne_zero (pow_ne_zero _ hπK) hD₂_π.1))
    have hT1_ord : S.ordVal D T1 = (e : ℤ) - 1 + m := by
      dsimp only [T1]
      rw [ordVal_mul S D huK (mul_ne_zero he_tame (mul_ne_zero (pow_ne_zero _ hπK) hD₂_π.1)),
        ordVal_mul S D he_tame (mul_ne_zero (pow_ne_zero _ hπK) hD₂_π.1),
        ordVal_mul S D (pow_ne_zero _ hπK) hD₂_π.1, ordVal_pow S D hπK (e - 1),
        hu_ord, he_ord, hπ_ord, hD₂_π.2, mul_one, zero_add, zero_add]
      have : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := Nat.cast_sub he_pos
      omega
    have hord_eq : S.ordVal D (D₂ t₀.1) = S.ordVal D T1 := by
      rw [hDt₀]
      by_cases hDu : D₂ (u : D.1).1 = 0
      · rw [hDu, mul_zero, add_zero]
      · have hT2_ne0 : π.1 ^ e * D₂ (u : D.1).1 ≠ 0 := mul_ne_zero (pow_ne_zero e hπK) hDu
        have hT2_ord : (e : ℤ) + m ≤ S.ordVal D (π.1 ^ e * D₂ (u : D.1).1) := by
          rw [ordVal_mul S D (pow_ne_zero e hπK) hDu, ordVal_pow S D hπK e, hπ_ord, mul_one]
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
  have hD₀_bdd : ∃ M₀ : ℤ, ∀ y : D.1, D₀ y.1 ≠ 0 → M₀ ≤ S.ordVal D (D₀ y.1) := by
    refine ⟨min M₁ (S.ordVal D c₀ + M₂), fun y hy0 => ?_⟩
    rw [hD₀_apply] at hy0 ⊢
    by_cases h1 : D₁ y.1 = 0
    · rw [h1, zero_sub] at hy0 ⊢
      have hc0 : c₀ ≠ 0 := left_ne_zero_of_mul (neg_ne_zero.mp hy0)
      have h2 : D₂ y.1 ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.mp hy0)
      rw [ordVal_neg, ordVal_mul S D hc0 h2]
      have := hM₂ y h2; omega
    · by_cases h2 : c₀ * D₂ y.1 = 0
      · rw [h2, sub_zero]; exact le_trans (min_le_left _ _) (hM₁ y h1)
      · have hc0 : c₀ ≠ 0 := left_ne_zero_of_mul h2
        have h2' : D₂ y.1 ≠ 0 := right_ne_zero_of_mul h2
        have hge := dvrOrd_add_ge_min D.1 h1 (neg_ne_zero.mpr h2) (by rwa [← sub_eq_add_neg])
        change min (S.ordVal D (D₁ y.1)) (S.ordVal D (-(c₀ * D₂ y.1))) ≤ S.ordVal D (D₁ y.1 + -(c₀ * D₂ y.1)) at hge
        rw [← sub_eq_add_neg, ordVal_neg, ordVal_mul S D hc0 h2'] at hge
        have hm1 := hM₁ y h1
        have hm2 := hM₂ y h2'
        omega
  have hD₀_mem : ∀ y : D.1, D₀ y.1 ∈ D.1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨y_bad, hy_bad⟩ := hnot
    have hy_bad_ne0 : D₀ y_bad.1 ≠ 0 := fun h0 => hy_bad (h0 ▸ D.1.zero_mem)
    obtain ⟨y₀, hy₀_ne0, hy₀_min⟩ := hex_min D₀ hD₀_bdd ⟨y_bad, hy_bad_ne0⟩
    have hm₀_neg : S.ordVal D (D₀ y₀.1) < 0 := by
      have hbad_neg : S.ordVal D (D₀ y_bad.1) < 0 := by
        by_contra hnn; push Not at hnn
        exact hy_bad ((dvrOrd_nonneg_iff D.1 hy_bad_ne0).mp hnn)
      have := hy₀_min y_bad hy_bad_ne0; omega
    obtain ⟨q, w, hqw, hdu⟩ := hlift_minpoly y₀
    have hrel := hder_aeval_E D₀ D₁_E (fun a => hD₀_E a.1 a.2) q y₀
    rw [hqw, Subalgebra.coe_mul, D₀.leibniz, smul_eq_mul, smul_eq_mul, hD₀_π, mul_zero, zero_add] at hrel
    set d_unit : D.1 := Polynomial.aeval (R := E) y₀ q.derivative
    set coeff_term : D.1 := Polynomial.aeval (R := E) y₀ (polyCoeffDer D₁_E q)
    have hd0 : d_unit.1 ≠ 0 := fun h0 => hdu.ne_zero (Subtype.ext h0)
    have hd_ord : S.ordVal D d_unit.1 = 0 := (dvrOrd_eq_zero_iff_unit D.1 hd0).mpr ⟨d_unit.2, hdu⟩
    have hT2_ne0 : d_unit.1 * D₀ y₀.1 ≠ 0 := mul_ne_zero hd0 hy₀_ne0
    have hT2_ord : S.ordVal D (d_unit.1 * D₀ y₀.1) = S.ordVal D (D₀ y₀.1) := by
      rw [ordVal_mul S D hd0 hy₀_ne0, hd_ord, zero_add]
    have hLHS_ne0_ord : coeff_term.1 + d_unit.1 * D₀ y₀.1 ≠ 0 ∧
        S.ordVal D (coeff_term.1 + d_unit.1 * D₀ y₀.1) = S.ordVal D (D₀ y₀.1) := by
      by_cases hc0 : coeff_term.1 = 0
      · rw [hc0, zero_add]; exact ⟨hT2_ne0, hT2_ord⟩
      · have hc_nn : 0 ≤ S.ordVal D coeff_term.1 := (dvrOrd_nonneg_iff D.1 hc0).mpr coeff_term.2
        have := hadd_lt hT2_ne0 hc0 (by omega)
        rw [add_comm] at this; exact ⟨this.1, this.2.trans hT2_ord⟩
    by_cases hDw : D₀ w.1 = 0
    · rw [hDw, mul_zero] at hrel; exact hLHS_ne0_ord.1 hrel.symm
    · have hRHS_ord : S.ordVal D (π.1 * D₀ w.1) = 1 + S.ordVal D (D₀ w.1) := by
        rw [ordVal_mul S D hπK hDw, hπ_ord]
      rw [hrel] at hRHS_ord
      have := hy₀_min w hDw
      omega
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ord : S.ordVal D ε = 0 := by
    rcases hε with rfl | rfl
    · exact ordVal_one S D
    · rw [ordVal_neg, ordVal_one]
  have hjac_D₀ : ∀ a b : K, ε * jac (C := C) a b = D₀ a * D₂ b - D₂ a * D₀ b := fun a b => by
    rw [← hjac_eq a b, hD₀_apply a, hD₀_apply b]; ring
  have hjac_ne0 : jac (C := C) u₀.1 v₀.1 ≠ 0 := (jac_params_ne_zero_and_div_mem S P hmax).1
  have hπ_z : S.ordVal D (π.1 ^ (-m)) = -m := by
    rw [ordVal_zpow S D hπK (-m), hπ_ord, mul_one]
  have hlower : m ≤ S.ordVal D (jac (C := C) u₀.1 v₀.1) := by
    have hu₀_D : u₀.1 ∈ D.1 := hPD u₀.2
    have hv₀_D : v₀.1 ∈ D.1 := hPD v₀.2
    have hscale : ∀ y : D.1, π.1 ^ (-m) * D₂ y.1 ∈ D.1 := fun y => by
      by_cases h0 : D₂ y.1 = 0
      · rw [h0, mul_zero]; exact D.1.zero_mem
      · refine (dvrOrd_nonneg_iff D.1 (mul_ne_zero (zpow_ne_zero (-m) hπK) h0)).mp ?_
        change 0 ≤ S.ordVal D (π.1 ^ (-m) * D₂ y.1)
        rw [ordVal_mul S D (zpow_ne_zero (-m) hπK) h0, hπ_z]
        have := hy₂_min y h0; omega
    have hprod_in : π.1 ^ (-m) * (ε * jac (C := C) u₀.1 v₀.1) ∈ D.1 := by
      rw [hjac_D₀]
      have heq : π.1 ^ (-m) * (D₀ u₀.1 * D₂ v₀.1 - D₂ u₀.1 * D₀ v₀.1) =
          D₀ u₀.1 * (π.1 ^ (-m) * D₂ v₀.1) - (π.1 ^ (-m) * D₂ u₀.1) * D₀ v₀.1 := by ring
      rw [heq]
      exact D.1.sub_mem
        (D.1.mul_mem (hD₀_mem ⟨u₀.1, hu₀_D⟩) (hscale ⟨v₀.1, hv₀_D⟩))
        (D.1.mul_mem (hscale ⟨u₀.1, hu₀_D⟩) (hD₀_mem ⟨v₀.1, hv₀_D⟩))
    have hnn := (dvrOrd_nonneg_iff D.1 (mul_ne_zero (zpow_ne_zero (-m) hπK) (mul_ne_zero hε0 hjac_ne0))).mpr hprod_in
    change 0 ≤ S.ordVal D (π.1 ^ (-m) * (ε * jac (C := C) u₀.1 v₀.1)) at hnn
    rw [ordVal_mul S D (zpow_ne_zero (-m) hπK) (mul_ne_zero hε0 hjac_ne0),
      ordVal_mul S D hε0 hjac_ne0, hπ_z, hε_ord, zero_add] at hnn
    omega
  have hupper : S.ordVal D (jac (C := C) u₀.1 v₀.1) ≤ m := by
    obtain ⟨x, hxE, hD₁x⟩ := hx_E
    have hD₂x : D₂ x = 0 := hD₂_E x hxE
    have hjac_xπ : ε * jac (C := C) x π.1 = D₂ π.1 := by
      rw [← hjac_eq x π.1, hD₁x, hD₂x, one_mul, zero_mul, sub_zero]
    have hne_xπ : jac (C := C) x π.1 ≠ 0 := fun h0 => hD₂_π.1 (by rw [← hjac_xπ, h0, mul_zero])
    have hle := ordVal_jac_params_le S hPD hmax (x := ⟨x, hE_D x hxE⟩) (y := π) hne_xπ
    dsimp only at hle
    have hord_xπ : S.ordVal D (jac (C := C) x π.1) = m := by
      have h1 := congr_arg (S.ordVal D) hjac_xπ
      rw [ordVal_mul S D hε0 hne_xπ, hε_ord, zero_add, hD₂_π.2] at h1
      exact h1
    omega
  rw [le_antisymm hupper hlower, hm_eq]
omit [IsAlgClosed C] in
lemma derX_and_derZ_baseHomX(r:RatFunc C):
  derX C K (baseHomX C K r)=baseHomX C K (derRatFuncX C r) ∧
  derZ C K (baseHomX C K r)=0:=by
 have hpoly:∀p:C[X],
   derX C K (baseHomX C K (algebraMap C[X] (RatFunc C) p)) =
    baseHomX C K (derRatFuncX C (algebraMap C[X] (RatFunc C) p)) ∧
   derZ C K (baseHomX C K (algebraMap C[X] (RatFunc C) p))=0:=fun p=>by
  rw[baseHomX_poly p,derRatFuncX_algebraMap_poly,baseHomX_poly]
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
      Derivation.leibniz_pow,derX_X0]
     cases n with
     | zero=>simp
     | succ k=>
      rw[Nat.add_sub_cancel,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
       map_mul,map_natCast]
      simp only[nsmul_eq_mul,smul_eq_mul,mul_one];ring
   · rw[Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
      Derivation.leibniz_pow,derZ_X0]
     simp
 obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 refine⟨?_, ?_⟩
 · rw[map_div₀,Derivation.leibniz_div,Derivation.leibniz_div,(hpoly a).1,(hpoly b).1]
   simp only[smul_eq_mul,map_mul,map_sub,map_pow,map_inv₀]
 · rw[map_div₀,Derivation.leibniz_div,(hpoly a).2,(hpoly b).2]
   simp
omit [IsAlgClosed C] in
lemma derZ_polyHomX(q:Polynomial (RatFunc C)):
  derZ C K (polyHomX C K q)=polyHomX C K q.derivative:=by
 induction q using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,Polynomial.derivative_add,map_add,hf,hg]
 | monomial n r=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow,
   map_mul,map_pow,polyHomX_C,polyHomX_X,Derivation.leibniz,(derX_and_derZ_baseHomX r).2,
   smul_eq_mul,smul_eq_mul,mul_zero,add_zero,Derivation.leibniz_pow,derZ_z0]
  cases n with
  | zero=>simp
  | succ k=>
   rw[Nat.add_sub_cancel,map_mul,map_pow,polyHomX_C,polyHomX_X,map_mul,map_natCast]
   simp only[nsmul_eq_mul,smul_eq_mul,mul_one];ring
omit [IsAlgClosed C] in
lemma derX_polyHomX(q:Polynomial (RatFunc C)):
  derX C K (polyHomX C K q)=polyHomX C K (polyCoeffDer (derRatFuncX C) q):=by
 induction q using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,map_add,hf,hg]
 | monomial n r=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial]
  have hpc:polyCoeffDer (derRatFuncX C) (Polynomial.C r*Polynomial.X^n) =
    Polynomial.C (derRatFuncX C r)*Polynomial.X^n:=by
   rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_X_pow_eq_monomial]
   ext i;rw[coeff_polyCoeffDer,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   by_cases h:n=i<;>simp[h]
  rw[hpc,map_mul (polyHomX C K),map_pow (polyHomX C K),map_mul (polyHomX C K),
   map_pow (polyHomX C K),polyHomX_C,polyHomX_C,polyHomX_X,
   Derivation.leibniz,Derivation.leibniz_pow,derX_z0,(derX_and_derZ_baseHomX r).1]
  simp[smul_eq_mul];ring
lemma derZ_and_derX_ratFuncZ(r:RatFunc C):
  derZ C K (ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K)) r) =
   ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K)) (derRatFuncX C r) ∧
  derX C K (ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K)) r)=0:=by
 let φz:=ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))
 have hpoly:∀p:C[X],
   derZ C K (φz (algebraMap C[X] (RatFunc C) p)) =
    φz (derRatFuncX C (algebraMap C[X] (RatFunc C) p)) ∧
   derX C K (φz (algebraMap C[X] (RatFunc C) p))=0:=fun p=>by
  rw[ratFuncHomOfTrans_algebraMap_poly,derRatFuncX_algebraMap_poly,ratFuncHomOfTrans_algebraMap_poly]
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
      Derivation.leibniz_pow,derZ_z0]
     cases n with
     | zero=>simp
     | succ k=>
      rw[Nat.add_sub_cancel,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
       map_mul,map_natCast]
      simp only[nsmul_eq_mul,smul_eq_mul,mul_one];ring
   · rw[Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
      Derivation.leibniz_pow,derX_z0]
     simp
 obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 refine⟨?_, ?_⟩
 · change derZ C K (φz (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b)) =
    φz (derRatFuncX C (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b))
   rw[map_div₀,Derivation.leibniz_div,Derivation.leibniz_div,(hpoly a).1,(hpoly b).1]
   simp only[smul_eq_mul,map_mul,map_sub,map_pow,map_inv₀]
 · change derX C K (φz (algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b))=0
   rw[map_div₀,Derivation.leibniz_div,(hpoly a).2,(hpoly b).2]
   simp
noncomputable def differentDiv(S:SmoothProjSurface C K):S.Div:=
 canonicalDiv S+(2:ℤ)•poleDivX S+(2:ℤ)•poleDivZ S
lemma differentDiv_apply(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):
  differentDiv S D=canonicalDiv S D+2*poleDivX S D+2*poleDivZ S D:=by
 simp[differentDiv,Finsupp.add_apply,Finsupp.smul_apply]
lemma differentDiv_nonneg(S:SmoothProjSurface C K):0≤differentDiv S:=
 effective_different_nonneg S
omit [IsAlgClosed C] [Algebra C K] [IsScalarTower C (K0Field C) K] in
private lemma ramification_mul_inertia_le(v:CurveRR7000.Place (RatFunc C) (FiberX C K)):
  match v with
  | Sum.inl v₀=>
    v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C)) *
     v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))≤Module.finrank (K0Field C) K
  | Sum.inr w₀=>
    w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)) *
     w₀.asIdeal.inertiaDeg (CurveRR7000.InftyRing (RatFunc C))≤Module.finrank (K0Field C) K:=by
 classical
 cases v with
 | inl v₀=>
  have hunder_ne:v₀.asIdeal.under (Polynomial (RatFunc C))≠ ⊥ := by
   intro hbot
   have:Algebra.IsIntegral (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)):=
    IsIntegralClosure.isIntegral_algebra (Polynomial (RatFunc C)) (FiberX C K)
   exact v₀.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
  let p:IsDedekindDomain.HeightOneSpectrum (Polynomial (RatFunc C)):=
   ⟨v₀.asIdeal.under (Polynomial (RatFunc C)),inferInstance,hunder_ne⟩
  have:v₀.asIdeal.LiesOver p.asIdeal:=⟨rfl⟩
  let:Fintype (p.asIdeal.primesOver (CurveRR7000.O_fin (RatFunc C) (FiberX C K))):=Fintype.ofFinite _
  rw[←FiberX.finrank_eq C K, ←CurveRR7000.finrank_O_fin (RatFunc C) (FiberX C K),
   ←Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (CurveRR7000.O_fin (RatFunc C) (FiberX C K))]
  exact Finset.single_le_sum
   (f:=fun Q:p.asIdeal.primesOver (CurveRR7000.O_fin (RatFunc C) (FiberX C K))=>
    Q.1.ramificationIdx (Polynomial (RatFunc C))*Q.1.inertiaDeg (Polynomial (RatFunc C)))
   (fun _ _=>Nat.zero_le _) (Finset.mem_univ ⟨v₀.asIdeal,v₀.isPrime,inferInstance⟩)
 | inr w₀=>
  have:=CurveRR7000.inftyPlace_liesOver (RatFunc C) (FiberX C K) w₀
  let:Fintype ((CurveRR7000.inftyMaxIdeal (RatFunc C)).asIdeal.primesOver
   (CurveRR7000.O_inf (RatFunc C) (FiberX C K))):=Fintype.ofFinite _
  rw[←FiberX.finrank_eq C K, ←CurveRR7000.finrank_O_inf (RatFunc C) (FiberX C K),
   ←Ideal.sum_ramification_inertia_eq_finrank (CurveRR7000.inftyMaxIdeal (RatFunc C)).asIdeal
    (CurveRR7000.O_inf (RatFunc C) (FiberX C K))]
  exact Finset.single_le_sum
   (f:=fun Q:(CurveRR7000.inftyMaxIdeal (RatFunc C)).asIdeal.primesOver
     (CurveRR7000.O_inf (RatFunc C) (FiberX C K))=>
    Q.1.ramificationIdx (CurveRR7000.InftyRing (RatFunc C)) *
     Q.1.inertiaDeg (CurveRR7000.InftyRing (RatFunc C)))
   (fun _ _=>Nat.zero_le _) (Finset.mem_univ ⟨w₀.asIdeal,w₀.isPrime,inferInstance⟩)
omit [IsAlgClosed C] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
 [Algebra.IsSeparable (K0Field C) K] in
private lemma cast_nat_ne_zero_of_tame
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  {e:ℕ}(he_pos:1≤e)(he_le:e≤Module.finrank (K0Field C) K):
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
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma exists_unit_mul_pow_of_ordVal(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {π:D.1}(hπ:Irreducible π){t₀:D.1}{e:ℕ}
  (ht₀0:t₀≠0)(hord:S.ordVal D t₀.1=(e:ℤ)):
  ∃u:D.1ˣ,t₀=(u:D.1)*π^e:=by
 obtain⟨m,u,hu⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht₀0 hπ
 have hπ_ord:S.ordVal D π.1=1:=ordVal_of_irreducible S D hπ
 have huK:(u:D.1).1≠0:=fun h0=>u.isUnit.ne_zero (Subtype.ext h0)
 have hπK:π.1≠0:=fun h0=>hπ.ne_zero (Subtype.ext h0)
 have hu_ord:S.ordVal D (u:D.1).1=0:=(dvrOrd_eq_zero_iff_unit D.1 huK).mpr ⟨(u:D.1).2,u.isUnit⟩
 have hm_eq:S.ordVal D t₀.1=(m:ℤ):=by
  have ht_val:t₀.1=(u:D.1).1*π.1^m:=by rw[hu];rfl
  rw[ht_val,ordVal_mul S D huK (pow_ne_zero m hπK),hu_ord,
   ordVal_pow S D hπK m,hπ_ord,mul_one,zero_add]
 have hme:m=e:=by omega
 subst hme
 exact⟨u,hu⟩
private lemma differentDiv_apply_horiz_inf(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (w₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_inf (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inr w₀):
  differentDiv S D=(CurveRR7000.Place.ramificationIdx (RatFunc C) (FiberX C K) (Sum.inr w₀):ℤ)-1:=by
 let E:Subfield K:=(baseHomX C K).fieldRange
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>
  ⟨algebraMap C (RatFunc C) c,baseHomX_C c⟩
 have hE_D:∀a∈E,a∈D.1:=by rintro _ ⟨r,rfl⟩;exact hD r
 have hD₂_E:∀a∈E,derZ C K a=0:=by rintro _ ⟨r,rfl⟩;exact(derX_and_derZ_baseHomX r).2
 have hD₁_E:∀a∈E,derX C K a∈E:=by
  rintro _ ⟨r,rfl⟩;exact⟨derRatFuncX C r,(derX_and_derZ_baseHomX r).1.symm⟩
 have hx_E:∃x∈E,derX C K x=1:=
  ⟨algebraMap (K0Field C) K (K0Field.X0 C),⟨RatFunc.X,baseHomX_X⟩,derX_X0⟩
 have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
 rw[hv] at hsub
 have hef_le:=ramification_mul_inertia_le (C:=C) (K:=K) (Sum.inr w₀)
 dsimp only at hef_le
 set e:=w₀.asIdeal.ramificationIdx (CurveRR7000.InftyRing (RatFunc C))
 set f:=w₀.asIdeal.inertiaDeg (CurveRR7000.InftyRing (RatFunc C))
 have he_pos:1≤e:=CurveRR7000.Place.ramificationIdx_pos (RatFunc C) (FiberX C K) (Sum.inr w₀)
 have hf_pos:1≤f:=Ideal.inertiaDeg_pos w₀.asIdeal (CurveRR7000.InftyRing (RatFunc C))
 have he_le:e≤Module.finrank (K0Field C) K:=le_trans (Nat.le_mul_of_pos_right e hf_pos) hef_le
 have hf_le:f≤Module.finrank (K0Field C) K:=le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
 have hsep_res:
   let _:Algebra E (IsLocalRing.ResidueField D.1):=
    ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
   Algebra.IsSeparable E (IsLocalRing.ResidueField D.1):=by
  let:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  have hsub_iff:∀z:K,z∈D.1↔w₀.valuation (FiberX C K) (toFX C K z)≤1:=fun z=>by
   change z∈dvrValuationSubring D.1↔_;rw[hsub];rfl
  let eQ:=dedekindQuotientEquivDvrResidue w₀ (toFX C K) D.1 hsub_iff
  let eRF:RatFunc C ≃+* E:=RingEquiv.ofBijective
   ((baseHomX C K).codRestrict E.toSubring (fun r=>⟨r,rfl⟩))
   ⟨fun r₁ r₂ h=>(baseHomX C K).injective (congr_arg Subtype.val h),
    fun ⟨_,⟨r,hr⟩⟩=>⟨r,Subtype.ext hr⟩⟩
  have:FiniteDimensional (RatFunc C) (CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal):=
   CurveRR7000.Place.finiteDimensional_residue (RatFunc C) (FiberX C K) (Sum.inr w₀)
  have hdeg_f:Module.finrank (RatFunc C) (CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal)=f:=
   CurveRR7000.Place.deg_inr (RatFunc C) (FiberX C K) w₀
  have:w₀.asIdeal.IsMaximal:=w₀.isMaximal
  let:Field (CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal):=Ideal.Quotient.field w₀.asIdeal
  have heQ_smul:∀(r:RatFunc C) (q:CurveRR7000.O_inf (RatFunc C) (FiberX C K) ⧸ w₀.asIdeal),
    eQ (r•q)=(eRF r)•(eQ q):=fun r q=>by
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective q
   rw[Algebra.smul_def,Algebra.smul_def]
   change eQ (Ideal.Quotient.mk w₀.asIdeal (algebraMap (RatFunc C) _ r)*Ideal.Quotient.mk w₀.asIdeal a) =
    IsLocalRing.residue D.1 ⟨baseHomX C K r,hD r⟩*eQ (Ideal.Quotient.mk w₀.asIdeal a)
   rw[eQ.map_mul]
   exact congr_arg (· * eQ (Ideal.Quotient.mk w₀.asIdeal a))
    (dedekindQuotientEquivDvrResidue_mk_eq w₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_inf_base r))
  obtain⟨hfinE,hfin_eq⟩:=finrank_eq_of_semilinear_ringEquiv eRF eQ heQ_smul
  rw[hdeg_f] at hfin_eq
  have hcharE:ringChar E=ringChar C:=by
   have:CharP E (ringChar C):=
    (RingHom.charP_iff_charP ((algebraMap C K).codRestrict E.toSubring hC_E) (ringChar C)).mp (ringChar.charP C)
   exact ringChar.eq E (ringChar C)
  exact isSeparable_of_finrank_lt_char (by rw[hcharE,hfin_eq];rcases htame with h0 | hlt;exact Or.inl h0;exact Or.inr (lt_of_le_of_lt hf_le hlt))
 set zk:=algebraMap (K0Field C) K (K0Field.z0 C)
 have hzk0:zk≠0:=fun h0=>zk_notMem_range (C:=C) (K:=K) ⟨0,by rw[map_zero];exact h0.symm⟩
 have hord_zinv:S.ordVal D zk⁻¹=(e:ℤ):=by
  rw[horizPrimeDivEquivPlace_ord S hnoX ⟨D,hD⟩ zk⁻¹,hv]
  have:=CurveRR7000.inftyPlace_liesOver (RatFunc C) (FiberX C K) w₀
  have hzk_eq:toFX C K zk=algebraMap (RatFunc (RatFunc C)) (FiberX C K) RatFunc.X:=
   (FiberX.algebraMap_curve_X C K).symm
  have hval_inv:w₀.valuation (FiberX C K) (toFX C K zk⁻¹)=WithZero.exp (-(e:ℤ)):=by
   have hxinv:toFX C K zk⁻¹ =
     algebraMap (CurveRR7000.InftyRing (RatFunc C)) (FiberX C K) (CurveRR7000.tInv (RatFunc C)):=by
    rw[map_inv₀,hzk_eq,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing (RatFunc C))
     (RatFunc (RatFunc C)) (FiberX C K)]
    change (algebraMap (RatFunc (RatFunc C)) (FiberX C K) RatFunc.X)⁻¹ =
     algebraMap (RatFunc (RatFunc C)) (FiberX C K) (RatFunc.X:RatFunc (RatFunc C))⁻¹
    rw[map_inv₀]
   rw[hxinv,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing (RatFunc C))
     (RatFunc (RatFunc C)) (FiberX C K),
    ←IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
     (A:=CurveRR7000.InftyRing (RatFunc C)) (K:=RatFunc (RatFunc C)) (L:=FiberX C K)
     (CurveRR7000.inftyMaxIdeal (RatFunc C)) w₀,
    CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal]
   change CurveRR7000.inftyVal (RatFunc C) (RatFunc.X:RatFunc (RatFunc C))⁻¹^e=_
   rw[CurveRR7000.inftyVal_X_inv, ←WithZero.exp_nsmul];simp
  have hzinvF:toFX C K zk⁻¹≠0:=
   (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr (inv_ne_zero hzk0)
  unfold CurveRR7000.Place.ord;rw[ite_eq_right hzinvF]
  change -WithZero.log (w₀.valuation (FiberX C K) (toFX C K zk⁻¹))=_
  rw[hval_inv,WithZero.log_exp,neg_neg]
 have hzinv_in:zk⁻¹∈D.1:=(dvrOrd_nonneg_iff D.1 (inv_ne_zero hzk0)).mp (by
  change 0≤S.ordVal D zk⁻¹;omega)
 let t₀:D.1:=⟨zk⁻¹,hzinv_in⟩
 have ht₀0:t₀≠0:=fun h0=>inv_ne_zero hzk0 (congr_arg Subtype.val h0)
 obtain⟨π,hπ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
 obtain⟨u,hu_eq⟩:=exists_unit_mul_pow_of_ordVal S D hπ ht₀0 hord_zinv
 have hD₂_t₀:derZ C K t₀.1= -(zk⁻¹^2):=by
  change derZ C K zk⁻¹=_
  rw[Derivation.leibniz_inv,derZ_z0,smul_eq_mul,mul_one]
 have hD₂_t₀_ne0:derZ C K t₀.1≠0:=by rw[hD₂_t₀];exact neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hzk0))
 have hD₂_t₀_ord:S.ordVal D (derZ C K t₀.1)=2*(e:ℤ):=by
  rw[hD₂_t₀,ordVal_neg,ordVal_pow S D (inv_ne_zero hzk0) 2,hord_zinv];ring
 obtain⟨P,hPD⟩:=D.exists_closedPt_onDiv
 obtain⟨u₀,v₀,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
 have hjac:=ordVal_jac_of_tame_dvr S hPD hmax (derX C K) (derZ C K) 1 (Or.inl rfl)
  (fun a b=>by unfold jac;ring) E hC_E hE_D hD₂_E hD₁_E hx_E hsep_res hπ
  he_pos (cast_nat_ne_zero_of_tame htame he_pos he_le) hu_eq hD₂_t₀_ne0 hD₂_t₀_ord
 have hX0:=((isHorizX_iff S D).mp hD).1
 rw[differentDiv_apply,canonicalDiv_eq_neg_ordVal_jac S hPD hmax,hjac,
  poleDivX_apply,hX0,neg_zero,max_self,poleDivZ_apply]
 have hord_z:S.ordVal D zk= -(e:ℤ):=by
  have:=ordVal_inv S D hzk0;omega
 rw[hord_z,neg_neg,max_eq_right (Nat.cast_nonneg e)]
 change -(2*(e:ℤ)-((e:ℤ)-1))+2*0+2*(e:ℤ)=(e:ℤ)-1
 ring
private lemma differentDiv_apply_horiz_fin_sep(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hp_deriv:p.derivative≠0):
  differentDiv S D=(CurveRR7000.Place.ramificationIdx (RatFunc C) (FiberX C K) (Sum.inl v₀):ℤ)-1:=by
 let E:Subfield K:=(baseHomX C K).fieldRange
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>⟨algebraMap C (RatFunc C) c,baseHomX_C c⟩
 have hE_D:∀a∈E,a∈D.1:=by rintro _ ⟨r,rfl⟩;exact hD r
 have hD₂_E:∀a∈E,derZ C K a=0:=by rintro _ ⟨r,rfl⟩;exact(derX_and_derZ_baseHomX r).2
 have hD₁_E:∀a∈E,derX C K a∈E:=by
  rintro _ ⟨r,rfl⟩;exact⟨derRatFuncX C r,(derX_and_derZ_baseHomX r).1.symm⟩
 have hx_E:∃x∈E,derX C K x=1:=
  ⟨algebraMap (K0Field C) K (K0Field.X0 C),⟨RatFunc.X,baseHomX_X⟩,derX_X0⟩
 have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
 rw[hv] at hsub
 have hef_le:=ramification_mul_inertia_le (C:=C) (K:=K) (Sum.inl v₀)
 dsimp only at hef_le
 set e:=v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C))
 set f:=v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))
 have he_pos:1≤e:=CurveRR7000.Place.ramificationIdx_pos (RatFunc C) (FiberX C K) (Sum.inl v₀)
 have hf_pos:1≤f:=Ideal.inertiaDeg_pos v₀.asIdeal (Polynomial (RatFunc C))
 have he_le:e≤Module.finrank (K0Field C) K:=le_trans (Nat.le_mul_of_pos_right e hf_pos) hef_le
 have hf_le:f≤Module.finrank (K0Field C) K:=le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
 have hsep_res:
   let _:Algebra E (IsLocalRing.ResidueField D.1):=
    ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
   Algebra.IsSeparable E (IsLocalRing.ResidueField D.1):=by
  let:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (FiberX C K) (toFX C K z)≤1:=fun z=>by
   change z∈dvrValuationSubring D.1↔_;rw[hsub];rfl
  let eQ:=dedekindQuotientEquivDvrResidue v₀ (toFX C K) D.1 hsub_iff
  let eRF:RatFunc C ≃+* E:=RingEquiv.ofBijective
   ((baseHomX C K).codRestrict E.toSubring (fun r=>⟨r,rfl⟩))
   ⟨fun r₁ r₂ h=>(baseHomX C K).injective (congr_arg Subtype.val h),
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
    (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=by
   let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
   have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
   have:v₀.asIdeal.IsMaximal:=v₀.isMaximal
   have:v₀.asIdeal.LiesOver pI:=⟨rfl⟩
   let:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
   let:Field (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=Ideal.Quotient.field v₀.asIdeal
   let:Algebra (Polynomial (RatFunc C) ⧸ pI)
     (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.LiesOver.over (p:=pI)).le
   have:IsScalarTower (RatFunc C) (Polynomial (RatFunc C) ⧸ pI)
     (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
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
     (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
    Module.Finite.of_restrictScalars_finite (Polynomial (RatFunc C)) _ _
   have hrank_f:Module.finrank (Polynomial (RatFunc C) ⧸ pI)
     (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal)=f:=
    (Ideal.inertiaDeg_eq_of_isMaximal pI v₀.asIdeal).symm
   have hchar_pI:ringChar (Polynomial (RatFunc C) ⧸ pI)=ringChar C:=by
    have:CharP (RatFunc C) (ringChar C):=
     (RingHom.charP_iff_charP (algebraMap C (RatFunc C)) (ringChar C)).mp (ringChar.charP C)
    have:CharP (Polynomial (RatFunc C) ⧸ pI) (ringChar C):=
     (RingHom.charP_iff_charP (algebraMap (RatFunc C) (Polynomial (RatFunc C) ⧸ pI)) (ringChar C)).mp this
    exact ringChar.eq _ (ringChar C)
   have hsep_top:Algebra.IsSeparable (Polynomial (RatFunc C) ⧸ pI)
     (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
    isSeparable_of_finrank_lt_char (by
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
      (dedekindQuotientEquivDvrResidue_mk_eq v₀ (toFX C K) D.1 hsub_iff _ (hD r) (toFX_symm_O_fin_base r))
   rw[←hcomm,h1]
  exact hQ_sep.of_dvd (minpoly.dvd E y hQ_ev)
 have hp_mem_D:polyHomX C K p∈D.1:=by
  change polyHomX C K p∈dvrValuationSubring D.1
  rw[hsub]
  change v₀.valuation (FiberX C K) (algebraMap (Polynomial (RatFunc C)) (FiberX C K) p)≤1
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
   (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
  exact v₀.valuation_le_one _
 let t₀:D.1:=⟨polyHomX C K p,hp_mem_D⟩
 have hord_t₀:S.ordVal D t₀.1=(e:ℤ):=by
  rw[horizPrimeDivEquivPlace_ord S hnoX ⟨D,hD⟩ t₀.1,hv]
  let p_spec:IsDedekindDomain.HeightOneSpectrum (Polynomial (RatFunc C)):=
   ⟨v₀.asIdeal.under (Polynomial (RatFunc C)),inferInstance,by
    rw[hp_gen];intro h0;exact hp_irred.ne_zero (Ideal.span_singleton_eq_bot.mp h0)⟩
  have:v₀.asIdeal.LiesOver p_spec.asIdeal:=⟨rfl⟩
  have hval_p:p_spec.intValuation p=WithZero.exp (-1:ℤ):=
   intValuation_prime_gen p_spec hp_irred.ne_zero hp_gen
  have hval_t₀:v₀.valuation (FiberX C K) (toFX C K t₀.1)=WithZero.exp (-(e:ℤ)):=by
   change v₀.valuation (FiberX C K) (algebraMap (Polynomial (RatFunc C)) (FiberX C K) p)=_
   rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) (FiberX C K),
    ←IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
     (A:=Polynomial (RatFunc C)) (K:=RatFunc (RatFunc C)) (L:=FiberX C K) p_spec v₀,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,hval_p, ←WithZero.exp_nsmul]
   simp[e]
  have ht₀F:toFX C K t₀.1≠0:=by
   intro h0
   rw[h0,map_zero] at hval_t₀
   exact WithZero.zero_ne_coe hval_t₀
  unfold CurveRR7000.Place.ord;rw[ite_eq_right ht₀F]
  change -WithZero.log (v₀.valuation (FiberX C K) (toFX C K t₀.1))=_
  rw[hval_t₀,WithZero.log_exp,neg_neg]
 have ht₀0:t₀≠0:=fun h0=>by
  have h1:S.ordVal D t₀.1=0:=by
   rw[show t₀.1=0 from congr_arg Subtype.val h0];unfold SmoothProjSurface.ordVal;exact dvrOrd_zero D.1
  omega
 obtain⟨π,hπ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
 obtain⟨u,hu_eq⟩:=exists_unit_mul_pow_of_ordVal S D hπ ht₀0 hord_t₀
 have hD₂_t₀:derZ C K t₀.1=polyHomX C K p.derivative:=derZ_polyHomX p
 have hD₂_t₀_ne0:derZ C K t₀.1≠0:=by
  rw[hD₂_t₀]
  exact(map_ne_zero_iff (polyHomX C K) polyHomX_injective).mpr hp_deriv
 have hD₂_t₀_ord:S.ordVal D (derZ C K t₀.1)=0:=by
  rw[horizPrimeDivEquivPlace_ord S hnoX ⟨D,hD⟩ (derZ C K t₀.1),hv]
  have hnot_mem:p.derivative∉v₀.asIdeal.under (Polynomial (RatFunc C)):=by
   rw[hp_gen,Ideal.mem_span_singleton]
   intro hdvd
   have hle:=Polynomial.natDegree_le_of_dvd hdvd hp_deriv
   have hpos:0<p.natDegree:=by
    by_contra h0;push Not at h0
    exact hp_deriv (by rw[Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0),Polynomial.derivative_C])
   have hlt:=Polynomial.natDegree_derivative_lt (by omega:p.natDegree≠0)
   omega
  have hnot_Ofin:algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) p.derivative ∉
    v₀.asIdeal:=hnot_mem
  have hval1:v₀.valuation (FiberX C K) (toFX C K (derZ C K t₀.1))=1:=by
   rw[hD₂_t₀,toFX_polyHomX]
   rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
    (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
   exact v₀.intValuation_eq_one_iff.mpr hnot_Ofin
  have hDF:toFX C K (derZ C K t₀.1)≠0:=
   (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr hD₂_t₀_ne0
  unfold CurveRR7000.Place.ord;rw[ite_eq_right hDF]
  change -WithZero.log (v₀.valuation (FiberX C K) (toFX C K (derZ C K t₀.1)))=0
  rw[hval1, ←WithZero.exp_zero,WithZero.log_exp,neg_zero]
 obtain⟨P,hPD⟩:=D.exists_closedPt_onDiv
 obtain⟨u₀,v₀_p,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
 have hjac:=ordVal_jac_of_tame_dvr S hPD hmax (derX C K) (derZ C K) 1 (Or.inl rfl)
  (fun a b=>by unfold jac;ring) E hC_E hE_D hD₂_E hD₁_E hx_E hsep_res hπ
  he_pos (cast_nat_ne_zero_of_tame htame he_pos he_le) hu_eq hD₂_t₀_ne0 hD₂_t₀_ord
 have hX0:=((isHorizX_iff S D).mp hD).1
 have hz_nn:0≤S.ordVal D (algebraMap (K0Field C) K (K0Field.z0 C)):=by
  have hzk0:algebraMap (K0Field C) K (K0Field.z0 C)≠0:=
   fun h0=>zk_notMem_range (C:=C) (K:=K) ⟨0,by rw[map_zero,h0]⟩
  refine(dvrOrd_nonneg_iff D.1 hzk0).mpr ?_
  change algebraMap (K0Field C) K (K0Field.z0 C)∈dvrValuationSubring D.1
  rw[hsub]
  change v₀.valuation (FiberX C K) (toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)))≤1
  rw[show toFX C K (algebraMap (K0Field C) K (K0Field.z0 C)) =
   algebraMap (Polynomial (RatFunc C)) (FiberX C K) Polynomial.X from (FiberX.algebraMap_curve_X C K).symm,
   IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
  exact v₀.valuation_le_one _
 rw[differentDiv_apply,canonicalDiv_eq_neg_ordVal_jac S hPD hmax,hjac,
  poleDivX_apply,hX0,neg_zero,max_self,poleDivZ_apply,max_eq_left (by omega)]
 change -(0-((e:ℤ)-1))+2*0+2*0=(e:ℤ)-1
 ring
private lemma swapPoly2_derivative{C:Type*} [Field C](F:Polynomial (Polynomial C)):
  (swapPoly2 C F).derivative=swapPoly2 C (polyCoeffDer (polyDerivDer (C:=C)) F):=by
 induction F using Polynomial.induction_on' with
 | add f g hf hg=>simp only[map_add,hf,hg]
 | monomial n f=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial]
  have hpc:polyCoeffDer (polyDerivDer (C:=C)) (Polynomial.C f*Polynomial.X^n) =
    Polynomial.C f.derivative*Polynomial.X^n:=by
   rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_X_pow_eq_monomial]
   ext k;rw[coeff_polyCoeffDer,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   by_cases h:n=k<;>simp[h,polyDerivDer]
  rw[hpc,map_mul (swapPoly2 C),map_pow (swapPoly2 C),swapPoly2_X,
   map_mul (swapPoly2 C),map_pow (swapPoly2 C),swapPoly2_X,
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
    map_mul (swapPoly2 C),map_mul (swapPoly2 C),map_pow (swapPoly2 C),
    map_mul (swapPoly2 C),map_pow (swapPoly2 C),swapPoly2_C_X]
   have hcc:swapPoly2 C (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=
    (swapPoly2 C).commutes c
   have hcm:swapPoly2 C (Polynomial.C (Polynomial.C (m:C)))=Polynomial.C (Polynomial.C (m:C)):=
    (swapPoly2 C).commutes (m:C)
   rw[hcc,hcm,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    Polynomial.derivative_pow,Polynomial.derivative_X,mul_one]
   have hcm_eq:(Polynomial.C (m:C[X]):Polynomial (Polynomial C))=Polynomial.C (Polynomial.C (m:C)):=by
    rw[←map_natCast Polynomial.C m]
   rw[hcm_eq]
private lemma nl1F{C L:Type*} [Field C][Field L][Algebra C L]
  (u v:L)(F:Polynomial (Polynomial C)):
  evalPoly2 v u (swapPoly2 C F)=evalPoly2 u v F:=by
 induction F using Polynomial.induction_on' with
 | add f₁ f₂ h₁ h₂=>simp only[map_add,h₁,h₂]
 | monomial i g=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul (swapPoly2 C),map_pow (swapPoly2 C),
   swapPoly2_X,map_mul (evalPoly2 v u),map_pow (evalPoly2 v u),evalPoly2_C_X,
   map_mul (evalPoly2 u v),map_pow (evalPoly2 u v),evalPoly2_C,evalPoly2_X]
  refine congr_arg (· * v^i) ?_
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂=>simp only[map_add,h₁,h₂]
  | monomial m c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul,Polynomial.C_pow,
    map_mul (swapPoly2 C),map_pow (swapPoly2 C),swapPoly2_C_X,
    map_mul (evalPoly2 v u),map_pow (evalPoly2 v u),evalPoly2_X,
    map_mul (Polynomial.aeval (R:=C) u),map_pow (Polynomial.aeval (R:=C) u),
    Polynomial.aeval_C,Polynomial.aeval_X]
   have hcc:swapPoly2 C (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=
    (swapPoly2 C).commutes c
   rw[hcc,evalPoly2_C,Polynomial.aeval_C]
private noncomputable def insepIota(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀):
  (Polynomial (RatFunc C) ⧸ v₀.asIdeal.under (Polynomial (RatFunc C))) →+*
   IsLocalRing.ResidueField D.1:=
 have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (FiberX C K) (toFX C K z)≤1:=fun z=>by
  have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
  rw[hv] at hsub;change z∈dvrValuationSubring D.1↔_;rw[hsub];rfl
 (dedekindQuotientEquivDvrResidue v₀ (toFX C K) D.1 hsub_iff).toRingHom.comp
  (Ideal.Quotient.lift (v₀.asIdeal.under (Polynomial (RatFunc C)))
   ((Ideal.Quotient.mk v₀.asIdeal).comp
    (algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K))))
   (fun _ ha=>Ideal.Quotient.eq_zero_iff_mem.mpr ha))
private lemma insepIota_mk_eq(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  (q:Polynomial (RatFunc C)){x:K}(hx:x∈D.1)(heq:polyHomX C K q=x):
  insepIota S hnoX D hD v₀ hv (Ideal.Quotient.mk _ q)=IsLocalRing.residue D.1 ⟨x,hx⟩:=by
 have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (FiberX C K) (toFX C K z)≤1:=fun z=>by
  have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
  rw[hv] at hsub;change z∈dvrValuationSubring D.1↔_;rw[hsub];rfl
 unfold insepIota
 exact dedekindQuotientEquivDvrResidue_mk_eq v₀ (toFX C K) D.1 hsub_iff _ hx
  ((toFX_symm_O_fin_poly q).trans heq)
private lemma insep_E_mem_iota_fieldRange(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hE_D:∀a∈(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange,a∈D.1):
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  ∀(a:(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange),
   IsLocalRing.residue D.1 ⟨a.1,hE_D a.1 a.2⟩∈(insepIota S hnoX D hD v₀ hv).fieldRange:=by
 intro pI hpI_max _ a
 let φz:=ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))
 set zk:=algebraMap (K0Field C) K (K0Field.z0 C)
 have hzk_nc:zk∉Set.range (algebraMap C K):=zk_notMem_range
 have hzk_in:zk∈D.1:=hE_D zk ⟨RatFunc.X,ratFuncHomOfTrans_X hzk_nc⟩
 let ι₀:=insepIota S hnoX D hD v₀ hv
 obtain⟨r,hr⟩:=a.2
 obtain⟨u,w,hw,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 have hpoly_in:∀g:C[X],IsLocalRing.residue D.1
   ⟨Polynomial.aeval (R:=C) zk g,by
    rw[←ratFuncHomOfTrans_algebraMap_poly hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩∈ι₀.fieldRange:=by
  intro g
  refine⟨Ideal.Quotient.mk pI (g.map (algebraMap C (RatFunc C))), ?_⟩
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂=>
   rw[Polynomial.map_add,map_add,map_add,h₁,h₂, ←map_add]
   congr 1;apply Subtype.ext;simp[map_add]
  | monomial n c=>
   rw[Polynomial.map_monomial, ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
    map_mul,map_pow]
   rw[insepIota_mk_eq S hnoX D hD v₀ hv _ (D.1.algebraMap_mem c) (by rw[polyHomX_C,baseHomX_C]),
    insepIota_mk_eq S hnoX D hD v₀ hv _ hzk_in polyHomX_X, ←map_pow, ←map_mul]
   congr 1;apply Subtype.ext
   exact(Polynomial.aeval_monomial (R:=C) zk).symm
 have hmem:IsLocalRing.residue D.1 ⟨a.1,hE_D a.1 a.2⟩ =
   IsLocalRing.residue D.1 ⟨Polynomial.aeval (R:=C) zk u,by
    rw[←ratFuncHomOfTrans_algebraMap_poly hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩ /
   IsLocalRing.residue D.1 ⟨Polynomial.aeval (R:=C) zk w,by
    rw[←ratFuncHomOfTrans_algebraMap_poly hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩:=by
  have hw0:w≠0:=nonZeroDivisors.ne_zero hw
  have hwK:Polynomial.aeval (R:=C) zk w≠0:=fun h=>
   hw0 (aeval_injective_of_notMem_range hzk_nc (h.trans (map_zero _).symm))
  have hw_ne0:IsLocalRing.residue D.1 ⟨Polynomial.aeval (R:=C) zk w,by
    rw[←ratFuncHomOfTrans_algebraMap_poly hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩≠0:=by
   intro h0
   have hm:(⟨Polynomial.aeval (R:=C) zk w,by
     rw[←ratFuncHomOfTrans_algebraMap_poly hzk_nc];exact hE_D _ ⟨_,rfl⟩⟩:D.1) ∈
     maximalIdeal D.1:=Ideal.Quotient.eq_zero_iff_mem.mp h0
   have hinv:(Polynomial.aeval (R:=C) zk w)⁻¹∈D.1:=by
    have h1:(Polynomial.aeval (R:=C) zk w)⁻¹=φz ((algebraMap C[X] (RatFunc C) w)⁻¹):=by
     rw[map_inv₀,ratFuncHomOfTrans_algebraMap_poly]
    rw[h1];exact hE_D _ ⟨_,rfl⟩
   exact(IsLocalRing.mem_maximalIdeal _).mp hm
    (isUnit_iff_exists_inv.mpr ⟨⟨_,hinv⟩,Subtype.ext (mul_inv_cancel₀ hwK)⟩)
  rw[eq_div_iff hw_ne0, ←map_mul];congr 1;apply Subtype.ext
  change a.1*Polynomial.aeval (R:=C) zk w=Polynomial.aeval (R:=C) zk u
  rw[←hr,map_div₀]
  change φz (algebraMap C[X] (RatFunc C) u)/φz (algebraMap C[X] (RatFunc C) w) *
   Polynomial.aeval (R:=C) zk w=Polynomial.aeval (R:=C) zk u
  rw[ratFuncHomOfTrans_algebraMap_poly,ratFuncHomOfTrans_algebraMap_poly,div_mul_cancel₀ _ hwK]
 rw[hmem];exact ι₀.fieldRange.div_mem (hpoly_in u) (hpoly_in w)
private lemma insep_L0_separable_top(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hE_D:∀a∈(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
   { (insepIota S hnoX D hD v₀ hv).fieldRange with
     algebraMap_mem':=insep_E_mem_iota_fieldRange S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
  Algebra.IsSeparable L₀ (IsLocalRing.ResidueField D.1):=by
 intro E _ pI hpI_max _ L₀
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>
  ⟨algebraMap C (RatFunc C) c,(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).commutes c⟩
 have hsub:=horizPrimeDivEquivPlace_subring S hnoX ⟨D,hD⟩
 rw[hv] at hsub
 have hef_le:=ramification_mul_inertia_le (C:=C) (K:=K) (Sum.inl v₀)
 dsimp only at hef_le
 set e:=v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C))
 set f:=v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))
 have he_pos:1≤e:=CurveRR7000.Place.ramificationIdx_pos (RatFunc C) (FiberX C K) (Sum.inl v₀)
 have hf_le:f≤Module.finrank (K0Field C) K:=le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
 have hsub_iff:∀z:K,z∈D.1↔v₀.valuation (FiberX C K) (toFX C K z)≤1:=fun z=>by
  change z∈dvrValuationSubring D.1↔_;rw[hsub];rfl
 let eQ:=dedekindQuotientEquivDvrResidue v₀ (toFX C K) D.1 hsub_iff
 have:v₀.asIdeal.IsMaximal:=v₀.isMaximal
 have:v₀.asIdeal.LiesOver pI:=⟨rfl⟩
 let:Field (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=Ideal.Quotient.field v₀.asIdeal
 let:Algebra (Polynomial (RatFunc C) ⧸ pI)
   (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
  Ideal.Quotient.algebraQuotientOfLEComap (Ideal.LiesOver.over (p:=pI)).le
 have:FiniteDimensional (Polynomial (RatFunc C) ⧸ pI)
   (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal):=
  Module.Finite.of_restrictScalars_finite (Polynomial (RatFunc C)) _ _
 have hrank_f:Module.finrank (Polynomial (RatFunc C) ⧸ pI)
   (CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal)=f:=
  (Ideal.inertiaDeg_eq_of_isMaximal pI v₀.asIdeal).symm
 let ι₀:=insepIota S hnoX D hD v₀ hv
 let eL₀:(Polynomial (RatFunc C) ⧸ pI) ≃+* L₀:=RingEquiv.ofBijective
  (ι₀.codRestrict L₀.toSubring (fun q=>⟨q,rfl⟩))
  ⟨fun q₁ q₂ h=>ι₀.injective (congr_arg Subtype.val h),
   fun ⟨_,⟨q,hq⟩⟩=>⟨q,Subtype.ext hq⟩⟩
 have heQ_smul:∀(q:Polynomial (RatFunc C) ⧸ pI)
   (y:CurveRR7000.O_fin (RatFunc C) (FiberX C K) ⧸ v₀.asIdeal),
   eQ (q•y)=(eL₀ q)•(eQ y):=fun q y=>by
  obtain⟨g,rfl⟩:=Ideal.Quotient.mk_surjective q
  rw[Algebra.smul_def,Algebra.smul_def,map_mul]
  rfl
 obtain⟨_,hfin_eq⟩:=finrank_eq_of_semilinear_ringEquiv eL₀ eQ heQ_smul
 rw[hrank_f] at hfin_eq
 have hcharL₀:ringChar L₀=ringChar C:=by
  have:CharP E (ringChar C):=
   (RingHom.charP_iff_charP ((algebraMap C K).codRestrict E.toSubring hC_E) (ringChar C)).mp (ringChar.charP C)
  have:CharP L₀ (ringChar C):=
   (RingHom.charP_iff_charP (algebraMap E L₀) (ringChar C)).mp this
  exact ringChar.eq L₀ (ringChar C)
 exact isSeparable_of_finrank_lt_char (by
  rw[hcharL₀,hfin_eq]
  rcases htame with h0 | hlt
  · exact Or.inl h0
  · exact Or.inr (lt_of_le_of_lt hf_le hlt))
private lemma insep_L0_eq_adjoin_Xbar(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hE_D:∀a∈(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
   { (insepIota S hnoX D hD v₀ hv).fieldRange with
     algebraMap_mem':=insep_E_mem_iota_fieldRange S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
  have hXk_in:algebraMap (K0Field C) K (K0Field.X0 C)∈D.1:=by
   rw[←baseHomX_X (C:=C) (K:=K)];exact hD RatFunc.X
  have hXbar_L₀:IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩∈L₀:=
   ⟨Ideal.Quotient.mk pI (Polynomial.C (RatFunc.X:RatFunc C)),
    insepIota_mk_eq S hnoX D hD v₀ hv _ hXk_in (by rw[polyHomX_C,baseHomX_X])⟩
  let Xbar:L₀:=⟨IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩,hXbar_L₀⟩
  IntermediateField.adjoin E ({Xbar}:Set L₀)= ⊤ := by
 intro E _ pI hpI_max _ L₀ hXk_in hXbar_L₀ Xbar
 let ι₀:=insepIota S hnoX D hD v₀ hv
 set zk:=algebraMap (K0Field C) K (K0Field.z0 C)
 have hzk_nc:zk∉Set.range (algebraMap C K):=zk_notMem_range
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>
  ⟨algebraMap C (RatFunc C) c,(ratFuncHomOfTrans (C:=C) hzk_nc).commutes c⟩
 have hzk_in:zk∈D.1:=hE_D zk ⟨RatFunc.X,ratFuncHomOfTrans_X hzk_nc⟩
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
      IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩^n
    rw[←map_pow, ←map_mul]
    exact insepIota_mk_eq S hnoX D hD v₀ hv _
     (D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hXk_in n))
     (by rw[polyHomX_C,baseHomX_poly,Polynomial.aeval_monomial])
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
    algebraMap E L₀ ⟨zk,⟨RatFunc.X,ratFuncHomOfTrans_X hzk_nc⟩⟩:=by
   apply Subtype.ext
   exact insepIota_mk_eq S hnoX D hD v₀ hv _ hzk_in polyHomX_X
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
private lemma insep_Xbar_separable(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hpc_not_mem:polyCoeffDer (derRatFuncX C) p∉v₀.asIdeal.under (Polynomial (RatFunc C)))
  (hE_D:∀a∈(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
  have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  let _:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
  let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
   { (insepIota S hnoX D hD v₀ hv).fieldRange with
     algebraMap_mem':=insep_E_mem_iota_fieldRange S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
  have hXk_in:algebraMap (K0Field C) K (K0Field.X0 C)∈D.1:=by
   rw[←baseHomX_X (C:=C) (K:=K)];exact hD RatFunc.X
  have hXbar_L₀:IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩∈L₀:=
   ⟨Ideal.Quotient.mk pI (Polynomial.C (RatFunc.X:RatFunc C)),
    insepIota_mk_eq S hnoX D hD v₀ hv _ hXk_in (by rw[polyHomX_C,baseHomX_X])⟩
  let Xbar:L₀:=⟨IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩,hXbar_L₀⟩
  IsSeparable E Xbar:=by
 intro E _ pI hpI_max _ L₀ hXk_in hXbar_L₀ Xbar
 let φz:=ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))
 let ι₀:=insepIota S hnoX D hD v₀ hv
 set zk:=algebraMap (K0Field C) K (K0Field.z0 C)
 have hzk_nc:zk∉Set.range (algebraMap C K):=zk_notMem_range
 have hC_E:∀c:C,algebraMap C K c∈E:=fun c=>⟨algebraMap C (RatFunc C) c,φz.commutes c⟩
 have hzk_in:zk∈D.1:=hE_D zk ⟨RatFunc.X,ratFuncHomOfTrans_X hzk_nc⟩
 have hclear:∀i:ℕ, ∃a b:C[X],b≠0 ∧
   p.coeff i=algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b:=fun i=>by
  obtain⟨a,b,hb,h⟩:=IsFractionRing.div_surjective (A:=C[X]) (p.coeff i)
  exact⟨a,b,nonZeroDivisors.ne_zero hb,h.symm⟩
 choose ca cb hcb hcab using hclear
 let B_den:C[X]:= ∏i∈Finset.range (p.natDegree+1),cb i
 have hB0:B_den≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hcb i
 have hnum:∀i∈Finset.range (p.natDegree+1), ∃q:C[X],
   algebraMap C[X] (RatFunc C) B_den*p.coeff i=algebraMap C[X] (RatFunc C) q:=fun i hi=>by
  obtain⟨rem,hrem⟩:=Finset.dvd_prod_of_mem cb hi
  refine⟨ca i*rem, ?_⟩
  dsimp only[B_den];rw[hcab i,hrem,map_mul,map_mul]
  have hcbK:algebraMap C[X] (RatFunc C) (cb i)≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcb i)
  field_simp [hcbK]
 let cq:ℕ→ C[X]:=fun i=>
  if hi:i∈Finset.range (p.natDegree+1) then (hnum i hi).choose else 0
 have hcq:∀i:ℕ,
   algebraMap C[X] (RatFunc C) B_den*p.coeff i=algebraMap C[X] (RatFunc C) (cq i):=fun i=>by
  dsimp only[cq]
  by_cases hi:i∈Finset.range (p.natDegree+1)
  · rw[dite_eq_left hi];exact(hnum i hi).choose_spec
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
 let Qs:Polynomial (Polynomial C):=swapPoly2 C Q
 let φz_poly:C[X] →+* E:=
  (φz.toRingHom.comp (algebraMap C[X] (RatFunc C))).codRestrict E.toSubring (fun f=>⟨_,rfl⟩)
 let P_X:Polynomial E:=Qs.map φz_poly
 let:Algebra C L₀:=((algebraMap E L₀).comp ((algebraMap C K).codRestrict E.toSubring hC_E)).toAlgebra
 let zbar:L₀:=algebraMap E L₀ ⟨zk,⟨RatFunc.X,ratFuncHomOfTrans_X hzk_nc⟩⟩
 have hzbar_val:(zbar:IsLocalRing.ResidueField D.1)=ι₀ (Ideal.Quotient.mk pI Polynomial.X):=
  (insepIota_mk_eq S hnoX D hD v₀ hv _ hzk_in polyHomX_X).symm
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
     rw[ratFuncHomOfTrans_algebraMap_poly,Polynomial.aeval_C]
   · apply Subtype.ext
     change IsLocalRing.residue D.1 ⟨φz (algebraMap C[X] (RatFunc C) Polynomial.X),_⟩ =
      IsLocalRing.residue D.1 ⟨zk,hzk_in⟩
     refine congr_arg (IsLocalRing.residue D.1) (Subtype.ext ?_)
     change φz (algebraMap C[X] (RatFunc C) Polynomial.X)=zk
     rw[ratFuncHomOfTrans_algebraMap_poly,Polynomial.aeval_X]
 have hEval_Qs:∀F:Polynomial (Polynomial C),
   Polynomial.aeval (R:=E) Xbar ((swapPoly2 C F).map φz_poly)=evalPoly2 Xbar zbar F:=fun F=>by
  have h1:∀G:Polynomial (Polynomial C),
    Polynomial.aeval (R:=E) Xbar (G.map φz_poly)=evalPoly2 zbar Xbar G:=fun G=>by
   induction G using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>simp only[Polynomial.map_add,map_add,h₁,h₂]
   | monomial n f=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
     Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,Polynomial.aeval_C,
     Polynomial.aeval_X,hφz_L₀ f,map_mul,map_pow,evalPoly2_C,evalPoly2_X]
  rw[h1 (swapPoly2 C F),nl1F Xbar zbar F]
 have hEval_ι₀:∀F:Polynomial (Polynomial C),
   (evalPoly2 Xbar zbar F:IsLocalRing.ResidueField D.1) =
    ι₀ (Ideal.Quotient.mk pI (F.map (algebraMap C[X] (RatFunc C)))):=fun F=>by
  induction F using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>
   rw[map_add,Polynomial.map_add,map_add,map_add]
   exact congr_arg₂ (· + ·) h₁ h₂
  | monomial n g=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,evalPoly2_C,evalPoly2_X,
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
      IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩^m =
     ι₀ (Ideal.Quotient.mk pI (Polynomial.C (algebraMap C[X] (RatFunc C) (Polynomial.monomial m c))))
    rw[←map_pow, ←map_mul]
    exact(insepIota_mk_eq S hnoX D hD v₀ hv _
     (D.1.mul_mem (D.1.algebraMap_mem c) (D.1.toSubring.pow_mem hXk_in m))
     (by rw[polyHomX_C,baseHomX_poly,Polynomial.aeval_monomial])).symm
 have hPX_ev0:Polynomial.aeval (R:=E) Xbar P_X=0:=by
  apply Subtype.ext
  change (Polynomial.aeval (R:=E) Xbar ((swapPoly2 C Q).map φz_poly):IsLocalRing.ResidueField D.1)=0
  rw[hEval_Qs Q,hEval_ι₀ Q,hQ_map,map_mul,map_mul]
  have hp0:Ideal.Quotient.mk pI p=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr (by
    change p∈v₀.asIdeal.under (Polynomial (RatFunc C));rw[hp_gen];exact Ideal.subset_span rfl)
  rw[hp0,map_zero,mul_zero]
 have hPX_deriv_ne0:Polynomial.aeval (R:=E) Xbar P_X.derivative≠0:=by
  intro h0
  have hval0:(Polynomial.aeval (R:=E) Xbar P_X.derivative:IsLocalRing.ResidueField D.1)=0:=
   congr_arg Subtype.val h0
  have hd_map:P_X.derivative=(swapPoly2 C (polyCoeffDer (polyDerivDer (C:=C)) Q)).map φz_poly:=by
   dsimp only[P_X,Qs];rw[Polynomial.derivative_map,swapPoly2_derivative Q]
  rw[hd_map,hEval_Qs,hEval_ι₀] at hval0
  have hQ_der_map:(polyCoeffDer (polyDerivDer (C:=C)) Q).map (algebraMap C[X] (RatFunc C)) =
    polyCoeffDer (derRatFuncX C) (Q.map (algebraMap C[X] (RatFunc C))):=by
   ext k
   rw[Polynomial.coeff_map,coeff_polyCoeffDer,coeff_polyCoeffDer,Polynomial.coeff_map]
   exact(derRatFuncX_algebraMap_poly C (Q.coeff k)).symm
  rw[hQ_der_map,hQ_map] at hval0
  have hprod_der:polyCoeffDer (derRatFuncX C) (Polynomial.C (algebraMap C[X] (RatFunc C) B_den)*p) =
    Polynomial.C (derRatFuncX C (algebraMap C[X] (RatFunc C) B_den))*p +
    Polynomial.C (algebraMap C[X] (RatFunc C) B_den)*polyCoeffDer (derRatFuncX C) p:=by
   ext k
   rw[coeff_polyCoeffDer,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,coeff_polyCoeffDer,Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring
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
  have hpc_q0:ι₀ (Ideal.Quotient.mk pI (polyCoeffDer (derRatFuncX C) p))=0:=
   (mul_eq_zero.mp hval0).resolve_left hB_ne0
  have hpc_mk0:Ideal.Quotient.mk pI (polyCoeffDer (derRatFuncX C) p)=0:=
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
private lemma insep_residue_separable_over_E(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D)
  (v₀:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
  (hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩=Sum.inl v₀)
  {p:Polynomial (RatFunc C)}(hp_irred:Irreducible p)
  (hp_gen:v₀.asIdeal.under (Polynomial (RatFunc C))=Ideal.span ({p}:Set (Polynomial (RatFunc C))))
  (hpc_not_mem:polyCoeffDer (derRatFuncX C) p∉v₀.asIdeal.under (Polynomial (RatFunc C)))
  (hE_D:∀a∈(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange,a∈D.1):
  let E:Subfield K:=(ratFuncHomOfTrans (C:=C) (zk_notMem_range (K:=K))).toRingHom.fieldRange
  let _:Algebra E (IsLocalRing.ResidueField D.1):=
   ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x=>hE_D x.1 x.2))).toAlgebra
  Algebra.IsSeparable E (IsLocalRing.ResidueField D.1):=by
 intro E _
 let pI:=v₀.asIdeal.under (Polynomial (RatFunc C))
 have:pI.IsMaximal:=by dsimp only[pI];rw[hp_gen];exact PrincipalIdealRing.isMaximal_of_irreducible hp_irred
 let:Field (Polynomial (RatFunc C) ⧸ pI):=Ideal.Quotient.field pI
 let L₀:IntermediateField E (IsLocalRing.ResidueField D.1):=
  { (insepIota S hnoX D hD v₀ hv).fieldRange with
    algebraMap_mem':=insep_E_mem_iota_fieldRange S hnoX D hD v₀ hv hp_irred hp_gen hE_D }
 have hsep_top:Algebra.IsSeparable L₀ (IsLocalRing.ResidueField D.1):=
  insep_L0_separable_top S htame hnoX D hD v₀ hv hp_irred hp_gen hE_D
 have hXk_in:algebraMap (K0Field C) K (K0Field.X0 C)∈D.1:=by
  rw[←baseHomX_X (C:=C) (K:=K)];exact hD RatFunc.X
 have hXbar_L₀:IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩∈L₀:=
  ⟨Ideal.Quotient.mk pI (Polynomial.C (RatFunc.X:RatFunc C)),
   insepIota_mk_eq S hnoX D hD v₀ hv _ hXk_in (by rw[polyHomX_C,baseHomX_X])⟩
 let Xbar:L₀:=⟨IsLocalRing.residue D.1 ⟨algebraMap (K0Field C) K (K0Field.X0 C),hXk_in⟩,hXbar_L₀⟩
 have hL₀_eq_adj:IntermediateField.adjoin E ({Xbar}:Set L₀)= ⊤ :=
  insep_L0_eq_adjoin_Xbar S hnoX D hD v₀ hv hp_irred hp_gen hE_D
 have hsep_Xbar:IsSeparable E Xbar:=
  insep_Xbar_separable S hnoX D hD v₀ hv hp_irred hp_gen hpc_not_mem hE_D
 have hsep_base:Algebra.IsSeparable E L₀:=by
  have hsep_adj:=(IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E L₀).mpr hsep_Xbar
  refine⟨fun y=> ?_⟩
  have hy:y∈IntermediateField.adjoin E ({Xbar}:Set L₀):=hL₀_eq_adj.symm ▸ trivial
  exact IntermediateField.isSeparable_of_mem_isSeparable E L₀ hy
 exact Algebra.IsSeparable.trans E L₀ (IsLocalRing.ResidueField D.1)
private lemma differentDiv_apply_horiz_fin_insep (S : SmoothProjSurface C K)
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    (hnoX : NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
    (D : S.toProjModel.PrimeDiv) (hD : IsHorizX S D)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin (RatFunc C) (FiberX C K)))
    (hv : horizPrimeDivEquivPlace S hnoX ⟨D, hD⟩ = Sum.inl v₀)
    {p : Polynomial (RatFunc C)} (hp_mon : p.Monic) (hp_irred : Irreducible p)
    (hp_gen : v₀.asIdeal.under (Polynomial (RatFunc C)) = Ideal.span ({p} : Set (Polynomial (RatFunc C))))
    (hp_deriv0 : p.derivative = 0) :
    differentDiv S D = (CurveRR7000.Place.ramificationIdx (RatFunc C) (FiberX C K) (Sum.inl v₀) : ℤ) - 1 := by
  have hsub := horizPrimeDivEquivPlace_subring S hnoX ⟨D, hD⟩
  rw [hv] at hsub
  have hef_le := ramification_mul_inertia_le (C := C) (K := K) (Sum.inl v₀)
  dsimp only at hef_le
  set e := v₀.asIdeal.ramificationIdx (Polynomial (RatFunc C))
  set f := v₀.asIdeal.inertiaDeg (Polynomial (RatFunc C))
  have he_pos : 1 ≤ e := CurveRR7000.Place.ramificationIdx_pos (RatFunc C) (FiberX C K) (Sum.inl v₀)
  have hf_pos : 1 ≤ f := Ideal.inertiaDeg_pos v₀.asIdeal (Polynomial (RatFunc C))
  have he_le : e ≤ Module.finrank (K0Field C) K := le_trans (Nat.le_mul_of_pos_right e hf_pos) hef_le
  have hf_le : f ≤ Module.finrank (K0Field C) K := le_trans (Nat.le_mul_of_pos_left f he_pos) hef_le
  have hpc_ne0 : polyCoeffDer (derRatFuncX C) p ≠ 0 :=
    polyCoeffDer_ne_zero_of_irreducible_of_derivative_eq_zero hp_irred hp_deriv0
  have hpc_lt : (polyCoeffDer (derRatFuncX C) p).natDegree < p.natDegree := by
    apply lt_of_le_of_ne
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [coeff_polyCoeffDer, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
    · intro heq
      have hlead := Polynomial.leadingCoeff_ne_zero.mpr hpc_ne0
      rw [Polynomial.leadingCoeff, heq, coeff_polyCoeffDer] at hlead
      have h1 : p.coeff p.natDegree = 1 := hp_mon.leadingCoeff
      rw [h1, Derivation.map_one_eq_zero] at hlead
      exact hlead rfl
  have hpc_not_mem : polyCoeffDer (derRatFuncX C) p ∉ v₀.asIdeal.under (Polynomial (RatFunc C)) := by
    rw [hp_gen, Ideal.mem_span_singleton]
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hpc_ne0
    omega
  let φz := ratFuncHomOfTrans (C := C) (zk_notMem_range (K := K))
  let E : Subfield K := φz.toRingHom.fieldRange
  set zk := algebraMap (K0Field C) K (K0Field.z0 C)
  have hzk_nc : zk ∉ Set.range (algebraMap C K) := zk_notMem_range
  have hzk_in : zk ∈ D.1 := by
    change zk ∈ dvrValuationSubring D.1
    rw [hsub]
    change v₀.valuation (FiberX C K) (toFX C K zk) ≤ 1
    rw [show toFX C K zk = algebraMap (Polynomial (RatFunc C)) (FiberX C K) Polynomial.X from
      (FiberX.algebraMap_curve_X C K).symm,
      IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
    exact v₀.valuation_le_one _
  have hzk_sub_ord0 : ∀ c : C, S.ordVal D (zk - algebraMap C K c) = 0 := by
    intro c
    have hne0 : zk - algebraMap C K c ≠ 0 := fun h0 => hzk_nc ⟨c, (sub_eq_zero.mp h0).symm⟩
    have hnn : 0 ≤ S.ordVal D (zk - algebraMap C K c) :=
      (dvrOrd_nonneg_iff D.1 hne0).mpr (D.1.sub_mem hzk_in (D.1.algebraMap_mem c))
    by_contra hne_ord
    have hpos : 0 < S.ordVal D (zk - algebraMap C K c) := by omega
    rw [horizPrimeDivEquivPlace_ord S hnoX ⟨D, hD⟩ (zk - algebraMap C K c), hv] at hpos
    let lin : Polynomial (RatFunc C) := Polynomial.X - Polynomial.C (algebraMap C (RatFunc C) c)
    have hlin_eq : polyHomX C K lin = zk - algebraMap C K c := by
      dsimp only [lin]
      rw [map_sub, polyHomX_X, polyHomX_C, baseHomX_C]
    have hlin_mem : lin ∈ v₀.asIdeal.under (Polynomial (RatFunc C)) := by
      change algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) lin ∈ v₀.asIdeal
      rw [← v₀.intValuation_lt_one_iff_mem]
      rw [← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := FiberX C K)]
      change v₀.valuation (FiberX C K)
        (algebraMap (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)
          (algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) lin)) < 1
      rw [← IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
        (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
      have hneF : toFX C K (zk - algebraMap C K c) ≠ 0 :=
        (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr hne0
      have hval := CurveRR7000.Place.val_eq_exp_neg_ord (RatFunc C) (FiberX C K) (Sum.inl v₀) hneF
      change v₀.valuation (FiberX C K) (toFX C K (zk - algebraMap C K c)) = _ at hval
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
        S.ordVal D (Polynomial.aeval (R := C) zk q) = 0 := by
      intro n; induction n with
      | zero =>
        intro q hdeg hq0
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hq0 ⊢
        rw [Polynomial.aeval_C]
        have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq0 (by rw [h0, map_zero])
        have hcK : algebraMap C K (q.coeff 0) ≠ 0 :=
          (map_ne_zero_iff (algebraMap C K) (algebraMap C K).injective).mpr hc0
        exact (dvrOrd_eq_zero_iff_unit D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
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
          exact (dvrOrd_eq_zero_iff_unit D.1 hcK).mpr ⟨D.1.algebraMap_mem _,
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
            hq₁0 (aeval_injective_of_notMem_range hzk_nc (h.trans (map_zero _).symm))
          rw [hq₁, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            ordVal_mul S D hzc0 hq₁K, hzk_sub_ord0 c, ih q₁ hdeg₁ hq₁0, zero_add]
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : Polynomial.aeval (R := C) zk b ≠ 0 := fun h =>
      hb0 (aeval_injective_of_notMem_range hzk_nc (h.trans (map_zero _).symm))
    have hbinv : (Polynomial.aeval (R := C) zk b)⁻¹ ∈ D.1 :=
      (dvrOrd_nonneg_iff D.1 (inv_ne_zero hbK)).mp (by
        change 0 ≤ S.ordVal D (Polynomial.aeval (R := C) zk b)⁻¹
        rw [ordVal_inv S D hbK, hpoly_ord0 b.natDegree b le_rfl hb0, neg_zero])
    change φz (algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b) ∈ D.1
    rw [map_div₀, ratFuncHomOfTrans_algebraMap_poly, ratFuncHomOfTrans_algebraMap_poly, div_eq_mul_inv]
    exact D.1.mul_mem (hpoly_in a) hbinv
  have hC_E : ∀ c : C, algebraMap C K c ∈ E := fun c => ⟨algebraMap C (RatFunc C) c, φz.commutes c⟩
  have hD₂_E : ∀ a ∈ E, derX C K a = 0 := by rintro _ ⟨r, rfl⟩; exact (derZ_and_derX_ratFuncZ r).2
  have hD₁_E : ∀ a ∈ E, derZ C K a ∈ E := by
    rintro _ ⟨r, rfl⟩; exact ⟨derRatFuncX C r, (derZ_and_derX_ratFuncZ r).1.symm⟩
  have hx_E : ∃ x ∈ E, derZ C K x = 1 :=
    ⟨zk, ⟨RatFunc.X, ratFuncHomOfTrans_X hzk_nc⟩, derZ_z0⟩
  have hsep_res :
      let _ : Algebra E (IsLocalRing.ResidueField D.1) :=
        ((IsLocalRing.residue D.1).comp (E.subtype.codRestrict D.1.toSubring (fun x => hE_D x.1 x.2))).toAlgebra
      Algebra.IsSeparable E (IsLocalRing.ResidueField D.1) :=
    insep_residue_separable_over_E S htame hnoX D hD v₀ hv hp_irred hp_gen hpc_not_mem hE_D
  have hp_mem_D : polyHomX C K p ∈ D.1 := by
    change polyHomX C K p ∈ dvrValuationSubring D.1
    rw [hsub]
    change v₀.valuation (FiberX C K) (algebraMap (Polynomial (RatFunc C)) (FiberX C K) p) ≤ 1
    rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
      (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K)]
    exact v₀.valuation_le_one _
  let t₀ : D.1 := ⟨polyHomX C K p, hp_mem_D⟩
  have hord_t₀ : S.ordVal D t₀.1 = (e : ℤ) := by
    rw [horizPrimeDivEquivPlace_ord S hnoX ⟨D, hD⟩ t₀.1, hv]
    let p_spec : IsDedekindDomain.HeightOneSpectrum (Polynomial (RatFunc C)) :=
      ⟨v₀.asIdeal.under (Polynomial (RatFunc C)), inferInstance, by
        rw [hp_gen]; intro h0; exact hp_irred.ne_zero (Ideal.span_singleton_eq_bot.mp h0)⟩
    have : v₀.asIdeal.LiesOver p_spec.asIdeal := ⟨rfl⟩
    have hval_p : p_spec.intValuation p = WithZero.exp (-1 : ℤ) :=
      intValuation_prime_gen p_spec hp_irred.ne_zero hp_gen
    have hval_t₀ : v₀.valuation (FiberX C K) (toFX C K t₀.1) = WithZero.exp (-(e : ℤ)) := by
      change v₀.valuation (FiberX C K) (algebraMap (Polynomial (RatFunc C)) (FiberX C K) p) = _
      rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) (FiberX C K),
        ← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver
          (A := Polynomial (RatFunc C)) (K := RatFunc (RatFunc C)) (L := FiberX C K) p_spec v₀,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hval_p, ← WithZero.exp_nsmul]
      simp [e]
    have ht₀F : toFX C K t₀.1 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hval_t₀; exact WithZero.zero_ne_coe hval_t₀
    unfold CurveRR7000.Place.ord; rw [ite_eq_right ht₀F]
    change -WithZero.log (v₀.valuation (FiberX C K) (toFX C K t₀.1)) = _
    rw [hval_t₀, WithZero.log_exp, neg_neg]
  have ht₀0 : t₀ ≠ 0 := fun h0 => by
    have h1 : S.ordVal D t₀.1 = 0 := by
      rw [show t₀.1 = 0 from congr_arg Subtype.val h0]; unfold SmoothProjSurface.ordVal; exact dvrOrd_zero D.1
    omega
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.1
  obtain ⟨u, hu_eq⟩ := exists_unit_mul_pow_of_ordVal S D hπ ht₀0 hord_t₀
  have hD₂_t₀ : derX C K t₀.1 = polyHomX C K (polyCoeffDer (derRatFuncX C) p) := derX_polyHomX p
  have hD₂_t₀_ne0 : derX C K t₀.1 ≠ 0 := by
    rw [hD₂_t₀]
    exact (map_ne_zero_iff (polyHomX C K) polyHomX_injective).mpr hpc_ne0
  have hD₂_t₀_ord : S.ordVal D (derX C K t₀.1) = 0 := by
    rw [horizPrimeDivEquivPlace_ord S hnoX ⟨D, hD⟩ (derX C K t₀.1), hv]
    have hnot_Ofin : algebraMap (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K))
        (polyCoeffDer (derRatFuncX C) p) ∉ v₀.asIdeal := hpc_not_mem
    have hval1 : v₀.valuation (FiberX C K) (toFX C K (derX C K t₀.1)) = 1 := by
      rw [hD₂_t₀, toFX_polyHomX]
      rw [IsScalarTower.algebraMap_apply (Polynomial (RatFunc C))
        (CurveRR7000.O_fin (RatFunc C) (FiberX C K)) (FiberX C K),
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact v₀.intValuation_eq_one_iff.mpr hnot_Ofin
    have hDF : toFX C K (derX C K t₀.1) ≠ 0 :=
      (map_ne_zero_iff (toFX C K) (toFX C K).injective).mpr hD₂_t₀_ne0
    unfold CurveRR7000.Place.ord; rw [ite_eq_right hDF]
    change -WithZero.log (v₀.valuation (FiberX C K) (toFX C K (derX C K t₀.1))) = 0
    rw [hval1, ← WithZero.exp_zero, WithZero.log_exp, neg_zero]
  obtain ⟨P, hPD⟩ := D.exists_closedPt_onDiv
  obtain ⟨u₀, v₀_p, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hjac := ordVal_jac_of_tame_dvr S hPD hmax (derZ C K) (derX C K) (-1) (Or.inr rfl)
    (fun a b => by unfold jac; ring) E hC_E hE_D hD₂_E hD₁_E hx_E hsep_res hπ
    he_pos (cast_nat_ne_zero_of_tame htame he_pos he_le) hu_eq hD₂_t₀_ne0 hD₂_t₀_ord
  have hX0 := ((isHorizX_iff S D).mp hD).1
  have hz_nn : 0 ≤ S.ordVal D (algebraMap (K0Field C) K (K0Field.z0 C)) :=
    (dvrOrd_nonneg_iff D.1 (fun h0 => hzk_nc ⟨0, by rw [map_zero]; exact h0.symm⟩)).mpr hzk_in
  rw [differentDiv_apply, canonicalDiv_eq_neg_ordVal_jac S hPD hmax, hjac,
    poleDivX_apply, hX0, neg_zero, max_self, poleDivZ_apply, max_eq_left (by omega)]
  change -(0 - ((e : ℤ) - 1)) + 2 * 0 + 2 * 0 = (e : ℤ) - 1
  ring
theorem differentDiv_apply_horiz(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)))
  (D:S.toProjModel.PrimeDiv)(hD:IsHorizX S D):
  differentDiv S D =
   CurveRR7000.diffDiv (RatFunc C) (FiberX C K) (horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩):=by
 have htame_rf:ringChar (RatFunc C)=0 ∨
   Module.finrank (RatFunc (RatFunc C)) (FiberX C K)<ringChar (RatFunc C):=by
  rw[FiberX.ringChar_ratFunc C,FiberX.finrank_eq C K];exact htame
 rw[CurveRR7000.tame_diffDiv_apply (RatFunc C) (FiberX C K) htame_rf]
 cases hv:horizPrimeDivEquivPlace S hnoX ⟨D,hD⟩ with
 | inr w₀=>exact differentDiv_apply_horiz_inf S htame hnoX D hD w₀ hv
 | inl v₀=>
  have hunder_ne:v₀.asIdeal.under (Polynomial (RatFunc C))≠ ⊥ := by
   intro hbot
   have:Algebra.IsIntegral (Polynomial (RatFunc C)) (CurveRR7000.O_fin (RatFunc C) (FiberX C K)):=
    IsIntegralClosure.isIntegral_algebra (Polynomial (RatFunc C)) (FiberX C K)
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
  · exact differentDiv_apply_horiz_fin_sep S htame hnoX D hD v₀ hv hp_irred hp_gen hder
  · push Not at hder
    exact differentDiv_apply_horiz_fin_insep S htame hnoX D hD v₀ hv hp_mon hp_irred hp_gen hder
theorem inter_differentDiv_poleDivX(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoX:NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C))):
  inter S (differentDiv S) (poleDivX S) =
   CurveRR7000.Divisor.deg (RatFunc C) (FiberX C K)
    (CurveRR7000.diffDiv (RatFunc C) (FiberX C K)):=
 inter_div_poleDivX_eq_curve_deg S hnoX (differentDiv S)
  (CurveRR7000.diffDiv (RatFunc C) (FiberX C K))
  (fun D hD=>differentDiv_apply_horiz S htame hnoX D hD)
theorem inter_differentDiv_poleDivZ(S:SmoothProjSurface C K)
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnoZ:NoBasePt S (algebraMap (K0Field C) K (K0Field.z0 C))):
  inter S (differentDiv S) (poleDivZ S) =
   CurveRR7000.Divisor.deg (RatFunc C) (FiberZ C K)
    (CurveRR7000.diffDiv (RatFunc C) (FiberZ C K)):=by
 have htame_sw:ringChar C=0∨Module.finrank (K0Field C) (SwapK C K)<ringChar C:=by
  rw[(SwapK.finrank_eq C K).2];exact htame
 have hnoX_sw:NoBasePt (SwapK.toSwap S) (algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C)):=by
  intro P
  rw[SwapK.algebraMap_X0 C K]
  exact hnoZ P
 have h:=inter_differentDiv_poleDivX (C:=C) (K:=SwapK C K) (SwapK.toSwap S) htame_sw hnoX_sw
 have hdiff_sw:differentDiv (SwapK.toSwap S)=differentDiv S:=by
  unfold differentDiv
  rw[SwapK.canonicalDiv_eq C K S,SwapK.poleDivX_eq C K S,SwapK.poleDivZ_eq C K S]
  abel
 have hpx_sw:poleDivX (SwapK.toSwap S)=poleDivZ S:=SwapK.poleDivX_eq C K S
 rw[hdiff_sw,hpx_sw] at h
 exact h
end HorizontalDifferent
section MasterTheorem
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
theorem exists_tame_jung_resolution
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C):
  ∃S:SmoothProjSurface C K,
   let A:=poleDivX S
   let B:=poleDivZ S
   let R:=differentDiv S
   (0≤R) ∧
   (inter S A A=0) ∧
   (inter S B B=0) ∧
   (inter S A B=(Module.finrank (K0Field C) K:ℤ)) ∧
   (∀D:S.toProjModel.PrimeDiv,0≤ inter S A (Finsupp.single D 1)) ∧
   (∀D:S.toProjModel.PrimeDiv,0≤ inter S B (Finsupp.single D 1)) ∧
   (inter S R A =
    CurveRR7000.Divisor.deg (RatFunc C) (FiberX C K)
     (CurveRR7000.diffDiv (RatFunc C) (FiberX C K))) ∧
   (inter S R B =
    CurveRR7000.Divisor.deg (RatFunc C) (FiberZ C K)
     (CurveRR7000.diffDiv (RatFunc C) (FiberZ C K))) ∧
   NoBasePt S (algebraMap (K0Field C) K (K0Field.X0 C)) ∧
   NoBasePt S (algebraMap (K0Field C) K (K0Field.z0 C)):=by
 obtain⟨yLegacy19,hdomY,S,hdomS⟩:=exists_smooth_resolution_of_tame_cover (C:=C) (K:=K) htame
 obtain⟨hnoX,hnoZ⟩:=nr2V hdomY hdomS
 have hXk_nc:algebraMap (K0Field C) K (K0Field.X0 C)∉Set.range (algebraMap C K):=Xk_notMem_range
 have hzk_nc:algebraMap (K0Field C) K (K0Field.z0 C)∉Set.range (algebraMap C K):=zk_notMem_range
 have hXk0:algebraMap (K0Field C) K (K0Field.X0 C)≠0:=fun h0=>hXk_nc ⟨0,by rw[map_zero,h0]⟩
 have hzk0:algebraMap (K0Field C) K (K0Field.z0 C)≠0:=fun h0=>hzk_nc ⟨0,by rw[map_zero,h0]⟩
 refine⟨S,differentDiv_nonneg S, ?_, ?_,inter_poleDivX_poleDivZ S hnoX, ?_, ?_,
  inter_differentDiv_poleDivX S htame hnoX,inter_differentDiv_poleDivZ S htame hnoZ,hnoX,hnoZ⟩
 · rw[←poleDiv_X0_eq S];exact inter_poleDiv_self_eq_zero S hXk0 hnoX
 · rw[←poleDiv_z0_eq S];exact inter_poleDiv_self_eq_zero S hzk0 hnoZ
 · intro D;rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_nonneg S hXk_nc D
 · intro D;rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S hzk_nc D
end MasterTheorem
end TameJung7000
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7014.Bezout4Cap
set_option autoImplicit false
open Polynomial MvPolynomial Finset
open K1 (K)
open K1_14 (L liftPoly)
open K1_13_6 (GenericField GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE sectionIdeal pointIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply unitGrade squarefree forms_of_counts)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal gradedIdeal_homogeneous mixedDegree_eq properCut mixedDegree_nonneg diagonal_hilbert gradedIdeal_degree_le)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 Support3Cap nbB7 support3Cap_finite neq2)
open Koala7000.Bezout3Cap (nad8 naD6 na2w na2x nbp4 na5W toGeo5 proj54 ext5 na7J na8O na7I nbs6 mem_ext5_iff ext5_colon ext5_isLeftRegular ext5_sup_span ext5_bot affineHilbertFunction_ext5_eq affineHilbertPolynomial_ext5_eq lastSlotSet lastSlotSet_finite instFiniteLastSlotSet lastSlotSet_nsmul_finite zero_mem_nsmul_lastSlotSet LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open scoped BigOperators Pointwise
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
noncomputable local instance:CommRing Poly4:=inferInstance
abbrev Cap4:=ℕ×ℕ×ℕ×ℕ
abbrev Class4:=Cap4×ℕ
def Chamber4(s:Cap4):Prop:=
 s.2.2.1≤ s.2.1∧s.2.1≤ s.1∧max s.2.1 (2*s.2.2.1)≤ s.2.2.2∧s.2.2.2≤ s.2.1+s.2.2.1
def addCap4(x y:Cap4):Cap4:=
 (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2)
def scaleCap4(n:ℕ)(x:Cap4):Cap4:=
 (n*x.1,n*x.2.1,n*x.2.2.1,n*x.2.2.2)
def addClass4(x y:Class4):Class4:=(addCap4 x.1 y.1,x.2+y.2)
def scaleClass4(n:ℕ)(x:Class4):Class4:=(scaleCap4 n x.1,n*x.2)
def zeroCap4:Cap4:=(0,0,0,0)
def unitCap4:Cap4:=(1,1,1,2)
def zeroClass4:Class4:=(zeroCap4,0)
def unitClass4:Class4:=(unitCap4,1)
def UClass4:Class4:=((0,0,0,0),1)
def nag9:Class4:=((1,1,1,2),0)
def na6z:Class4:=((1,0,0,0),0)
def ray2:Cap4:=(1,1,0,1)
def leCap4(x y:Cap4):Prop:=
 x.1≤y.1∧x.2.1≤y.2.1∧x.2.2.1≤y.2.2.1∧x.2.2.2≤y.2.2.2
def leClass4(x y:Class4):Prop:=leCap4 x.1 y.1∧x.2≤y.2
def J4Z(d t u w:ℤ):ℤ:=
 let a:=t+u-w
 u*(6*d*t-3*d*u-3*t*t+u*u)-a*a*(3*(d-t)+a)
def M4Z(x y z:ℤ×ℤ×ℤ×ℤ):ℤ:=
 let d:=x.1;let t:=x.2.1;let u:=x.2.2.1;let w:=x.2.2.2
 let D:=y.1;let T:=y.2.1;let U:=y.2.2.1;let W:=y.2.2.2
 let e:=z.1;let h:=z.2.1;let i:=z.2.2.1;let j:=z.2.2.2
 let a:=t+u-w;let A:=T+U-W;let b:=h+i-j
 d*(T*i+h*U-U*i)+D*(t*i+h*u-u*i)+e*(t*U+T*u-u*U)
  - u*T*h-U*t*h-i*t*T+u*U*i
  - (d-t)*A*b-(D-T)*a*b-(e-h)*a*A-a*A*b
def cap4Z(s:Cap4):ℤ×ℤ×ℤ×ℤ:=(s.1,s.2.1,s.2.2.1,s.2.2.2)
def J4(s:Cap4):ℤ:=J4Z s.1 s.2.1 s.2.2.1 s.2.2.2
def M4(x y z:Cap4):ℤ:=M4Z (cap4Z x) (cap4Z y) (cap4Z z)
def I4(c0 c1 c2 c3:Class4):ℤ:=
 (c0.2:ℤ)*M4 c1.1 c2.1 c3.1 +
 (c1.2:ℤ)*M4 c0.1 c2.1 c3.1 +
 (c2.2:ℤ)*M4 c0.1 c1.1 c3.1 +
 (c3.2:ℤ)*M4 c0.1 c1.1 c2.1
theorem chamber4_zero:Chamber4 zeroCap4:=by simp[Chamber4,zeroCap4]
theorem chamber4_unit:Chamber4 unitCap4:=by simp[Chamber4,unitCap4]
theorem chamber4_U:Chamber4 UClass4.1:=by simp[Chamber4,UClass4]
theorem naW6:Chamber4 nag9.1:=by simp[Chamber4,nag9]
theorem na8b:Chamber4 ray2:=by simp[Chamber4,ray2]
theorem chamber4_add{x y:Cap4}(hx:Chamber4 x)(hy:Chamber4 y):
  Chamber4 (addCap4 x y):=by
 rcases x with ⟨dx,tx,ux,wx⟩;rcases y with ⟨dy,ty,uy,wy⟩
 unfold Chamber4 addCap4 at *
 dsimp only at *
 omega
theorem chamber4_scale{x:Cap4}(hx:Chamber4 x)(n:ℕ):
  Chamber4 (scaleCap4 n x):=by
 rcases x with ⟨dx,tx,ux,wx⟩
 unfold Chamber4 scaleCap4 at *
 dsimp only at *
 refine⟨Nat.mul_le_mul_left n hx.1,Nat.mul_le_mul_left n hx.2.1, ?_, ?_⟩
 · have ht:tx≤wx:=le_trans (le_max_left _ _) hx.2.2.1
   have hu:2*ux≤wx:=le_trans (le_max_right _ _) hx.2.2.1
   refine max_le (Nat.mul_le_mul_left n ht) ?_
   calc 2*(n*ux)=n*(2*ux):=by ring
    _≤n*wx:=Nat.mul_le_mul_left n hu
 · calc n*wx≤n*(tx+ux):=Nat.mul_le_mul_left n hx.2.2.2
    _=n*tx+n*ux:=Nat.mul_add n tx ux
theorem M4Z_diag(x:ℤ×ℤ×ℤ×ℤ):M4Z x x x=J4Z x.1 x.2.1 x.2.2.1 x.2.2.2:=by
 unfold M4Z J4Z;ring
theorem M4_diag(x:Cap4):M4 x x x=J4 x:=M4Z_diag (cap4Z x)
theorem ne7C(x y z:ℤ×ℤ×ℤ×ℤ):M4Z x y z=M4Z y x z:=by
 unfold M4Z;ring
theorem ne7D(x y z:ℤ×ℤ×ℤ×ℤ):M4Z x y z=M4Z x z y:=by
 unfold M4Z;ring
theorem M4Z_add_left(x1 x2 y z:ℤ×ℤ×ℤ×ℤ):
  M4Z (x1.1+x2.1,x1.2.1+x2.2.1,x1.2.2.1+x2.2.2.1,x1.2.2.2+x2.2.2.2) y z =
   M4Z x1 y z+M4Z x2 y z:=by
 unfold M4Z;ring
theorem M4Z_smul_left(k:ℤ)(x y z:ℤ×ℤ×ℤ×ℤ):
  M4Z (k*x.1,k*x.2.1,k*x.2.2.1,k*x.2.2.2) y z=k*M4Z x y z:=by
 unfold M4Z;ring
theorem nbf6(x y z:Cap4):M4 x y z=M4 y x z:=ne7C _ _ _
theorem nbf7(x y z:Cap4):M4 x y z=M4 x z y:=ne7D _ _ _
theorem M4_add_left(x1 x2 y z:Cap4):M4 (addCap4 x1 x2) y z=M4 x1 y z+M4 x2 y z:=by
 have h:cap4Z (addCap4 x1 x2) =
   ((cap4Z x1).1+(cap4Z x2).1,(cap4Z x1).2.1+(cap4Z x2).2.1,
    (cap4Z x1).2.2.1+(cap4Z x2).2.2.1,(cap4Z x1).2.2.2+(cap4Z x2).2.2.2):=by
  simp[cap4Z,addCap4]
 unfold M4;rw[h];exact M4Z_add_left (cap4Z x1) (cap4Z x2) (cap4Z y) (cap4Z z)
theorem M4_scale_left(n:ℕ)(x y z:Cap4):M4 (scaleCap4 n x) y z=(n:ℤ)*M4 x y z:=by
 have h:cap4Z (scaleCap4 n x) =
   ((n:ℤ)*(cap4Z x).1,(n:ℤ)*(cap4Z x).2.1,
    (n:ℤ)*(cap4Z x).2.2.1,(n:ℤ)*(cap4Z x).2.2.2):=by
  simp[cap4Z,scaleCap4]
 unfold M4;rw[h];exact M4Z_smul_left (n:ℤ) (cap4Z x) (cap4Z y) (cap4Z z)
theorem I4_diag(c:Class4):I4 c c c c=4*(c.2:ℤ)*J4 c.1:=by
 unfold I4;rw[M4_diag];ring
theorem na1M(c0 c1 c2 c3:Class4):I4 c0 c1 c2 c3=I4 c1 c0 c2 c3:=by
 unfold I4
 rw[nbf6 c0.1 c1.1 c3.1,nbf6 c0.1 c1.1 c2.1]
 ring
theorem nbf3(c0 c1 c2 c3:Class4):I4 c0 c1 c2 c3=I4 c0 c2 c1 c3:=by
 unfold I4
 rw[nbf6 c1.1 c2.1 c3.1,nbf7 c0.1 c1.1 c2.1]
 ring
theorem nbf4(c0 c1 c2 c3:Class4):I4 c0 c1 c2 c3=I4 c0 c1 c3 c2:=by
 unfold I4
 rw[nbf7 c1.1 c2.1 c3.1,nbf7 c0.1 c2.1 c3.1]
 ring
theorem I4_add_left(c0 c0' c1 c2 c3:Class4):
  I4 (addClass4 c0 c0') c1 c2 c3=I4 c0 c1 c2 c3+I4 c0' c1 c2 c3:=by
 unfold I4 addClass4
 dsimp only
 rw[Nat.cast_add,M4_add_left,M4_add_left,M4_add_left]
 ring
theorem I4_scale_left(n:ℕ)(c0 c1 c2 c3:Class4):
  I4 (scaleClass4 n c0) c1 c2 c3=(n:ℤ)*I4 c0 c1 c2 c3:=by
 unfold I4 scaleClass4
 dsimp only
 rw[Nat.cast_mul,M4_scale_left,M4_scale_left,M4_scale_left]
 ring
def Support4Cap(d t u w A:ℕ):Set (Fin 4 →₀ ℕ):=
 {e | e 3≤A∧e 2≤u∧e 1+e 2≤t∧e 1+2*e 2≤w∧e 0+e 1+e 2≤d}
def nag8(d t u w:ℕ):Set (Fin 3 →₀ ℕ):=
 {e | e 2≤u∧e 1+e 2≤t∧e 1+2*e 2≤w∧e 0+e 1+e 2≤d}
def count4(d t u w:ℕ):ℕ:=
 ∑l∈Finset.range (u+1), ∑j∈Finset.range (min (t-l) (w-2*l)+1),(d-j-l+1)
theorem ne72(d t u w A:ℕ):
  Support4Cap d t u w A⊆Support3Cap d t u A:=by
 intro e he
 exact⟨he.2.2.2.2,he.2.2.1,he.2.1,he.1⟩
theorem ne71(d t u w:ℕ):
  nag8 d t u w⊆nbB7 d t u:=by
 intro e he
 exact⟨he.2.2.2,he.2.1,he.1⟩
theorem Support4Cap_finite(d t u w A:ℕ):(Support4Cap d t u w A).Finite:=
 (support3Cap_finite d t u A).subset (ne72 d t u w A)
instance instFiniteSupport4Cap (d t u w A:ℕ):Finite (Support4Cap d t u w A):=
 (Support4Cap_finite d t u w A).to_subtype
theorem nbf8(d t u w:ℕ):(nag8 d t u w).Finite:=
 (neq2 d t u).subset (ne71 d t u w)
theorem zero_mem_Support4Cap(d t u w A:ℕ):(0:Fin 4 →₀ ℕ)∈Support4Cap d t u w A:=by
 simp[Support4Cap]
theorem nb6d(d t u w:ℕ):(0:Fin 3 →₀ ℕ)∈nag8 d t u w:=by
 simp[nag8]
theorem Support4Cap_mono{d1 t1 u1 w1 A1 d2 t2 u2 w2 A2:ℕ}
  (hd:d1≤d2)(ht:t1≤t2)(hu:u1≤u2)(hw:w1≤w2)(hA:A1≤A2):
  Support4Cap d1 t1 u1 w1 A1⊆Support4Cap d2 t2 u2 w2 A2:=by
 intro e he
 exact⟨he.1.trans hA,he.2.1.trans hu,he.2.2.1.trans ht,
  he.2.2.2.1.trans hw,he.2.2.2.2.trans hd⟩
private lemma split_cap4_triple{d1 t1 u1 w1 d2 t2 u2 w2 y z e:ℕ}
  (h1:Chamber4 (d1,t1,u1,w1))(h2:Chamber4 (d2,t2,u2,w2))
  (he:e≤u1+u2)(hze:z+e≤t1+t2)(hz2e:z+2*e≤w1+w2)
  (hyze:y+z+e≤d1+d2):
  ∃y1 z1 e1 y2 z2 e2:ℕ,
   y1+y2=y∧z1+z2=z∧e1+e2=e ∧
   e1≤u1∧z1+e1≤t1∧z1+2*e1≤w1∧y1+z1+e1≤d1 ∧
   e2≤u2∧z2+e2≤t2∧z2+2*e2≤w2∧y2+z2+e2≤d2:=by
 unfold Chamber4 at h1 h2
 dsimp only at h1 h2
 by_cases hcase:e≤(w1-t1)+(w2-t2)
 · let e1:=min e (w1-t1)
   let e2:=e-e1
   let z1:=min z (t1-e1)
   let z2:=z-z1
   let y1:=min y (d1-(z1+e1))
   let y2:=y-y1
   refine⟨y1,z1,e1,y2,z2,e2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only[y1,y2,z1,z2,e1,e2];omega
 · let e1:=min u1 (e-(w2-t2))
   let e2:=e-e1
   let z1:=min z (w1-2*e1)
   let z2:=z-z1
   let y1:=min y (d1-(z1+e1))
   let y2:=y-y1
   refine⟨y1,z1,e1,y2,z2,e2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only[y1,y2,z1,z2,e1,e2];omega
theorem Support4Cap_add{c1 c2:Class4}(h1:Chamber4 c1.1)(h2:Chamber4 c2.1):
  Support4Cap c1.1.1 c1.1.2.1 c1.1.2.2.1 c1.1.2.2.2 c1.2 +
   Support4Cap c2.1.1 c2.1.2.1 c2.1.2.2.1 c2.1.2.2.2 c2.2 =
  Support4Cap (c1.1.1+c2.1.1) (c1.1.2.1+c2.1.2.1)
   (c1.1.2.2.1+c2.1.2.2.1) (c1.1.2.2.2+c2.1.2.2.2) (c1.2+c2.2):=by
 ext m
 constructor
 · rintro ⟨a,ha,b,hb,rfl⟩
   simp only[Support4Cap,Set.mem_ofPred_eq,Finsupp.add_apply] at ha hb ⊢
   omega
 · intro hm
   simp only[Support4Cap,Set.mem_ofPred_eq] at hm
   obtain⟨y1,z1,e1,y2,z2,e2,hy,hz,he,h1e,h1ze,h1w,h1d,h2e,h2ze,h2w,h2d⟩:=
    split_cap4_triple h1 h2 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
   let x1:=min (m 3) c1.2
   let x2:=m 3-x1
   have hx:x1+x2=m 3∧x1≤c1.2∧x2≤c2.2:=by dsimp[x1,x2];omega
   let v1:Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![y1,z1,e1,x1]
   let v2:Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![y2,z2,e2,x2]
   refine⟨v1,⟨hx.2.1,h1e,h1ze,h1w,h1d⟩,v2,⟨hx.2.2,h2e,h2ze,h2w,h2d⟩, ?_⟩
   ext i
   fin_cases i
   · exact hy
   · exact hz
   · exact he
   · exact hx.1
theorem Support4Cap_zero:Support4Cap 0 0 0 0 0=0:=by
 ext m
 simp only[Support4Cap,Set.mem_ofPred_eq,Set.mem_zero]
 constructor
 · rintro ⟨h3,h2,h12,_,h012⟩
   ext i;fin_cases i
   · change m 0=0;omega
   · change m 1=0;omega
   · change m 2=0;omega
   · change m 3=0;omega
 · rintro rfl;simp
theorem Support4Cap_nsmul{c:Class4}(hc:Chamber4 c.1)(n:ℕ):
  n•Support4Cap c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2 =
   Support4Cap (n*c.1.1) (n*c.1.2.1) (n*c.1.2.2.1) (n*c.1.2.2.2) (n*c.2):=by
 induction n with
 | zero=>simpa using Support4Cap_zero.symm
 | succ n ih=>
  rw[succ_nsmul,ih]
  have hadd:=Support4Cap_add (c1:=scaleClass4 n c) (c2:=c) (chamber4_scale hc n) hc
  simp only[scaleClass4,scaleCap4] at hadd
  rw[hadd]
  simp only[Nat.succ_mul]
def nag2(c:Class4):Set Exponent:=
 {m | m 3≤c.2∧m 2≤c.1.2.2.1∧m 1+m 2≤c.1.2.1 ∧
    m 1+2*m 2≤c.1.2.2.2∧m 0+m 1+m 2≤c.1.1∧m 4=0}
noncomputable section
lemma na0A(c:Class4):
  nag2 c=nad8 '' Support4Cap c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2:=by
 ext m
 constructor
 · intro hm
   let m4:Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![m 0,m 1,m 2,m 3]
   refine⟨m4,⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1⟩, ?_⟩
   ext i
   fin_cases i
   · exact naD6 m4 0
   · exact naD6 m4 1
   · exact naD6 m4 2
   · exact naD6 m4 3
   · change nad8 m4 4=m 4
     rw[na2w];exact hm.2.2.2.2.2.symm
 · rintro ⟨m4,hm4,rfl⟩
   refine⟨?_, ?_, ?_, ?_, ?_,na2w m4⟩
   · change nad8 m4 (3:Fin 4).castSucc≤c.2
     simp only[naD6];exact hm4.1
   · change nad8 m4 (2:Fin 4).castSucc≤c.1.2.2.1
     simp only[naD6];exact hm4.2.1
   · change nad8 m4 (1:Fin 4).castSucc+nad8 m4 (2:Fin 4).castSucc≤c.1.2.1
     simp only[naD6];exact hm4.2.2.1
   · change nad8 m4 (1:Fin 4).castSucc+2*nad8 m4 (2:Fin 4).castSucc≤c.1.2.2.2
     simp only[naD6];exact hm4.2.2.2.1
   · change nad8 m4 (0:Fin 4).castSucc+nad8 m4 (1:Fin 4).castSucc +
      nad8 m4 (2:Fin 4).castSucc≤c.1.1
     simp only[naD6];exact hm4.2.2.2.2
theorem neq4(c:Class4):(nag2 c).Finite:=by
 rw[na0A]
 exact(Support4Cap_finite _ _ _ _ _).image _
instance instFiniteSupport4Cap5 (c:Class4):Finite (nag2 c):=
 (neq4 c).to_subtype
theorem nb6e(c:Class4):(0:Exponent)∈nag2 c:=by
 simp[nag2]
theorem na5H{c1 c2:Class4}(h:leClass4 c1 c2):
  nag2 c1⊆nag2 c2:=by
 intro m hm
 exact⟨hm.1.trans h.2,hm.2.1.trans h.1.2.2.1,hm.2.2.1.trans h.1.2.1,
  hm.2.2.2.1.trans h.1.2.2.2,hm.2.2.2.2.1.trans h.1.1,hm.2.2.2.2.2⟩
theorem nb5P:nag2 zeroClass4=0:=by
 ext m
 simp only[nag2,zeroClass4,zeroCap4,Set.mem_ofPred_eq,Set.mem_zero]
 constructor
 · rintro ⟨h3,h2,h12,_,h012,h4⟩
   ext i;fin_cases i
   · change m 0=0;omega
   · change m 1=0;omega
   · change m 2=0;omega
   · change m 3=0;omega
   · change m 4=0;omega
 · rintro rfl;simp
theorem na7U{c1 c2:Class4}(h1:Chamber4 c1.1)(h2:Chamber4 c2.1):
  nag2 c1+nag2 c2=nag2 (addClass4 c1 c2):=by
 rw[na0A,na0A,na0A]
 have himg:nad8 '' Support4Cap c1.1.1 c1.1.2.1 c1.1.2.2.1 c1.1.2.2.2 c1.2 +
   nad8 '' Support4Cap c2.1.1 c2.1.2.1 c2.1.2.2.1 c2.1.2.2.2 c2.2 =
   nad8 '' (Support4Cap c1.1.1 c1.1.2.1 c1.1.2.2.1 c1.1.2.2.2 c1.2 +
    Support4Cap c2.1.1 c2.1.2.1 c2.1.2.2.1 c2.1.2.2.2 c2.2):=by
  ext m
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact⟨a+b,Set.add_mem_add ha hb,nbp4 a b⟩
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact⟨nad8 a,⟨a,ha,rfl⟩,nad8 b,⟨b,hb,rfl⟩,(nbp4 a b).symm⟩
 rw[himg,Support4Cap_add h1 h2]
 rfl
theorem na1I{c:Class4}(hc:Chamber4 c.1)(n:ℕ):
  n•nag2 c=nag2 (scaleClass4 n c):=by
 induction n with
 | zero=>simpa[scaleClass4,scaleCap4,zeroClass4,zeroCap4] using nb5P.symm
 | succ n ih=>
  rw[succ_nsmul,ih,na7U (chamber4_scale hc n) hc]
  rcases c with ⟨⟨d,t,u,w⟩,a⟩
  simp[addClass4,addCap4,scaleClass4,scaleCap4,Nat.succ_mul]
private def jetFinset4(d t u w:ℕ):Finset (ℕ×ℕ×ℕ):=
 (Finset.range (u+1)).biUnion fun l=>
  (Finset.range (min (t-l) (w-2*l)+1)).biUnion fun j=>
   (Finset.range (d-j-l+1)).image fun i=>(i,j,l)
private lemma ngE1(d t u w:ℕ):
  (jetFinset4 d t u w).card=count4 d t u w:=by
 have hdisj1:Set.PairwiseDisjoint (Finset.range (u+1):Set ℕ) fun l=>
   (Finset.range (min (t-l) (w-2*l)+1)).biUnion fun j=>
    (Finset.range (d-j-l+1)).image fun i=>(i,j,l):=by
  intro l1 _ l2 _ hne
  rw[Function.onFun,Finset.disjoint_left]
  intro p hp1 hp2
  simp only[Finset.mem_biUnion,Finset.mem_image,Finset.mem_range] at hp1 hp2
  rcases hp1 with ⟨_,_,_,_,rfl⟩
  rcases hp2 with ⟨_,_,_,_,hEq⟩
  exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
 unfold jetFinset4 count4
 rw[Finset.card_biUnion hdisj1]
 refine Finset.sum_congr rfl fun l _=> ?_
 have hdisj2:Set.PairwiseDisjoint (Finset.range (min (t-l) (w-2*l)+1):Set ℕ) fun j=>
   (Finset.range (d-j-l+1)).image fun i=>(i,j,l):=by
  intro j1 _ j2 _ hne
  rw[Function.onFun,Finset.disjoint_left]
  intro p hp1 hp2
  simp only[Finset.mem_image,Finset.mem_range] at hp1 hp2
  rcases hp1 with ⟨_,_,rfl⟩
  rcases hp2 with ⟨_,_,hEq⟩
  exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
 rw[Finset.card_biUnion hdisj2]
 refine Finset.sum_congr rfl fun j _=> ?_
 rw[Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).1),Finset.card_range]
private lemma sum_j_eq(d l m:ℕ)(hml:m+l≤d):
  2*((∑j∈Finset.range (m+1),(d-j-l+1):ℕ):ℤ) =
   ((m:ℤ)+1)*(2*d-2*l-m+2):=by
 induction m with
 | zero=>
  simp only[Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.sub_zero]
  have hcast:((d-l+1:ℕ):ℤ)=(d:ℤ)-l+1:=by omega
  rw[hcast];push_cast;ring
 | succ m ih=>
  rw[Finset.sum_range_succ,Nat.cast_add,mul_add,ih (by omega)]
  have hcast:((d-(m+1)-l+1:ℕ):ℤ)=(d:ℤ)-(m+1)-l+1:=by omega
  rw[hcast];push_cast;ring
theorem card_count4_eq{d t u w:ℕ}(hc:Chamber4 (d,t,u,w)):
  6*(count4 d t u w:ℤ) =
   ((u:ℤ)+1)*(6*d*t-3*d*u-3*t*t+u*u+6*d+3*t-4*u+6) -
    ((t:ℤ)+u-w)*((t:ℤ)+u-w+1) *
     (3*((d:ℤ)-t)+((t:ℤ)+u-w)+2):=by
 unfold Chamber4 at hc
 dsimp only at hc
 have hpart1:∀k:ℕ,k≤w-t →
   6*((∑l∈Finset.range (k+1),
    ∑j∈Finset.range (min (t-l) (w-2*l)+1),(d-j-l+1):ℕ):ℤ) =
    ((k:ℤ)+1)*(6*d*t-3*d*k-3*t*t+k*k+6*d+3*t-4*k+6):=by
  intro k hk
  induction k with
  | zero=>
   simp only[Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.sub_zero,mul_zero]
   have hmin:min t w=t:=min_eq_left (by omega)
   rw[hmin]
   have hj:=sum_j_eq d 0 t (by omega)
   simp only[Nat.sub_zero] at hj
   push_cast at hj ⊢;linarith
  | succ k ih=>
   rw[Finset.sum_range_succ,Nat.cast_add,mul_add,ih (by omega)]
   have hmin:min (t-(k+1)) (w-2*(k+1))=t-(k+1):=min_eq_left (by omega)
   rw[hmin]
   have hj:=sum_j_eq d (k+1) (t-(k+1)) (by omega)
   have hsub:((t-(k+1):ℕ):ℤ)=(t:ℤ)-(k+1):=by omega
   rw[hsub] at hj
   push_cast at hj ⊢;linarith
 have hpart2:∀u':ℕ,w-t≤u'→u'≤u →
   6*((∑l∈Finset.range (u'+1),
    ∑j∈Finset.range (min (t-l) (w-2*l)+1),(d-j-l+1):ℕ):ℤ) =
    ((u':ℤ)+1)*(6*d*t-3*d*u'-3*t*t+u'*u'+6*d+3*t-4*u'+6) -
     ((t:ℤ)+u'-w)*((t:ℤ)+u'-w+1) *
      (3*((d:ℤ)-t)+((t:ℤ)+u'-w)+2):=by
  intro u' hlo hhi
  induction u',hlo using Nat.le_induction with
  | base=>
   rw[hpart1 (w-t) le_rfl]
   have hsub:((w-t:ℕ):ℤ)=(w:ℤ)-t:=by omega
   rw[hsub];ring
  | succ u0 hlo0 ih=>
   rw[Finset.sum_range_succ,Nat.cast_add,mul_add,ih (by omega)]
   have hmin:min (t-(u0+1)) (w-2*(u0+1))=w-2*(u0+1):=min_eq_right (by omega)
   rw[hmin]
   have hj:=sum_j_eq d (u0+1) (w-2*(u0+1)) (by omega)
   have hsub:((w-2*(u0+1):ℕ):ℤ)=(w:ℤ)-2*(u0+1):=by omega
   rw[hsub] at hj
   push_cast at hj ⊢;linarith
 exact hpart2 u (by omega) le_rfl
theorem nqI2{d t u w:ℕ}(hc:Chamber4 (d,t,u,w)):
  (nag8 d t u w).ncard=count4 d t u w:=by
 classical
 unfold Chamber4 at hc;dsimp only at hc
 let e:nag8 d t u w ≃ jetFinset4 d t u w:=
  { toFun:=fun m=>
     ⟨(m.1 0,m.1 1,m.1 2),by
      unfold jetFinset4
      simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image]
      have hm:=m.2
      simp only[nag8,Set.mem_ofPred_eq] at hm
      refine⟨m.1 2,by omega,m.1 1,by omega,m.1 0,by omega,rfl⟩⟩
    invFun:=fun p=>
     ⟨Finsupp.equivFunOnFinite.symm ![p.1.1,p.1.2.1,p.1.2.2],by
      have hp:=p.2
      unfold jetFinset4 at hp
      simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hp
      rcases hp with ⟨l0,hl0,j0,hj0,i0,hi0,hEq⟩
      have hi:p.1.1=i0:=(Prod.mk.inj hEq).1.symm
      have hj:p.1.2.1=j0:=(Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
      have hl:p.1.2.2=l0:=(Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
      change p.1.2.2≤u∧p.1.2.1+p.1.2.2≤t ∧
       p.1.2.1+2*p.1.2.2≤w∧p.1.1+p.1.2.1+p.1.2.2≤d
      omega⟩
    left_inv:=fun m=>by
     apply Subtype.ext;ext i;fin_cases i<;>rfl
    right_inv:=fun p=>by
     apply Subtype.ext;rfl }
 rw[←Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_eq_fintype_card,
  Fintype.card_coe,ngE1]
theorem ngv4{d t u w:ℕ}(hc:Chamber4 (d,t,u,w))(A:ℕ):
  (Support4Cap d t u w A).ncard=(A+1)*count4 d t u w:=by
 classical
 let e:Support4Cap d t u w A ≃ Fin (A+1)×nag8 d t u w:=
  { toFun:=fun m=>
     ⟨⟨m.1 3,Nat.lt_succ_of_le m.2.1⟩,
     ⟨Finsupp.equivFunOnFinite.symm ![m.1 0,m.1 1,m.1 2],
      ⟨m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,m.2.2.2.2.2⟩⟩⟩
    invFun:=fun p=>
     ⟨Finsupp.equivFunOnFinite.symm ![p.2.1 0,p.2.1 1,p.2.1 2,p.1.1],
      ⟨Nat.lt_succ_iff.mp p.1.2,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩⟩
    left_inv:=fun m=>by
     apply Subtype.ext;ext i;fin_cases i<;>rfl
    right_inv:=fun p=>by
     apply Prod.ext
     · apply Fin.ext;rfl
     · apply Subtype.ext;ext i;fin_cases i<;>rfl }
 rw[←Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_prod,Nat.card_fin,
  Nat.card_coe_set_eq,nqI2 hc]
theorem card_Support4Cap_eq{d t u w:ℕ}(hc:Chamber4 (d,t,u,w))(A:ℕ):
  6*((Support4Cap d t u w A).ncard:ℤ) =
   ((A:ℤ)+1) *
    (((u:ℤ)+1)*(6*d*t-3*d*u-3*t*t+u*u+6*d+3*t-4*u+6) -
     ((t:ℤ)+u-w)*((t:ℤ)+u-w+1) *
      (3*((d:ℤ)-t)+((t:ℤ)+u-w)+2)):=by
 rw[ngv4 hc A,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
 linear_combination ((A:ℤ)+1)*card_count4_eq hc
theorem ngS6(c:Class4)(hc:Chamber4 c.1):
  6*((nag2 c).ncard:ℤ) =
   ((c.2:ℤ)+1) *
    (((c.1.2.2.1:ℤ)+1) *
     (6*c.1.1*c.1.2.1-3*c.1.1*c.1.2.2.1-3*c.1.2.1*c.1.2.1 +
      c.1.2.2.1*c.1.2.2.1+6*c.1.1+3*c.1.2.1-4*c.1.2.2.1+6) -
     ((c.1.2.1:ℤ)+c.1.2.2.1-c.1.2.2.2) *
      ((c.1.2.1:ℤ)+c.1.2.2.1-c.1.2.2.2+1) *
      (3*((c.1.1:ℤ)-c.1.2.1)+((c.1.2.1:ℤ)+c.1.2.2.1-c.1.2.2.2)+2)):=by
 rw[na0A,Set.ncard_image_of_injective _ nad8.injective]
 exact card_Support4Cap_eq hc c.2
instance instFiniteSupport4Cap5AddLast (c:Class4) (k:ℕ):
  Finite (nag2 c+k•lastSlotSet):=
 ((neq4 c).add (lastSlotSet_nsmul_finite k)).to_subtype
def family4(cs:Fin 4→ Class4):Family:=
 Fin.lastCases lastSlotSet (fun i=>nag2 (scaleClass4 2 (cs i)))
@[simp] lemma family4_castSucc (cs:Fin 4→ Class4) (i:Fin 4):
  family4 cs i.castSucc=nag2 (scaleClass4 2 (cs i)):=by
 simp[family4]
@[simp] lemma family4_last (cs:Fin 4→ Class4):
  family4 cs (Fin.last 4)=lastSlotSet:=
 Fin.lastCases_last
instance instFiniteFamily4 (cs:Fin 4→ Class4) (i:Fin 5):Finite (family4 cs i):=by
 refine Fin.lastCases ?_ ?_ i
 · rw[family4_last];infer_instance
 · intro j;rw[family4_castSucc];infer_instance
theorem zero_mem_family4(cs:Fin 4→ Class4)(i:Fin 5):(0:Exponent)∈family4 cs i:=by
 refine Fin.lastCases ?_ ?_ i
 · rw[family4_last];exact Or.inl rfl
 · intro j;rw[family4_castSucc];exact nb6e _
def CoversCoords4(cs:Fin 4→ Class4):Prop:=
 (∃i:Fin 4,1≤(cs i).1.1) ∧
 (∃i:Fin 4,1≤(cs i).1.2.1∧1≤(cs i).1.2.2.2∧1≤(cs i).1.1) ∧
 (∃i:Fin 4,1≤(cs i).1.2.2.1∧1≤(cs i).1.2.1∧1≤(cs i).1.2.2.2∧1≤(cs i).1.1) ∧
 (∃i:Fin 4,1≤(cs i).2)
theorem coversCoords4_of_unit{cs:Fin 4→ Class4}{i:Fin 4}
  (h:leClass4 unitClass4 (cs i)):CoversCoords4 cs:=
 ⟨⟨i,h.1.1⟩,
  ⟨i,h.1.2.1,le_trans (by decide:1≤2) h.1.2.2.2,h.1.1⟩,
  ⟨i,h.1.2.2.1,h.1.2.1,le_trans (by decide:1≤2) h.1.2.2.2,h.1.1⟩,
  ⟨i,h.2⟩⟩
theorem coords_family4{cs:Fin 4→ Class4}(hc:CoversCoords4 cs):
  ∀v:Fin 5, ∃i:Fin 5,Finsupp.single v 1∈family4 cs i:=by
 intro v
 fin_cases v
 · obtain⟨i,hi⟩:=hc.1
   refine⟨i.castSucc, ?_⟩
   rw[family4_castSucc]
   simp only[nag2,scaleClass4,scaleCap4,Set.mem_ofPred_eq,Finsupp.single_apply]
   norm_num;omega
 · obtain⟨i,ht,hw,hd⟩:=hc.2.1
   refine⟨i.castSucc, ?_⟩
   rw[family4_castSucc]
   simp only[nag2,scaleClass4,scaleCap4,Set.mem_ofPred_eq,Finsupp.single_apply]
   norm_num;omega
 · obtain⟨i,hu,ht,hw,hd⟩:=hc.2.2.1
   refine⟨i.castSucc, ?_⟩
   rw[family4_castSucc]
   simp only[nag2,scaleClass4,scaleCap4,Set.mem_ofPred_eq,Finsupp.single_apply]
   norm_num;omega
 · obtain⟨i,ha⟩:=hc.2.2.2
   refine⟨i.castSucc, ?_⟩
   rw[family4_castSucc]
   simp only[nag2,scaleClass4,scaleCap4,Set.mem_ofPred_eq,Finsupp.single_apply]
   norm_num;omega
 · refine⟨Fin.last 4, ?_⟩
   rw[family4_last]
   exact Or.inr rfl
def mixedDeg4(cs:Fin 4→ Class4)(I:Ideal Poly4)(S:Finset (Fin 4)):ℚ:=
 mixedDegree (family4 cs) (ext5 I) (S.image Fin.castSucc)
def HasCap4(P:Poly4)(c:Class4):Prop:=
 ∀m∈P.support,m∈Support4Cap c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2
theorem hasCap4_mono{P:Poly4}{c1 c2:Class4}(h:leClass4 c1 c2)(hP:HasCap4 P c1):
  HasCap4 P c2:=
 fun m hm=>Support4Cap_mono h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2 (hP m hm)
theorem hasCap4_zero(c:Class4):HasCap4 0 c:=by
 intro m hm;simp at hm
theorem hasCap4_C(c:Class4)(a:BaseField):HasCap4 (MvPolynomial.C a) c:=by
 intro m hm
 have hm0:m=0:=Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
 subst hm0
 exact zero_mem_Support4Cap _ _ _ _ _
theorem hasCap4_neg{P:Poly4}{c:Class4}(hP:HasCap4 P c):HasCap4 (-P) c:=by
 intro m hm
 rw[MvPolynomial.support_neg] at hm
 exact hP m hm
theorem hasCap4_add{P Q:Poly4}{c:Class4}(hP:HasCap4 P c)(hQ:HasCap4 Q c):
  HasCap4 (P+Q) c:=by
 intro m hm
 rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
 · exact hP m h1
 · exact hQ m h2
theorem hasCap4_sub{P Q:Poly4}{c:Class4}(hP:HasCap4 P c)(hQ:HasCap4 Q c):
  HasCap4 (P-Q) c:=by
 rw[sub_eq_add_neg]
 exact hasCap4_add hP (hasCap4_neg hQ)
theorem hasCap4_sum{ι:Type*}(s:Finset ι)(f:ι→ Poly4){c:Class4}
  (hf:∀i∈s,HasCap4 (f i) c):HasCap4 (∑i∈s,f i) c:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using hasCap4_zero c
 | insert i s hi ih=>
  rw[Finset.sum_insert hi]
  exact hasCap4_add (hf i (Finset.mem_insert_self _ _))
   (ih fun j hj=>hf j (Finset.mem_insert_of_mem hj))
theorem hasCap4_C_mul(a:BaseField){P:Poly4}{c:Class4}(hP:HasCap4 P c):
  HasCap4 (MvPolynomial.C a*P) c:=by
 intro m hm
 rw[←MvPolynomial.smul_eq_C_mul] at hm
 exact hP m (MvPolynomial.support_smul hm)
theorem hasCap4_mul{P Q:Poly4}{c1 c2:Class4}(hP:HasCap4 P c1)(hQ:HasCap4 Q c2):
  HasCap4 (P*Q) (addClass4 c1 c2):=by
 intro m hm
 have hmul:=MvPolynomial.support_mul P Q hm
 rw[Finset.mem_add] at hmul
 obtain⟨a,ha,b,hb,rfl⟩:=hmul
 have ha':=hP a ha
 have hb':=hQ b hb
 simp only[Support4Cap,addClass4,addCap4,Set.mem_ofPred_eq,Finsupp.add_apply] at ha' hb' ⊢
 omega
theorem hasCap4_pow{P:Poly4}{c:Class4}(hP:HasCap4 P c)(n:ℕ):
  HasCap4 (P^n) (scaleClass4 n c):=by
 induction n with
 | zero=>simpa[scaleClass4,scaleCap4,zeroClass4,zeroCap4] using hasCap4_C zeroClass4 1
 | succ n ih=>
  rw[pow_succ]
  have hmul:=hasCap4_mul ih hP
  have heq:addClass4 (scaleClass4 n c) c=scaleClass4 (n+1) c:=by
   rcases c with ⟨⟨d,t,u,w⟩,a⟩
   simp[addClass4,addCap4,scaleClass4,scaleCap4,Nat.succ_mul]
  rwa[heq] at hmul
theorem na91:HasCap4 (MvPolynomial.X (0:Fin 4)) na6z:=by
 intro m hm
 have h:m=Finsupp.single 0 1:=by simpa[MvPolynomial.support_X] using hm
 subst h;simp[Support4Cap,na6z]
theorem na6g:HasCap4 (MvPolynomial.X (1:Fin 4)) (ray2,0):=by
 intro m hm
 have h:m=Finsupp.single 1 1:=by simpa[MvPolynomial.support_X] using hm
 subst h;simp[Support4Cap,ray2]
theorem na1i:HasCap4 (MvPolynomial.X (2:Fin 4)) nag9:=by
 intro m hm
 have h:m=Finsupp.single 2 1:=by simpa[MvPolynomial.support_X] using hm
 subst h;simp[Support4Cap,nag9]
theorem na8F:HasCap4 (MvPolynomial.X (3:Fin 4)) UClass4:=by
 intro m hm
 have h:m=Finsupp.single 3 1:=by simpa[MvPolynomial.support_X] using hm
 subst h;simp[Support4Cap,UClass4]
lemma nC5q{cs:Fin 4→ Class4}{i:Fin 4}{D:Poly4}
  (hD:HasCap4 D (cs i)):
  (∀m∈(toGeo5 D).support,m∈family4 cs i.castSucc) ∧
  (∀m∈((toGeo5 D)^2).support,m∈family4 cs i.castSucc):=by
 have h1:∀m∈(toGeo5 D).support,m∈nag2 (cs i):=by
  intro m hm
  have hm':m∈(MvPolynomial.rename Fin.castSucc
    (MvPolynomial.map (algebraMap BaseField GeoField) D)).support:=hm
  rw[MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm'
  obtain⟨m4,hm4,rfl⟩:=Finset.mem_image.mp hm'
  have hm4D:=MvPolynomial.support_map_subset (algebraMap BaseField GeoField) D hm4
  rw[na0A]
  exact⟨m4,hD m4 hm4D,rfl⟩
 have hle:leClass4 (cs i) (scaleClass4 2 (cs i)):=by
  rcases cs i with ⟨⟨d,t,u,w⟩,a⟩
  unfold leClass4 leCap4 scaleClass4 scaleCap4;dsimp only;omega
 refine⟨fun m hm=>by rw[family4_castSucc];exact na5H hle (h1 m hm), ?_⟩
 intro m hm
 rw[family4_castSucc]
 rw[pow_two] at hm
 have hmul:=MvPolynomial.support_mul (toGeo5 D) (toGeo5 D) hm
 rw[Finset.mem_add] at hmul
 obtain⟨a,ha,b,hb,rfl⟩:=hmul
 have ha':=h1 a ha
 have hb':=h1 b hb
 simp only[nag2,scaleClass4,scaleCap4,Set.mem_ofPred_eq,Finsupp.add_apply] at ha' hb' ⊢
 omega
def sumClass4(cs:Fin 4→ Class4)(t:Fin 4→ℕ):Class4:=
 ((∑i:Fin 4,t i*(cs i).1.1,
  ∑i:Fin 4,t i*(cs i).1.2.1,
  ∑i:Fin 4,t i*(cs i).1.2.2.1,
  ∑i:Fin 4,t i*(cs i).1.2.2.2),
  ∑i:Fin 4,t i*(cs i).2)
lemma nb9h{cs:Fin 4→ Class4}(hc:∀i,Chamber4 (cs i).1)(t:Fin 4→ℕ):
  Chamber4 (sumClass4 cs t).1:=by
 unfold Chamber4 sumClass4
 dsimp only
 refine⟨Finset.sum_le_sum fun i _=>Nat.mul_le_mul_left _ (hc i).1,
  Finset.sum_le_sum fun i _=>Nat.mul_le_mul_left _ (hc i).2.1, ?_, ?_⟩
 · refine max_le
    (Finset.sum_le_sum fun i _=>Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (hc i).2.2.1))
    ?_
   rw[Finset.mul_sum]
   refine Finset.sum_le_sum fun i _=> ?_
   calc 2*(t i*(cs i).1.2.2.1)=t i*(2*(cs i).1.2.2.1):=by ring
    _≤t i*(cs i).1.2.2.2:=Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (hc i).2.2.1)
 · rw[←Finset.sum_add_distrib]
   refine Finset.sum_le_sum fun i _=> ?_
   rw[←Nat.mul_add]
   exact Nat.mul_le_mul_left _ (hc i).2.2.2
private lemma finset_sum_mem_sum{ι:Type*} [DecidableEq ι](s:Finset ι)
  {f:ι→Exponent}{S:ι→ Set Exponent}(h:∀i∈s,f i∈S i):
  (∑i∈s,f i)∈ ∑i∈s,S i:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih=>
  rw[Finset.sum_insert hi,Finset.sum_insert hi]
  exact Set.add_mem_add (h i (Finset.mem_insert_self _ _))
   (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
private lemma diagonalExponents_family4(cs:Fin 4→ Class4)(hc:∀i,Chamber4 (cs i).1)
  (t:Grade):
  diagonalExponents (family4 cs) t =
   nag2 (scaleClass4 2 (sumClass4 cs (fun i=>t i.castSucc))) +
    (t (Fin.last 4))•lastSlotSet:=by
 classical
 have hsum4:∀(s:Finset (Fin 4)),
   (∑i∈s,(t i.castSucc)•nag2 (scaleClass4 2 (cs i))) =
    nag2 (scaleClass4 2
     ((∑i∈s,t i.castSucc*(cs i).1.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.2.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.2.2),
      ∑i∈s,t i.castSucc*(cs i).2)):=by
  intro s
  induction s using Finset.induction_on with
  | empty=>
   simp only[Finset.sum_empty]
   simpa[scaleClass4,scaleCap4,zeroClass4,zeroCap4] using nb5P.symm
  | insert i s hi ih=>
   rw[Finset.sum_insert hi,ih,na1I (chamber4_scale (hc i) 2)]
   have hch1:Chamber4 (scaleClass4 (t i.castSucc) (scaleClass4 2 (cs i))).1:=
    chamber4_scale (chamber4_scale (hc i) 2) _
   have hch2_inner:Chamber4
     (∑j∈s,t j.castSucc*(cs j).1.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.2.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.2.2):=by
    unfold Chamber4;dsimp only
    refine⟨Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (hc j).1,
     Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (hc j).2.1, ?_, ?_⟩
    · refine max_le
       (Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (hc j).2.2.1))
       ?_
      rw[Finset.mul_sum]
      refine Finset.sum_le_sum fun j _=> ?_
      calc 2*(t j.castSucc*(cs j).1.2.2.1)=t j.castSucc*(2*(cs j).1.2.2.1):=by ring
       _≤t j.castSucc*(cs j).1.2.2.2:=Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (hc j).2.2.1)
    · rw[←Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _=> ?_
      rw[←Nat.mul_add]
      exact Nat.mul_le_mul_left _ (hc j).2.2.2
   have hch2:Chamber4 (scaleClass4 2
     ((∑j∈s,t j.castSucc*(cs j).1.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.2.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.2.2),
      ∑j∈s,t j.castSucc*(cs j).2)).1:=chamber4_scale hch2_inner 2
   rw[na7U hch1 hch2]
   congr 1
   simp only[addClass4,addCap4,scaleClass4,scaleCap4,Finset.sum_insert hi]
   refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_<;>ring
 have hdiag:diagonalExponents (family4 cs) t =
   ∑i:Fin 5,(t i)•family4 cs i:=by
  ext m
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hmem:∀i:Fin 5,(∑j:Fin (t i),u i j)∈(t i)•family4 cs i:=by
     intro i
     have hstep:∀(k:ℕ) (f:Fin k→Exponent),(∀j,f j∈family4 cs i) →
       (∑j:Fin k,f j)∈k•family4 cs i:=by
      intro k
      induction k with
      | zero=>intro f _;simp
      | succ k ih=>
       intro f hf
       rw[Fin.sum_univ_castSucc,succ_nsmul]
       exact Set.add_mem_add (ih _ fun j=>hf j.castSucc) (hf (Fin.last k))
     exact hstep (t i) (u i) (hu i)
    exact finset_sum_mem_sum Finset.univ (fun i _=>hmem i)
  · intro hm
    have hex:∀(s:Finset (Fin 5)) {m:Exponent},m∈ ∑i∈s,(t i)•family4 cs i →
      ∃u:(i:Fin 5)→Fin (t i)→Exponent,
       (∀i∈s, ∀j,u i j∈family4 cs i)∧m= ∑i∈s, ∑j,u i j:=by
     intro s
     induction s using Finset.induction_on with
     | empty=>
      intro m hm;simp only[Finset.sum_empty,Set.mem_zero] at hm;subst hm
      exact⟨fun _ _=>0,fun _ h=>(Finset.notMem_empty _ h).elim,by simp⟩
     | insert i s hi ih=>
      intro m hm
      rw[Finset.sum_insert hi] at hm
      rcases hm with ⟨a,ha,b,hb,rfl⟩
      obtain⟨u,hu,rfl⟩:=ih hb
      have h1:∀(k:ℕ) {a:Exponent},a∈k•family4 cs i →
        ∃v:Fin k→Exponent,(∀j,v j∈family4 cs i)∧a= ∑j,v j:=by
       intro k
       induction k with
       | zero=>
        intro a ha;simp only[zero_smul,Set.mem_zero] at ha;subst ha
        exact⟨fun j=>j.elim0,fun j=>j.elim0,by simp⟩
       | succ k ihk=>
        intro a ha;rw[succ_nsmul] at ha
        rcases ha with ⟨a1,ha1,a2,ha2,rfl⟩
        obtain⟨v,hv,rfl⟩:=ihk ha1
        refine⟨Fin.snoc v a2,fun j=>Fin.lastCases (by simpa using ha2) (fun j'=>by simpa using hv j') j, ?_⟩
        rw[Fin.sum_univ_castSucc];simp
      obtain⟨v,hv,rfl⟩:=h1 (t i) ha
      refine⟨Function.update u i v, ?_, ?_⟩
      · intro k hk j
        rcases Finset.mem_insert.mp hk with rfl | hks
        · simp[hv j]
        · have hne:k≠i:=fun he=>hi (he ▸ hks)
          simp[Function.update_of_ne hne,hu k hks j]
      · rw[Finset.sum_insert hi,Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk=> ?_
        have hne:k≠i:=fun he=>hi (he ▸ hk)
        simp[Function.update_of_ne hne]
    obtain⟨u,hu,rfl⟩:=hex Finset.univ hm
    exact⟨u,fun i j=>hu i (Finset.mem_univ i) j,rfl⟩
 rw[hdiag,Fin.sum_univ_castSucc]
 have hcast:(∑i:Fin 4,(t i.castSucc)•family4 cs i.castSucc) =
   ∑i:Fin 4,(t i.castSucc)•nag2 (scaleClass4 2 (cs i)):=by
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[family4_castSucc]
 rw[hcast,hsum4 Finset.univ,family4_last]
 rfl
private lemma proj54_monomial_emb45(m4:Fin 4 →₀ ℕ)(c:GeoField):
  proj54 (MvPolynomial.monomial (nad8 m4) c)=MvPolynomial.monomial m4 c:=by
 have hren:MvPolynomial.monomial (nad8 m4) c =
   MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial m4 c):=by
  rw[MvPolynomial.rename_monomial];rfl
 rw[hren,na7I]
private lemma proj54_monomial_of_last_ne_zero{m:Exponent}(hm4:m 4≠0)(c:GeoField):
  proj54 (MvPolynomial.monomial m c)=0:=by
 have hsplit:m=(m-Finsupp.single (4:Fin 5) 1)+Finsupp.single (4:Fin 5) 1:=by
  ext i
  by_cases hi:i=4
  · subst hi;simp only[Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
  · simp only[Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
     ite_eq_right (Ne.symm hi),Nat.sub_zero,add_zero]
 have hmul:MvPolynomial.monomial m c =
   MvPolynomial.monomial (m-Finsupp.single (4:Fin 5) 1) c*MvPolynomial.X 4:=by
  have hX4:(MvPolynomial.X (4:Fin 5):GeoJets5)=MvPolynomial.monomial (Finsupp.single 4 1) 1:=rfl
  rw[hX4,MvPolynomial.monomial_mul_monomial,mul_one, ←hsplit]
 rw[hmul,map_mul,na8O,mul_zero]
private lemma affineHilbertFunction_span_X4_eq(c:Class4)(hc:Chamber4 c.1)(k N:ℕ):
  MvPolynomial.affineHilbertFunction
   ((Ideal.span {MvPolynomial.X (4:Fin 5)}:Ideal GeoJets5).comap
    (MvPolynomial.monomialMap GeoField (nag2 c+k•lastSlotSet))) N =
  (nag2 (scaleClass4 N c)).ncard:=by
 classical
 let S:=nag2 c+k•lastSlotSet
 have h0S:(0:Exponent)∈S:=by
  simpa only[add_zero] using Set.add_mem_add (nb6e c) (zero_mem_nsmul_lastSlotSet k)
 let IX4:Ideal GeoJets5:=Ideal.span {MvPolynomial.X (4:Fin 5)}
 have hquot:=K1_13_6_2_4_1_2.quotient_image_finrank
  (MvPolynomial.restrictTotalDegree S GeoField N)
  (IX4.comap (MvPolynomial.monomialMap GeoField S))
  IX4 (MvPolynomial.monomialMap GeoField S) le_rfl (fun _ _ h=>h)
 have haff:=K1_13_6_2_4_1_2.affine_image S h0S N
 change Module.finrank GeoField
   ((MvPolynomial.restrictTotalDegree S GeoField N).map
    (Ideal.Quotient.mkₐ GeoField _).toLinearMap)=_
 rw[hquot,haff]
 let eqv:(GeoJets5 ⧸ IX4) ≃ₗ[GeoField] MvPolynomial (Fin 4) GeoField:=
  LinearEquiv.ofBijective
   (Ideal.Quotient.liftₐ IX4 proj54 (fun g hg=>
    RingHom.mem_ker.mp (nbs6.symm ▸ hg))).toLinearMap
   ⟨by
    intro x y hxy
    obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
    obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
    have hsub:proj54 (a-b)=0:=by rw[map_sub,sub_eq_zero];exact hxy
    exact sub_eq_zero.mp (by
     rw[←map_sub]
     refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
     change a-b∈Ideal.span {MvPolynomial.X (4:Fin 5)}
     rw[←nbs6]
     exact RingHom.mem_ker.mpr hsub),
    fun q=>⟨Ideal.Quotient.mk _ (MvPolynomial.rename Fin.castSucc q),na7I q⟩⟩
 let S4:=Support4Cap (N*c.1.1) (N*c.1.2.1) (N*c.1.2.2.1) (N*c.1.2.2.2) (N*c.2)
 have hmap_eq:((MvPolynomial.restrictSupport GeoField (N•S)).map
   (Ideal.Quotient.mkₐ GeoField IX4).toLinearMap).map eqv.toLinearMap =
   MvPolynomial.restrictSupport GeoField S4:=by
  have hNS:N•S=nag2 (scaleClass4 N c)+(N*k)•lastSlotSet:=by
   have hadd:∀(A B:Set Exponent) (n:ℕ),n•(A+B)=n•A+n•B:=by
    intro A B n
    induction n with
    | zero=>simp
    | succ n ih=>
     rw[succ_nsmul,succ_nsmul,succ_nsmul,ih]
     ext x;constructor
     · rintro ⟨_,⟨a1,ha1,b1,hb1,rfl⟩,_,⟨a2,ha2,b2,hb2,rfl⟩,rfl⟩
       exact⟨a1+a2,Set.add_mem_add ha1 ha2,b1+b2,Set.add_mem_add hb1 hb2,
        by dsimp only;rw[add_assoc,add_left_comm a2, ←add_assoc]⟩
     · rintro ⟨_,⟨a1,ha1,a2,ha2,rfl⟩,_,⟨b1,hb1,b2,hb2,rfl⟩,rfl⟩
       exact⟨a1+b1,Set.add_mem_add ha1 hb1,a2+b2,Set.add_mem_add ha2 hb2,
        by dsimp only;rw[add_assoc,add_left_comm b1, ←add_assoc]⟩
   rw[hadd,na1I hc N,mul_smul]
  have hzero_nk:(0:Exponent)∈(N*k)•lastSlotSet:=zero_mem_nsmul_lastSlotSet (N*k)
  have hlast_only_all:∀(n:ℕ) {m:Exponent},m∈n•lastSlotSet→ ∀i:Fin 4,m i.castSucc=0:=by
   intro n
   induction n with
   | zero=>intro m hm;simp only[zero_smul,Set.mem_zero] at hm;subst hm;intro i;simp
   | succ n ih=>
    intro m hm
    rw[succ_nsmul] at hm
    rcases hm with ⟨a,ha,b,hb,rfl⟩
    intro i
    rw[Finsupp.add_apply,ih ha i,zero_add]
    rcases hb with rfl | rfl
    · simp
    · exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)
  have hlast_only:∀m∈(N*k)•lastSlotSet, ∀i:Fin 4,m i.castSucc=0:=
   fun _ hm=>hlast_only_all (N*k) hm
  apply le_antisymm
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    change proj54 p∈MvPolynomial.restrictSupport GeoField S4
    have hsum:=p.support_sum_monomial_coeff
    rw[←hsum,map_sum]
    refine Submodule.sum_mem _ fun m hm=> ?_
    have hmS:=((MvPolynomial.mem_restrictSupport_iff GeoField).mp hp) hm
    rw[hNS] at hmS
    rcases hmS with ⟨a,ha,b,hb,rfl⟩
    by_cases hb4:b 4=0
    · have hb0:b=0:=by
       ext i;refine Fin.lastCases hb4 (fun j=>hlast_only b hb j) i
      subst hb0;dsimp only;rw[add_zero]
      rw[na0A] at ha
      obtain⟨a4,ha4,rfl⟩:=ha
      rw[proj54_monomial_emb45,MvPolynomial.monomial_mem_restrictSupport]
      exact Or.inl ha4
    · have hab4:(a+b) 4≠0:=by rw[Finsupp.add_apply,ha.2.2.2.2.2,zero_add];exact hb4
      rw[proj54_monomial_of_last_ne_zero hab4];exact Submodule.zero_mem _
  · intro q hq
    refine⟨Ideal.Quotient.mk _ (MvPolynomial.rename Fin.castSucc q),
     ⟨MvPolynomial.rename Fin.castSucc q, ?_,rfl⟩,na7I q⟩
    rw[SetLike.mem_coe,MvPolynomial.mem_restrictSupport_iff]
    rw[MvPolynomial.mem_restrictSupport_iff] at hq
    intro m hm
    rw[MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
    obtain⟨m4,hm4,rfl⟩:=Finset.mem_image.mp hm
    rw[hNS]
    have hm5:nad8 m4∈nag2 (scaleClass4 N c):=by
     rw[na0A];exact⟨m4,hq hm4,rfl⟩
    have hadd5:nad8 m4∈nag2 (scaleClass4 N c)+(N*k)•lastSlotSet:=by
     simpa only[add_zero] using Set.add_mem_add hm5 hzero_nk
    exact hadd5
 have hfin_eq:Module.finrank GeoField
   ((MvPolynomial.restrictSupport GeoField (N•S)).map
    (Ideal.Quotient.mkₐ GeoField IX4).toLinearMap) =
   Module.finrank GeoField (MvPolynomial.restrictSupport GeoField S4):=by
  rw[←hmap_eq]
  exact(Submodule.equivMapOfInjective eqv.toLinearMap eqv.injective _).finrank_eq
 rw[hfin_eq,Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport GeoField S4),
  Nat.card_coe_set_eq,na0A,Set.ncard_image_of_injective _ nad8.injective]
 rfl
private lemma nh0g(c:Class4)(hc:Chamber4 c.1)(k:ℕ):
  (MvPolynomial.affineHilbertPolynomial
   ((Ideal.span {MvPolynomial.X (4:Fin 5)}:Ideal GeoJets5).comap
    (MvPolynomial.monomialMap GeoField (nag2 c+k•lastSlotSet)))).coeff 4 =
  ((c.2:ℚ)*(J4 c.1:ℚ))/6:=by
 let d:ℚ:=c.1.1;let t:ℚ:=c.1.2.1;let u:ℚ:=c.1.2.2.1;let w:ℚ:=c.1.2.2.2
 let A:ℚ:=c.2
 let a:ℚ:=t+u-w
 let J3in:ℚ:=6*d*t-3*d*u-3*t*t+u*u
 let L1in:ℚ:=6*d+3*t-4*u
 let Q3:ℚ:=u*J3in-a*a*(3*(d-t)+a)
 let Q2:ℚ:=u*L1in+J3in-(2*a*a+a*(3*(d-t)+a))
 let Q1:ℚ:=6*u+L1in-2*a
 let P:Polynomial ℚ:=
  Polynomial.C (A*Q3/6)*Polynomial.X^4 +
  Polynomial.C ((A*Q2+Q3)/6)*Polynomial.X^3 +
  Polynomial.C ((A*Q1+Q2)/6)*Polynomial.X^2 +
  Polynomial.C ((6*A+Q1)/6)*Polynomial.X +
  Polynomial.C 1
 have hPeq:P=MvPolynomial.affineHilbertPolynomial
   ((Ideal.span {MvPolynomial.X (4:Fin 5)}:Ideal GeoJets5).comap
    (MvPolynomial.monomialMap GeoField (nag2 c+k•lastSlotSet))):=by
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀:=0) fun N _=> ?_
  rw[affineHilbertFunction_span_X4_eq c hc k N]
  have hcard:=ngS6 (scaleClass4 N c) (chamber4_scale hc N)
  have hcardQ:(6:ℚ)*(((nag2 (scaleClass4 N c)).ncard:ℕ):ℚ) =
    (((scaleClass4 N c).2:ℚ)+1) *
     ((((scaleClass4 N c).1.2.2.1:ℚ)+1) *
      (6*(scaleClass4 N c).1.1*(scaleClass4 N c).1.2.1 -
       3*(scaleClass4 N c).1.1*(scaleClass4 N c).1.2.2.1 -
       3*(scaleClass4 N c).1.2.1*(scaleClass4 N c).1.2.1 +
       (scaleClass4 N c).1.2.2.1*(scaleClass4 N c).1.2.2.1 +
       6*(scaleClass4 N c).1.1+3*(scaleClass4 N c).1.2.1 -
       4*(scaleClass4 N c).1.2.2.1+6) -
      (((scaleClass4 N c).1.2.1:ℚ)+(scaleClass4 N c).1.2.2.1-(scaleClass4 N c).1.2.2.2) *
       (((scaleClass4 N c).1.2.1:ℚ)+(scaleClass4 N c).1.2.2.1-(scaleClass4 N c).1.2.2.2+1) *
       (3*(((scaleClass4 N c).1.1:ℚ)-(scaleClass4 N c).1.2.1) +
        (((scaleClass4 N c).1.2.1:ℚ)+(scaleClass4 N c).1.2.2.1-(scaleClass4 N c).1.2.2.2)+2)):=by
   exact_mod_cast hcard
  have hPeval:6*P.eval (N:ℚ)=(6:ℚ)*(((nag2 (scaleClass4 N c)).ncard:ℕ):ℚ):=by
   rw[hcardQ]
   simp only[P,Q3,Q2,Q1,J3in,L1in,a,d,t,u,w,A,scaleClass4,scaleCap4,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
   push_cast;ring
  linarith
 rw[←hPeq]
 simp only[P,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,
  Polynomial.coeff_C]
 norm_num
 simp only[Q3,J3in,a,d,t,u,w,A,J4,J4Z]
 push_cast;ring
private lemma affineHilbertPolynomial_comap_congr{I:Ideal GeoJets5}{S1 S2:Set Exponent}
  [Finite S1][Finite S2](h:S1=S2):
  MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap GeoField S1)) =
  MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap GeoField S2)):=by
 subst h;congr!
private def F4Q(c0 c1 c2 c3:Class4):ℚ:=(I4 c0 c1 c2 c3:ℚ)
private lemma F4Q_diag(c:Class4):F4Q c c c c=4*(c.2:ℚ)*(J4 c.1:ℚ):=by
 unfold F4Q;exact_mod_cast I4_diag c
private lemma naC9(c0 c1 c2 c3:Class4):F4Q c0 c1 c2 c3=F4Q c1 c0 c2 c3:=by
 unfold F4Q;exact_mod_cast na1M c0 c1 c2 c3
private lemma nas0(c0 c1 c2 c3:Class4):F4Q c0 c1 c2 c3=F4Q c0 c2 c1 c3:=by
 unfold F4Q;exact_mod_cast nbf3 c0 c1 c2 c3
private lemma naA1(c0 c1 c2 c3:Class4):F4Q c0 c1 c2 c3=F4Q c0 c1 c3 c2:=by
 unfold F4Q;exact_mod_cast nbf4 c0 c1 c2 c3
private lemma nbf1(a b c1 c2 c3:Class4):
  F4Q (addClass4 a b) c1 c2 c3=F4Q a c1 c2 c3+F4Q b c1 c2 c3:=by
 unfold F4Q;exact_mod_cast I4_add_left a b c1 c2 c3
private lemma nbB1(c0 a b c2 c3:Class4):
  F4Q c0 (addClass4 a b) c2 c3=F4Q c0 a c2 c3+F4Q c0 b c2 c3:=by
 rw[naC9,nbf1,naC9 a,naC9 b]
private lemma nb6n(c0 c1 a b c3:Class4):
  F4Q c0 c1 (addClass4 a b) c3=F4Q c0 c1 a c3+F4Q c0 c1 b c3:=by
 rw[nas0,nbB1,nas0 c0 a,nas0 c0 b]
private lemma ne7i(c0 c1 c2 a b:Class4):
  F4Q c0 c1 c2 (addClass4 a b)=F4Q c0 c1 c2 a+F4Q c0 c1 c2 b:=by
 rw[naA1,nb6n,naA1 c0 c1 a,naA1 c0 c1 b]
private lemma nc0o(x v:Class4):
  F4Q (addClass4 x v) (addClass4 x v) (addClass4 x v) (addClass4 x v)-F4Q x x x x =
   4*F4Q x x x v+6*F4Q x x v v+4*F4Q x v v v+F4Q v v v v:=by
 simp only[nbf1,nbB1,nb6n,ne7i]
 have h1:F4Q x x v x=F4Q x x x v:=naA1 _ _ _ _
 have h2:F4Q x v x x=F4Q x x x v:=by rw[nas0,naA1]
 have h3:F4Q v x x x=F4Q x x x v:=by rw[naC9,nas0,naA1]
 have h4:F4Q x v x v=F4Q x x v v:=nas0 _ _ _ _
 have h5:F4Q x v v x=F4Q x x v v:=by rw[naA1,nas0]
 have h6:F4Q v x x v=F4Q x x v v:=by rw[naC9,nas0]
 have h7:F4Q v x v x=F4Q x x v v:=by rw[naC9,naA1,nas0]
 have h8:F4Q v v x x=F4Q x x v v:=by rw[nas0,naC9,naA1,nas0]
 have h9:F4Q v x v v=F4Q x v v v:=naC9 _ _ _ _
 have h10:F4Q v v x v=F4Q x v v v:=by rw[nas0,naC9]
 have h11:F4Q v v v x=F4Q x v v v:=by rw[naA1,nas0,naC9]
 rw[h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
 ring
private lemma nc0p(x v0 v1:Class4):
  (F4Q (addClass4 (addClass4 x v1) v0) (addClass4 (addClass4 x v1) v0)
     (addClass4 (addClass4 x v1) v0) (addClass4 (addClass4 x v1) v0) -
   F4Q (addClass4 x v1) (addClass4 x v1) (addClass4 x v1) (addClass4 x v1)) -
  (F4Q (addClass4 x v0) (addClass4 x v0) (addClass4 x v0) (addClass4 x v0)-F4Q x x x x) =
   12*F4Q x x v0 v1+12*F4Q x v0 v0 v1+12*F4Q x v0 v1 v1 +
   4*F4Q v0 v0 v0 v1+6*F4Q v0 v0 v1 v1+4*F4Q v0 v1 v1 v1:=by
 rw[nc0o (addClass4 x v1) v0,nc0o x v0]
 simp only[nbf1,nbB1,nb6n]
 have h1:F4Q x x v1 v0=F4Q x x v0 v1:=naA1 _ _ _ _
 have h2:F4Q x v1 x v0=F4Q x x v0 v1:=by rw[nas0,naA1]
 have h3:F4Q v1 x x v0=F4Q x x v0 v1:=by rw[naC9,nas0,naA1]
 have h4:F4Q x v1 v1 v0=F4Q x v0 v1 v1:=by rw[naA1,nas0]
 have h5:F4Q v1 x v1 v0=F4Q x v0 v1 v1:=by rw[naC9,naA1,nas0]
 have h6:F4Q v1 v1 x v0=F4Q x v0 v1 v1:=by rw[nas0,naC9,naA1,nas0]
 have h7:F4Q v1 v1 v1 v0=F4Q v0 v1 v1 v1:=by rw[naA1,nas0,naC9]
 have h8:F4Q x v1 v0 v0=F4Q x v0 v0 v1:=by rw[nas0,naA1]
 have h9:F4Q v1 x v0 v0=F4Q x v0 v0 v1:=by rw[naC9,nas0,naA1]
 have h10:F4Q v1 v1 v0 v0=F4Q v0 v0 v1 v1:=by rw[nas0,naC9,naA1,nas0]
 have h11:F4Q v1 v0 v0 v0=F4Q v0 v0 v0 v1:=by rw[naC9,nas0,naA1]
 rw[h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
 ring
private lemma nc0q(x v0 v1 v2:Class4):
  let g:=fun y:Class4=>F4Q y y y y
  ((g (addClass4 (addClass4 (addClass4 x v2) v1) v0)-g (addClass4 (addClass4 x v2) v1)) -
   (g (addClass4 (addClass4 x v2) v0)-g (addClass4 x v2))) -
  ((g (addClass4 (addClass4 x v1) v0)-g (addClass4 x v1)) -
   (g (addClass4 x v0)-g x)) =
   24*F4Q x v0 v1 v2+12*F4Q v0 v0 v1 v2+12*F4Q v0 v1 v1 v2+12*F4Q v0 v1 v2 v2:=by
 dsimp only
 rw[nc0p (addClass4 x v2) v0 v1,nc0p x v0 v1]
 simp only[nbf1,nbB1]
 have h1:F4Q x v2 v0 v1=F4Q x v0 v1 v2:=by rw[nas0,naA1]
 have h2:F4Q v2 x v0 v1=F4Q x v0 v1 v2:=by rw[naC9,nas0,naA1]
 have h3:F4Q v2 v2 v0 v1=F4Q v0 v1 v2 v2:=by rw[nas0,naC9,naA1,nas0]
 have h4:F4Q v2 v0 v0 v1=F4Q v0 v0 v1 v2:=by rw[naC9,nas0,naA1]
 have h5:F4Q v2 v0 v1 v1=F4Q v0 v1 v1 v2:=by rw[naC9,nas0,naA1]
 rw[h1,h2,h3,h4,h5]
 ring
private lemma ne7j(x v0 v1 v2 v3:Class4):
  let g:=fun y:Class4=>F4Q y y y y
  let d3:=fun y:Class4=>
   ((g (addClass4 (addClass4 (addClass4 y v2) v1) v0)-g (addClass4 (addClass4 y v2) v1)) -
    (g (addClass4 (addClass4 y v2) v0)-g (addClass4 y v2))) -
   ((g (addClass4 (addClass4 y v1) v0)-g (addClass4 y v1)) -
    (g (addClass4 y v0)-g y))
  d3 (addClass4 x v3)-d3 x=24*F4Q v0 v1 v2 v3:=by
 dsimp only
 rw[nc0q (addClass4 x v3) v0 v1 v2,nc0q x v0 v1 v2,nbf1]
 have h1:F4Q v3 v0 v1 v2=F4Q v0 v1 v2 v3:=by rw[naC9,nas0,naA1]
 rw[h1]
 ring
theorem na65(cs:Fin 4→ Class4)(hc:∀i,Chamber4 (cs i).1):
  mixedDeg4 cs ⊥ Finset.univ=(I4 (cs 0) (cs 1) (cs 2) (cs 3):ℚ):=by
 unfold mixedDeg4 mixedDegree
 rw[ext5_bot]
 have hcard:(Finset.univ.image Fin.castSucc:Finset (Fin 5)).card=4:=by
  rw[Finset.card_image_of_injective _ (Fin.castSucc_injective 4),Finset.card_univ,Fintype.card_fin]
 rw[hcard]
 have hsum:(∑J∈(Finset.univ.image Fin.castSucc:Finset (Fin 5)).powerset,
   (-1:ℚ)^(4-J.card) *
    (MvPolynomial.affineHilbertPolynomial
     ((Ideal.span {MvPolynomial.X (4:Fin 5)}:Ideal GeoJets5).comap
      (MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) (positiveDiagonal J))))).coeff 4) =
   ∑K∈(Finset.univ:Finset (Fin 4)).powerset,
    (-1:ℚ)^(4-K.card) *
     (let s:=sumClass4 cs (fun i=>if i∈K then 2 else 1)
      (2/3:ℚ)*F4Q s s s s):=by
  refine Finset.sum_bij (fun J _=>Finset.univ.filter fun i:Fin 4=>i.castSucc∈J) ?_ ?_ ?_ ?_
  · intro J _;exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro J1 hJ1 J2 hJ2 hEq
    have hsub1:=Finset.mem_powerset.mp hJ1
    have hsub2:=Finset.mem_powerset.mp hJ2
    ext x
    refine Fin.lastCases ?_ ?_ x
    · constructor<;>intro hx
      · have:=hsub1 hx;simp at this
      · have:=hsub2 hx;simp at this
    · intro i
      have hi:=Finset.ext_iff.mp hEq i
      simpa using hi
  · intro K _
    refine⟨K.image Fin.castSucc,Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ _)), ?_⟩
    ext i;simp[(Fin.castSucc_injective 4).eq_iff]
  · intro J hJ
    have hsub:=Finset.mem_powerset.mp hJ
    set K:=Finset.univ.filter fun i:Fin 4=>i.castSucc∈J
    have hKJ:K.image Fin.castSucc=J:=by
     ext x;refine Fin.lastCases ?_ ?_ x
     · simp only[Finset.mem_image,Fin.castSucc_ne_last,and_false,exists_false,false_iff]
       intro hx;have:=hsub hx;simp at this
     · intro i;simp[K,(Fin.castSucc_injective 4).eq_iff]
    have hcardEq:K.card=J.card:=by
     rw[←hKJ,Finset.card_image_of_injective _ (Fin.castSucc_injective 4)]
    rw[hcardEq]
    congr 1
    have hdiag:=diagonalExponents_family4 cs hc (positiveDiagonal J)
    have hpos_i:∀i:Fin 4,positiveDiagonal J i.castSucc=if i∈K then 2 else 1:=by
     intro i;rw[positiveDiagonal_apply];simp[K]
    have hsum_eq:sumClass4 cs (fun i=>positiveDiagonal J i.castSucc) =
      sumClass4 cs (fun i=>if i∈K then 2 else 1):=by
     unfold sumClass4;simp only[hpos_i]
    rw[hsum_eq] at hdiag
    have hcoeff:(MvPolynomial.affineHilbertPolynomial
      ((Ideal.span {MvPolynomial.X (4:Fin 5)}:Ideal GeoJets5).comap
       (MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) (positiveDiagonal J))))).coeff 4 =
      (MvPolynomial.affineHilbertPolynomial
       ((Ideal.span {MvPolynomial.X (4:Fin 5)}:Ideal GeoJets5).comap
        (MvPolynomial.monomialMap GeoField
         (nag2 (scaleClass4 2 (sumClass4 cs (fun i=>if i∈K then 2 else 1))) +
          (positiveDiagonal J (Fin.last 4))•lastSlotSet)))).coeff 4:=
     congrArg (fun p=>p.coeff 4) (affineHilbertPolynomial_comap_congr hdiag)
    rw[hcoeff,nh0g (scaleClass4 2 (sumClass4 cs (fun i=>if i∈K then 2 else 1)))
     (chamber4_scale (nb9h hc _) 2)]
    set s:=sumClass4 cs (fun i=>if i∈K then 2 else 1)
    have hJ2:(J4 (scaleCap4 2 s.1):ℚ)=8*(J4 s.1:ℚ):=by
     have hZ:J4 (scaleCap4 2 s.1)=8*J4 s.1:=by
      unfold J4 J4Z scaleCap4;push_cast;ring
     exact_mod_cast hZ
    dsimp only
    rw[F4Q_diag]
    change (((2*s.2:ℕ):ℚ)*(J4 (scaleCap4 2 s.1):ℚ))/6 =
     (2/3:ℚ)*(4*(s.2:ℚ)*(J4 s.1:ℚ))
    rw[hJ2,Nat.cast_mul];norm_num;ring
 rw[hsum]
 let base:=addClass4 (addClass4 (addClass4 (cs 0) (cs 1)) (cs 2)) (cs 3)
 let addIf:=fun (b:Bool) (x v:Class4)=>if b then addClass4 x v else x
 have h16:(∑K∈(Finset.univ:Finset (Fin 4)).powerset,
    (-1:ℚ)^(4-K.card) *
     (let s:=sumClass4 cs (fun i=>if i∈K then 2 else 1)
      (2/3:ℚ)*F4Q s s s s)) =
   ∑b:Bool×Bool×Bool×Bool,
    (-1:ℚ)^(4-((if b.1 then 1 else 0)+(if b.2.1 then 1 else 0) +
      (if b.2.2.1 then 1 else 0)+(if b.2.2.2 then 1 else 0))) *
     (let s:=addIf b.2.2.2 (addIf b.2.2.1 (addIf b.2.1 (addIf b.1 base (cs 0)) (cs 1)) (cs 2)) (cs 3)
      (2/3:ℚ)*F4Q s s s s):=by
  refine Finset.sum_bij (fun K _=>(decide ((0:Fin 4)∈K),decide ((1:Fin 4)∈K),
    decide ((2:Fin 4)∈K),decide ((3:Fin 4)∈K))) ?_ ?_ ?_ ?_
  · intro _ _;exact Finset.mem_univ _
  · intro K1 _ K2 _ hEq
    have h0:((0:Fin 4)∈K1)↔((0:Fin 4)∈K2):=by
     have:=congrArg Prod.fst hEq;simpa using this
    have h1:((1:Fin 4)∈K1)↔((1:Fin 4)∈K2):=by
     have:=congrArg (fun p=>p.2.1) hEq;simpa using this
    have h2:((2:Fin 4)∈K1)↔((2:Fin 4)∈K2):=by
     have:=congrArg (fun p=>p.2.2.1) hEq;simpa using this
    have h3:((3:Fin 4)∈K1)↔((3:Fin 4)∈K2):=by
     have:=congrArg (fun p=>p.2.2.2) hEq;simpa using this
    ext i;fin_cases i<;>[exact h0;exact h1;exact h2;exact h3]
  · rintro ⟨b0,b1,b2,b3⟩ _
    refine⟨Finset.univ.filter fun i:Fin 4=>(![b0,b1,b2,b3] i)=true,
     Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    simp
  · intro K _
    have hcardK:K.card =
      (if decide ((0:Fin 4)∈K) then 1 else 0) +
      (if decide ((1:Fin 4)∈K) then 1 else 0) +
      (if decide ((2:Fin 4)∈K) then 1 else 0) +
      (if decide ((3:Fin 4)∈K) then 1 else 0):=by
     have hsumK:K.card= ∑i:Fin 4,if i∈K then 1 else 0:=by
      rw[Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id]
     rw[hsumK,Fin.sum_univ_four]
     simp only[decide_eq_true_eq]
    have hsEq:sumClass4 cs (fun i=>if i∈K then 2 else 1) =
      addIf (decide ((3:Fin 4)∈K))
       (addIf (decide ((2:Fin 4)∈K))
        (addIf (decide ((1:Fin 4)∈K))
         (addIf (decide ((0:Fin 4)∈K)) base (cs 0))
         (cs 1))
        (cs 2))
       (cs 3):=by
     have hstep:∀(b0 b1 b2 b3:Bool),
       sumClass4 cs ![if b0 then 2 else 1,if b1 then 2 else 1,
         if b2 then 2 else 1,if b3 then 2 else 1] =
       addIf b3 (addIf b2 (addIf b1 (addIf b0 base (cs 0)) (cs 1)) (cs 2)) (cs 3):=by
      intro b0 b1 b2 b3
      cases b0<;>cases b1<;>cases b2<;>cases b3 <;>
       · simp only[sumClass4,Fin.sum_univ_four,addIf,base,addClass4,addCap4,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
          ite_true,ite_false,Bool.false_eq_true]
         refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_<;>(dsimp only;omega)
     have hfK:(fun i:Fin 4=>if i∈K then (2:ℕ) else 1) =
       ![if decide ((0:Fin 4)∈K) then 2 else 1,
        if decide ((1:Fin 4)∈K) then 2 else 1,
        if decide ((2:Fin 4)∈K) then 2 else 1,
        if decide ((3:Fin 4)∈K) then 2 else 1]:=by
      funext i;fin_cases i<;>simp
     rw[hfK]
     exact hstep _ _ _ _
    rw[hcardK,hsEq]
 rw[h16]
 have hpol:=ne7j base (cs 3) (cs 2) (cs 1) (cs 0)
 have hsym:F4Q (cs 3) (cs 2) (cs 1) (cs 0)=F4Q (cs 0) (cs 1) (cs 2) (cs 3):=by
  rw[naC9,nas0,naA1,naC9,nas0,naC9]
 rw[hsym] at hpol
 simp only[Fintype.sum_prod_type,Fintype.sum_bool,addIf,
  ite_true,ite_false,Bool.false_eq_true]
 change _/(2:ℚ)^4=F4Q (cs 0) (cs 1) (cs 2) (cs 3)
 linarith
theorem mixedDeg4_nonneg(cs:Fin 4→ Class4)(P:Ideal Poly4)(S:Finset (Fin 4))
  (hdim:DimLE4 P S.card):0≤ mixedDeg4 cs P S:=by
 unfold mixedDeg4
 have hcard:(S.image Fin.castSucc).card=S.card:=
  Finset.card_image_of_injective _ (Fin.castSucc_injective 4)
 exact mixedDegree_nonneg (family4 cs) (zero_mem_family4 cs) (ext5 P) _ (by rw[hcard];exact hdim)
theorem naZ1(cs:Fin 4→ Class4)(P:Ideal Poly4)(S:Finset (Fin 4))(i:Fin 4)
  (hi:i∉S)(hdim:DimLE4 P (S.card+1))(D:Poly4)
  (hD:HasCap4 D (cs i))(hreg:IsLeftRegular (Ideal.Quotient.mk P D)):
  mixedDeg4 cs (P⊔Ideal.span {D}) S≤ mixedDeg4 cs P (insert i S):=by
 unfold mixedDeg4
 rw[ext5_sup_span,Finset.image_insert]
 have hi':i.castSucc∉S.image Fin.castSucc:=by
  intro hmem;obtain⟨j,hj,hEq⟩:=Finset.mem_image.mp hmem
  exact hi (Fin.castSucc_injective 4 hEq ▸ hj)
 have hcard:(S.image Fin.castSucc).card=S.card:=
  Finset.card_image_of_injective _ (Fin.castSucc_injective 4)
 obtain⟨hD1,hD2⟩:=nC5q hD
 exact properCut (family4 cs) (zero_mem_family4 cs) (ext5 P) (S.image Fin.castSucc)
  i.castSucc hi' (by rw[hcard];exact hdim) (toGeo5 D) hD1 hD2 (ext5_isLeftRegular hreg)
private theorem np62{cs:Fin 4→ Class4}(hc:CoversCoords4 cs)
  {S:Finset (Fin 4)}{J Q:Ideal Poly4}(hJ:DimLE4 J S.card){a:Poly4}
  (ha:∀x:Poly4,x*a∈J↔x∈Q):
  mixedDeg4 cs J S=mixedDeg4 cs (J⊔Ideal.span {a}) S+mixedDeg4 cs Q S:=by
 classical
 have hcard:(S.image Fin.castSucc).card=S.card:=
  Finset.card_image_of_injective _ (Fin.castSucc_injective 4)
 have hcolon:=ext5_colon ha
 have hdiag (U:Finset (Fin 5)):
   let f:=MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) (positiveDiagonal U))
   (MvPolynomial.affineHilbertPolynomial ((ext5 J).comap f)).coeff S.card =
    (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (ext5 J) (toGeo5 a)).comap f)).coeff S.card +
     (MvPolynomial.affineHilbertPolynomial ((ext5 Q).comap f)).coeff S.card:=by
  let t:=positiveDiagonal U
  have ht:∀i,0<t i:=fun i=>by rw[positiveDiagonal_apply];split<;>decide
  let f:=MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) t)
  have hf:Function.Surjective f:=
   Low48BentCycle.diagonal_surjective (zero_mem_family4 cs) (coords_family4 hc) ht
  obtain⟨A,hA⟩:=hf (toGeo5 a)
  change (MvPolynomial.affineHilbertPolynomial ((ext5 J).comap f)).coeff S.card =
   (MvPolynomial.affineHilbertPolynomial ((sectionIdeal (ext5 J) (toGeo5 a)).comap f)).coeff S.card +
    (MvPolynomial.affineHilbertPolynomial ((ext5 Q).comap f)).coeff S.card
  have hsection:(sectionIdeal (ext5 J) (toGeo5 a)).comap f=(ext5 J).comap f⊔Ideal.span {A}:=by
   have hk:(ext5 J).comap f⊔Ideal.span {A} =
     ((ext5 J).comap f⊔Ideal.span {A})⊔Ideal.comap f ⊥ :=
    (sup_eq_left.mpr ((Ideal.comap_mono bot_le).trans le_sup_left)).symm
   calc
    (sectionIdeal (ext5 J) (toGeo5 a)).comap f =
      (((ext5 J).comap f⊔Ideal.span {A}).map f).comap f:=by
     rw[Ideal.map_sup,Ideal.map_comap_of_surjective f hf,Ideal.map_span,
      Set.image_singleton,hA,sectionIdeal]
    _=(ext5 J).comap f⊔Ideal.span {A}:=
     (Ideal.comap_map_of_surjective f hf _).trans hk.symm
  have hAann (x:MvPolynomial (diagonalExponents (family4 cs) t) GeoField):
    x*A∈(ext5 J).comap f↔x∈(ext5 Q).comap f:=by
   simp only[Ideal.mem_comap,map_mul,hA,hcolon]
  have hd:=Low48BentCycle.diagonal_degree_le (family4 cs) (ext5 J) t hJ
  have hlow:=K1_13_7_6_1.hilbertCoeff_step
   (J:=(ext5 J).comap f) (K:=(ext5 J).comap f⊔Ideal.span {A})
   le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self A)) hAann hd
  rw[hsection]
  exact le_antisymm (K1_13_6_2_4_2_1.proof _ _ A hAann _ hd) hlow
 unfold mixedDeg4 mixedDegree
 rw[ext5_sup_span,hcard, ←add_div, ←Finset.sum_add_distrib]
 congr 1
 refine Finset.sum_congr rfl fun U _=> ?_
 rw[hdiag U,mul_add]
private lemma local_step_poly4{H J Q P:Ideal Poly4}(hHJ:H≤J)(hQ:Q.IsPrime)
  {a:Poly4}(ha:∀x,x*a∈J↔x∈Q)(hP:H.IsMinimalPrime P):
  LengthAt4 J P hP.isPrime =
   (if Q=P then 1 else 0)+LengthAt4 (J⊔Ideal.span {a}) P hP.isPrime:=by
 classical
 have:=hP.isPrime
 let A:=Localization.AtPrime P
 let f:Poly4 →+* A:=algebraMap Poly4 A
 have hf:=K1_13_7_6_1.length_factor
  (K1_13_7_6_1.factor_localizes (S:=A) P.primeCompl ha)
 change Module.length A (A ⧸ J.map f)=_ +
  Module.length A (A ⧸ (J⊔Ideal.span {a}).map f)
 rw[Ideal.map_sup,Ideal.map_span,Set.image_singleton,hf]
 congr 1
 by_cases h:Q=P
 · subst Q
   rw[ite_eq_left rfl]
   have he:P.map f=IsLocalRing.maximalIdeal A:=Localization.AtPrime.map_eq_maximalIdeal
   rw[he]
   have:IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A):=
    isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).1
   exact Module.length_eq_one A _
 · rw[ite_eq_right h]
   have hHQ:H≤Q:=fun x hx=>(ha x).mp (J.mul_mem_right _ (hHJ hx))
   have hnot:¬ Q≤P:=fun hle=>h (hle.antisymm (hP.2 ⟨hQ,hHQ⟩ hle))
   obtain⟨s,hs,hsp⟩:=Set.not_subset.mp hnot
   have he:Q.map f= ⊤ :=
    (Q.map f).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem f hs)
     (IsLocalization.map_units A (⟨s,hsp⟩:P.primeCompl))
   rw[he]
   exact Module.length_eq_zero
private lemma lengthAt4_top(P:Ideal Poly4)(hP:P.IsPrime):LengthAt4 ⊤ P hP=0:=by
 have:=hP
 let A:=Localization.AtPrime P
 change Module.length A (A ⧸ (⊤ : Ideal Poly4).map (algebraMap Poly4 A))=0
 rw[Ideal.map_top]
 exact Module.length_eq_zero
private def weight4(J P:Ideal Poly4):ℕ:=by
 classical
 exact if h:P.IsPrime then (LengthAt4 J P h).toNat else 0
private lemma weight4_eq{J P:Ideal Poly4}(h:P.IsPrime):
  weight4 J P=(LengthAt4 J P h).toNat:=dite_eq_left h
private theorem nkR3{cs:Fin 4→ Class4}(hc:CoversCoords4 cs)
  {H:Ideal Poly4}{S:Finset (Fin 4)}(hH:DimLE4 H S.card)
  {ι:Type*}(T:Finset ι){C:ι→Ideal Poly4}
  (hinj:Set.InjOn C (T:Set ι))(hp:∀a∈T,H.IsMinimalPrime (C a))
  (J:Ideal Poly4)(hHJ:H≤J):
  (∀a (ha:a∈T),LengthAt4 J (C a) (hp a ha).isPrime≠ ⊤) ∧
   (∑a∈T,(weight4 J (C a):ℚ)*mixedDeg4 cs (C a) S)≤ mixedDeg4 cs J S:=by
 classical
 let D (P:Ideal Poly4):=mixedDeg4 cs P S
 change _∧(∑a∈T,(weight4 J (C a):ℚ)*D (C a))≤D J
 revert hHJ
 induction J using WellFounded.induction (wellFounded_gt (α:=Ideal Poly4)) with
 | h J ih=>
  intro hHJ
  by_cases hJ:J= ⊤
  · subst J
    have hz (a:ι) (ha:a∈T):LengthAt4 ⊤ (C a) (hp a ha).isPrime=0:=
     lengthAt4_top _ (hp a ha).isPrime
    refine⟨fun a ha=>by simp[hz a ha], ?_⟩
    have hs:(∑a∈T,(weight4 ⊤ (C a):ℚ)*D (C a))=0:=
     Finset.sum_eq_zero fun a ha=>by simp[weight4_eq (hp a ha).isPrime,hz a ha]
    rw[hs]
    have htop:ext5 (⊤ : Ideal Poly4)= ⊤ := by
     unfold ext5;rw[Ideal.map_top,top_sup_eq]
    simp[D,mixedDeg4,mixedDegree,htop,MvPolynomial.affineHilbertPolynomial_top]
  obtain⟨a,Q,haJ,hQ,hann⟩:=K1_13_7_6_1.exists_prime_factor hJ
  let K:=J⊔Ideal.span {a}
  have hJK:J≤K:=le_sup_left
  have haK:a∈K:=Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  have hlt:J<K:=lt_of_le_of_ne hJK fun he=>haJ (he ▸ haK)
  have hHQ:H≤Q:=fun x hx=>(hann x).mp (J.mul_mem_right _ (hHJ hx))
  obtain⟨hfinK,hboundK⟩:=ih K hlt (hHJ.trans hJK)
  have hstep (i:ι) (hi:i∈T):
    LengthAt4 J (C i) (hp i hi).isPrime =
     (if Q=C i then 1 else 0)+LengthAt4 K (C i) (hp i hi).isPrime:=
   local_step_poly4 hHJ hQ hann (hp i hi)
  have hDQ:0≤D Q:=mixedDeg4_nonneg cs Q S (dimLE4_of_le hHQ hH)
  have hweight (i:ι) (hi:i∈T):
    (weight4 J (C i):ℚ)=(weight4 K (C i):ℚ)+(if Q=C i then 1 else 0):=by
   rw[weight4_eq (hp i hi).isPrime,weight4_eq (J:=K) (hp i hi).isPrime,hstep i hi]
   split_ifs with hEq
   · rw[ENat.toNat_add (by simp) (hfinK i hi)];simp[add_comm]
   · simp
  refine⟨fun i hi=> ?_, ?_⟩
  · rw[hstep i hi]
    have hfinite:(if Q=C i then 1 else 0:ℕ∞)≠ ⊤ := by split_ifs<;>simp
    exact WithTop.add_ne_top.mpr ⟨hfinite,hfinK i hi⟩
  · have hindicator:(∑i∈T,if Q=C i then D Q else 0)≤D Q:=by
     by_cases hex:∃i∈T,Q=C i
     · obtain⟨i,hi,he⟩:=hex
       rw[Finset.sum_eq_single_of_mem i hi,ite_eq_left he]
       intro j hj hji
       exact ite_eq_right fun hjQ=>hji (hinj hj hi (hjQ.symm.trans he))
     · rw[Finset.sum_eq_zero (fun i hi=>ite_eq_right (fun h=>hex ⟨i,hi,h⟩))]
       exact hDQ
    calc
     _=(∑i∈T,(weight4 K (C i):ℚ)*D (C i)) +
       (∑i∈T,if Q=C i then D Q else 0):=by
      rw[←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi=> ?_
      rw[hweight i hi,add_mul]
      split_ifs with he
      · rw[←he,one_mul]
      · rw[zero_mul]
     _≤D K+D Q:=add_le_add hboundK hindicator
     _=D J:=(np62 hc (dimLE4_of_le hHJ hH) hann).symm
theorem na8d{cs:Fin 4→ Class4}(hc:CoversCoords4 cs)
  (J:Ideal Poly4)(S:Finset (Fin 4))(hJ:DimLE4 J S.card)
  {ι:Type*}(T:Finset ι)(C:ι→Ideal Poly4)(w:ι→ℕ)
  (hinj:Set.InjOn C (T:Set ι))
  (h:∀a∈T, ∃hm:J.IsMinimalPrime (C a),(w a:ℕ∞)≤LengthAt4 J (C a) hm.isPrime):
  (∑a∈T,(w a:ℚ)*mixedDeg4 cs (C a) S)≤ mixedDeg4 cs J S:=by
 have hp (a:ι) (ha:a∈T):J.IsMinimalPrime (C a):=(h a ha).choose
 obtain⟨hfin,hbudget⟩:=nkR3 hc hJ T hinj hp J le_rfl
 refine le_trans (Finset.sum_le_sum fun a ha=> ?_) hbudget
 have hlen:(w a:ℕ∞)≤LengthAt4 J (C a) (hp a ha).isPrime:=(h a ha).choose_spec
 have hw:w a≤weight4 J (C a):=by
  rw[weight4_eq (hp a ha).isPrime]
  exact ENat.toNat_le_toNat hlen (hfin a ha)
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
  (mixedDeg4_nonneg cs (C a) S (dimLE4_of_le (hp a ha).le hJ))
theorem na2v{cs:Fin 4→ Class4}(hc:CoversCoords4 cs)
  (P:Ideal Poly4)(S:Finset (Fin 4))(i:Fin 4)
  (hP:P.IsPrime)(hi:i∉S)(hdim:DimLE4 P (S.card+1))
  (D:Poly4)(hD:HasCap4 D (cs i))(hprop:D∉P)
  {ι:Type*}(T:Finset ι)(C:ι→Ideal Poly4)(w:ι→ℕ)
  (hinj:Set.InjOn C (T:Set ι))
  (hcomp:∀a∈T, ∃hm:(P⊔Ideal.span {D}).IsMinimalPrime (C a),
   (w a:ℕ∞)≤LengthAt4 (P⊔Ideal.span {D}) (C a) hm.isPrime):
  (∑a∈T,(w a:ℚ)*mixedDeg4 cs (C a) S)≤ mixedDeg4 cs P (insert i S):=by
 have:=hP
 have hr:IsLeftRegular (Ideal.Quotient.mk P D):=
  IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
 exact(na8d hc (P⊔Ideal.span {D}) S (dimLE4_after_section hr hdim)
  T C w hinj hcomp).trans (naZ1 cs P S i hi hdim D hD hr)
private lemma nl2y(x:Fin 4→BaseField):
  ext5 (pointKer4 x) =
   pointIdeal (Fin.lastCases (0:GeoField) (fun i=>algebraMap BaseField GeoField (x i))):=by
 let x5:Fin 5→GeoField:=Fin.lastCases 0 (fun i=>algebraMap BaseField GeoField (x i))
 apply le_antisymm
 · rw[ext5]
   refine sup_le ?_ ?_
   · rw[Ideal.map_le_iff_le_comap]
     intro f hf
     change MvPolynomial.eval x5 (toGeo5 f)=0
     have hev:∀g:Poly4,MvPolynomial.eval x5 (toGeo5 g) =
       algebraMap BaseField GeoField (MvPolynomial.eval x g):=by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c=>simp[toGeo5]
      | add p q hp hq=>simp[map_add,hp,hq]
      | mul_X p i hp=>
       rw[map_mul,map_mul,map_mul,map_mul,hp]
       congr 1
       simp[toGeo5,x5,Fin.lastCases_castSucc]
     rw[hev f,RingHom.mem_ker.mp hf,map_zero]
   · rw[Ideal.span_singleton_le_iff_mem]
     change MvPolynomial.eval x5 (MvPolynomial.X (Fin.last 4))=0
     rw[MvPolynomial.eval_X]
     exact Fin.lastCases_last
 · intro g hg
   rw[mem_ext5_iff]
   let x4:Fin 4→GeoField:=fun i=>algebraMap BaseField GeoField (x i)
   have hg4:MvPolynomial.eval x4 (proj54 g)=0:=by
    have hcomp:(MvPolynomial.eval x4).comp proj54.toRingHom=MvPolynomial.eval x5:=by
     apply MvPolynomial.ringHom_ext
     · intro c;simp[proj54]
     · intro c
       refine Fin.lastCases ?_ ?_ c
       · rw[RingHom.comp_apply,MvPolynomial.eval_X]
         have h0:proj54 (MvPolynomial.X (Fin.last 4))=0:=na8O
         have hx50:x5 (Fin.last 4)=0:=Fin.lastCases_last
         rw[show proj54.toRingHom (MvPolynomial.X (Fin.last 4))=0 from h0,map_zero,hx50]
       · intro i;simp[proj54,x5,x4,Fin.lastCases_castSucc]
    have h1:=congrArg (fun f:GeoJets5 →+* GeoField=>f g) hcomp
    have hg0:MvPolynomial.eval x5 g=0:=RingHom.mem_ker.mp hg
    exact h1.trans hg0
   have hspan:proj54 g-MvPolynomial.C (MvPolynomial.eval x4 (proj54 g)) ∈
     (pointKer4 x).map (MvPolynomial.map (algebraMap BaseField GeoField)):=by
    induction (proj54 g) using MvPolynomial.induction_on with
    | C c=>simp
    | add p q hp hq=>
     rw[map_add,map_add]
     have hsub:p+q-(MvPolynomial.C (MvPolynomial.eval x4 p)+MvPolynomial.C (MvPolynomial.eval x4 q)) =
       (p-MvPolynomial.C (MvPolynomial.eval x4 p))+(q-MvPolynomial.C (MvPolynomial.eval x4 q)):=by ring
     rw[hsub];exact Ideal.add_mem _ hp hq
    | mul_X p i hp=>
     rw[map_mul,MvPolynomial.eval_X,map_mul]
     have hsub:p*MvPolynomial.X i-MvPolynomial.C (MvPolynomial.eval x4 p)*MvPolynomial.C (x4 i) =
       (p-MvPolynomial.C (MvPolynomial.eval x4 p))*MvPolynomial.X i +
       MvPolynomial.C (MvPolynomial.eval x4 p)*(MvPolynomial.X i-MvPolynomial.C (x4 i)):=by ring
     rw[hsub]
     refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
     have hXi:MvPolynomial.X i-MvPolynomial.C (x4 i) =
       MvPolynomial.map (algebraMap BaseField GeoField) (MvPolynomial.X i-MvPolynomial.C (x i)):=by
      simp[x4]
     rw[hXi]
     exact Ideal.mem_map_of_mem _ (by simp[pointKer4,RingHom.mem_ker])
   rwa[hg4,map_zero,sub_zero] at hspan
theorem na66(cs:Fin 4→ Class4)(x:Fin 4→BaseField):
  mixedDeg4 cs (pointKer4 x) ∅ = 1:=by
 let x5:Fin 5→GeoField:=Fin.lastCases 0 (fun i=>algebraMap BaseField GeoField (x i))
 unfold mixedDeg4 mixedDegree
 rw[nl2y x]
 simp only[Finset.image_empty,Finset.powerset_empty,Finset.sum_singleton,Finset.card_empty,
  tsub_self,pow_zero,one_mul,div_one]
 let A:=diagonalExponents (family4 cs) (positiveDiagonal ∅)
 let φ:=(MvPolynomial.aeval x5).comp (MvPolynomial.monomialMap GeoField A)
 have hφ:Function.Surjective φ:=fun a=>⟨MvPolynomial.C a,φ.commutes a⟩
 have hker:(pointIdeal x5).comap (MvPolynomial.monomialMap GeoField A)=RingHom.ker φ:=rfl
 let e:=Ideal.quotientKerAlgEquivOfSurjective hφ
 have:Module.Finite GeoField (MvPolynomial A GeoField ⧸ RingHom.ker φ):=
  Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
 change (MvPolynomial.affineHilbertPolynomial
  ((pointIdeal x5).comap (MvPolynomial.monomialMap GeoField A))).coeff 0=1
 rw[hker,MvPolynomial.affineHilbertPolynomial_eq_C_finrank,Polynomial.coeff_C_zero,
  e.toLinearEquiv.finrank_eq,Module.finrank_self,Nat.cast_one]
theorem nba9{C:Ideal Poly4}(hprime:C.IsPrime)(hdim:DimLE4 C 1)
  {z:Fin 4→BaseField}(hz:C≤pointKer4 z){D:Poly4}(hprop:D∉C)
  (hD:MvPolynomial.eval z D=0):
  ∃hm:(C⊔Ideal.span {D}).IsMinimalPrime (pointKer4 z),
   (1:ℕ∞)≤LengthAt4 (C⊔Ideal.span {D}) (pointKer4 z) hm.isPrime:=
 Koala7000.Bezout3Cap.point_component_poly4 hprime hdim hz hprop hD
def curveDeg4(C:Ideal Poly4)(c:Class4):ℚ:=
 mixedDeg4 ![c,unitClass4,unitClass4,unitClass4] C {0}
def deg4Cap(C:Ideal Poly4)(L0:Cap4):ℚ:=
 (MvPolynomial.affineHilbertPolynomial
  (C.comap (MvPolynomial.monomialMap BaseField
   (Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1)))).coeff 1 -
 (MvPolynomial.affineHilbertPolynomial
  (C.comap (MvPolynomial.monomialMap BaseField
   (Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1)))).coeff 1
theorem na6u{L0:Cap4}(hL0:Chamber4 L0):
  (2•Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0+Support4Cap 1 1 1 2 1 =
   Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) ∧
  (Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0+Support4Cap 1 1 1 2 1 =
   Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1):=by
 refine⟨?_, ?_⟩
 · have hns:=Support4Cap_nsmul (c:=(L0,0)) hL0 2
   have hadd:=Support4Cap_add (c1:=scaleClass4 2 (L0,0)) (c2:=unitClass4)
    (chamber4_scale hL0 2) chamber4_unit
   simpa[scaleClass4,scaleCap4,unitClass4,unitCap4] using hns.symm ▸ hadd
 · have hadd:=Support4Cap_add (c1:=(L0,0)) (c2:=unitClass4) hL0 chamber4_unit
   simpa[unitClass4,unitCap4] using hadd
private lemma coeff1_le_of_eventually_le{P Q:Polynomial ℚ}(hP:P.natDegree≤1)
  (hQ:Q.natDegree≤1){N0:ℕ}{M:ℚ}
  (h:∀N≥N0,P.eval (N:ℚ)≤Q.eval (N:ℚ)+M):P.coeff 1≤Q.coeff 1:=by
 by_contra hlt
 push Not at hlt
 have hpos:0<P.coeff 1-Q.coeff 1:=sub_pos.mpr hlt
 have hlinP:∀x:ℚ,P.eval x=P.coeff 0+P.coeff 1*x:=fun x=>by
  have:=P.as_sum_range_C_mul_X_pow' (show P.natDegree<2 by omega)
  conv_lhs=>rw[this]
  simp[Finset.sum_range_succ]
 have hlinQ:∀x:ℚ,Q.eval x=Q.coeff 0+Q.coeff 1*x:=fun x=>by
  have:=Q.as_sum_range_C_mul_X_pow' (show Q.natDegree<2 by omega)
  conv_lhs=>rw[this]
  simp[Finset.sum_range_succ]
 obtain⟨N,hN⟩:=exists_nat_gt ((Q.coeff 0-P.coeff 0+M)/(P.coeff 1-Q.coeff 1))
 let N':=max N N0
 have h1:=h N' (le_max_right _ _)
 rw[hlinP,hlinQ] at h1
 have h2:(Q.coeff 0-P.coeff 0+M)/(P.coeff 1-Q.coeff 1)<(N':ℚ):=
  lt_of_lt_of_le hN (by exact_mod_cast le_max_left N N0)
 have h3:=(div_lt_iff₀ hpos).mp h2
 linarith
private lemma linear_natDegree_le(a b:ℚ):
  (Polynomial.C a+Polynomial.C b*Polynomial.X).natDegree≤1:=by
 refine(Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
 · simp
 · exact(Polynomial.natDegree_C_mul_le _ _).trans (by simp)
private def grade5(a0 a1 a2 a3 a4:ℕ):Grade:=
 Finsupp.equivFunOnFinite.symm ![a0,a1,a2,a3,a4]
@[simp] private lemma grade5_0 (a0 a1 a2 a3 a4:ℕ):grade5 a0 a1 a2 a3 a4 0=a0:=rfl
@[simp] private lemma grade5_1 (a0 a1 a2 a3 a4:ℕ):grade5 a0 a1 a2 a3 a4 1=a1:=rfl
@[simp] private lemma grade5_2 (a0 a1 a2 a3 a4:ℕ):grade5 a0 a1 a2 a3 a4 2=a2:=rfl
@[simp] private lemma grade5_3 (a0 a1 a2 a3 a4:ℕ):grade5 a0 a1 a2 a3 a4 3=a3:=rfl
@[simp] private lemma grade5_4 (a0 a1 a2 a3 a4:ℕ):grade5 a0 a1 a2 a3 a4 4=a4:=rfl
@[simp] private lemma grade5_castSucc0 (a0 a1 a2 a3 a4:ℕ):
  grade5 a0 a1 a2 a3 a4 (Fin.castSucc (0:Fin 4))=a0:=rfl
@[simp] private lemma grade5_castSucc1 (a0 a1 a2 a3 a4:ℕ):
  grade5 a0 a1 a2 a3 a4 (Fin.castSucc (1:Fin 4))=a1:=rfl
@[simp] private lemma grade5_castSucc2 (a0 a1 a2 a3 a4:ℕ):
  grade5 a0 a1 a2 a3 a4 (Fin.castSucc (2:Fin 4))=a2:=rfl
@[simp] private lemma grade5_castSucc3 (a0 a1 a2 a3 a4:ℕ):
  grade5 a0 a1 a2 a3 a4 (Fin.castSucc (3:Fin 4))=a3:=rfl
private lemma grade5_le{N a0 a1 a2 a3 a4:ℕ}
  (h0:N≤a0)(h1:N≤a1)(h2:N≤a2)(h3:N≤a3)(h4:N≤a4):
  ∀i:Fin 5,N≤grade5 a0 a1 a2 a3 a4 i:=fun i=>by
 fin_cases i<;>assumption
private lemma linear_form_eval{p:K1_13_6_2_4_1.Form}(hp:p.totalDegree≤1)(t:Grade):
  MvPolynomial.eval (fun i=>(t i:ℚ)) p =
   p.coeff 0 + ∑i:Fin 5,p.coeff (unitGrade i)*(t i:ℚ):=by
 classical
 have hsupp:p.support⊆insert (0:Grade) (Finset.univ.image unitGrade):=by
  intro d hd
  have hdeg:d.degree≤1:=(MvPolynomial.le_totalDegree hd).trans hp
  rw[Finsupp.degree_eq_sum] at hdeg
  by_cases h0:d=0
  · subst h0;exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    have hex:∃i:Fin 5,d i≠0:=by
     by_contra hall;push Not at hall;exact h0 (Finsupp.ext hall)
    obtain⟨i,hi⟩:=hex
    have hle1:d i≤1:=(Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans hdeg
    have hdi:d i=1:=by omega
    have hother:∀j:Fin 5,j≠i→d j=0:=by
     intro j hj
     have h2:d i+d j≤ ∑k:Fin 5,d k:=by
      rw[←Finset.sum_pair hj.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
     omega
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ i, ?_⟩
    ext j
    by_cases hji:j=i
    · subst hji;simp[unitGrade,hdi]
    · simp[unitGrade,Finsupp.single_eq_of_ne hji,hother j hji]
 rw[MvPolynomial.eval_eq,Finset.sum_subset hsupp (fun d _ hd=>by
  rw[MvPolynomial.notMem_support_iff.mp hd,zero_mul])]
 have h0not:(0:Grade)∉Finset.univ.image unitGrade:=by
  simp only[Finset.mem_image,Finset.mem_univ,true_and,not_exists]
  intro i hi
  have:=congrArg (fun g:Grade=>g i) hi
  simp[unitGrade] at this
 rw[Finset.sum_insert h0not,Finset.sum_image (fun i _ j _ h=>by
  by_contra hne
  have:=congrArg (fun g:Grade=>g i) h
  simp[unitGrade,Finsupp.single_eq_of_ne hne] at this)]
 simp only[Finsupp.coe_zero,Pi.zero_apply,pow_zero,Finset.prod_const_one,mul_one]
 congr 1
 refine Finset.sum_congr rfl fun i _=> ?_
 rw[unitGrade,Finsupp.support_single i one_ne_zero,Finset.prod_singleton,
  Finsupp.single_eq_same,pow_one]
private lemma gradedHilbert_curve_linear(B:Family) [∀i,Finite (B i)](h0:∀i,0∈B i)
  (P:Ideal GeoJets5)(hdim:DimLE P 1):
  ∃(N0:ℕ) (c0:ℚ) (c:Fin 5→ℚ),
   (∀i,mixedDegree B P {i}=c i/2) ∧
   ∀t:Grade,(∀i,N0≤t i) →
    (Module.finrank GeoField
     ((MvPolynomial.restrictSupport GeoField (diagonalExponents B t)).map
      (Ideal.Quotient.mkₐ GeoField P).toLinearMap):ℚ) =
     c0 + ∑i:Fin 5,c i*(t i:ℚ):=by
 obtain⟨p,_,hp,_,_⟩:=forms_of_counts K1_13_6_2_4_1_1.proof
  (Low48BentCycle.Generator B) (Low48BentCycle.slot B) (gradedIdeal B P) (gradedIdeal B P)
  (gradedIdeal_homogeneous B P) (gradedIdeal_homogeneous B P) le_rfl
 have hdiag (t:Grade) (_:∀j,0<t j) (n:ℕ):=diagonal_hilbert B h0 P t n
 have hdeg:p.totalDegree≤1:=gradedIdeal_degree_le B P hdim hp hdiag
 obtain⟨N0,hN0⟩:=hp
 refine⟨N0,p.coeff 0,fun i=>p.coeff (unitGrade i), ?_, ?_⟩
 · intro i
   rw[mixedDegree_eq B P {i} ⟨N0,hN0⟩ hdiag,Finset.card_singleton,pow_one]
   congr 1
   have hsq:squarefree ({i}:Finset (Fin 5))=unitGrade i:=by
    ext j
    simp[squarefree,unitGrade,Finsupp.single_apply]
   rw[hsq]
 · intro t ht
   have hrep:=hN0 t ht
   have hlin:=linear_form_eval hdeg t
   rw[hlin] at hrep
   dsimp only at hrep
   have hq_eq:K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B) (gradedIdeal B P) t =
     Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField (diagonalExponents B t)).map
       (Ideal.Quotient.mkₐ GeoField P).toLinearMap):=by
    have h1:=diagonal_hilbert B h0 P t 1
    rw[one_smul] at h1
    have haff:=K1_13_6_2_4_1_2.quotient_image_finrank
     (MvPolynomial.restrictTotalDegree (diagonalExponents B t) GeoField 1)
     (diagonalIdeal B P t) P (MvPolynomial.monomialMap GeoField (diagonalExponents B t))
     le_rfl (fun _ _ h=>h)
    have hzero_diag:(0:Exponent)∈diagonalExponents B t:=
     ⟨fun _ _=>0,fun i _=>h0 i,by simp⟩
    have himg:=K1_13_6_2_4_1_2.affine_image (diagonalExponents B t) hzero_diag 1
    rw[one_smul] at himg
    rw[h1]
    change Module.finrank GeoField
      ((MvPolynomial.restrictTotalDegree (diagonalExponents B t) GeoField 1).map
       (Ideal.Quotient.mkₐ GeoField (diagonalIdeal B P t)).toLinearMap)=_
    rw[haff,himg]
   rw[←hq_eq, ←hrep]
private lemma finrank_restrictSupport_mono_mod_X4(C:Ideal Poly4){S T:Set Exponent}
  [Finite S][Finite T]
  (hsub:∀m∈S,m 4=0→m∈T):
  Module.finrank GeoField
   ((MvPolynomial.restrictSupport GeoField S).map (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) ≤
  Module.finrank GeoField
   ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap):=by
 have hfinT:Module.Finite GeoField (MvPolynomial.restrictSupport GeoField T):=
  Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField T)
 have:Module.Finite GeoField
   ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap):=
  Module.Finite.map _ _
 refine Submodule.finrank_mono ?_
 rintro _ ⟨p,hp,rfl⟩
 let q:GeoJets5:= ∑m∈p.support.filter (fun m=>m 4=0),MvPolynomial.monomial m (p.coeff m)
 refine⟨q, ?_, ?_⟩
 · rw[SetLike.mem_coe,MvPolynomial.mem_restrictSupport_iff]
   intro m hm
   have hms:=Finset.mem_filter.mp (by
    have hsup:q.support⊆p.support.filter (fun m=>m 4=0):=by
     intro k hk
     rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_sum] at hk
     obtain⟨k',hk',hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero hk
     rw[MvPolynomial.coeff_monomial] at hne
     split_ifs at hne with heq
     · exact heq ▸ hk'
     · exact(hne rfl).elim
    exact hsup hm)
   exact hsub m (((MvPolynomial.mem_restrictSupport_iff GeoField).mp (SetLike.mem_coe.mp hp)) hms.1) hms.2
 · change Ideal.Quotient.mk (ext5 C) q=Ideal.Quotient.mk (ext5 C) p
   symm
   rw[←sub_eq_zero, ←map_sub,Ideal.Quotient.eq_zero_iff_mem,mem_ext5_iff,map_sub]
   have hpq:proj54 p=proj54 q:=by
    conv_lhs=>rw[←p.support_sum_monomial_coeff]
    rw[map_sum,map_sum, ←Finset.sum_filter_add_sum_filter_not p.support (fun m=>m 4=0)]
    have hzero: ∑m∈p.support.filter (fun m=> ¬m 4=0),
      proj54 (MvPolynomial.monomial m (p.coeff m))=0:=
     Finset.sum_eq_zero fun m hm=>proj54_monomial_of_last_ne_zero (Finset.mem_filter.mp hm).2 _
    rw[hzero,add_zero]
   rw[hpq,sub_self];exact Submodule.zero_mem _
private lemma nbM7{c:Class4}{k:ℕ}{m:Exponent}
  (hm:m∈nag2 c+k•lastSlotSet)(hm4:m 4=0):m∈nag2 c:=by
 rcases hm with ⟨a,ha,b,hb,rfl⟩
 have hlast:∀(n:ℕ) {b:Exponent},b∈n•lastSlotSet→ ∀i:Fin 4,b i.castSucc=0:=by
  intro n
  induction n with
  | zero=>intro b hb i;simp only[zero_smul,Set.mem_zero] at hb;subst hb;simp
  | succ n ih=>
   intro b hb i;rw[succ_nsmul] at hb
   rcases hb with ⟨x,hx,y,hy,rfl⟩
   rw[Finsupp.add_apply,ih hx i,zero_add]
   rcases hy with rfl | rfl
   · simp
   · exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)
 have hb4:b 4=0:=by rw[Finsupp.add_apply,ha.2.2.2.2.2,zero_add] at hm4;exact hm4
 have hb0:b=0:=by ext i;exact Fin.lastCases hb4 (fun j=>hlast k hb j) i
 simpa[hb0] using ha
theorem na2I{C:Ideal Poly4}(hdim:DimLE4 C 1)
  {cs:Fin 4→ Class4}(hc:∀i,Chamber4 (cs i).1)
  (hcov:leClass4 unitClass4 (addClass4 (cs 1) (addClass4 (cs 2) (cs 3)))):
  mixedDeg4 cs C {0}=curveDeg4 C (cs 0):=by
 let cs0:Fin 4→ Class4:= ![cs 0,unitClass4,unitClass4,unitClass4]
 have hc0:∀i,Chamber4 (cs0 i).1:=fun i=>by
  fin_cases i<;>[exact hc 0;exact chamber4_unit;exact chamber4_unit;exact chamber4_unit]
 obtain⟨N1,a1,c1,hm1,hl1⟩:=gradedHilbert_curve_linear (family4 cs) (zero_mem_family4 cs) (ext5 C) hdim
 obtain⟨N2,a2,c2,hm2,hl2⟩:=gradedHilbert_curve_linear (family4 cs0) (zero_mem_family4 cs0) (ext5 C) hdim
 have heq1:mixedDeg4 cs C {0}=c1 0/2:=by
  unfold mixedDeg4;simpa using hm1 0
 have heq2:curveDeg4 C (cs 0)=c2 0/2:=by
  unfold curveDeg4 mixedDeg4;simpa using hm2 0
 rw[heq1,heq2]
 let R:=addClass4 (cs 1) (addClass4 (cs 2) (cs 3))
 let M:ℕ:=max (max R.1.1 R.2) 1
 have hR_le:leClass4 R (scaleClass4 M unitClass4):=by
  have hchR:Chamber4 R.1:=chamber4_add (hc 1) (chamber4_add (hc 2) (hc 3))
  have h1:=hchR.1;have h2:=hchR.2.1;have h4:=hchR.2.2.2
  simp only[leClass4,leCap4,scaleClass4,scaleCap4,unitClass4,unitCap4,M]
  omega
 let N0:=max (max N1 N2) 1
 have hle1:c2 0≤c1 0:=by
  have hP:=coeff1_le_of_eventually_le
   (P:=Polynomial.C (a2+c2 1*N0+c2 2*N0+c2 3*N0+c2 4*N0)+Polynomial.C (c2 0)*Polynomial.X)
   (Q:=Polynomial.C (a1+c1 1*(3*N0)+c1 2*(3*N0)+c1 3*(3*N0)+c1 4*(3*N0))+Polynomial.C (c1 0)*Polynomial.X)
   (linear_natDegree_le _ _) (linear_natDegree_le _ _)
   (N0:=N0) (M:=0) (fun N hN=>by
    let t2:Grade:=grade5 N N0 N0 N0 N0
    let t1:Grade:=grade5 N (3*N0) (3*N0) (3*N0) (3*N0)
    have ht2:∀i,N2≤t2 i:=grade5_le (by omega) (by omega) (by omega) (by omega) (by omega)
    have ht1:∀i,N1≤t1 i:=grade5_le (by omega) (by omega) (by omega) (by omega) (by omega)
    have he2:=hl2 t2 ht2
    have he1:=hl1 t1 ht1
    have hsub:∀m∈diagonalExponents (family4 cs0) t2,m 4=0 →
      m∈diagonalExponents (family4 cs) t1:=by
     intro m hm hm4
     rw[diagonalExponents_family4 cs0 hc0 t2] at hm
     rw[diagonalExponents_family4 cs hc t1]
     have hm0:=nbM7 hm hm4
     have h0last:(0:Exponent)∈(t1 (Fin.last 4))•lastSlotSet:=
      zero_mem_nsmul_lastSlotSet _
     have hle_sum:leClass4 (scaleClass4 2 (sumClass4 cs0 (fun i=>t2 i.castSucc)))
       (scaleClass4 2 (sumClass4 cs (fun i=>t1 i.castSucc))):=by
      simp only[leClass4,leCap4,scaleClass4,scaleCap4,sumClass4,Fin.sum_univ_four,
       cs0,t1,t2,unitClass4,unitCap4,Matrix.cons_val_zero,Matrix.cons_val_one,
       Matrix.cons_val,grade5_castSucc0,grade5_castSucc1,grade5_castSucc2,grade5_castSucc3]
      have h1:=hcov.1.1;have h2:=hcov.1.2.1;have h3:=hcov.1.2.2.1
      have h4:=hcov.1.2.2.2;have h5:=hcov.2
      simp only[addClass4,addCap4,unitClass4,unitCap4] at h1 h2 h3 h4 h5
      refine⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩<;>nlinarith
     simpa using Set.add_mem_add (na5H hle_sum hm0) h0last
    have hfin:(Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs0) t2)).map
      (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap):ℚ) ≤
      (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs) t1)).map
      (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap):ℚ):=by
     exact_mod_cast finrank_restrictSupport_mono_mod_X4 C hsub
    rw[he2,he1] at hfin
    simp only[Fin.sum_univ_five,t1,t2,grade5_0,grade5_1,grade5_2,grade5_3,grade5_4,
     Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
     add_zero] at hfin ⊢
    push_cast at hfin ⊢;linarith)
  simp only[Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X] at hP
  norm_num at hP;exact hP
 have hle2:c1 0≤c2 0:=by
  have hP:=coeff1_le_of_eventually_le
   (P:=Polynomial.C (a1+c1 1*N0+c1 2*N0+c1 3*N0+c1 4*N0)+Polynomial.C (c1 0)*Polynomial.X)
   (Q:=Polynomial.C (a2+c2 1*(M*N0)+c2 2*(M*N0)+c2 3*(M*N0)+c2 4*(M*N0))+Polynomial.C (c2 0)*Polynomial.X)
   (linear_natDegree_le _ _) (linear_natDegree_le _ _)
   (N0:=N0) (M:=0) (fun N hN=>by
    let t1:Grade:=grade5 N N0 N0 N0 N0
    let t2:Grade:=grade5 N (M*N0) (M*N0) (M*N0) (M*N0)
    have hM1:1≤M:=le_max_right _ _
    have hN2:N2≤N0:=le_trans (le_max_right N1 N2) (le_max_left _ 1)
    have ht1:∀i,N1≤t1 i:=grade5_le (by omega) (by omega) (by omega) (by omega) (by omega)
    have ht2:∀i,N2≤t2 i:=grade5_le (by omega) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    have he1:=hl1 t1 ht1
    have he2:=hl2 t2 ht2
    have hsub:∀m∈diagonalExponents (family4 cs) t1,m 4=0 →
      m∈diagonalExponents (family4 cs0) t2:=by
     intro m hm hm4
     rw[diagonalExponents_family4 cs hc t1] at hm
     rw[diagonalExponents_family4 cs0 hc0 t2]
     have hm0:=nbM7 hm hm4
     have h0last:(0:Exponent)∈(t2 (Fin.last 4))•lastSlotSet:=
      zero_mem_nsmul_lastSlotSet _
     have hle_sum:leClass4 (scaleClass4 2 (sumClass4 cs (fun i=>t1 i.castSucc)))
       (scaleClass4 2 (sumClass4 cs0 (fun i=>t2 i.castSucc))):=by
      simp only[leClass4,leCap4,scaleClass4,scaleCap4,sumClass4,Fin.sum_univ_four,
       cs0,t1,t2,unitClass4,unitCap4,Matrix.cons_val_zero,Matrix.cons_val_one,
       Matrix.cons_val,grade5_castSucc0,grade5_castSucc1,grade5_castSucc2,grade5_castSucc3]
      have h1:=hR_le.1.1;have h2:=hR_le.1.2.1;have h3:=hR_le.1.2.2.1
      have h4:=hR_le.1.2.2.2;have h5:=hR_le.2
      simp only[R,addClass4,addCap4,scaleClass4,scaleCap4,unitClass4,unitCap4] at h1 h2 h3 h4 h5
      refine⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩<;>nlinarith
     simpa using Set.add_mem_add (na5H hle_sum hm0) h0last
    have hfin:(Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs) t1)).map
      (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap):ℚ) ≤
      (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs0) t2)).map
      (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap):ℚ):=by
     exact_mod_cast finrank_restrictSupport_mono_mod_X4 C hsub
    rw[he1,he2] at hfin
    simp only[Fin.sum_univ_five,t1,t2,grade5_0,grade5_1,grade5_2,grade5_3,grade5_4,
     Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
     add_zero] at hfin ⊢
    push_cast at hfin ⊢;linarith)
  simp only[Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X] at hP
  norm_num at hP;exact hP
 linarith
theorem curveDeg4_add{C:Ideal Poly4}(hdim:DimLE4 C 1){c1 c2:Class4}
  (h1:Chamber4 c1.1)(h2:Chamber4 c2.1):
  curveDeg4 C (addClass4 c1 c2)=curveDeg4 C c1+curveDeg4 C c2:=by
 let cs12:Fin 4→ Class4:= ![c1,c2,unitClass4,unitClass4]
 let csSum:Fin 4→ Class4:= ![addClass4 c1 c2,unitClass4,unitClass4,unitClass4]
 have hc12:∀i,Chamber4 (cs12 i).1:=fun i=>by
  fin_cases i<;>[exact h1;exact h2;exact chamber4_unit;exact chamber4_unit]
 have hcSum:∀i,Chamber4 (csSum i).1:=fun i=>by
  fin_cases i<;>[exact chamber4_add h1 h2;exact chamber4_unit;exact chamber4_unit;exact chamber4_unit]
 obtain⟨N1,a1,d1,hm1,hl1⟩:=gradedHilbert_curve_linear (family4 cs12) (zero_mem_family4 cs12) (ext5 C) hdim
 obtain⟨N2,a2,d2,hm2,hl2⟩:=gradedHilbert_curve_linear (family4 csSum) (zero_mem_family4 csSum) (ext5 C) hdim
 have hd10:d1 0/2=curveDeg4 C c1:=by
  rw[←hm1 0]
  have hcov1:leClass4 unitClass4 (addClass4 (cs12 1) (addClass4 (cs12 2) (cs12 3))):=by
   simp only[cs12,leClass4,leCap4,addClass4,addCap4,unitClass4,unitCap4,
    Matrix.cons_val_one,Matrix.cons_val]
   omega
  exact na2I hdim hc12 hcov1
 have hd11:d1 1/2=curveDeg4 C c2:=by
  let cs21:Fin 4→ Class4:= ![c2,c1,unitClass4,unitClass4]
  have hc21:∀i,Chamber4 (cs21 i).1:=fun i=>by
   fin_cases i<;>[exact h2;exact h1;exact chamber4_unit;exact chamber4_unit]
  have hcov2:leClass4 unitClass4 (addClass4 (cs21 1) (addClass4 (cs21 2) (cs21 3))):=by
   simp only[cs21,leClass4,leCap4,addClass4,addCap4,unitClass4,unitCap4,
    Matrix.cons_val_one,Matrix.cons_val]
   omega
  have hswap:mixedDegree (family4 cs12) (ext5 C) {1}=mixedDegree (family4 cs21) (ext5 C) {0}:=by
   obtain⟨N3,a3,d3,hm3,hl3⟩:=gradedHilbert_curve_linear (family4 cs21) (zero_mem_family4 cs21) (ext5 C) hdim
   rw[hm1 1,hm3 0]
   let N0:=max N1 N3
   have hEq:∀N≥N0,a1+d1 0*N0+d1 1*N+d1 2*N0+d1 3*N0+d1 4*N0 =
     a3+d3 0*N+d3 1*N0+d3 2*N0+d3 3*N0+d3 4*N0:=by
    intro N hN
    let t1:Grade:=grade5 N0 N N0 N0 N0
    let t3:Grade:=grade5 N N0 N0 N0 N0
    have h1':=hl1 t1 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have h3':=hl3 t3 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
    have hdiag_eq:diagonalExponents (family4 cs12) t1=diagonalExponents (family4 cs21) t3:=by
     rw[diagonalExponents_family4 cs12 hc12 t1,diagonalExponents_family4 cs21 hc21 t3]
     congr 2
     simp only[scaleClass4,scaleCap4,sumClass4,Fin.sum_univ_four,cs12,cs21,t1,t3,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      grade5_castSucc0,grade5_castSucc1,grade5_castSucc2,grade5_castSucc3]
     refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_<;>(dsimp only;ring)
    rw[hdiag_eq] at h1'
    have heq:=h1'.symm.trans h3'
    simp only[Fin.sum_univ_five,t1,t3,grade5_0,grade5_1,grade5_2,grade5_3,grade5_4] at heq
    linarith
   have hleA:=coeff1_le_of_eventually_le
    (P:=Polynomial.C (a1+d1 0*N0+d1 2*N0+d1 3*N0+d1 4*N0)+Polynomial.C (d1 1)*Polynomial.X)
    (Q:=Polynomial.C (a3+d3 1*N0+d3 2*N0+d3 3*N0+d3 4*N0)+Polynomial.C (d3 0)*Polynomial.X)
    (linear_natDegree_le _ _) (linear_natDegree_le _ _)
    (N0:=N0) (M:=0) (fun N hN=>by simp;linarith [hEq N hN])
   have hleB:=coeff1_le_of_eventually_le
    (P:=Polynomial.C (a3+d3 1*N0+d3 2*N0+d3 3*N0+d3 4*N0)+Polynomial.C (d3 0)*Polynomial.X)
    (Q:=Polynomial.C (a1+d1 0*N0+d1 2*N0+d1 3*N0+d1 4*N0)+Polynomial.C (d1 1)*Polynomial.X)
    (linear_natDegree_le _ _) (linear_natDegree_le _ _)
    (N0:=N0) (M:=0) (fun N hN=>by simp;linarith [hEq N hN])
   simp only[Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X] at hleA hleB
   norm_num at hleA hleB
   linarith
  rw[←hm1 1,hswap]
  exact na2I hdim hc21 hcov2
 let N0:=max (max N1 N2) 1
 have hdiag_eq:∀N≥N0,
   a1+d1 0*N+d1 1*N+d1 2*(3*N0)+d1 3*(3*N0)+d1 4*N0 =
   a2+d2 0*N+d2 1*(2*N0)+d2 2*(2*N0)+d2 3*(2*N0)+d2 4*N0:=by
  intro N hN
  let t1:Grade:=grade5 N N (3*N0) (3*N0) N0
  let t2:Grade:=grade5 N (2*N0) (2*N0) (2*N0) N0
  have h1':=hl1 t1 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
  have h2':=hl2 t2 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
  have hdeq:diagonalExponents (family4 cs12) t1=diagonalExponents (family4 csSum) t2:=by
   rw[diagonalExponents_family4 cs12 hc12 t1,diagonalExponents_family4 csSum hcSum t2]
   congr 2
   simp only[scaleClass4,scaleCap4,sumClass4,Fin.sum_univ_four,cs12,csSum,addClass4,addCap4,t1,t2,
    unitClass4,unitCap4,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    grade5_castSucc0,grade5_castSucc1,grade5_castSucc2,grade5_castSucc3]
   refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_<;>(dsimp only;ring)
  rw[hdeq] at h1'
  have heq:=h1'.symm.trans h2'
  simp only[Fin.sum_univ_five,t1,t2,grade5_0,grade5_1,grade5_2,grade5_3,grade5_4] at heq
  push_cast at heq ⊢;linarith
 have hleA:=coeff1_le_of_eventually_le
  (P:=Polynomial.C (a1+d1 2*(3*N0)+d1 3*(3*N0)+d1 4*N0)+Polynomial.C (d1 0+d1 1)*Polynomial.X)
  (Q:=Polynomial.C (a2+d2 1*(2*N0)+d2 2*(2*N0)+d2 3*(2*N0)+d2 4*N0)+Polynomial.C (d2 0)*Polynomial.X)
  (linear_natDegree_le _ _) (linear_natDegree_le _ _)
  (N0:=N0) (M:=0) (fun N hN=>by simp;linarith [hdiag_eq N hN])
 have hleB:=coeff1_le_of_eventually_le
  (P:=Polynomial.C (a2+d2 1*(2*N0)+d2 2*(2*N0)+d2 3*(2*N0)+d2 4*N0)+Polynomial.C (d2 0)*Polynomial.X)
  (Q:=Polynomial.C (a1+d1 2*(3*N0)+d1 3*(3*N0)+d1 4*N0)+Polynomial.C (d1 0+d1 1)*Polynomial.X)
  (linear_natDegree_le _ _) (linear_natDegree_le _ _)
  (N0:=N0) (M:=0) (fun N hN=>by simp;linarith [hdiag_eq N hN])
 simp only[Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X] at hleA hleB
 norm_num at hleA hleB
 have hsum_eq:curveDeg4 C (addClass4 c1 c2)=d2 0/2:=by
  unfold curveDeg4 mixedDeg4;simpa using hm2 0
 linarith
theorem curveDeg4_zero{C:Ideal Poly4}(hdim:DimLE4 C 1):curveDeg4 C zeroClass4=0:=by
 have h:=curveDeg4_add hdim (c1:=zeroClass4) (c2:=zeroClass4) chamber4_zero chamber4_zero
 have hz:addClass4 zeroClass4 zeroClass4=zeroClass4:=rfl
 rw[hz] at h
 linarith
theorem curveDeg4_scale{C:Ideal Poly4}(hdim:DimLE4 C 1){c:Class4}(hc:Chamber4 c.1)
  (n:ℕ):curveDeg4 C (scaleClass4 n c)=(n:ℚ)*curveDeg4 C c:=by
 induction n with
 | zero=>
  have hz:scaleClass4 0 c=zeroClass4:=by simp[scaleClass4,scaleCap4,zeroClass4,zeroCap4]
  rw[hz,curveDeg4_zero hdim];simp
 | succ n ih=>
  have hadd:scaleClass4 (n+1) c=addClass4 (scaleClass4 n c) c:=by
   rcases c with ⟨⟨d,t,u,w⟩,a⟩
   simp[scaleClass4,scaleCap4,addClass4,addCap4,Nat.succ_mul]
  rw[hadd,curveDeg4_add hdim (chamber4_scale hc n) hc,ih,Nat.cast_add,Nat.cast_one]
  ring
theorem na8e{C:Ideal Poly4}(hdim:DimLE4 C 1){L0:Cap4}(hL0:Chamber4 L0):
  deg4Cap C L0=curveDeg4 C (L0,0):=by
 let B:Family:=
  ![nag2 (L0,0),nag2 unitClass4,{0},{0},lastSlotSet]
 have:∀i,Finite (B i):=fun i=>by
  fin_cases i
  · change Finite (nag2 (L0,0));infer_instance
  · change Finite (nag2 unitClass4);infer_instance
  · change Finite ({0}:Set Exponent);exact(Set.finite_singleton _).to_subtype
  · change Finite ({0}:Set Exponent);exact(Set.finite_singleton _).to_subtype
  · change Finite lastSlotSet;infer_instance
 have h0B:∀i,(0:Exponent)∈B i:=fun i=>by
  fin_cases i
  · exact nb6e _
  · exact nb6e _
  · exact Set.mem_singleton _
  · exact Set.mem_singleton _
  · exact Or.inl rfl
 obtain⟨NB,aB,dB,hmB,hlB⟩:=gradedHilbert_curve_linear B h0B (ext5 C) hdim
 have hdiagB:∀t:Grade,
   diagonalExponents B t =
    nag2 (addClass4 (scaleClass4 (t 0) (L0,0)) (scaleClass4 (t 1) unitClass4)) +
     (t 4)•lastSlotSet:=by
  intro t
  have hstep:∀(S:Set Exponent) (k:ℕ),
    {m | ∃f:Fin k→Exponent,(∀j,f j∈S)∧m= ∑j,f j}=k•S:=by
   intro S k
   induction k with
   | zero=>
    ext m;simp only[Set.mem_ofPred_eq,zero_smul,Set.mem_zero]
    constructor
    · rintro ⟨_,_,rfl⟩;simp
    · rintro rfl;exact⟨fun j=>j.elim0,fun j=>j.elim0,by simp⟩
   | succ k ih=>
    ext m;rw[succ_nsmul];simp only[Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f,hf,rfl⟩
      rw[Fin.sum_univ_castSucc]
      exact Set.add_mem_add (ih ▸ ⟨fun j=>f j.castSucc,fun j=>hf j.castSucc,rfl⟩)
       (hf (Fin.last k))
    · rintro ⟨a,ha,b,hb,rfl⟩
      rw[←ih] at ha;rcases ha with ⟨f,hf,rfl⟩
      refine⟨Fin.snoc f b,fun j=>Fin.lastCases (by simpa using hb) (fun j'=>by simpa using hf j') j, ?_⟩
      rw[Fin.sum_univ_castSucc];simp
  have hdiag_sum:diagonalExponents B t= ∑i:Fin 5,(t i)•B i:=by
   ext m
   constructor
   · rintro ⟨u,hu,rfl⟩
     exact finset_sum_mem_sum Finset.univ fun i _=>
      (hstep (B i) (t i)) ▸ ⟨u i,hu i,rfl⟩
   · intro hm
     rw[Fin.sum_univ_five] at hm
     rcases hm with ⟨_,⟨_,⟨_,⟨a0,ha0,a1,ha1,rfl⟩,a2,ha2,rfl⟩,a3,ha3,rfl⟩,a4,ha4,rfl⟩
     rw[←hstep] at ha0 ha1 ha2 ha3 ha4
     rcases ha0 with ⟨u0,hu0,rfl⟩
     rcases ha1 with ⟨u1,hu1,rfl⟩
     rcases ha2 with ⟨u2,hu2,rfl⟩
     rcases ha3 with ⟨u3,hu3,rfl⟩
     rcases ha4 with ⟨u4,hu4,rfl⟩
     refine⟨fun i=>match i with
      | ⟨0,_⟩=>u0 | ⟨1,_⟩=>u1 | ⟨2,_⟩=>u2 | ⟨3,_⟩=>u3 | ⟨4,_⟩=>u4,
      fun i=>by fin_cases i<;>[exact hu0;exact hu1;exact hu2;exact hu3;exact hu4], ?_⟩
     rw[Fin.sum_univ_five]
  rw[hdiag_sum,Fin.sum_univ_five]
  have hz2:(t 2)•({0}:Set Exponent)=0:=by
   have h:∀k:ℕ,k•({0}:Set Exponent)=0:=fun k=>by
    induction k with | zero=>simp | succ k ih=>rw[succ_nsmul,ih];ext x;simp
   exact h (t 2)
  have hz3:(t 3)•({0}:Set Exponent)=0:=by
   have h:∀k:ℕ,k•({0}:Set Exponent)=0:=fun k=>by
    induction k with | zero=>simp | succ k ih=>rw[succ_nsmul,ih];ext x;simp
   exact h (t 3)
  change (t 0)•nag2 (L0,0)+(t 1)•nag2 unitClass4 +
    (t 2)•({0}:Set Exponent)+(t 3)•({0}:Set Exponent)+(t 4)•lastSlotSet=_
  rw[hz2,hz3,add_zero,add_zero,na1I hL0 (t 0),
   na1I chamber4_unit (t 1),
   na7U (chamber4_scale hL0 (t 0)) (chamber4_scale chamber4_unit (t 1))]
 let S1:=Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1
 let S2:=Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1
 have h0S1:(0:Fin 4 →₀ ℕ)∈S1:=zero_mem_Support4Cap _ _ _ _ _
 have h0S2:(0:Fin 4 →₀ ℕ)∈S2:=zero_mem_Support4Cap _ _ _ _ _
 have hP1:MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S1)) =
   Polynomial.C aB+Polynomial.C (dB 0+dB 1+dB 2+dB 3+dB 4)*Polynomial.X:=by
  rw[←affineHilbertPolynomial_ext5_eq C S1 h0S1]
  symm
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀:=max NB 1) fun N hN=> ?_
  let t:Grade:=grade5 N N N N N
  have hlt:=hlB t (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
  have hquot:=K1_13_6_2_4_1_2.quotient_image_finrank
   (MvPolynomial.restrictTotalDegree (nad8 '' S1) GeoField N)
   ((ext5 C).comap (MvPolynomial.monomialMap GeoField (nad8 '' S1))) (ext5 C)
   (MvPolynomial.monomialMap GeoField (nad8 '' S1)) le_rfl (fun _ _ h=>h)
  have haff:=K1_13_6_2_4_1_2.affine_image (nad8 '' S1) ⟨0,h0S1,na2x⟩ N
  have hfin_eq:MvPolynomial.affineHilbertFunction
    ((ext5 C).comap (MvPolynomial.monomialMap GeoField (nad8 '' S1))) N =
    Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents B t)).map
     (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap):=by
   change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (nad8 '' S1) GeoField N).map
     (Ideal.Quotient.mkₐ GeoField _).toLinearMap)=_
   rw[hquot,haff]
   have hS1eq:N•(nad8 '' S1) =
     nag2 (scaleClass4 N ((L0.1+1,L0.2.1+1,L0.2.2.1+1,L0.2.2.2+2),1)):=by
    have h1:nad8 '' S1 =
      nag2 ((L0.1+1,L0.2.1+1,L0.2.2.1+1,L0.2.2.2+2),1):=
     (na0A ((L0.1+1,L0.2.1+1,L0.2.2.1+1,L0.2.2.2+2),1)).symm
    rw[h1,na1I (chamber4_add hL0 chamber4_unit) N]
   have hB_eq:addClass4 (scaleClass4 (t 0) (L0,0)) (scaleClass4 (t 1) unitClass4) =
     scaleClass4 N ((L0.1+1,L0.2.1+1,L0.2.2.1+1,L0.2.2.2+2),1):=by
    simp only[t,addClass4,addCap4,scaleClass4,scaleCap4,unitClass4,unitCap4,
     grade5_0,grade5_1]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_<;>ring
   rw[hS1eq]
   apply le_antisymm
   · refine finrank_restrictSupport_mono_mod_X4 C fun m hm _=> ?_
     rw[hdiagB t,hB_eq]
     simpa using Set.add_mem_add hm (zero_mem_nsmul_lastSlotSet (t 4))
   · refine finrank_restrictSupport_mono_mod_X4 C fun m hm hm4=> ?_
     rw[hdiagB t,hB_eq] at hm
     exact nbM7 hm hm4
  rw[hfin_eq,hlt]
  simp only[Fin.sum_univ_five,t,grade5_0,grade5_1,grade5_2,grade5_3,grade5_4,
   Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  ring
 have hP2:MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S2)) =
   Polynomial.C aB+Polynomial.C (2*dB 0+dB 1+dB 2+dB 3+dB 4)*Polynomial.X:=by
  rw[←affineHilbertPolynomial_ext5_eq C S2 h0S2]
  symm
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀:=max NB 1) fun N hN=> ?_
  let t:Grade:=grade5 (2*N) N N N N
  have hlt:=hlB t (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
  have hquot:=K1_13_6_2_4_1_2.quotient_image_finrank
   (MvPolynomial.restrictTotalDegree (nad8 '' S2) GeoField N)
   ((ext5 C).comap (MvPolynomial.monomialMap GeoField (nad8 '' S2))) (ext5 C)
   (MvPolynomial.monomialMap GeoField (nad8 '' S2)) le_rfl (fun _ _ h=>h)
  have haff:=K1_13_6_2_4_1_2.affine_image (nad8 '' S2) ⟨0,h0S2,na2x⟩ N
  have hfin_eq:MvPolynomial.affineHilbertFunction
    ((ext5 C).comap (MvPolynomial.monomialMap GeoField (nad8 '' S2))) N =
    Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents B t)).map
     (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap):=by
   change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (nad8 '' S2) GeoField N).map
     (Ideal.Quotient.mkₐ GeoField _).toLinearMap)=_
   rw[hquot,haff]
   have hS2eq:N•(nad8 '' S2) =
     nag2 (scaleClass4 N ((2*L0.1+1,2*L0.2.1+1,2*L0.2.2.1+1,2*L0.2.2.2+2),1)):=by
    have h2:nad8 '' S2 =
      nag2 ((2*L0.1+1,2*L0.2.1+1,2*L0.2.2.1+1,2*L0.2.2.2+2),1):=
     (na0A ((2*L0.1+1,2*L0.2.1+1,2*L0.2.2.1+1,2*L0.2.2.2+2),1)).symm
    rw[h2,na1I (chamber4_add (chamber4_scale hL0 2) chamber4_unit) N]
   have hB_eq:addClass4 (scaleClass4 (t 0) (L0,0)) (scaleClass4 (t 1) unitClass4) =
     scaleClass4 N ((2*L0.1+1,2*L0.2.1+1,2*L0.2.2.1+1,2*L0.2.2.2+2),1):=by
    simp only[t,addClass4,addCap4,scaleClass4,scaleCap4,unitClass4,unitCap4,
     grade5_0,grade5_1]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_<;>ring
   rw[hS2eq]
   apply le_antisymm
   · refine finrank_restrictSupport_mono_mod_X4 C fun m hm _=> ?_
     rw[hdiagB t,hB_eq]
     simpa using Set.add_mem_add hm (zero_mem_nsmul_lastSlotSet (t 4))
   · refine finrank_restrictSupport_mono_mod_X4 C fun m hm hm4=> ?_
     rw[hdiagB t,hB_eq] at hm
     exact nbM7 hm hm4
  rw[hfin_eq,hlt]
  simp only[Fin.sum_univ_five,t,grade5_0,grade5_1,grade5_2,grade5_3,grade5_4,
   Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  push_cast;ring
 have hdeg_eq:deg4Cap C L0=dB 0:=by
  unfold deg4Cap
  change (MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S2))).coeff 1 -
   (MvPolynomial.affineHilbertPolynomial (C.comap (MvPolynomial.monomialMap BaseField S1))).coeff 1=dB 0
  rw[hP2,hP1]
  simp only[Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X,
   one_ne_zero,ite_false,ite_true,zero_add]
  ring
 let cs0:Fin 4→ Class4:= ![(L0,0),unitClass4,unitClass4,unitClass4]
 have hc0:∀i,Chamber4 (cs0 i).1:=fun i=>by
  fin_cases i<;>[exact hL0;exact chamber4_unit;exact chamber4_unit;exact chamber4_unit]
 obtain⟨N0',a0,d0,hm0,hl0⟩:=gradedHilbert_curve_linear (family4 cs0) (zero_mem_family4 cs0) (ext5 C) hdim
 let K0:=max (max NB N0') 1
 have hEq0:∀N≥K0,
   aB+dB 0*(2*N)+dB 1*(6*K0)+dB 2*K0+dB 3*K0+dB 4*K0 =
   a0+d0 0*N+d0 1*K0+d0 2*K0+d0 3*K0+d0 4*K0:=by
  intro N hN
  let tB:Grade:=grade5 (2*N) (6*K0) K0 K0 K0
  let t0:Grade:=grade5 N K0 K0 K0 K0
  have hB':=hlB tB (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
  have h0':=hl0 t0 (grade5_le (by omega) (by omega) (by omega) (by omega) (by omega))
  have hdeq:diagonalExponents B tB=diagonalExponents (family4 cs0) t0:=by
   rw[hdiagB tB,diagonalExponents_family4 cs0 hc0 t0]
   congr 2
   simp only[addClass4,addCap4,scaleClass4,scaleCap4,sumClass4,Fin.sum_univ_four,
    cs0,tB,t0,unitClass4,unitCap4,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    grade5_0,grade5_1,grade5_castSucc0,grade5_castSucc1,grade5_castSucc2,grade5_castSucc3]
   refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_<;>ring
  rw[hdeq] at hB'
  have heq:=hB'.symm.trans h0'
  simp only[Fin.sum_univ_five,tB,t0,grade5_0,grade5_1,grade5_2,grade5_3,grade5_4] at heq
  push_cast at heq ⊢;linarith
 have hleA:=coeff1_le_of_eventually_le
  (P:=Polynomial.C (aB+dB 1*(6*K0)+dB 2*K0+dB 3*K0+dB 4*K0)+Polynomial.C (2*dB 0)*Polynomial.X)
  (Q:=Polynomial.C (a0+d0 1*K0+d0 2*K0+d0 3*K0+d0 4*K0)+Polynomial.C (d0 0)*Polynomial.X)
  (linear_natDegree_le _ _) (linear_natDegree_le _ _)
  (N0:=K0) (M:=0) (fun N hN=>by simp;linarith [hEq0 N hN])
 have hleB:=coeff1_le_of_eventually_le
  (P:=Polynomial.C (a0+d0 1*K0+d0 2*K0+d0 3*K0+d0 4*K0)+Polynomial.C (d0 0)*Polynomial.X)
  (Q:=Polynomial.C (aB+dB 1*(6*K0)+dB 2*K0+dB 3*K0+dB 4*K0)+Polynomial.C (2*dB 0)*Polynomial.X)
  (linear_natDegree_le _ _) (linear_natDegree_le _ _)
  (N0:=K0) (M:=0) (fun N hN=>by simp;linarith [hEq0 N hN])
 simp only[Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X] at hleA hleB
 norm_num at hleA hleB
 have hcurve:curveDeg4 C (L0,0)=d0 0/2:=by unfold curveDeg4 mixedDeg4;simpa using hm0 0
 linarith
def cap4OfRow(D w t u:ℕ):Cap4:=(D,t,u,min w (t+u))
end
end Koala7014.Bezout4Cap
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7014.IsolatedJet22J
set_option autoImplicit false
open Polynomial MvPolynomial
open K1 (K)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap)
abbrev n7014:ℕ:=262144
def lamMode1(_T k:ℕ)(L0:Cap4):ℕ:=
 (k-121358)*(L0.1-L0.2.1)+235368+k*L0.2.1
def Kcost1(T k:ℕ)(L0:Cap4):ℕ:=
 let lam:ℕ:=lamMode1 T k L0
 let D:ℕ:=129*p7000
 let num:ℕ:=D-1000*lam
 max 89000 ((40000*D*(D+num)+num*num-1)/(num*num))
lemma scaled_max_le_Kcost1(T k:ℕ)(L0:Cap4)
  (heps:1000*lamMode1 T k L0<129*p7000):
  let ε:ℚ:=1-(1000*(lamMode1 T k L0:ℚ))/(129*(p7000:ℚ))
  (10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)≤(Kcost1 T k L0:ℚ):=by
 intro ε
 unfold Kcost1
 dsimp only
 set lam:=lamMode1 T k L0
 set D:ℕ:=129*p7000
 set num:ℕ:=D-1000*lam
 have hnum_pos:0<num:=Nat.sub_pos_of_lt heps
 have hD_pos:(0:ℚ)<(D:ℚ):=by
  change (0:ℚ)<((129*2130706433:ℕ):ℚ)
  norm_num
 have hnum_q:(num:ℚ)=(D:ℚ)-1000*(lam:ℚ):=by
  have hle:1000*lam≤D:=le_of_lt heps
  have h1:((D-1000*lam:ℕ):ℚ)=(D:ℚ)-((1000*lam:ℕ):ℚ):=Nat.cast_sub hle
  simpa[num] using h1
 have hnum_pos_q:(0:ℚ)<(num:ℚ):=Nat.cast_pos.mpr hnum_pos
 have hε_eq:ε=(num:ℚ)/(D:ℚ):=by
  dsimp only[ε]
  rw[show(129*(p7000:ℚ))=(D:ℚ) by push_cast [D];ring]
  rw[hnum_q]
  field_simp [ne_of_gt hD_pos]
  rfl
 rw[Nat.cast_max,mul_max_of_nonneg _ _ (by norm_num:(0:ℚ)≤10000)]
 refine max_le_max (by norm_num) ?_
 have hrhs_eq:(10000:ℚ)*(4*(1+ε)/ε^2) =
   ((40000*D*(D+num):ℕ):ℚ)/((num*num:ℕ):ℚ):=by
  rw[hε_eq]
  push_cast
  field_simp [ne_of_gt hD_pos,ne_of_gt hnum_pos_q]
  ring
 rw[hrhs_eq]
 have hnn_pos:0<num*num:=Nat.mul_pos hnum_pos hnum_pos
 have hceil:40000*D*(D+num) ≤
   ((40000*D*(D+num)+num*num-1)/(num*num))*(num*num):=by
  have hdiv:=Nat.div_add_mod (40000*D*(D+num)+num*num-1) (num*num)
  have hmod:=Nat.mod_lt (40000*D*(D+num)+num*num-1) hnn_pos
  rw[mul_comm] at hdiv
  omega
 rw[div_le_iff₀ (Nat.cast_pos.mpr hnn_pos)]
 exact_mod_cast hceil
noncomputable section
structure IsolatedCurve22J_7014(T k:ℕ) (L0:Cap4) (C:Ideal Poly4):Prop where
 isPrime:C.IsPrime
 chamber:Chamber4 L0
 cap_pos:1≤L0.1
 eps_pos:1000*lamMode1 T k L0<129*p7000
 dom_z:∀f:Polynomial BaseField,f≠0 →
  Polynomial.aeval (MvPolynomial.X (3:Fin 4)) f∉C
 dom_Y:∀f:Polynomial BaseField,f≠0 →
  Polynomial.aeval (MvPolynomial.X (0:Fin 4)) f∉C
 fin_over_z:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)
 deg_pos:1≤Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)
 deg_lt_p:Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)<p7000
 isolated:
  ∃(s:Fin 3→ Cap4) (P:Fin 3→ Poly3Z),
   (∀i,Chamber4 (s i)) ∧
   (s 0).1+(s 1).1+(s 2).1≤L0.1+3 ∧
   (s 0).2.1+(s 1).2.1+(s 2).2.1≤L0.2.1+2 ∧
   (s 0).2.2.1+(s 1).2.2.1+(s 2).2.2.1≤L0.2.2.1+1 ∧
   (s 0).2.2.2+(s 1).2.2.2+(s 2).2.2.2≤L0.2.2.2+3 ∧
   (∀i, ∀m∈(P i).support,m∈nag8 (s i).1 (s i).2.1 (s i).2.2.1 (s i).2.2.2) ∧
   (Ideal.span {P 0,P 1,P 2}).IsMinimalPrime (C.map toPoly3Z)
end
end Koala7014.IsolatedJet22J
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Bezoutian3Cap7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial Pointwise
open Koala7000.IsolatedJet22J
open K1_14 (L)
open SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000 CurveFiberDeg7000 TameJung7000
open CurveRR7000 CurveRRConst7000 BezoutianSpan7000
section FieldSetup
lemma charP_L:CharP L p7000:=
 charP_of_injective_algebraMap (algebraMap K1.K L).injective p7000
lemma nbb0:Nat.Prime p7000:=by
 have:CharP L p7000:=charP_L
 have h0:p7000≠0:=by decide
 exact(CharP.char_is_prime_or_zero L p7000).resolve_right h0
lemma ringChar_L:ringChar L=p7000:=by
 have:CharP L p7000:=charP_L
 exact ringChar.eq L p7000
lemma charP_baseField:CharP BaseField p7000:=by
 have:CharP L p7000:=charP_L
 have hinj:Function.Injective ((algebraMap (Polynomial L) BaseField).comp Polynomial.C):=
  (IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective
 exact charP_of_injective_ringHom hinj p7000
lemma charP_ratZ:CharP RatZ p7000:=by
 have:CharP BaseField p7000:=charP_baseField
 have hinj:Function.Injective ((algebraMap (Polynomial BaseField) RatZ).comp Polynomial.C):=
  (IsFractionRing.injective (Polynomial BaseField) RatZ).comp Polynomial.C_injective
 exact charP_of_injective_ringHom hinj p7000
def baseFieldEquivRatFunc:BaseField ≃ₐ[L] RatFunc L:=
 (IsLocalization.algEquiv (nonZeroDivisors (Polynomial L)) BaseField (RatFunc L)).restrictScalars L
lemma baseFieldEquivRatFunc_algebraMap(f:Polynomial L):
  baseFieldEquivRatFunc (algebraMap (Polynomial L) BaseField f) =
   algebraMap (Polynomial L) (RatFunc L) f:=
 (IsLocalization.algEquiv (nonZeroDivisors (Polynomial L)) BaseField (RatFunc L)).commutes f
private def polyBaseToRatFunc:Polynomial BaseField →+* RatFunc (RatFunc L):=
 (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))).comp
  (Polynomial.mapRingHom baseFieldEquivRatFunc.toRingHom)
private def polyRatFuncToRatZ:Polynomial (RatFunc L) →+* RatZ:=
 (algebraMap (Polynomial BaseField) RatZ).comp
  (Polynomial.mapRingHom baseFieldEquivRatFunc.symm.toRingHom)
private lemma polyBaseToRatFunc_units(s:nonZeroDivisors (Polynomial BaseField)):
  IsUnit (polyBaseToRatFunc s.1):=by
 refine @Ne.isUnit (RatFunc (RatFunc L)) _ _ fun h0=> ?_
 have h1:s.1.map baseFieldEquivRatFunc.toRingHom=0:=
  (map_eq_zero_iff (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
   (IsFractionRing.injective (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).mp h0
 exact nonZeroDivisors.ne_zero s.2
  (Polynomial.map_injective baseFieldEquivRatFunc.toRingHom baseFieldEquivRatFunc.injective
   (by rw[h1,Polynomial.map_zero]))
private lemma polyRatFuncToRatZ_units(s:nonZeroDivisors (Polynomial (RatFunc L))):
  IsUnit (polyRatFuncToRatZ s.1):=by
 refine @Ne.isUnit RatZ _ _ fun h0=> ?_
 have h1:s.1.map baseFieldEquivRatFunc.symm.toRingHom=0:=
  (map_eq_zero_iff (algebraMap (Polynomial BaseField) RatZ)
   (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp h0
 exact nonZeroDivisors.ne_zero s.2
  (Polynomial.map_injective baseFieldEquivRatFunc.symm.toRingHom baseFieldEquivRatFunc.symm.injective
   (by rw[h1,Polynomial.map_zero]))
private def ratZToRatFuncHom:RatZ →+* RatFunc (RatFunc L):=
 IsLocalization.lift (M:=nonZeroDivisors (Polynomial BaseField)) polyBaseToRatFunc_units
private def ratFuncToRatZHom:RatFunc (RatFunc L) →+* RatZ:=
 IsLocalization.lift (M:=nonZeroDivisors (Polynomial (RatFunc L))) polyRatFuncToRatZ_units
private lemma ratZToRatFuncHom_apply(q:Polynomial BaseField):
  ratZToRatFuncHom (algebraMap (Polynomial BaseField) RatZ q) =
   algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
    (q.map baseFieldEquivRatFunc.toRingHom):=
 IsLocalization.lift_eq (M:=nonZeroDivisors (Polynomial BaseField)) polyBaseToRatFunc_units q
private lemma ratFuncToRatZHom_apply(q:Polynomial (RatFunc L)):
  ratFuncToRatZHom (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q) =
   algebraMap (Polynomial BaseField) RatZ (q.map baseFieldEquivRatFunc.symm.toRingHom):=
 IsLocalization.lift_eq (M:=nonZeroDivisors (Polynomial (RatFunc L))) polyRatFuncToRatZ_units q
def ratZEquivRatFunc:RatZ ≃ₐ[L] RatFunc (RatFunc L):=by
 have hleft:Function.LeftInverse ratFuncToRatZHom ratZToRatFuncHom:=fun x=>by
  obtain⟨⟨a,s⟩,hxs⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial BaseField)) x
  have hs0:algebraMap (Polynomial BaseField) RatZ s.1≠0:=
   fun h0=>nonZeroDivisors.ne_zero s.2
    ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
  have hx:x=algebraMap (Polynomial BaseField) RatZ a /
    algebraMap (Polynomial BaseField) RatZ s.1:=eq_div_of_mul_eq hs0 hxs
  have h1:∀q:Polynomial BaseField,
    ratFuncToRatZHom (ratZToRatFuncHom (algebraMap (Polynomial BaseField) RatZ q)) =
     algebraMap (Polynomial BaseField) RatZ q:=fun q=>by
   rw[ratZToRatFuncHom_apply,ratFuncToRatZHom_apply,Polynomial.map_map]
   have hcomp:baseFieldEquivRatFunc.symm.toRingHom.comp baseFieldEquivRatFunc.toRingHom =
     RingHom.id BaseField:=RingHom.ext fun r=>baseFieldEquivRatFunc.symm_apply_apply r
   rw[hcomp,Polynomial.map_id]
  rw[hx,map_div₀,map_div₀,h1 a,h1 s.1]
 have hright:Function.RightInverse ratFuncToRatZHom ratZToRatFuncHom:=fun y=>by
  obtain⟨⟨a,s⟩,hys⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) y
  have hs0:algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1≠0:=
   fun h0=>nonZeroDivisors.ne_zero s.2
    ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
  have h1:∀q:Polynomial (RatFunc L),
    ratZToRatFuncHom (ratFuncToRatZHom (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q)) =
     algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q:=fun q=>by
   rw[ratFuncToRatZHom_apply,ratZToRatFuncHom_apply,Polynomial.map_map]
   have hcomp:baseFieldEquivRatFunc.toRingHom.comp baseFieldEquivRatFunc.symm.toRingHom =
     RingHom.id (RatFunc L):=RingHom.ext fun r=>baseFieldEquivRatFunc.apply_symm_apply r
   rw[hcomp,Polynomial.map_id]
  have hmul:ratZToRatFuncHom (ratFuncToRatZHom y) *
     algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 =
    y*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1:=
   calc ratZToRatFuncHom (ratFuncToRatZHom y) *
       algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1
     = ratZToRatFuncHom (ratFuncToRatZHom y) *
       ratZToRatFuncHom (ratFuncToRatZHom
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)):=by rw[h1 s.1]
    _=ratZToRatFuncHom (ratFuncToRatZHom
       (y*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)):=by
      rw[←map_mul, ←map_mul]
    _=ratZToRatFuncHom (ratFuncToRatZHom
       (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) a)):=by rw[hys]
    _=algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) a:=h1 a
    _=y*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1:=hys.symm
  have hinv:algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 *
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹=1:=
   @mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hs0
  calc ratZToRatFuncHom (ratFuncToRatZHom y)
    = ratZToRatFuncHom (ratFuncToRatZHom y)*1:=(mul_one _).symm
   _=ratZToRatFuncHom (ratFuncToRatZHom y) *
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 *
       (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹):=by rw[hinv]
   _=(ratZToRatFuncHom (ratFuncToRatZHom y) *
      algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1) *
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹:=(mul_assoc _ _ _).symm
   _=(y*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1) *
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹:=by rw[hmul]
   _=y*(algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1 *
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)⁻¹):=mul_assoc _ _ _
   _=y*1:=by rw[hinv]
   _=y:=mul_one _
 let re:RatZ ≃+* RatFunc (RatFunc L):=
  { toFun:=ratZToRatFuncHom
    invFun:=ratFuncToRatZHom
    left_inv:=hleft
    right_inv:=hright
    map_mul':=map_mul ratZToRatFuncHom
    map_add':=map_add ratZToRatFuncHom }
 refine AlgEquiv.ofRingEquiv (f:=re) fun c=> ?_
 change ratZToRatFuncHom (algebraMap (Polynomial BaseField) RatZ (Polynomial.C (algebraMap L BaseField c))) =
  algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C (algebraMap L (RatFunc L) c))
 rw[ratZToRatFuncHom_apply,Polynomial.map_C]
 congr 2
 exact baseFieldEquivRatFunc.commutes c
lemma ratZEquivRatFunc_algebraMap_poly(q:Polynomial BaseField):
  ratZEquivRatFunc (algebraMap (Polynomial BaseField) RatZ q) =
   algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
    (q.map baseFieldEquivRatFunc.toRingHom):=by
 change ratZToRatFuncHom (algebraMap (Polynomial BaseField) RatZ q)=_
 exact ratZToRatFuncHom_apply q
lemma ratZEquivRatFunc_algebraMap_base(r:BaseField):
  ratZEquivRatFunc (algebraMap BaseField RatZ r) =
   algebraMap (RatFunc L) (RatFunc (RatFunc L)) (baseFieldEquivRatFunc r):=by
 have h1:algebraMap BaseField RatZ r=algebraMap (Polynomial BaseField) RatZ (Polynomial.C r):=rfl
 rw[h1,ratZEquivRatFunc_algebraMap_poly,Polynomial.map_C]
 rfl
lemma ratZEquivRatFunc_X:
  ratZEquivRatFunc (algebraMap (Polynomial BaseField) RatZ Polynomial.X) =
   (RatFunc.X:RatFunc (RatFunc L)):=by
 rw[ratZEquivRatFunc_algebraMap_poly,Polynomial.map_X];rfl
def ratZEquivK0Field:RatZ ≃ₐ[L] K0Field L:=
 ratZEquivRatFunc.trans ((K0Field.equivRatFunc L).symm.restrictScalars L)
lemma ratZEquivK0Field_z:
  ratZEquivK0Field (algebraMap (Polynomial BaseField) RatZ Polynomial.X) =
   K0Field.z0 L:=by
 unfold ratZEquivK0Field
 rw[AlgEquiv.trans_apply,ratZEquivRatFunc_X]
 rfl
end FieldSetup
section CurveKSetup
def poly4SubmonoidZ:Submonoid Poly4 where
 carrier:={s | ∃f:Polynomial BaseField,f≠0∧s=Polynomial.aeval (MvPolynomial.X (3:Fin 4)) f}
 one_mem':=⟨1,one_ne_zero,by simp⟩
 mul_mem':=by
  rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
  exact⟨f*g,mul_ne_zero hf hg,by rw[map_mul]⟩
lemma toPoly3Z_aeval_X3(f:Polynomial BaseField):
  toPoly3Z (Polynomial.aeval (MvPolynomial.X (3:Fin 4)) f) =
   MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ f):=by
 induction f using Polynomial.induction_on' with
 | add f₁ f₂ h₁ h₂=>rw[map_add,map_add,map_add,map_add,h₁,h₂]
 | monomial n r=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,
   Polynomial.aeval_X,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
  have hC:toPoly3Z (MvPolynomial.C r) =
    MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ (Polynomial.C r)):=by
   unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_C];rfl
  have hX:toPoly3Z (MvPolynomial.X (3:Fin 4)) =
    MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X):=by
   unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_X'];rfl
  change toPoly3Z (MvPolynomial.C r)*toPoly3Z (MvPolynomial.X (3:Fin 4))^n=_
  rw[hC,hX]
lemma toPoly3Z_X_lt(i:Fin 3):
  toPoly3Z (MvPolynomial.X i.castSucc)=MvPolynomial.X i:=by
 fin_cases i<;>(unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_X'];rfl)
lemma toPoly3Z_C(r:BaseField):
  toPoly3Z (MvPolynomial.C r)=MvPolynomial.C (algebraMap BaseField RatZ r):=by
 unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_C];rfl
def embed3(m:Fin 3 →₀ ℕ):Fin 4 →₀ ℕ:=
 Finsupp.single 0 (m 0)+Finsupp.single 1 (m 1)+Finsupp.single 2 (m 2)
def proj3(m:Fin 4 →₀ ℕ):Fin 3 →₀ ℕ:=
 Finsupp.single 0 (m 0)+Finsupp.single 1 (m 1)+Finsupp.single 2 (m 2)
private lemma nl1D{m m':Fin 4 →₀ ℕ}
  (hproj:proj3 m'=proj3 m)(h3:m' 3=m 3):m'=m:=by
 ext i
 fin_cases i
 · have h0:=DFunLike.congr_fun hproj 0;simpa[proj3] using h0
 · have h1:=DFunLike.congr_fun hproj 1;simpa[proj3] using h1
 · have h2:=DFunLike.congr_fun hproj 2;simpa[proj3] using h2
 · exact h3
lemma na1K(m:Fin 3 →₀ ℕ):
  toPoly3Z (MvPolynomial.monomial (embed3 m) (1:BaseField)) =
   MvPolynomial.monomial m (1:RatZ):=by
 have h4:(MvPolynomial.monomial (embed3 m) (1:BaseField):Poly4) =
   MvPolynomial.X 0^m 0*MvPolynomial.X 1^m 1*MvPolynomial.X 2^m 2:=by
  rw[MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
   Fin.prod_univ_four]
  simp[embed3]
 have h3:(MvPolynomial.monomial m (1:RatZ):Poly3Z) =
   MvPolynomial.X 0^m 0*MvPolynomial.X 1^m 1*MvPolynomial.X 2^m 2:=by
  rw[MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
   Fin.prod_univ_three]
 rw[h4,h3,map_mul,map_mul,map_pow,map_pow,map_pow]
 have h0:toPoly3Z (MvPolynomial.X (0:Fin 4))=MvPolynomial.X 0:=toPoly3Z_X_lt 0
 have h1:toPoly3Z (MvPolynomial.X (1:Fin 4))=MvPolynomial.X 1:=toPoly3Z_X_lt 1
 have h2:toPoly3Z (MvPolynomial.X (2:Fin 4))=MvPolynomial.X 2:=toPoly3Z_X_lt 2
 rw[h0,h1,h2]
private lemma toPoly3Z_monomial_eq(m:Fin 4 →₀ ℕ)(r:BaseField):
  toPoly3Z (MvPolynomial.monomial m r) =
   MvPolynomial.monomial (proj3 m)
    (algebraMap (Polynomial BaseField) RatZ (Polynomial.monomial (m 3) r)):=by
 have hm_eq:(MvPolynomial.monomial m r:Poly4) =
   MvPolynomial.C r*MvPolynomial.monomial (embed3 (proj3 m)) 1 *
    MvPolynomial.X (3:Fin 4)^m 3:=by
  rw[MvPolynomial.monomial_eq,MvPolynomial.monomial_eq,map_one,one_mul,
   Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
   Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
   Fin.prod_univ_four,Fin.prod_univ_four]
  have h0:embed3 (proj3 m) 0=m 0:=by simp[embed3,proj3]
  have h1:embed3 (proj3 m) 1=m 1:=by simp[embed3,proj3]
  have h2:embed3 (proj3 m) 2=m 2:=by simp[embed3,proj3]
  have h3:embed3 (proj3 m) 3=0:=by simp[embed3]
  rw[h0,h1,h2,h3,pow_zero,mul_one];ring
 rw[hm_eq,map_mul,map_mul,map_pow,toPoly3Z_C,na1K]
 have hX3:toPoly3Z (MvPolynomial.X (3:Fin 4)) =
   MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X):=by
  unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_X'];rfl
 rw[hX3, ←map_pow,mul_comm (MvPolynomial.C _*MvPolynomial.monomial (proj3 m) 1),
  ←mul_assoc, ←map_mul,MvPolynomial.C_mul_monomial,mul_one]
 congr 1
 rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,mul_comm];rfl
lemma toPoly3Z_coeff_eq(p:Poly4)(α:Fin 3 →₀ ℕ):
  (toPoly3Z p).coeff α=algebraMap (Polynomial BaseField) RatZ
   (∑m∈p.support.filter (fun m=>proj3 m=α),
    Polynomial.monomial (m 3) (p.coeff m)):=by
 conv_lhs=>rw[p.as_sum]
 rw[map_sum,MvPolynomial.coeff_sum,map_sum]
 have hterm:∀m∈p.support,
   (toPoly3Z (MvPolynomial.monomial m (p.coeff m))).coeff α =
   if proj3 m=α then algebraMap (Polynomial BaseField) RatZ (Polynomial.monomial (m 3) (p.coeff m))
   else 0:=fun m _=>by
  rw[toPoly3Z_monomial_eq,MvPolynomial.coeff_monomial]
 rw[Finset.sum_congr rfl hterm, ←Finset.sum_filter]
lemma toPoly3Z_injective:Function.Injective toPoly3Z:=by
 rw[injective_iff_map_eq_zero]
 intro p hp
 ext m
 by_contra hm_ne
 have hm_supp:m∈p.support:=MvPolynomial.mem_support_iff.mpr hm_ne
 have h0:(toPoly3Z p).coeff (proj3 m)=0:=by rw[hp];simp
 rw[toPoly3Z_coeff_eq] at h0
 have hpoly0:(∑m'∈p.support.filter (fun m'=>proj3 m'=proj3 m),
   Polynomial.monomial (m' 3) (p.coeff m'))=0:=
  (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp h0
 have hc0:=congr_arg (fun q:Polynomial BaseField=>q.coeff (m 3)) hpoly0
 rw[Polynomial.coeff_zero, ←Polynomial.lcoeff_apply,map_sum] at hc0
 have hterm:∀m'∈p.support.filter (fun m'=>proj3 m'=proj3 m),
   Polynomial.lcoeff BaseField (m 3) (Polynomial.monomial (m' 3) (p.coeff m')) =
   if m'=m then p.coeff m else 0:=fun m' hm'=>by
  rw[Polynomial.lcoeff_apply,Polynomial.coeff_monomial]
  by_cases hEq:m'=m
  · subst hEq;simp
  · have h3ne:m' 3≠m 3:=fun h3=>hEq (nl1D (Finset.mem_filter.mp hm').2 h3)
    simp[h3ne,hEq]
 rw[Finset.sum_congr rfl hterm,Finset.sum_ite_eq'] at hc0
 have hm_filt:m∈p.support.filter (fun m'=>proj3 m'=proj3 m):=
  Finset.mem_filter.mpr ⟨hm_supp,rfl⟩
 rw[ite_eq_left hm_filt] at hc0
 exact hm_ne hc0
lemma isLocalization_poly3Z:
  letI:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
  IsLocalization poly4SubmonoidZ Poly3Z:=by
 let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
 refine
  { map_units:= ?_
    surj:= ?_
    exists_of_eq:= ?_ }
 · rintro ⟨s,f,hf,rfl⟩
   change IsUnit (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) f))
   rw[toPoly3Z_aeval_X3]
   have hne:algebraMap (Polynomial BaseField) RatZ f≠0:=
    fun h0=>hf ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
   exact(IsUnit.mk0 _ hne).map MvPolynomial.C
 · intro g
   have hcoeff_clear:∀α:Fin 3 →₀ ℕ, ∃(num:Polynomial BaseField) (den:Polynomial BaseField),
     den≠0∧g.coeff α*algebraMap (Polynomial BaseField) RatZ den =
      algebraMap (Polynomial BaseField) RatZ num:=fun α=>by
    obtain⟨⟨num,⟨den,hden⟩⟩,hEq⟩:=
     IsLocalization.surj (nonZeroDivisors (Polynomial BaseField)) (g.coeff α)
    exact⟨num,den,nonZeroDivisors.ne_zero hden,hEq⟩
   choose num den hden_ne hden_eq using hcoeff_clear
   let D:Polynomial BaseField:= ∏α∈g.support,den α
   have hD_ne:D≠0:=Finset.prod_ne_zero_iff.mpr fun α _=>hden_ne α
   let s:poly4SubmonoidZ:=⟨Polynomial.aeval (MvPolynomial.X 3) D,D,hD_ne,rfl⟩
   let h_poly:Poly4:= ∑α∈g.support,
    Polynomial.aeval (MvPolynomial.X 3) (num α * ∏β∈g.support.erase α,den β) *
     MvPolynomial.monomial (embed3 α) 1
   refine⟨⟨h_poly,s⟩, ?_⟩
   change g*toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) D)=toPoly3Z h_poly
   rw[toPoly3Z_aeval_X3]
   conv_lhs=>rw[g.as_sum,Finset.sum_mul]
   rw[map_sum]
   refine Finset.sum_congr rfl fun α hα=> ?_
   rw[map_mul,toPoly3Z_aeval_X3,na1K,MvPolynomial.C_mul_monomial,mul_one,
    mul_comm,MvPolynomial.C_mul_monomial]
   congr 1
   have hD_split:D=den α * ∏β∈g.support.erase α,den β:=
    (Finset.mul_prod_erase g.support den hα).symm
   rw[hD_split,map_mul,map_mul]
   calc algebraMap (Polynomial BaseField) RatZ (den α) *
       algebraMap (Polynomial BaseField) RatZ (∏β∈g.support.erase α,den β)*g.coeff α
     = (g.coeff α*algebraMap (Polynomial BaseField) RatZ (den α)) *
       algebraMap (Polynomial BaseField) RatZ (∏β∈g.support.erase α,den β):=by ring
    _=algebraMap (Polynomial BaseField) RatZ (num α) *
       algebraMap (Polynomial BaseField) RatZ (∏β∈g.support.erase α,den β):=by
      rw[hden_eq α]
 · intro x y hxy
   refine⟨1, ?_⟩
   change (1:Poly4)*x=(1:Poly4)*y
   rw[one_mul,one_mul]
   exact toPoly3Z_injective hxy
namespace CurveK
lemma separable_of_irreducible_deriv_ne_zero{E:Type*} [Field E]{p:Polynomial E}
  (hp:Irreducible p)(hder:p.derivative≠0):p.Separable:=by
 refine hp.coprime_iff_not_dvd.mpr fun hdvd=> ?_
 have hdeg_ne:p.natDegree≠0:=fun h0=>
  hder (by rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C])
 have hle:p.natDegree≤p.derivative.natDegree:=Polynomial.natDegree_le_of_dvd hdvd hder
 have hlt:p.derivative.natDegree<p.natDegree:=Polynomial.natDegree_derivative_lt hdeg_ne
 omega
lemma isSeparable_of_finrank_lt_char{E F:Type*} [Field E][Field F][Algebra E F]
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
 exact separable_of_irreducible_deriv_ne_zero hirr hderiv_ne
end CurveK
end CurveKSetup
section Deg3CapBridge
lemma exists_notMem_biUnion_of_infinite{F V:Type*} [Field F][Infinite F]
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
lemma finrank_rrSpace_le_deg_add_constRank{F K:Type*} [Field F][Field K]
  [Algebra F K][Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
  [Algebra F[X] K][IsScalarTower F F[X] K][IsScalarTower F[X] (RatFunc F) K]
  [Algebra (InftyRing F) K][IsScalarTower F (InftyRing F) K]
  [IsScalarTower (InftyRing F) (RatFunc F) K]
  [FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
  {D:Divisor F K}(hD:0≤D):
  letI:=ConstFiber.finiteDimensional_constField F K
  (Module.finrank F (rrSpace F K D):ℤ) ≤
   Divisor.deg F K D+(Module.finrank F (constField F K):ℤ):=by
 let:FiniteDimensional F (constField F K):=ConstFiber.finiteDimensional_constField F K
 obtain⟨e,hval_eq,_,hdeg_eq⟩:=ConstFiber.exists_place_equiv_constField F K
 let F':=constField F K
 let K':=ConstFiber F K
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
 let:Module F (rrSpace F' K' D'):=Module.compHom (rrSpace F' K' D') (algebraMap F F')
 have:IsScalarTower F F' (rrSpace F' K' D'):=IsScalarTower.of_algebraMap_smul fun _ _=>rfl
 let eqSet:rrSpace F K D ≃ₗ[F] (rrSpace F' K' D'):=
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
 have hfinrank_eq:Module.finrank F (rrSpace F K D) =
   Module.finrank F F'*Module.finrank F' (rrSpace F' K' D'):=by
  rw[eqSet.finrank_eq]
  exact(Module.finrank_mul_finrank F F' (rrSpace F' K' D')).symm
 have hrr:=CurveRR7000.riemannRoch F' K' D'
 have hW_mono:rrSpace F' K' (canonicalDiv F' K'-D')≤rrSpace F' K' (canonicalDiv F' K'):=
  rrSpace_mono F' K' (sub_le_self _ hD'_nonneg)
 have hlW_le:rrDim F' K' (canonicalDiv F' K'-D')≤genus F' K':=by
  have hspec:=CurveRR7000.speciality_eq_rrDim_canonical_sub F' K' 0
  rw[sub_zero] at hspec
  change Module.finrank F' (rrSpace F' K' (canonicalDiv F' K'-D'))≤ speciality F' K' 0
  rw[hspec]
  exact Submodule.finrank_mono hW_mono
 have hlD'_le:(Module.finrank F' (rrSpace F' K' D'):ℤ)≤Divisor.deg F' K' D'+1:=by
  change (rrDim F' K' D':ℤ)≤_;omega
 rw[hfinrank_eq,hdeg_D,Nat.cast_mul]
 have hr_nn:(0:ℤ)≤(Module.finrank F F':ℤ):=Nat.cast_nonneg _
 nlinarith
lemma poly_coeff_one_eq_of_linear_sandwich(P:Polynomial ℚ)(e M₁ C_up N₀:ℕ)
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
end Bezoutian3Cap7000
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Bezoutian4Cap7014
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial Pointwise
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nag8 deg4Cap Support4Cap_finite zero_mem_Support4Cap na6u)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)
open K1_14 (L)
open SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000 CurveFiberDeg7000 TameJung7000
open CurveRR7000 CurveRRConst7000 BezoutianSpan4Cap7014
open Bezoutian3Cap7000 (charP_L nbb0 ringChar_L charP_baseField charP_ratZ baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap ratZEquivRatFunc ratZEquivRatFunc_algebraMap_poly ratZEquivRatFunc_algebraMap_base ratZEquivRatFunc_X ratZEquivK0Field ratZEquivK0Field_z poly4SubmonoidZ toPoly3Z_aeval_X3 toPoly3Z_X_lt toPoly3Z_C embed3 proj3 na1K toPoly3Z_coeff_eq toPoly3Z_injective isLocalization_poly3Z exists_notMem_biUnion_of_infinite finrank_rrSpace_le_deg_add_constRank poly_coeff_one_eq_of_linear_sandwich)
section CurveK4Setup
lemma isPrime_map_toPoly3Z{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  (C.map toPoly3Z).IsPrime:=by
 let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
 have hloc:=isLocalization_poly3Z
 have hdisj:Disjoint (poly4SubmonoidZ:Set Poly4) (C:Set Poly4):=by
  rw[Set.disjoint_left]
  rintro _ ⟨f,hf,rfl⟩ hmem
  exact hC.dom_z f hf hmem
 exact IsLocalization.isPrime_of_isPrime_disjoint poly4SubmonoidZ Poly3Z C hC.isPrime hdisj
lemma comap_map_toPoly3Z{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  (C.map toPoly3Z).comap toPoly3Z=C:=by
 let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
 have hloc:=isLocalization_poly3Z
 apply le_antisymm
 · intro p hp
   change toPoly3Z p∈C.map (algebraMap Poly4 Poly3Z) at hp
   rw[IsLocalization.mem_map_algebraMap_iff poly4SubmonoidZ Poly3Z] at hp
   obtain⟨⟨⟨c,hcC⟩,⟨s,f,hf,rfl⟩⟩,hEq⟩:=hp
   have hmul:Polynomial.aeval (MvPolynomial.X 3) f*p=c:=
    toPoly3Z_injective (by rw[map_mul,mul_comm];exact hEq)
   have hmem:Polynomial.aeval (MvPolynomial.X 3) f*p∈C:=hmul ▸ hcC
   exact(hC.isPrime.mem_or_mem hmem).resolve_left (hC.dom_z f hf)
 · exact Ideal.le_comap_map
lemma isMaximal_map_toPoly3Z{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  (C.map toPoly3Z).IsMaximal:=by
 have:(C.map toPoly3Z).IsPrime:=isPrime_map_toPoly3Z hC
 have:IsDomain (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.isDomain _
 have:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 have:Algebra.IsIntegral RatZ (Poly3Z ⧸ C.map toPoly3Z):=
  Algebra.IsIntegral.of_finite RatZ _
 have hinj:Function.Injective (algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z)):=
  RingHom.injective _
 have hfield:IsField (Poly3Z ⧸ C.map toPoly3Z):=
  (Algebra.IsIntegral.isField_iff_isField (R:=RatZ) (S:=Poly3Z ⧸ C.map toPoly3Z) hinj).mp
   (Field.toIsField RatZ)
 exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient (C.map toPoly3Z)).mpr hfield
structure CurveK4{T k:ℕ} {L0:Cap4} (C:Ideal Poly4) (_hC:IsolatedCurve22J_7014 T k L0 C) where
 val:Poly3Z ⧸ C.map toPoly3Z
namespace CurveK4
variable{T k:ℕ}{L0:Cap4}(C:Ideal Poly4)(hC:IsolatedCurve22J_7014 T k L0 C)
def equivQuot:CurveK4 C hC ≃ (Poly3Z ⧸ C.map toPoly3Z) where
 toFun:=CurveK4.val
 invFun:=CurveK4.mk
 left_inv _:=rfl
 right_inv _:=rfl
instance instField:Field (CurveK4 C hC):=
 letI:(C.map toPoly3Z).IsMaximal:=isMaximal_map_toPoly3Z hC
 letI:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 (equivQuot C hC).field
def ringEquivQuot:CurveK4 C hC ≃+* (Poly3Z ⧸ C.map toPoly3Z) where
 toFun:=CurveK4.val
 invFun:=CurveK4.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
 map_add' _ _:=rfl
def mkQuot:Poly3Z →+* CurveK4 C hC:=
 (ringEquivQuot C hC).symm.toRingHom.comp (Ideal.Quotient.mk (C.map toPoly3Z))
instance instAlgebraRatZ:Algebra RatZ (CurveK4 C hC):=
 ((mkQuot C hC).comp MvPolynomial.C).toAlgebra
instance instAlgebraK0:Algebra (K0Field L) (CurveK4 C hC):=
 ((algebraMap RatZ (CurveK4 C hC)).comp ratZEquivK0Field.symm.toRingHom).toAlgebra
instance instAlgebraL:Algebra L (CurveK4 C hC):=
 ((algebraMap (K0Field L) (CurveK4 C hC)).comp (algebraMap L (K0Field L))).toAlgebra
instance instIsScalarTowerLK0:IsScalarTower L (K0Field L) (CurveK4 C hC):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
def fromPoly4:Poly4 →+* CurveK4 C hC:=
 (mkQuot C hC).comp toPoly3Z
lemma fromPoly4_eq_mk_toPoly3Z(p:Poly4):
  fromPoly4 C hC p=CurveK4.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p)):=rfl
lemma fromPoly4_C(r:BaseField):
  fromPoly4 C hC (MvPolynomial.C r) =
   algebraMap RatZ (CurveK4 C hC) (algebraMap BaseField RatZ r):=by
 rw[fromPoly4_eq_mk_toPoly3Z,toPoly3Z_C];rfl
lemma fromPoly4_X3:
  fromPoly4 C hC (MvPolynomial.X (3:Fin 4)) =
   algebraMap (K0Field L) (CurveK4 C hC) (K0Field.z0 L):=by
 rw[fromPoly4_eq_mk_toPoly3Z]
 have h1:toPoly3Z (MvPolynomial.X (3:Fin 4)) =
   MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X):=by
  unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_X'];rfl
 rw[h1]
 change algebraMap RatZ (CurveK4 C hC) (algebraMap (Polynomial BaseField) RatZ Polynomial.X) =
  algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (K0Field.z0 L))
 rw[←ratZEquivK0Field_z,AlgEquiv.symm_apply_apply]
lemma fromPoly4_C_baseField(r:BaseField):
  fromPoly4 C hC (MvPolynomial.C r) =
   algebraMap (K0Field L) (CurveK4 C hC)
    (algebraMap (RatFunc L) (K0Field L) (baseFieldEquivRatFunc r)):=by
 rw[fromPoly4_C]
 change algebraMap RatZ (CurveK4 C hC) (algebraMap BaseField RatZ r) =
  algebraMap RatZ (CurveK4 C hC)
   (ratZEquivK0Field.symm (algebraMap (RatFunc L) (K0Field L) (baseFieldEquivRatFunc r)))
 congr 1
 apply ratZEquivK0Field.injective
 rw[AlgEquiv.apply_symm_apply]
 unfold ratZEquivK0Field
 rw[AlgEquiv.trans_apply,ratZEquivRatFunc_algebraMap_base]
 rfl
lemma ker_fromPoly4:RingHom.ker (fromPoly4 C hC)=C:=by
 ext p
 rw[RingHom.mem_ker,fromPoly4_eq_mk_toPoly3Z]
 change CurveK4.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p))=CurveK4.mk 0↔p∈C
 rw[show(CurveK4.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p))=CurveK4.mk 0)↔
   Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p)=0 from
   ⟨fun h=>congr_arg CurveK4.val h,fun h=>congr_arg CurveK4.mk h⟩,
  Ideal.Quotient.eq_zero_iff_mem]
 have h:=comap_map_toPoly3Z hC
 exact⟨fun hp=>by rw[←h];exact hp,fun hp=>by rw[←h] at hp;exact hp⟩
def toQuotEquiv:CurveK4 C hC ≃ₗ[RatZ] (Poly3Z ⧸ C.map toPoly3Z) where
 toFun:=CurveK4.val
 invFun:=CurveK4.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' r x:=by
  obtain⟨p,hp⟩:=Ideal.Quotient.mk_surjective x.val
  change Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.C r)*x.val=r•x.val
  rw[←hp, ←map_mul, ←MvPolynomial.smul_eq_C_mul]
  exact map_smul (Ideal.Quotient.mkₐ RatZ (C.map toPoly3Z)) r p
instance instFiniteDimensionalRatZ:FiniteDimensional RatZ (CurveK4 C hC):=
 haveI:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 (toQuotEquiv C hC).symm.finiteDimensional
instance instFiniteDimensionalK0 : FiniteDimensional (K0Field L) (CurveK4 C hC) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RatZ) (M := CurveK4 C hC)
  refine Module.Finite.of_fg_top ⟨s, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span RatZ (s : Set (CurveK4 C hC)) := by rw [hs]; trivial
  refine Submodule.span_induction
    (p := fun y _ => y ∈ Submodule.span (K0Field L) (s : Set (CurveK4 C hC)))
    (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
    (fun r y _ hy => ?_) hx
  have hsmul : r • y = (ratZEquivK0Field r) • y := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change algebraMap RatZ (CurveK4 C hC) r * y =
      algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r)) * y
    rw [AlgEquiv.symm_apply_apply]
  rw [hsmul]
  exact Submodule.smul_mem _ _ hy
lemma finrank_K0_eq:
  Module.finrank (K0Field L) (CurveK4 C hC)=Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z):=by
 let b:=Module.finBasis RatZ (CurveK4 C hC)
 let e:CurveK4 C hC ≃ₗ[K0Field L] (Fin (Module.finrank RatZ (CurveK4 C hC))→K0Field L):=
  { toFun:=fun x i=>ratZEquivK0Field (b.repr x i)
    invFun:=fun v=> ∑i,(ratZEquivK0Field.symm (v i))•b i
    map_add':=fun x y=>funext fun i=>by simp[map_add]
    map_smul':=fun r x=>funext fun i=>by
     have hsmul:r•x=(ratZEquivK0Field.symm r)•x:=by
      rw[Algebra.smul_def,Algebra.smul_def];rfl
     rw[hsmul,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,
      AlgEquiv.apply_symm_apply];rfl
    left_inv:=fun x=>by
     dsimp only
     conv_rhs=>rw[←b.sum_repr x]
     refine Finset.sum_congr rfl fun i _=>by rw[AlgEquiv.symm_apply_apply]
    right_inv:=fun v=>funext fun i=>by
     dsimp only
     rw[map_sum]
     change ratZEquivK0Field ((Finsupp.applyAddHom i)
      (∑x,b.repr (ratZEquivK0Field.symm (v x)•b x)))=v i
     rw[map_sum,Finset.sum_eq_single i]
     · simp[AlgEquiv.apply_symm_apply]
     · intro j _ hji;simp[hji.symm]
     · intro hnot;exact absurd (Finset.mem_univ i) hnot }
 rw[e.finrank_eq,Module.finrank_fin_fun,(toQuotEquiv C hC).finrank_eq]
instance instIsSeparableK0:Algebra.IsSeparable (K0Field L) (CurveK4 C hC):=by
 have:CharP RatZ p7000:=charP_ratZ
 have:CharP (K0Field L) p7000:=
  charP_of_injective_ringHom ratZEquivK0Field.toRingHom.injective p7000
 have hlt:Module.finrank (K0Field L) (CurveK4 C hC)<p7000:=by
  rw[finrank_K0_eq C hC];exact hC.deg_lt_p
 exact Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char nbb0 hlt
lemma tame_K0:
  ringChar L=0∨Module.finrank (K0Field L) (CurveK4 C hC)<ringChar L:=by
 right
 rw[ringChar_L,finrank_K0_eq C hC]
 exact hC.deg_lt_p
end CurveK4
end CurveK4Setup
section BezoutianBridge
theorem support4Cap3_spans_curveK{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  Submodule.span (RatFunc (RatFunc L))
   ((fun m=>TameJung7000.toFX L (CurveK4 C hC)
    (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
     nag8 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2)= ⊤ := by
 have:(C.map toPoly3Z).IsMaximal:=isMaximal_map_toPoly3Z hC
 let:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 have:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 have:CharP RatZ p7000:=charP_ratZ
 have:Algebra.IsSeparable RatZ (Poly3Z ⧸ C.map toPoly3Z):=
  Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char nbb0 hC.deg_lt_p
 obtain⟨s,P,_,hs1,hs2,hs3,hs4,hP,hmin⟩:=hC.isolated
 have hspan_ratZ:=
  BezoutianSpan4Cap7014.neq3 (C.map toPoly3Z) L0 s P
   hs1 hs2 hs3 hs4 hP hmin
 rw[eq_top_iff]
 intro x _
 let xQ:Poly3Z ⧸ C.map toPoly3Z:=
  CurveK4.toQuotEquiv C hC ((TameJung7000.toFX L (CurveK4 C hC)).symm x)
 have hx_mem:xQ∈Submodule.span RatZ
   ((fun α=>Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))) ''
    Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2):=by
  rw[hspan_ratZ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun y _=>
   TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y) ∈
    Submodule.span (RatFunc (RatFunc L))
     ((fun m=>TameJung7000.toFX L (CurveK4 C hC)
      (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
       nag8 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2))
  (by
   rintro _ ⟨α,hα,rfl⟩
   refine Submodule.subset_span ⟨α,hα, ?_⟩
   change TameJung7000.toFX L (CurveK4 C hC)
     (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 α) 1)) =
    TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm
     (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))))
   congr 1
   rw[CurveK4.fromPoly4_eq_mk_toPoly3Z,na1K];rfl)
  (by rw[map_zero,map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add,map_add];exact Submodule.add_mem _ ha hb)
  (fun r y _ hy=>by
   have hsmul:TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm (r•y)) =
     (ratZEquivRatFunc r) •
      TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y):=by
    rw[map_smul]
    change TameJung7000.toFX L (CurveK4 C hC)
      (algebraMap RatZ (CurveK4 C hC) r*(CurveK4.toQuotEquiv C hC).symm y) =
     algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (ratZEquivRatFunc r) *
      TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y)
    rw[map_mul]
    congr 1
    change algebraMap RatZ (CurveK4 C hC) r =
     algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r))
    rw[AlgEquiv.symm_apply_apply]
   rw[hsmul]
   exact Submodule.smul_mem _ _ hy) hx_mem
 simpa[xQ] using hmem
end BezoutianBridge
section Deg4CapBridge
private lemma place_ord_zero{F K:Type*} [Field F][Field K]
  [Algebra F K][Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
  [Algebra F[X] K][IsScalarTower F F[X] K][IsScalarTower F[X] (RatFunc F) K]
  [Algebra (InftyRing F) K][IsScalarTower F (InftyRing F) K]
  [IsScalarTower (InftyRing F) (RatFunc F) K]
  [FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
  (v:Place F K):
  Place.ord F K v 0=0:=by
 simp[Place.ord]
section ForFixedCurve
variable{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}(hC:IsolatedCurve22J_7014 T k L0 C)
def evalFX:Poly4 →+* FiberX L (CurveK4 C hC):=
 (TameJung7000.toFX L (CurveK4 C hC)).toRingHom.comp (CurveK4.fromPoly4 C hC)
lemma evalFX_C(r:BaseField):
  evalFX hC (MvPolynomial.C r) =
   algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc r):=by
 change TameJung7000.toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC (MvPolynomial.C r))=_
 rw[CurveK4.fromPoly4_C_baseField]
 rfl
lemma evalFX_X3:
  evalFX hC (MvPolynomial.X (3:Fin 4)) =
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
    (RatFunc.X:RatFunc (RatFunc L)):=by
 change TameJung7000.toFX L (CurveK4 C hC)
  (CurveK4.fromPoly4 C hC (MvPolynomial.X (3:Fin 4)))=_
 rw[CurveK4.fromPoly4_X3, ←FiberX.algebraMap_curve_X L (CurveK4 C hC)]
 rfl
lemma ker_evalFX:RingHom.ker (evalFX hC)=C:=by
 ext p
 rw[RingHom.mem_ker]
 change TameJung7000.toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC p)=0↔p∈C
 rw[map_eq_zero_iff _ (TameJung7000.toFX L (CurveK4 C hC)).injective, ←RingHom.mem_ker,
  CurveK4.ker_fromPoly4 C hC]
private def poleSupportSet(S:Set (Fin 4 →₀ ℕ))[Finite S]:
  Finset (Place (RatFunc L) (FiberX L (CurveK4 C hC))):=
 S.toFinite.toFinset.biUnion fun m=>
  (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC))
   (evalFX hC (MvPolynomial.monomial m 1))).support
def poleDivOfSet(S:Set (Fin 4 →₀ ℕ))[Finite S]:
  Divisor (RatFunc L) (FiberX L (CurveK4 C hC)):=
 Finsupp.onFinset (poleSupportSet hC S)
  (fun v=>(((S.toFinite.toFinset.sup fun m=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m 1)))).toNat):ℕ):ℤ))
  (fun v hv=>by
   have hpos:0<S.toFinite.toFinset.sup fun m=>
     (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1)))).toNat:=by
    have hne:(((S.toFinite.toFinset.sup fun m=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m 1)))).toNat):ℕ):ℤ)≠0:=hv
    omega
   obtain⟨m,hm,hm_pos⟩:∃m∈S.toFinite.toFinset,
     0<(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1)))).toNat:=by
    by_contra hall;push Not at hall
    have h0:(S.toFinite.toFinset.sup fun m=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m 1)))).toNat)≤0:=
     Finset.sup_le fun m hm=>Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hall m hm))
    omega
   refine Finset.mem_biUnion.mpr ⟨m,hm, ?_⟩
   have hm_ne:evalFX hC (MvPolynomial.monomial m 1)≠0:=fun h0=>by
    rw[h0,place_ord_zero] at hm_pos;simp at hm_pos
   rw[Finsupp.mem_support_iff,poleDivElem_apply hm_ne v]
   omega)
lemma poleDivOfSet_apply(S:Set (Fin 4 →₀ ℕ))[Finite S]
  (v:Place (RatFunc L) (FiberX L (CurveK4 C hC))):
  poleDivOfSet hC S v=(((S.toFinite.toFinset.sup fun m=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m 1)))).toNat):ℕ):ℤ):=rfl
lemma poleDivOfSet_nonneg(S:Set (Fin 4 →₀ ℕ))[Finite S]:
  0≤poleDivOfSet hC S:=fun v=>by
 rw[Finsupp.zero_apply,poleDivOfSet_apply]
 exact Nat.cast_nonneg _
lemma poleDivOfSet_congr{S₁ S₂:Set (Fin 4 →₀ ℕ)} [Finite S₁][Finite S₂](hEq:S₁=S₂):
  poleDivOfSet hC S₁=poleDivOfSet hC S₂:=by
 ext v
 rw[poleDivOfSet_apply,poleDivOfSet_apply]
 congr 1
 have hfin:S₁.toFinite.toFinset=S₂.toFinite.toFinset:=by
  ext m;simp[Set.Finite.mem_toFinset,hEq]
 rw[hfin]
lemma monomial_mem_rrSpace_poleDivOfSet{S:Set (Fin 4 →₀ ℕ)} [Finite S]
  {m:Fin 4 →₀ ℕ}(hm:m∈S):
  evalFX hC (MvPolynomial.monomial m 1) ∈
   rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet hC S):=by
 intro v
 by_cases hx0:evalFX hC (MvPolynomial.monomial m 1)=0
 · rw[hx0,map_zero];exact zero_le
 · rw[Place.val_le_exp_iff _ _ v hx0,poleDivOfSet_apply]
   have hm_fin:m∈S.toFinite.toFinset:=S.toFinite.mem_toFinset.mpr hm
   have hsup:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat ≤
     S.toFinite.toFinset.sup (fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=
    Finset.le_sup (f:=fun m'=>
     (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin
   omega
lemma poleDivOfSet_add{S₁ S₂:Set (Fin 4 →₀ ℕ)} [Finite S₁][Finite S₂]
  (h0₁:(0:Fin 4 →₀ ℕ)∈S₁)(h0₂:(0:Fin 4 →₀ ℕ)∈S₂):
  letI:Finite (S₁+S₂):=(S₁.toFinite.add S₂.toFinite).to_subtype
  poleDivOfSet hC (S₁+S₂)=poleDivOfSet hC S₁+poleDivOfSet hC S₂:=by
 let:Finite (S₁+S₂):=(S₁.toFinite.add S₂.toFinite).to_subtype
 have hwitness:∀(S:Set (Fin 4 →₀ ℕ)) [Finite S],(0:Fin 4 →₀ ℕ)∈S →
   ∀v:Place (RatFunc L) (FiberX L (CurveK4 C hC)),
    ∃m∈S,evalFX hC (MvPolynomial.monomial m 1)≠0 ∧
     -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1))=poleDivOfSet hC S v:=by
  intro S _ h0S v
  by_cases hzero:poleDivOfSet hC S v=0
  · refine⟨0,h0S, ?_, ?_⟩
    · have h1:evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) 1)=1:=by simp
      rw[h1];exact one_ne_zero
    · have h1:evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) 1)=1:=by simp
      rw[h1,Place.ord_one,neg_zero,hzero]
  · have hnn:=poleDivOfSet_nonneg hC S v
    rw[Finsupp.zero_apply] at hnn
    have hpos:0<S.toFinite.toFinset.sup (fun m=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m 1)))).toNat):=by
     rw[poleDivOfSet_apply] at hzero hnn;omega
    have hne:S.toFinite.toFinset.Nonempty:=⟨0,S.toFinite.mem_toFinset.mpr h0S⟩
    obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image S.toFinite.toFinset
     (fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hne
    have hm_eq:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
      S.toFinite.toFinset.sup (fun m'=>
       (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=
     le_antisymm
      (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
      (Finset.sup_le hmax)
    have hm_ne:evalFX hC (MvPolynomial.monomial m 1)≠0:=fun h0=>by
     rw[h0,place_ord_zero] at hm_eq;simp at hm_eq;omega
    refine⟨m,S.toFinite.mem_toFinset.mp hm_fin,hm_ne, ?_⟩
    rw[poleDivOfSet_apply, ←hm_eq];omega
 ext v
 rw[Finsupp.add_apply,poleDivOfSet_apply,poleDivOfSet_apply,poleDivOfSet_apply,
  ←Nat.cast_add]
 congr 1
 apply le_antisymm
 · refine Finset.sup_le fun m hm=> ?_
   have hm_add:m∈S₁+S₂:=(S₁+S₂).toFinite.mem_toFinset.mp hm
   obtain⟨m₁,hm₁,m₂,hm₂,rfl⟩:=Set.mem_add.mp hm_add
   have hmul:evalFX hC (MvPolynomial.monomial (m₁+m₂) 1) =
     evalFX hC (MvPolynomial.monomial m₁ 1)*evalFX hC (MvPolynomial.monomial m₂ 1):=by
    rw[←map_mul,MvPolynomial.monomial_mul_monomial,mul_one]
   rw[hmul]
   by_cases hprod0:evalFX hC (MvPolynomial.monomial m₁ 1) *
     evalFX hC (MvPolynomial.monomial m₂ 1)=0
   · rw[hprod0,place_ord_zero];simp
   · have hne₁:evalFX hC (MvPolynomial.monomial m₁ 1)≠0:=fun h=>hprod0 (by simp[h])
     have hne₂:evalFX hC (MvPolynomial.monomial m₂ 1)≠0:=fun h=>hprod0 (by simp[h])
     rw[Place.ord_mul (RatFunc L) (FiberX L (CurveK4 C hC)) v hne₁ hne₂]
     have hle₁:=Finset.le_sup (f:=fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) (S₁.toFinite.mem_toFinset.mpr hm₁)
     have hle₂:=Finset.le_sup (f:=fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) (S₂.toFinite.mem_toFinset.mpr hm₂)
     omega
 · obtain⟨m₁,hm₁,hne₁,hord₁⟩:=hwitness S₁ h0₁ v
   obtain⟨m₂,hm₂,hne₂,hord₂⟩:=hwitness S₂ h0₂ v
   have hmem:m₁+m₂∈(S₁+S₂).toFinite.toFinset:=
    (S₁+S₂).toFinite.mem_toFinset.mpr (Set.add_mem_add hm₁ hm₂)
   have hmul:evalFX hC (MvPolynomial.monomial (m₁+m₂) 1) =
     evalFX hC (MvPolynomial.monomial m₁ 1)*evalFX hC (MvPolynomial.monomial m₂ 1):=by
    rw[←map_mul,MvPolynomial.monomial_mul_monomial,mul_one]
   have hord_sum: -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial (m₁+m₂) 1)) =
     poleDivOfSet hC S₁ v+poleDivOfSet hC S₂ v:=by
    rw[hmul,Place.ord_mul (RatFunc L) (FiberX L (CurveK4 C hC)) v hne₁ hne₂]
    omega
   have hle:=Finset.le_sup (f:=fun m'=>
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hmem
   rw[hord_sum,poleDivOfSet_apply,poleDivOfSet_apply] at hle
   omega
def poleDiv4Cap:Divisor (RatFunc L) (FiberX L (CurveK4 C hC)):=
 poleDivOfSet hC (Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0)
lemma poleDivOfSet_sub_eq_poleDiv4Cap:
  poleDivOfSet hC
   (Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) -
  poleDivOfSet hC
   (Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   poleDiv4Cap hC:=by
 let S₀:=Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 let S₁:=Support4Cap 1 1 1 2 1
 have h0₀:(0:Fin 4 →₀ ℕ)∈S₀:=zero_mem_Support4Cap _ _ _ _ _
 have h0₁:(0:Fin 4 →₀ ℕ)∈S₁:=zero_mem_Support4Cap _ _ _ _ _
 obtain⟨hset2,hset1⟩:=na6u hC.chamber
 have h2S₀:(2:ℕ)•S₀=S₀+S₀:=by
  rw[succ_nsmul,one_nsmul]
 have h0_add:(0:Fin 4 →₀ ℕ)∈S₀+S₀:=by
  simpa using Set.add_mem_add h0₀ h0₀
 let:Finite (S₀+S₀):=(S₀.toFinite.add S₀.toFinite).to_subtype
 let:Finite (S₀+S₀+S₁):=((S₀+S₀).toFinite.add S₁.toFinite).to_subtype
 let:Finite (S₀+S₁):=(S₀.toFinite.add S₁.toFinite).to_subtype
 have hdiv2:poleDivOfSet hC
   (Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) =
   poleDivOfSet hC S₀+poleDivOfSet hC S₀+poleDivOfSet hC S₁:=by
  rw[poleDivOfSet_congr hC (h2S₀ ▸ hset2).symm,
   poleDivOfSet_add hC h0_add h0₁,poleDivOfSet_add hC h0₀ h0₀]
 have hdiv1:poleDivOfSet hC
   (Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   poleDivOfSet hC S₀+poleDivOfSet hC S₁:=by
  rw[poleDivOfSet_congr hC hset1.symm,poleDivOfSet_add hC h0₀ h0₁]
 rw[hdiv2,hdiv1]
 unfold poleDiv4Cap
 abel
private lemma bivar_transpose_eval_and_deriv
  (u:FiberX L (CurveK4 C hC))
  (hu_trans:∀f:Polynomial (RatFunc L),f≠0 →
   Polynomial.aeval (R:=RatFunc L) u f≠0)
  (Q:Polynomial (Polynomial (RatFunc L))):
  let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   (Polynomial.aeval (R:=RatFunc L) u).toRingHom
  have hφu_inj:Function.Injective φu:=by
   rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
  let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=IsFractionRing.lift hφu_inj
  let zK:FiberX L (CurveK4 C hC):=
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L))
  let mDeg:ℕ:=Q.support.sup fun i=>(Q.coeff i).natDegree
  let Hpoly:Polynomial (Polynomial (RatFunc L)):=
   ∑k∈Finset.range (mDeg+1),
    Polynomial.monomial k (∑i∈Q.support,Polynomial.monomial i ((Q.coeff i).coeff k))
  let H:Polynomial (RatFunc (RatFunc L)):=
   Hpoly.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
  Polynomial.eval₂ ιu zK H =
   Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q ∧
  Polynomial.aeval u (polyCoeffDer (polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Q) =
   Polynomial.eval₂ ιu zK H.derivative:=by
 intro φu hφu_inj ιu zK mDeg Hpoly H
 have hιu_poly:∀g:Polynomial (RatFunc L),
   ιu (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) g) =
    Polynomial.aeval (R:=RatFunc L) u g:=fun g=>
  IsFractionRing.lift_algebraMap hφu_inj g
 have hC_eq:∀c:RatFunc L,
   algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) (Polynomial.C c) =
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c:=fun c=>by
  change algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))
   (algebraMap (RatFunc L) (Polynomial (RatFunc L)) c)=_
  rw[←IsScalarTower.algebraMap_apply (RatFunc L) (Polynomial (RatFunc L))
   (FiberX L (CurveK4 C hC))]
 have hX_eq:algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) Polynomial.X=zK:=by
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
   (FiberX L (CurveK4 C hC))];rfl
 have hH_eval_eq:∀(r:Polynomial (Polynomial (RatFunc L))),
   Polynomial.eval₂ ιu zK (r.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) =
   ∑k∈r.support,Polynomial.aeval (R:=RatFunc L) u (r.coeff k)*zK^k:=fun r=>by
  rw[Polynomial.eval₂_map]
  conv_lhs=>rw[r.as_sum_support_C_mul_X_pow]
  change Polynomial.eval₂RingHom
   (ιu.comp (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) zK
   (∑x∈r.support,Polynomial.C (r.coeff x)*Polynomial.X^x)=_
  rw[map_sum]
  refine Finset.sum_congr rfl fun k _=> ?_
  change Polynomial.eval₂ _ zK (Polynomial.C (r.coeff k)*Polynomial.X^k)=_
  rw[Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow,RingHom.comp_apply,
   hιu_poly]
 have hH_supp:∀k∈Finset.range (mDeg+1),
   Hpoly.coeff k= ∑i∈Q.support,Polynomial.monomial i ((Q.coeff i).coeff k):=fun k hk=>by
  dsimp only[Hpoly]
  rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single k]
  · simp[Polynomial.lcoeff_apply]
  · intro j _ hjk;simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hjk]
  · intro hnot;exact absurd hk hnot
 constructor
 · rw[hH_eval_eq Hpoly]
   have hQ_sum:Polynomial.eval₂
      (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q =
     ∑i∈Q.support,Polynomial.eval₂
      (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u
      (Polynomial.C (Q.coeff i)*Polynomial.X^i):=by
    conv_lhs=>rw[Q.as_sum_support_C_mul_X_pow]
    exact map_sum
     (Polynomial.eval₂RingHom (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u)
     _ _
   rw[hQ_sum]
   have hQ_exp: ∑i∈Q.support,Polynomial.eval₂
      (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u
      (Polynomial.C (Q.coeff i)*Polynomial.X^i) =
     ∑i∈Q.support, ∑k∈Finset.range (mDeg+1),
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) ((Q.coeff i).coeff k) *
       u^i*zK^k:=by
    refine Finset.sum_congr rfl fun i hi=> ?_
    rw[Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow]
    have hdeg_le:(Q.coeff i).natDegree≤ mDeg:=
     Finset.le_sup (f:=fun i=>(Q.coeff i).natDegree) hi
    conv_lhs=>rw[Polynomial.as_sum_range' (Q.coeff i) (mDeg+1) (Nat.lt_succ_of_le hdeg_le)]
    rw[map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _=> ?_
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hC_eq,hX_eq];ring
   rw[hQ_exp,Finset.sum_comm]
   have hH_sub:Hpoly.support⊆Finset.range (mDeg+1):=by
    intro k hk
    by_contra hnot
    have h0:Hpoly.coeff k=0:=by
     dsimp only[Hpoly]
     rw[←Polynomial.lcoeff_apply,map_sum]
     refine Finset.sum_eq_zero fun j hj=> ?_
     have hjk:j≠k:=fun h=>hnot (h ▸ hj)
     simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hjk]
    exact(Polynomial.mem_support_iff.mp hk) h0
   rw[Finset.sum_subset hH_sub (fun k _ hnot=>by
    rw[Polynomial.notMem_support_iff.mp hnot,map_zero,zero_mul])]
   refine Finset.sum_congr rfl fun k hk=> ?_
   rw[hH_supp k hk,map_sum,Finset.sum_mul]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[Polynomial.aeval_monomial]
 · have hH_der_eq:H.derivative =
     Hpoly.derivative.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))):=by
    dsimp only[H];rw[Polynomial.derivative_map]
   rw[hH_der_eq,hH_eval_eq Hpoly.derivative]
   have hLHS:Polynomial.aeval u
      (polyCoeffDer (polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Q) =
     ∑i∈Q.support, ∑k∈Finset.range (mDeg+1),
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) ((Q.coeff i).coeff k) *
       ((k:FiberX L (CurveK4 C hC))*zK^(k-1))*u^i:=by
    rw[Polynomial.aeval_def]
    have hsupp_sub:(polyCoeffDer (polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Q).support ⊆
      Q.support:=by
     intro i hi
     rw[Polynomial.mem_support_iff,coeff_polyCoeffDer] at hi
     rw[Polynomial.mem_support_iff]
     intro h0;exact hi (by rw[h0,map_zero])
    rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_subset hsupp_sub (fun i _ hnot=>by
     rw[Polynomial.notMem_support_iff.mp hnot,map_zero,zero_mul])]
    refine Finset.sum_congr rfl fun i hi=> ?_
    rw[coeff_polyCoeffDer]
    change algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))
     (Q.coeff i).derivative*u^i=_
    have hdeg_le:(Q.coeff i).natDegree≤ mDeg:=
     Finset.le_sup (f:=fun i=>(Q.coeff i).natDegree) hi
    conv_lhs=>rw[Polynomial.as_sum_range' (Q.coeff i) (mDeg+1) (Nat.lt_succ_of_le hdeg_le)]
    rw[map_sum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _=> ?_
    rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow]
    cases k with
    | zero=>simp
    | succ k'=>
     simp only[Nat.add_sub_cancel,map_mul,map_pow,map_natCast]
     rw[hC_eq,hX_eq];ring
   rw[hLHS,Finset.sum_comm]
   have hHder_sub:Hpoly.derivative.support⊆Finset.range mDeg:=by
    intro k hk
    have hlt:k<Hpoly.natDegree:=by
     have:=Polynomial.le_natDegree_of_mem_supp k hk
     have h2:=Polynomial.natDegree_derivative_lt (p:=Hpoly) (by
      intro h0
      rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C] at hk;simp at hk)
     omega
    have hH_le:Hpoly.natDegree≤ mDeg:=by
     refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj=> ?_
     dsimp only[Hpoly]
     rw[←Polynomial.lcoeff_apply,map_sum]
     refine Finset.sum_eq_zero fun r hr=> ?_
     have hrj:r≠j:=by have:=Finset.mem_range.mp hr;omega
     simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hrj]
    exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hH_le)
   rw[Finset.sum_subset hHder_sub (fun k _ hnot=>by
    rw[Polynomial.notMem_support_iff.mp hnot,map_zero,zero_mul])]
   rw[Finset.sum_range_succ']
   simp only[Nat.cast_zero,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
   refine Finset.sum_congr rfl fun k hk=> ?_
   rw[Polynomial.coeff_derivative]
   have hk1:k+1∈Finset.range (mDeg+1):=
    Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hk) 1)
   rw[hH_supp (k+1) hk1,map_mul,map_add,map_natCast,map_one,map_sum,Finset.sum_mul,
    Finset.sum_mul]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[Polynomial.aeval_monomial,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one];ring
private lemma exists_separable_poly_for_z_over_u
  (u:FiberX L (CurveK4 C hC))
  (hu_trans:∀f:Polynomial (RatFunc L),f≠0 →
   Polynomial.aeval (R:=RatFunc L) u f≠0)
  (hDz_ne:(SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
    (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1 u≠0):
  let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   (Polynomial.aeval (R:=RatFunc L) u).toRingHom
  have hφu_inj:Function.Injective φu:=by
   rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
  let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=IsFractionRing.lift hφu_inj
  let zK:FiberX L (CurveK4 C hC):=
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L))
  ∃H:Polynomial (RatFunc (RatFunc L)),
   Polynomial.eval₂ ιu zK H=0∧Polynomial.eval₂ ιu zK H.derivative≠0:=by
 intro φu hφu_inj ιu zK
 let Dz:Derivation (RatFunc L) (FiberX L (CurveK4 C hC)) (FiberX L (CurveK4 C hC)):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1
 have hDz_base:∀e:RatFunc (RatFunc L),
   Dz (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) e) =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (derRatFuncX (RatFunc L) e):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).2
 let p:Polynomial (RatFunc (RatFunc L)):=minpoly (RatFunc (RatFunc L)) u
 have hp_sep:p.Separable:=Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) u
 have hp_deriv_ne:Polynomial.aeval u p.derivative≠0:=
  hp_sep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc (RatFunc L)) u)
 have hclr:∀i:ℕ, ∃(num den:Polynomial (RatFunc L)),den≠0 ∧
   p.coeff i*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) den =
    algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) num:=fun i=>by
  obtain⟨⟨num,⟨den,hden⟩⟩,hEq⟩:=
   IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) (p.coeff i)
  exact⟨num,den,nonZeroDivisors.ne_zero hden,hEq⟩
 choose num den hden_ne hden_eq using hclr
 let D₀:Polynomial (RatFunc L):= ∏i∈p.support,den i
 have hD₀_ne:D₀≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hden_ne i
 let Q:Polynomial (Polynomial (RatFunc L)):=
  ∑i∈p.support,Polynomial.monomial i (num i * ∏j∈p.support.erase i,den j)
 have hQ_map:Q.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))) =
   Polynomial.C (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) D₀)*p:=by
  ext i
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases hi:i∈p.support
  · dsimp only[Q]
    rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single i]
    · simp only[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,Finsupp.single_eq_same]
      have hD_sp:D₀=den i * ∏j∈p.support.erase i,den j:=
       (Finset.mul_prod_erase p.support den hi).symm
      have hmul1:algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) D₀*p.coeff i =
        (p.coeff i*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (den i)) *
         algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
          (∏j∈p.support.erase i,den j):=by
       rw[hD_sp,map_mul];ring
      rw[hmul1,hden_eq i, ←map_mul]
    · intro j _ hji;simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hji]
    · intro hnot;exact absurd hi hnot
  · have hp0:p.coeff i=0:=Polynomial.notMem_support_iff.mp hi
    rw[hp0,mul_zero]
    dsimp only[Q]
    rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_zero]
    · exact map_zero _
    · intro j hj
      have hji:j≠i:=fun h=>hi (h ▸ hj)
      simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hji]
 have hD₀_K_ne:algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) D₀≠0:=by
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
   (FiberX L (CurveK4 C hC))]
  have hinj:Function.Injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))):=
   (injective_iff_map_eq_zero _).mpr fun r hr=>by
    by_contra hr0
    have h1:algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (r*r⁻¹)=0:=by
     rw[map_mul,hr,zero_mul]
    rw[@mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hr0,map_one] at h1
    exact one_ne_zero h1
  exact(map_ne_zero_iff _ hinj).mpr
   ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc L))
    (RatFunc (RatFunc L)))).mpr hD₀_ne)
 have hQ_eval0:Polynomial.eval₂
   (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q=0:=by
  have h1:Polynomial.eval₂
     (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q =
    Polynomial.aeval u (Q.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))):=by
   rw[Polynomial.aeval_map_algebraMap];rfl
  rw[h1,hQ_map,map_mul,minpoly.aeval,mul_zero]
 obtain⟨hHz_eq_Q,hHder_eq⟩:=bivar_transpose_eval_and_deriv hC u hu_trans Q
 let mDeg:ℕ:=Q.support.sup fun i=>(Q.coeff i).natDegree
 let Hpoly:Polynomial (Polynomial (RatFunc L)):=
  ∑k∈Finset.range (mDeg+1),
   Polynomial.monomial k (∑i∈Q.support,Polynomial.monomial i ((Q.coeff i).coeff k))
 let H:Polynomial (RatFunc (RatFunc L)):=
  Hpoly.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
 have hHz_zero:Polynomial.eval₂ ιu zK H=0:=hHz_eq_Q.trans hQ_eval0
 have hcomp_der:∀g:Polynomial (RatFunc L),
   Dz (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) g) =
    algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) g.derivative:=fun g=>by
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
   (FiberX L (CurveK4 C hC)),hDz_base,
   CurveFiberDeg7000.derRatFuncX_algebraMap_poly (RatFunc L) g,
   ←IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
    (FiberX L (CurveK4 C hC))]
 have hDzQ:Dz (Polynomial.eval₂
    (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q) =
   Polynomial.eval₂ ιu zK H.derivative +
   Polynomial.eval₂
    (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q.derivative*Dz u:=by
  have hchain:=SurfaceCanonical7000.derivation_aeval_eq
   (SurfaceCanonical7000.polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Dz hcomp_der Q u
  change Dz (Polynomial.aeval u Q)=_
  rw[hchain,hHder_eq];rfl
 have hQT_ne:Polynomial.eval₂
   (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q.derivative≠0:=by
  have h1:Polynomial.eval₂
     (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q.derivative =
    Polynomial.aeval u
     (Q.derivative.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))):=by
   rw[Polynomial.aeval_map_algebraMap];rfl
  rw[h1, ←Polynomial.derivative_map,hQ_map,Polynomial.derivative_C_mul,map_mul,
   Polynomial.aeval_C,
   ←IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
    (FiberX L (CurveK4 C hC))]
  exact mul_ne_zero hD₀_K_ne hp_deriv_ne
 refine⟨H,hHz_zero,fun h0=> ?_⟩
 rw[hQ_eval0,map_zero,h0,zero_add] at hDzQ
 exact mul_ne_zero hQT_ne hDz_ne hDzQ.symm
lemma isSeparable_over_element_of_derZ_ne_zero
  (u:FiberX L (CurveK4 C hC))
  (hu_trans:∀f:Polynomial (RatFunc L),f≠0 →
   Polynomial.aeval (R:=RatFunc L) u f≠0)
  (hDz_ne:(SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
    (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1 u≠0):
  let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   (Polynomial.aeval (R:=RatFunc L) u).toRingHom
  have hφu_inj:Function.Injective φu:=by
   rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
  let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   IsFractionRing.lift hφu_inj
  letI:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=ιu.toAlgebra
  FiniteDimensional (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) ∧
   Algebra.IsSeparable (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=by
 intro φu hφu_inj ιu
 let zK:FiberX L (CurveK4 C hC):=
  algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L))
 obtain⟨H,hHz_zero,hH_deriv_ne⟩:=exists_separable_poly_for_z_over_u hC u hu_trans hDz_ne
 let algU:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=ιu.toAlgebra
 have hH_ne0:H≠0:=fun h0=>by
  rw[h0,Polynomial.derivative_zero,Polynomial.eval₂_zero] at hH_deriv_ne;exact hH_deriv_ne rfl
 let:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=algU
 have hz_int:IsIntegral (RatFunc (RatFunc L)) zK:=
  isAlgebraic_iff_isIntegral.mp ⟨H,hH_ne0,hHz_zero⟩
 have hz_sep:(minpoly (RatFunc (RatFunc L)) zK).Separable:=by
  let mp:=minpoly (RatFunc (RatFunc L)) zK
  obtain⟨g,hg⟩:=minpoly.dvd (RatFunc (RatFunc L)) zK hHz_zero
  have hmp_deriv_ne:mp.derivative≠0:=by
   intro h0
   have h1:=congr_arg Polynomial.derivative hg
   rw[Polynomial.derivative_mul,h0,zero_mul,zero_add] at h1
   have h2:Polynomial.eval₂
      (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK H.derivative =
     Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK mp *
      Polynomial.eval₂
       (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK g.derivative:=by
    rw[h1,Polynomial.eval₂_mul]
   have hmp0:Polynomial.eval₂
     (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK mp=0:=
    minpoly.aeval (RatFunc (RatFunc L)) zK
   rw[hmp0,zero_mul] at h2
   exact hH_deriv_ne h2
  exact Bezoutian3Cap7000.CurveK.separable_of_irreducible_deriv_ne_zero
   (minpoly.irreducible hz_int) hmp_deriv_ne
 let E_zu:IntermediateField (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  IntermediateField.adjoin (RatFunc (RatFunc L)) ({zK}:Set (FiberX L (CurveK4 C hC)))
 have hF_in_Ezu:∀c:RatFunc L,
   (FiberX.instAlgebraBase (C:=L) (K:=CurveK4 C hC)).algebraMap c∈E_zu:=fun c=>by
  have heq:(FiberX.instAlgebraBase (C:=L) (K:=CurveK4 C hC)).algebraMap c =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c)):=by
   change _=ιu (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c))
   rw[IsFractionRing.lift_algebraMap hφu_inj]
   change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c =
    Polynomial.aeval (R:=RatFunc L) u (Polynomial.C c)
   rw[Polynomial.aeval_C]
  rw[heq];exact E_zu.algebraMap_mem _
 have hFz_in_Ezu:∀r:RatFunc (RatFunc L),
   (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap r∈E_zu:=by
  intro r
  obtain⟨⟨a,s⟩,hrs⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) r
  have hs0:algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1≠0:=
   fun h0=>nonZeroDivisors.ne_zero s.2 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
  have hpoly_in:∀q:Polynomial (RatFunc L),
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q)∈E_zu:=fun q=>by
   induction q using Polynomial.induction_on' with
   | add q₁ q₂ h₁ h₂=>rw[map_add,map_add];exact E_zu.add_mem h₁ h₂
   | monomial n c=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
    have hX_zK:(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) Polynomial.X)=zK:=rfl
    rw[hX_zK]
    exact E_zu.mul_mem (hF_in_Ezu c)
     (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton zK)) n)
  have hmul_E:=congr_arg (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap hrs
  rw[map_mul] at hmul_E
  have hs_K_ne:(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)≠0:=by
   intro h0
   have h1:=congr_arg (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
    (@mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hs0)
   rw[map_mul,h0,zero_mul,map_one] at h1
   exact zero_ne_one h1
  have hr_div:(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap r =
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) a) /
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1):=
   eq_div_of_mul_eq hs_K_ne hmul_E
  rw[hr_div]
  exact E_zu.div_mem (hpoly_in a) (hpoly_in s.1)
 have:FiniteDimensional (RatFunc (RatFunc L)) E_zu:=
  IntermediateField.adjoin.finiteDimensional hz_int
 have:Algebra.IsSeparable (RatFunc (RatFunc L)) E_zu:=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
   (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))).mpr hz_sep
 have:FiniteDimensional E_zu (FiberX L (CurveK4 C hC)):=by
  obtain⟨s,hs⟩:=
   @Module.Finite.fg_top (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).toModule
    (FiberX.instFiniteDimensional (C:=L) (K:=CurveK4 C hC))
  refine Module.Finite.of_fg_top ⟨s,eq_top_iff.mpr fun x _=> ?_⟩
  let:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
   FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)
  have hx:x∈Submodule.span (RatFunc (RatFunc L)) (s:Set (FiberX L (CurveK4 C hC))):=by
   rw[hs];trivial
  refine Submodule.span_induction
   (p:=fun y _=>y∈Submodule.span E_zu (s:Set (FiberX L (CurveK4 C hC))))
   (fun y hy=>Submodule.subset_span hy) (Submodule.zero_mem _)
   (fun _ _ _ _ ha hb=>Submodule.add_mem _ ha hb)
   (fun r y _ hy=> ?_) hx
  let rE:E_zu:=
   ⟨(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap r,hFz_in_Ezu r⟩
  change rE•y∈Submodule.span E_zu (s:Set (FiberX L (CurveK4 C hC)))
  exact Submodule.smul_mem _ rE hy
 have:Algebra.IsSeparable E_zu (FiberX L (CurveK4 C hC)):=by
  refine⟨fun x=> ?_⟩
  have hx_sep_z:(@minpoly (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)) x).Separable:=
   @Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC))
    (FiberX.instIsSeparable (C:=L) (K:=CurveK4 C hC)) x
  let ιFz:RatFunc (RatFunc L) →+* E_zu:=
   (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap.codRestrict
    E_zu.toSubring hFz_in_Ezu
  let qE:Polynomial E_zu:=
   (@minpoly (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)) x).map ιFz
  have hqE_sep:qE.Separable:=hx_sep_z.map
  have hqE_root:Polynomial.aeval x qE=0:=by
   dsimp only[qE]
   rw[Polynomial.aeval_def,Polynomial.eval₂_map]
   exact @minpoly.aeval (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)) x
  exact Polynomial.Separable.of_dvd hqE_sep (minpoly.dvd E_zu x hqE_root)
 exact⟨Module.Finite.trans E_zu (FiberX L (CurveK4 C hC)),
  Algebra.IsSeparable.trans (RatFunc (RatFunc L)) E_zu (FiberX L (CurveK4 C hC))⟩
private structure FiberOverElem(u:FiberX L (CurveK4 C hC))
  (_hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0) where
 val:FiberX L (CurveK4 C hC)
namespace FiberOverElem
private def equivFX{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  FiberOverElem hC u hu ≃ FiberX L (CurveK4 C hC) where
 toFun:=FiberOverElem.val
 invFun:=FiberOverElem.mk
 left_inv _:=rfl
 right_inv _:=rfl
private instance instField {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Field (FiberOverElem hC u hu):=
 (equivFX hC u hu).field
private def ringEquivFX{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  FiberOverElem hC u hu ≃+* FiberX L (CurveK4 C hC) where
 toFun:=FiberOverElem.val
 invFun:=FiberOverElem.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
 map_add' _ _:=rfl
private def ιuHom{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  RatFunc (RatFunc L) →+* FiberOverElem hC u hu:=
 let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
  (Polynomial.aeval (R:=RatFunc L) u).toRingHom
 have hφu_inj:Function.Injective φu:=by
  rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu f hf0 hf
 (ringEquivFX hC u hu).symm.toRingHom.comp (IsFractionRing.lift hφu_inj)
private instance instAlgebraRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 (ιuHom hC u hu).toAlgebra
private instance instAlgebraBase {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (RatFunc L) (FiberOverElem hC u hu):=
 ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
  (algebraMap (RatFunc L) (RatFunc (RatFunc L)))).toAlgebra
private instance instIsScalarTowerBaseRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (RatFunc L) (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun r x y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def r x,map_mul,
   mul_assoc]
  rfl⟩
private instance instAlgebraPoly {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (Polynomial (RatFunc L)) (FiberOverElem hC u hu):=
 ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
  (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).toAlgebra
private instance instIsScalarTowerBasePoly {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (RatFunc L) (Polynomial (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun r p y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
  rfl⟩
private instance instIsScalarTowerPolyRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun p x y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def p x,map_mul,
   mul_assoc]
  rfl⟩
private instance instAlgebraInfty {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (InftyRing (RatFunc L)) (FiberOverElem hC u hu):=
 ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
  (algebraMap (InftyRing (RatFunc L)) (RatFunc (RatFunc L)))).toAlgebra
private instance instIsScalarTowerBaseInfty {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (RatFunc L) (InftyRing (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun r x y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
  congr 1⟩
private instance instIsScalarTowerInftyRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (InftyRing (RatFunc L)) (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun x r y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
  rfl⟩
end FiberOverElem
private lemma evalFX_C_mul(r:BaseField)(q:Poly4):
  evalFX hC (MvPolynomial.C r*q)=(baseFieldEquivRatFunc r)•evalFX hC q:=by
 rw[map_mul,evalFX_C]
 exact(Algebra.smul_def (baseFieldEquivRatFunc r) (evalFX hC q)).symm
private def ιQMap(S:Set (Fin 4 →₀ ℕ)):
  (MvPolynomial S BaseField ⧸ C.comap (MvPolynomial.monomialMap BaseField S)) →+*
   FiberX L (CurveK4 C hC):=
 Ideal.Quotient.lift (C.comap (MvPolynomial.monomialMap BaseField S))
  ((evalFX hC).comp (MvPolynomial.monomialMap BaseField S).toRingHom)
  fun p hp=>by
   change evalFX hC (MvPolynomial.monomialMap BaseField S p)=0
   rw[←RingHom.mem_ker,ker_evalFX hC];exact hp
private lemma ιQMap_mk(S:Set (Fin 4 →₀ ℕ))(p:MvPolynomial S BaseField):
  ιQMap hC S (Ideal.Quotient.mk _ p)=evalFX hC (MvPolynomial.monomialMap BaseField S p):=rfl
private lemma ιQMap_injective(S:Set (Fin 4 →₀ ℕ)):Function.Injective (ιQMap hC S):=by
 rw[injective_iff_map_eq_zero]
 intro x hx
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
 rw[ιQMap_mk] at hx
 rw[Ideal.Quotient.eq_zero_iff_mem]
 change MvPolynomial.monomialMap BaseField S p∈C
 rw[←ker_evalFX hC];exact hx
private lemma ιQMap_smul(S:Set (Fin 4 →₀ ℕ))(r:BaseField)
  (x:MvPolynomial S BaseField ⧸ C.comap (MvPolynomial.monomialMap BaseField S)):
  ιQMap hC S (r•x)=(baseFieldEquivRatFunc r)•ιQMap hC S x:=by
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
 have hsm:r•Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) p =
   Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) (MvPolynomial.C r*p):=by
  rw[←MvPolynomial.smul_eq_C_mul]
  exact(map_smul (Ideal.Quotient.mkₐ BaseField
   (C.comap (MvPolynomial.monomialMap BaseField S))) r p).symm
 rw[hsm,ιQMap_mk,ιQMap_mk,
  map_mul,MvPolynomial.monomialMap,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,
  evalFX_C_mul]
private def imgSubmod(S:Set (Fin 4 →₀ ℕ))(N:ℕ):
  Submodule (RatFunc L) (FiberX L (CurveK4 C hC)) where
 carrier:=ιQMap hC S ''
  (MvPolynomial.quotientDegreeLE (C.comap (MvPolynomial.monomialMap BaseField S)) N:Set _)
 add_mem':=by
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  exact⟨a+b,Submodule.add_mem _ ha hb,map_add (ιQMap hC S) a b⟩
 zero_mem':=⟨0,Submodule.zero_mem _,map_zero (ιQMap hC S)⟩
 smul_mem':=by
  rintro c _ ⟨a,ha,rfl⟩
  refine⟨(baseFieldEquivRatFunc.symm c)•a,Submodule.smul_mem _ _ ha, ?_⟩
  rw[ιQMap_smul,AlgEquiv.apply_symm_apply]
private lemma finrank_imgSubmod_eq_affineHilbertFunction(S:Set (Fin 4 →₀ ℕ))[Finite S](N:ℕ):
  MvPolynomial.affineHilbertFunction (C.comap (MvPolynomial.monomialMap BaseField S)) N =
   Module.finrank (RatFunc L) (imgSubmod hC S N):=by
 let I_S:=C.comap (MvPolynomial.monomialMap BaseField S)
 let ιQ:=ιQMap hC S
 have hιQ_inj:=ιQMap_injective hC S
 have hιQ_smul:=ιQMap_smul hC S
 unfold MvPolynomial.affineHilbertFunction
 let b:=Module.finBasis BaseField (MvPolynomial.quotientDegreeLE I_S N)
 let e:(imgSubmod hC S N) ≃ₗ[RatFunc L]
   (Fin (Module.finrank BaseField (MvPolynomial.quotientDegreeLE I_S N))→RatFunc L):=
  { toFun:=fun y i=>
     baseFieldEquivRatFunc (b.repr ⟨Classical.choose y.2,(Classical.choose_spec y.2).1⟩ i)
    invFun:=fun v=>⟨∑i,(v i)•ιQ (b i).1,Submodule.sum_mem _ fun i _=>
     Submodule.smul_mem _ (v i) ⟨(b i).1,(b i).2,rfl⟩⟩
    map_add':=fun y₁ y₂=>funext fun i=>by
     let a₁:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y₁.2,(Classical.choose_spec y₁.2).1⟩
     let a₂:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y₂.2,(Classical.choose_spec y₂.2).1⟩
     let a12:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose (y₁+y₂).2,(Classical.choose_spec (y₁+y₂).2).1⟩
     have heq:a12=a₁+a₂:=Subtype.ext (hιQ_inj (by
      rw[Submodule.coe_add,map_add,(Classical.choose_spec (y₁+y₂).2).2,
       (Classical.choose_spec y₁.2).2,(Classical.choose_spec y₂.2).2];rfl))
     change baseFieldEquivRatFunc (b.repr a12 i) =
      baseFieldEquivRatFunc (b.repr a₁ i)+baseFieldEquivRatFunc (b.repr a₂ i)
     rw[heq,map_add,Finsupp.add_apply,map_add]
    map_smul':=fun c y=>funext fun i=>by
     let a:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y.2,(Classical.choose_spec y.2).1⟩
     let ca:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose (c•y).2,(Classical.choose_spec (c•y).2).1⟩
     have heq:ca=(baseFieldEquivRatFunc.symm c)•a:=Subtype.ext (hιQ_inj (by
      rw[Submodule.coe_smul,(Classical.choose_spec (c•y).2).2,hιQ_smul,
       AlgEquiv.apply_symm_apply,(Classical.choose_spec y.2).2];rfl))
     change baseFieldEquivRatFunc (b.repr ca i)=c*baseFieldEquivRatFunc (b.repr a i)
     rw[heq,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,AlgEquiv.apply_symm_apply]
    left_inv:=fun y=>Subtype.ext (by
     let a:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y.2,(Classical.choose_spec y.2).1⟩
     change ∑i,(baseFieldEquivRatFunc (b.repr a i))•ιQ (b i).1=y.1
     have hspec:ιQ a.1=y.1:=(Classical.choose_spec y.2).2
     rw[←hspec]
     have ha_sum:a.1= ∑i,(b.repr a i)•(b i).1:=by
      have:=congr_arg Subtype.val (b.sum_repr a).symm
      rw[Submodule.coe_sum] at this
      exact this
     rw[ha_sum,map_sum]
     refine Finset.sum_congr rfl fun i _=>(hιQ_smul _ _).symm)
    right_inv:=fun v=>funext fun i=>by
     let a_sum:MvPolynomial.quotientDegreeLE I_S N:=
      ∑j,(baseFieldEquivRatFunc.symm (v j))•b j
     have hsum_img:ιQ a_sum.1= ∑j,(v j)•ιQ (b j).1:=by
      have ha_val:a_sum.1= ∑j,(baseFieldEquivRatFunc.symm (v j))•(b j).1:=by
       simp[a_sum]
      rw[ha_val,map_sum]
      refine Finset.sum_congr rfl fun j _=>by
       rw[hιQ_smul,AlgEquiv.apply_symm_apply]
     let y_v:imgSubmod hC S N:=⟨∑j,(v j)•ιQ (b j).1,Submodule.sum_mem _ fun j _=>
      Submodule.smul_mem _ (v j) ⟨(b j).1,(b j).2,rfl⟩⟩
     have heq:(⟨Classical.choose y_v.2,(Classical.choose_spec y_v.2).1⟩:
       MvPolynomial.quotientDegreeLE I_S N)=a_sum:=
      Subtype.ext (hιQ_inj ((Classical.choose_spec y_v.2).2.trans hsum_img.symm))
     change baseFieldEquivRatFunc
      (b.repr ⟨Classical.choose y_v.2,(Classical.choose_spec y_v.2).1⟩ i)=v i
     rw[heq]
     have hrepr_sum:b.repr a_sum= ∑j,b.repr ((baseFieldEquivRatFunc.symm (v j))•b j):=
      map_sum b.repr.toLinearMap _ _
     rw[hrepr_sum]
     change baseFieldEquivRatFunc ((Finsupp.applyAddHom i)
      (∑j,b.repr ((baseFieldEquivRatFunc.symm (v j))•b j)))=v i
     rw[map_sum,Finset.sum_eq_single i]
     · simp[AlgEquiv.apply_symm_apply]
     · intro j _ hji;simp[hji.symm]
     · intro hnot;exact absurd (Finset.mem_univ i) hnot }
 rw[e.finrank_eq,Module.finrank_fin_fun]
private lemma imgSubmod_le_rrSpace{S:Set (Fin 4 →₀ ℕ)} [Finite S](h0S:(0:Fin 4 →₀ ℕ)∈S)
  (N:ℕ):
  imgSubmod hC S N ≤
   rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•poleDivOfSet hC S):=by
 have hmon_nsmul:∀(n:ℕ), ∀m∈n•S,
   evalFX hC (MvPolynomial.monomial m 1) ∈
    rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((n:ℤ)•poleDivOfSet hC S):=fun n=>by
  induction n with
  | zero=>
   intro m hm
   rw[zero_nsmul,Set.mem_zero] at hm
   subst hm
   have h1:evalFX hC (MvPolynomial.monomial 0 (1:BaseField))=1:=by simp
   rw[h1,Nat.cast_zero,zero_smul]
   intro v;simp
  | succ k ih=>
   intro m hm
   rw[succ_nsmul] at hm
   obtain⟨m₁,hm₁,m₂,hm₂,rfl⟩:=Set.mem_add.mp hm
   have hmul:evalFX hC (MvPolynomial.monomial (m₁+m₂) (1:BaseField)) =
     evalFX hC (MvPolynomial.monomial m₁ 1)*evalFX hC (MvPolynomial.monomial m₂ 1):=by
    rw[←map_mul,MvPolynomial.monomial_mul_monomial,mul_one]
   rw[hmul,Nat.cast_succ,add_smul,one_smul]
   exact rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK4 C hC)) (ih m₁ hm₁)
    (monomial_mem_rrSpace_poleDivOfSet hC hm₂)
 rintro _ ⟨x,hx,rfl⟩
 obtain⟨p,hp_deg,rfl⟩:=MvPolynomial.mem_quotientDegreeLE.mp hx
 have hmem_nsmul:MvPolynomial.monomialMap BaseField S p ∈
   MvPolynomial.restrictSupport BaseField (N•S):=
  MvPolynomial.monomialMap_mem_restrictSupport_nsmul h0S hp_deg
 let q:=MvPolynomial.monomialMap BaseField S p
 rw[ιQMap_mk]
 change evalFX hC q ∈
  rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•poleDivOfSet hC S)
 rw[q.as_sum,map_sum]
 refine Submodule.sum_mem _ fun m hm=> ?_
 rw[show MvPolynomial.monomial m (q.coeff m) =
   MvPolynomial.C (q.coeff m)*MvPolynomial.monomial m 1 from by
    rw[MvPolynomial.C_mul_monomial,mul_one],evalFX_C_mul]
 exact Submodule.smul_mem _ (baseFieldEquivRatFunc (q.coeff m)) (hmon_nsmul N m (hmem_nsmul hm))
private lemma exists_generic_separating_elem{S:Set (Fin 4 →₀ ℕ)} [Finite S]
  (h0S:(0:Fin 4 →₀ ℕ)∈S)(h3S:Finsupp.single (3:Fin 4) 1∈S):
  ∃u:FiberX L (CurveK4 C hC),
   u∈imgSubmod hC S 1 ∧
   poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) u=poleDivOfSet hC S ∧
   (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
    (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1 u≠0 ∧
   (∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):=by
 let Δ:=poleDivOfSet hC S
 let Dz:Derivation (RatFunc L) (FiberX L (CurveK4 C hC)) (FiberX L (CurveK4 C hC)):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1
 have hDz_base:∀e:RatFunc (RatFunc L),
   Dz (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) e) =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (derRatFuncX (RatFunc L) e):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).2
 have hmon_in_img1:∀m∈S,evalFX hC (MvPolynomial.monomial m 1)∈imgSubmod hC S 1:=
  fun m hm=>
   ⟨Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) (MvPolynomial.X ⟨m,hm⟩),
    MvPolynomial.mk_X_mem_quotientDegreeLE (C.comap (MvPolynomial.monomialMap BaseField S))
     ⟨m,hm⟩,
    by rw[ιQMap_mk,MvPolynomial.monomialMap_X]⟩
 let H_der:Submodule (RatFunc L) (imgSubmod hC S 1):=
  LinearMap.ker ((Dz.toLinearMap).comp (imgSubmod hC S 1).subtype)
 have hHder_proper:H_der≠ ⊤ := by
  intro htop
  have hz_in:evalFX hC (MvPolynomial.X (3:Fin 4))∈imgSubmod hC S 1:=by
   simpa[MvPolynomial.X] using hmon_in_img1 (Finsupp.single 3 1) h3S
  have h0:Dz (evalFX hC (MvPolynomial.X (3:Fin 4)))=0:=by
   have hmem:(⟨evalFX hC (MvPolynomial.X 3),hz_in⟩:imgSubmod hC S 1)∈H_der:=by
    rw[htop];trivial
   exact hmem
  rw[evalFX_X3,hDz_base,derRatFuncX_X,map_one] at h0
  exact one_ne_zero h0
 let H_pole:Place (RatFunc L) (FiberX L (CurveK4 C hC)) →
   Submodule (RatFunc L) (imgSubmod hC S 1):=
  fun v=>
   { carrier:={x | Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v x.1<WithZero.exp (Δ v)}
     add_mem':=fun {a b} ha hb=>
      (Valuation.map_add (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) _ _).trans_lt
       (max_lt ha hb)
     zero_mem':=by simp
     smul_mem':=fun c {a} ha=>
      (Place.val_smul_F (RatFunc L) (FiberX L (CurveK4 C hC)) v c a.1).trans_lt ha }
 have hHpole_proper:∀v∈Δ.support,H_pole v≠ ⊤ := fun v hv htop=>by
  have hpos:0<Δ v:=by
   have hne:=Finsupp.mem_support_iff.mp hv
   have hnn:=poleDivOfSet_nonneg hC S v
   rw[Finsupp.zero_apply] at hnn
   change 0<poleDivOfSet hC S v
   change poleDivOfSet hC S v≠0 at hne
   omega
  have hsup_pos:0<S.toFinite.toFinset.sup (fun m=>
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat):=by
   rw[show Δ v=poleDivOfSet hC S v from rfl,poleDivOfSet_apply] at hpos;omega
  obtain⟨m,hm,hm_eq⟩:∃m∈S.toFinite.toFinset,
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
     S.toFinite.toFinset.sup (fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=by
   have hne:S.toFinite.toFinset.Nonempty:=⟨0,S.toFinite.mem_toFinset.mpr h0S⟩
   obtain⟨m,hm,hmax⟩:=Finset.exists_max_image S.toFinite.toFinset
    (fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hne
   exact⟨m,hm,le_antisymm
    (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm)
    (Finset.sup_le hmax)⟩
  have hm_S:m∈S:=S.toFinite.mem_toFinset.mp hm
  let x_m:imgSubmod hC S 1:=⟨evalFX hC (MvPolynomial.monomial m 1),hmon_in_img1 m hm_S⟩
  have hxm_val:x_m.1=evalFX hC (MvPolynomial.monomial m 1):=rfl
  have hlt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v x_m.1<WithZero.exp (Δ v):=by
   have hmem:x_m∈H_pole v:=by rw[htop];trivial
   exact hmem
  have hxm_ne:x_m.1≠0:=by
   intro h0
   have:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat=0:=by
    rw[←hxm_val,h0,place_ord_zero];simp
   omega
  have hord_m: -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v x_m.1=Δ v:=by
   rw[hxm_val,show Δ v=poleDivOfSet hC S v from rfl,poleDivOfSet_apply, ←hm_eq];omega
  have hval_m:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v x_m.1=WithZero.exp (Δ v):=by
   rw[←hord_m]
   unfold Place.ord
   rw[ite_eq_right hxm_ne,neg_neg,WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hxm_ne)]
  exact(lt_irrefl _) (hval_m ▸ hlt)
 let idxFin:Finset (Option (Place (RatFunc L) (FiberX L (CurveK4 C hC)))):=
  insert none (Δ.support.image some)
 let H_all:Option (Place (RatFunc L) (FiberX L (CurveK4 C hC))) →
   Submodule (RatFunc L) (imgSubmod hC S 1)
  | none=>H_der
  | some v=>H_pole v
 have hHall_proper:∀i∈idxFin,H_all i≠ ⊤ := fun i hi=>by
  rcases Finset.mem_insert.mp hi with rfl | hmem
  · exact hHder_proper
  · obtain⟨v,hv,rfl⟩:=Finset.mem_image.mp hmem
    exact hHpole_proper v hv
 have:Infinite (RatFunc L):=
  Infinite.of_injective (algebraMap L (RatFunc L)) (algebraMap L (RatFunc L)).injective
 obtain⟨uSub,hu_avoid⟩:=exists_notMem_biUnion_of_infinite idxFin H_all hHall_proper
 let u:FiberX L (CurveK4 C hC):=uSub.1
 have hu_Dz:Dz u≠0:=hu_avoid none (Finset.mem_insert_self none _)
 have hu0:u≠0:=fun h0=>hu_Dz (by rw[h0,map_zero])
 have hu_pole:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) u=Δ:=by
  ext v
  rw[poleDivElem_apply hu0 v]
  have hle_val:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u≤WithZero.exp (Δ v):=by
   have hmem_rr:=imgSubmod_le_rrSpace hC h0S 1 uSub.2
   rw[Nat.cast_one,one_smul] at hmem_rr
   exact hmem_rr v
  by_cases hv:v∈Δ.support
  · have hnot_lt:¬ Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u<WithZero.exp (Δ v):=
     hu_avoid (some v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hv))
    have hval_eq:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u=WithZero.exp (Δ v):=
     le_antisymm hle_val (not_lt.mp hnot_lt)
    have hord_u:Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v u= -Δ v:=by
     unfold Place.ord;rw[ite_eq_right hu0,hval_eq,WithZero.log_exp]
    have hnn:0≤Δ v:=poleDivOfSet_nonneg hC S v
    rw[hord_u,neg_neg,max_eq_right hnn]
  · have hΔ0:Δ v=0:=Finsupp.notMem_support_iff.mp hv
    rw[hΔ0] at hle_val ⊢
    have hord_nn:0≤Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v u:=by
     have:=(Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hu0 0).mp hle_val
     omega
    omega
 have hu_trans:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0:=by
  intro f hf0 hfu
  have hΔ0:Δ=0:=by
   rw[←hu_pole]
   ext v
   rw[poleDivElem_apply hu0 v,Finsupp.zero_apply]
   have hu_int:IsIntegral (RatFunc L) u:=isAlgebraic_iff_isIntegral.mp ⟨f,hf0,hfu⟩
   have hval_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u≤1:=by
    by_contra hgt
    have h1lt:1<Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u:=lt_of_not_ge hgt
    obtain⟨q,hq_mon,hq_ev⟩:=hu_int
    have hq_ev':q.aeval u=0:=hq_ev
    rw[Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,Finset.sum_range_succ,
     hq_mon.coeff_natDegree,map_one,one_mul] at hq_ev'
    have hun_eq:u^q.natDegree =
      - ∑i∈Finset.range q.natDegree,
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i:=
     eq_neg_of_add_eq_zero_right hq_ev'
    have hval_un:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (u^q.natDegree) =
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=map_pow _ _ _
    have hterm_lt:∀i∈Finset.range q.natDegree,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=fun i hi=>by
     rw[map_mul,map_pow]
     have hc_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i))≤1:=by
      rcases eq_or_ne (q.coeff i) 0 with hc0 | hc0
      · simp[hc0]
      · rw[Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v hc0]
     have hpow_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^i <
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=
      pow_lt_pow_right₀ h1lt (Finset.mem_range.mp hi)
     exact(mul_le_of_le_one_left' hc_le).trans_lt hpow_lt
    have hsum_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (∑i∈Finset.range q.natDegree,
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=by
     have hfin:∀s:Finset ℕ,(∀i∈s,
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree) →
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (∑i∈s,algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=fun s=>by
      induction s using Finset.induction_on with
      | empty=>
       intro _;rw[Finset.sum_empty,map_zero]
       exact zero_lt_one.trans_le (one_le_pow₀ h1lt.le)
      | insert a s ha ih=>
       intro hall
       rw[Finset.sum_insert ha]
       exact(Valuation.map_add _ _ _).trans_lt (max_lt
        (hall a (Finset.mem_insert_self a s))
        (ih fun i hi=>hall i (Finset.mem_insert_of_mem hi)))
     exact hfin _ hterm_lt
    rw[hun_eq,Valuation.map_neg] at hval_un
    exact ne_of_lt hsum_lt hval_un
   have:=(Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hu0 0).mp
    (by rwa[WithZero.exp_zero])
   omega
  have hz_ne:evalFX hC (MvPolynomial.X (3:Fin 4))≠0:=by
   intro h0
   have hmem:MvPolynomial.X (3:Fin 4)∈C:=(ker_evalFX hC).symm ▸ h0
   exact hC.dom_z Polynomial.X Polynomial.X_ne_zero (by simpa using hmem)
  have hz_pole_le:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC))
    (evalFX hC (MvPolynomial.X (3:Fin 4)))≤Δ:=fun v=>by
   rw[poleDivElem_apply hz_ne v,
    show Δ v=poleDivOfSet hC S v from rfl,poleDivOfSet_apply]
   have hmem:Finsupp.single (3:Fin 4) 1∈S.toFinite.toFinset:=
    S.toFinite.mem_toFinset.mpr h3S
   have hle:=Finset.le_sup (f:=fun m'=>
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hmem
   have hX3:MvPolynomial.monomial (Finsupp.single (3:Fin 4) 1) (1:BaseField) =
     MvPolynomial.X 3:=rfl
   rw[hX3] at hle
   have hleZ:=Int.ofNat_le.mpr hle
   omega
  have hdeg_z:Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC))
     (evalFX hC (MvPolynomial.X (3:Fin 4)))) =
    (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):ℤ):=by
   rw[evalFX_X3,CurveRRConst7000.poleDivElem_X,
    CurveRR7000.deg_poleDivX (RatFunc L) (FiberX L (CurveK4 C hC))]
  have hdeg_le:=Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) hz_pole_le
  rw[hΔ0,Divisor.deg_zero,hdeg_z] at hdeg_le
  have hd_pos:1≤Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=by
   rw[FiberX.finrank_eq,CurveK4.finrank_K0_eq C hC];exact hC.deg_pos
  omega
 exact⟨u,uSub.2,hu_pole,hu_Dz,hu_trans⟩
private lemma transfer_fd_sep_of_ringEquiv{K₁ K₂:Type*} [Field K₁][Field K₂]
  (alg₁:Algebra (RatFunc (RatFunc L)) K₁)[Algebra (RatFunc (RatFunc L)) K₂](e:K₁ ≃+* K₂)
  (hcomm:∀r:RatFunc (RatFunc L),
   e (alg₁.algebraMap r)=algebraMap (RatFunc (RatFunc L)) K₂ r)
  (hfd: @FiniteDimensional (RatFunc (RatFunc L)) K₁ _ _ alg₁.toModule)
  (hsep: @Algebra.IsSeparable (RatFunc (RatFunc L)) K₁ _ _ alg₁):
  FiniteDimensional (RatFunc (RatFunc L)) K₂∧Algebra.IsSeparable (RatFunc (RatFunc L)) K₂:=by
 let:Algebra (RatFunc (RatFunc L)) K₁:=alg₁
 let eA:K₁ ≃ₐ[RatFunc (RatFunc L)] K₂:=
  { toRingEquiv:=e
    commutes':=hcomm }
 refine⟨eA.toLinearEquiv.finiteDimensional,⟨fun x=> ?_⟩⟩
 have hsep_x:(minpoly (RatFunc (RatFunc L)) (eA.symm x)).Separable:=
  Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) (eA.symm x)
 have heq_mp:minpoly (RatFunc (RatFunc L)) (eA.symm x)=minpoly (RatFunc (RatFunc L)) x:=
  minpoly.algEquiv_eq eA.symm x
 change (minpoly (RatFunc (RatFunc L)) x).Separable
 rwa[←heq_mp]
private lemma affineHilbertFunction_lower_bound{S:Set (Fin 4 →₀ ℕ)} [Finite S]
  (h0S:(0:Fin 4 →₀ ℕ)∈S)(hsingleS:∀i:Fin 4,Finsupp.single i 1∈S):
  let eDeg:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet hC S)).toNat
  ∃M₁:ℕ, ∀N:ℕ,M₁≤N →
   (eDeg:ℚ)*((N:ℚ)-(M₁:ℚ)) ≤
    (MvPolynomial.affineHilbertFunction
     (C.comap (MvPolynomial.monomialMap BaseField S)) N:ℚ):=by
 intro eDeg
 let I_S:=C.comap (MvPolynomial.monomialMap BaseField S)
 let Δ:=poleDivOfSet hC S
 have hdeg_nonneg:0≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=by
  have h0:=Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet_nonneg hC S)
  rwa[Divisor.deg_zero] at h0
 have heDeg_cast:(eDeg:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=
  Int.toNat_of_nonneg hdeg_nonneg
 obtain⟨u,hu_img1,hu_pole,hu_Dz,hu_trans⟩:=
  exists_generic_separating_elem hC h0S (hsingleS 3)
 let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
  (Polynomial.aeval (R:=RatFunc L) u).toRingHom
 have hφu_inj:Function.Injective φu:=by
  rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
 let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=IsFractionRing.lift hφu_inj
 obtain⟨hfd_u,hsep_u⟩:=isSeparable_over_element_of_derZ_ne_zero hC u hu_trans hu_Dz
 let K_u:=FiberOverElem hC u hu_trans
 obtain⟨hfd_Ku,hsep_Ku⟩:=transfer_fd_sep_of_ringEquiv ιu.toAlgebra
  (FiberOverElem.ringEquivFX hC u hu_trans).symm (fun _=>rfl) hfd_u hsep_u
 have hfinrank_u:(Module.finrank (RatFunc (RatFunc L)) K_u:ℤ) =
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=by
  change (Module.finrank (RatFunc (RatFunc L)) K_u:ℤ) =
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet hC S)
  rw[←hu_pole]
  let eId:FiberX L (CurveK4 C hC) ≃ₐ[RatFunc L] K_u:=
   { toRingEquiv:=(FiberOverElem.ringEquivFX hC u hu_trans).symm
     commutes':=fun c=>(FiberOverElem.ringEquivFX hC u hu_trans).injective (by
      change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c =
       IsFractionRing.lift hφu_inj
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c))
      rw[IsFractionRing.lift_algebraMap hφu_inj]
      simp[φu]) }
  have hu_eq_X:eId u=algebraMap (RatFunc (RatFunc L)) K_u (RatFunc.X:RatFunc (RatFunc L)):=by
   apply(FiberOverElem.ringEquivFX hC u hu_trans).injective
   change u=IsFractionRing.lift hφu_inj
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) Polynomial.X)
   rw[IsFractionRing.lift_algebraMap hφu_inj]
   simp[φu]
  exact(CurveRRConst7000.deg_poleDivElem_eq_finrank
   (F:=RatFunc L) (K₁:=FiberX L (CurveK4 C hC)) (K₂:=K_u) eId u hu_eq_X).symm
 have hfinrank_u_nat:Module.finrank (RatFunc (RatFunc L)) K_u=eDeg:=by omega
 have:Module.Free (RatFunc (RatFunc L)) K_u:=
  Module.Free.of_divisionRing (RatFunc (RatFunc L)) K_u
 let bU:=Module.finBasis (RatFunc (RatFunc L)) K_u
 have hfrac_KX:∀y:FiberX L (CurveK4 C hC),
   ∃(a s:Poly4),evalFX hC s≠0∧y*evalFX hC s=evalFX hC a:=by
  intro y
  obtain⟨g,hg⟩:=Ideal.Quotient.mk_surjective ((TameJung7000.toFX L (CurveK4 C hC)).symm y).val
  let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
  have:IsLocalization poly4SubmonoidZ Poly3Z:=isLocalization_poly3Z
  obtain⟨⟨a,⟨s,f,hf,rfl⟩⟩,hgs⟩:=IsLocalization.surj poly4SubmonoidZ g
  have hs_ne:evalFX hC (Polynomial.aeval (MvPolynomial.X 3) f)≠0:=by
   intro h0
   have hmem:Polynomial.aeval (MvPolynomial.X 3) f∈C:=by
    rw[←ker_evalFX hC];exact h0
   exact hC.dom_z f hf hmem
  refine⟨a,Polynomial.aeval (MvPolynomial.X 3) f,hs_ne, ?_⟩
  apply(TameJung7000.toFX L (CurveK4 C hC)).symm.injective
  rw[map_mul]
  apply CurveK4.equivQuot C hC |>.injective
  change ((TameJung7000.toFX L (CurveK4 C hC)).symm y).val *
    Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) f)) =
   Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z a)
  rw[←hg, ←map_mul]
  exact congr_arg (Ideal.Quotient.mk (C.map toPoly3Z)) hgs
 choose numB denB hdenB_ne hdenB_eq using
  fun j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u)=>hfrac_KX (bU j).val
 let gPoly:Poly4:= ∏j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),denB j
 have hg_ne:evalFX hC gPoly≠0:=by
  rw[map_prod];exact Finset.prod_ne_zero_iff.mpr fun j _=>hdenB_ne j
 have hw_in_range:∀j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
   ∃p:Poly4,evalFX hC p=evalFX hC gPoly*(bU j).val:=fun j=>by
  refine⟨numB j * ∏i∈Finset.univ.erase j,denB i, ?_⟩
  have hg_sp:gPoly=denB j * ∏i∈Finset.univ.erase j,denB i:=
   (Finset.mul_prod_erase Finset.univ denB (Finset.mem_univ j)).symm
  rw[hg_sp,map_mul,map_mul,mul_comm (evalFX hC (denB j)),mul_assoc,
   mul_comm (evalFX hC (denB j)),hdenB_eq j,mul_comm]
 choose pB hpB using hw_in_range
 have hlift_deg:∀j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
   ∃M:ℕ,evalFX hC (pB j)∈imgSubmod hC S M:=fun j=>by
  obtain⟨q,hq⟩:=MvPolynomial.monomialMap_surjective hsingleS (pB j)
  refine⟨q.totalDegree,Ideal.Quotient.mk I_S q,MvPolynomial.mk_mem_quotientDegreeLE le_rfl, ?_⟩
  rw[ιQMap_mk,hq]
 choose degB hdegB using hlift_deg
 let M₁:ℕ:=Finset.univ.sup degB
 have himg_mono:∀{a b:ℕ},a≤b→imgSubmod hC S a≤ imgSubmod hC S b:=
  fun hab _ ⟨x,hx,hEq⟩=>⟨x,MvPolynomial.quotientDegreeLE_mono I_S hab hx,hEq⟩
 have himg_mul:∀{a b:ℕ} {x y:FiberX L (CurveK4 C hC)},
   x∈imgSubmod hC S a→y∈imgSubmod hC S b→x*y∈imgSubmod hC S (a+b):=by
  rintro a b _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact⟨x*y,MvPolynomial.mul_mem_quotientDegreeLE hx hy,map_mul _ x y⟩
 have hu_pow_mem:∀k:ℕ,u^k∈imgSubmod hC S k:=fun k=>by
  induction k with
  | zero=>
   rw[pow_zero]
   exact⟨1,MvPolynomial.one_mem_quotientDegreeLE I_S 0,map_one _⟩
  | succ k ih=>
   rw[pow_succ];exact himg_mul ih hu_img1
 refine⟨M₁,fun N hMN=> ?_⟩
 rw[finrank_imgSubmod_eq_affineHilbertFunction hC S N]
 let K_span:=N-M₁
 let vec:Fin K_span×Fin (Module.finrank (RatFunc (RatFunc L)) K_u)→imgSubmod hC S N:=
  fun ⟨k,j⟩=>
   ⟨u^(k:ℕ)*(evalFX hC gPoly*(bU j).val),by
    have h1:u^(k:ℕ)∈imgSubmod hC S (k:ℕ):=hu_pow_mem k
    have h2:evalFX hC gPoly*(bU j).val∈imgSubmod hC S M₁:=by
     rw[←hpB j]
     exact himg_mono (Finset.le_sup (f:=degB) (Finset.mem_univ j)) (hdegB j)
    exact himg_mono (by omega) (himg_mul h1 h2)⟩
 have hli:LinearIndependent (RatFunc L) vec:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc
  have hval0: ∑p:Fin K_span×Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c p) *
     (u^(p.1:ℕ)*(evalFX hC gPoly*(bU p.2).val))=0:=by
   have h:=congr_arg Subtype.val hc
   simpa[vec,Algebra.smul_def] using h
  have hfact:evalFX hC gPoly * ∑j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    (∑k:Fin K_span,
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c (k,j))*u^(k:ℕ)) *
     (bU j).val=0:=by
   rw[←hval0,Finset.mul_sum,Fintype.sum_prod_type_right]
   refine Finset.sum_congr rfl fun j _=> ?_
   rw[Finset.sum_mul,Finset.mul_sum]
   refine Finset.sum_congr rfl fun k _=>by ring
  have hsum0: ∑j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    (∑k:Fin K_span,
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c (k,j))*u^(k:ℕ)) *
     (bU j).val=0:=
   (mul_eq_zero.mp hfact).resolve_left hg_ne
  let q:Fin (Module.finrank (RatFunc (RatFunc L)) K_u)→ Polynomial (RatFunc L):=fun j=>
   ∑k:Fin K_span,Polynomial.monomial (k:ℕ) (c (k,j))
  have hq_eval:∀j,(algebraMap (RatFunc (RatFunc L)) K_u
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))).val =
    ∑k:Fin K_span,
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c (k,j))*u^(k:ℕ):=fun j=>by
   change IsFractionRing.lift hφu_inj
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))=_
   rw[IsFractionRing.lift_algebraMap hφu_inj]
   change Polynomial.aeval (R:=RatFunc L) u (q j)=_
   dsimp only[q];rw[map_sum]
   refine Finset.sum_congr rfl fun k _=>by rw[Polynomial.aeval_monomial]
  have hlin_u: ∑j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))•bU j=0:=by
   apply(FiberOverElem.ringEquivFX hC u hu_trans).injective
   rw[map_sum,map_zero, ←hsum0]
   refine Finset.sum_congr rfl fun j _=> ?_
   change (algebraMap (RatFunc (RatFunc L)) K_u
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))*bU j).val=_
   change (algebraMap (RatFunc (RatFunc L)) K_u
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))).val*(bU j).val=_
   rw[hq_eval j]
  have hq_zero:=Fintype.linearIndependent_iff.mp bU.linearIndependent _ hlin_u
  intro ⟨k,j⟩
  have hqj0:q j=0:=
   (map_eq_zero_iff _
    (IsFractionRing.injective (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).mp (hq_zero j)
  have hcoeff:=congr_arg (fun f:Polynomial (RatFunc L)=>f.coeff (k:ℕ)) hqj0
  rw[Polynomial.coeff_zero] at hcoeff
  dsimp only[q] at hcoeff
  rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single k] at hcoeff
  · simpa[Polynomial.lcoeff_apply] using hcoeff
  · intro k' _ hk'k
    have hne:(k':ℕ)≠(k:ℕ):=fun h=>hk'k (Fin.ext h)
    simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hne]
  · intro hnot;exact absurd (Finset.mem_univ k) hnot
 have:FiniteDimensional (RatFunc L) (imgSubmod hC S N):=
  Submodule.finiteDimensional_of_le (imgSubmod_le_rrSpace hC h0S N)
 have hcard_le:=hli.fintype_card_le_finrank
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hfinrank_u_nat] at hcard_le
 have hnat:eDeg*(N-M₁)≤Module.finrank (RatFunc L) (imgSubmod hC S N):=by
  rwa[mul_comm] at hcard_le
 have hq:((eDeg*(N-M₁):ℕ):ℚ)≤(Module.finrank (RatFunc L) (imgSubmod hC S N):ℚ):=by
  exact_mod_cast hnat
 rwa[Nat.cast_mul,Nat.cast_sub hMN] at hq
theorem affineHilbertPolynomial_coeff_one_support4Cap{d t u w:ℕ}
  (hu:1≤u)(ht:1≤t)(hw:2≤w)(hd:1≤d):
  (MvPolynomial.affineHilbertPolynomial
   (C.comap (MvPolynomial.monomialMap BaseField (Support4Cap d t u w 1)))).coeff 1 =
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (poleDivOfSet hC (Support4Cap d t u w 1)):ℚ):=by
 let S:=Support4Cap d t u w 1
 let I_S:=C.comap (MvPolynomial.monomialMap BaseField S)
 let Δ:=poleDivOfSet hC S
 have h0S:(0:Fin 4 →₀ ℕ)∈S:=zero_mem_Support4Cap d t u w 1
 have hsingleS:∀i:Fin 4,Finsupp.single i 1∈S:=fun i=>by
  fin_cases i<;>simp[S,Support4Cap]<;>omega
 let:FiniteDimensional (RatFunc L) (constField (RatFunc L) (FiberX L (CurveK4 C hC))):=
  ConstFiber.finiteDimensional_constField (RatFunc L) (FiberX L (CurveK4 C hC))
 let rConst:ℕ:=Module.finrank (RatFunc L) (constField (RatFunc L) (FiberX L (CurveK4 C hC)))
 have hdeg_nonneg:0≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=by
  have h0:=Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet_nonneg hC S)
  rwa[Divisor.deg_zero] at h0
 let eDeg:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ).toNat
 have heDeg_cast:(eDeg:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=
  Int.toNat_of_nonneg hdeg_nonneg
 have hhi_bound:∀N:ℕ,(MvPolynomial.affineHilbertFunction I_S N:ℚ) ≤
   (eDeg:ℚ)*(N:ℚ)+(rConst:ℚ):=fun N=>by
  rw[finrank_imgSubmod_eq_affineHilbertFunction hC S N]
  have hle1:Module.finrank (RatFunc L) (imgSubmod hC S N) ≤
    Module.finrank (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•Δ)):=
   Submodule.finrank_mono (imgSubmod_le_rrSpace hC h0S N)
  have hle2:=finrank_rrSpace_le_deg_add_constRank
   (F:=RatFunc L) (K:=FiberX L (CurveK4 C hC)) (D:=(N:ℤ)•Δ)
   (smul_nonneg (Nat.cast_nonneg N) (poleDivOfSet_nonneg hC S))
  rw[Divisor.deg_smul, ←heDeg_cast] at hle2
  have hZ:(Module.finrank (RatFunc L) (imgSubmod hC S N):ℤ) ≤
    (eDeg:ℤ)*(N:ℤ)+(rConst:ℤ):=by
   have:(Module.finrank (RatFunc L) (imgSubmod hC S N):ℤ) ≤
     (Module.finrank (RatFunc L)
      (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•Δ)):ℤ):=
    Int.ofNat_le.mpr hle1
   linarith
  exact_mod_cast hZ
 obtain⟨M₁,hlo_bound⟩:=affineHilbertFunction_lower_bound hC h0S hsingleS
 obtain⟨N_hilb,hN_hilb⟩:=MvPolynomial.exists_eval_affineHilbertPolynomial I_S
 have hcoeff1:=poly_coeff_one_eq_of_linear_sandwich
  (MvPolynomial.affineHilbertPolynomial I_S) eDeg M₁ rConst (max N_hilb M₁)
  (fun N hN=>by
   rw[hN_hilb N (le_of_max_le_left hN)]
   exact hlo_bound N (le_of_max_le_right hN))
  (fun N hN=>by
   rw[hN_hilb N (le_of_max_le_left hN)]
   exact hhi_bound N)
 rw[hcoeff1, ←heDeg_cast]
 exact_mod_cast rfl
theorem deg4Cap_eq_poleDiv4Cap_deg:
  deg4Cap C L0 =
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
 unfold deg4Cap
 rw[affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
   affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
   ←Int.cast_sub, ←Divisor.deg_sub,poleDivOfSet_sub_eq_poleDiv4Cap hC]
theorem one_le_deg_poleDiv4Cap:
  1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=by
 let Yk:FiberX L (CurveK4 C hC):=evalFX hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
   rw[←ker_evalFX hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have:=hC.cap_pos;simp[Support4Cap];omega
 have hle:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk≤poleDiv4Cap hC:=fun v=>by
  rw[poleDivElem_apply hYk_ne v,poleDiv4Cap,poleDivOfSet_apply]
  have hm:=(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:BaseField) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have hY_pole_pos:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
   (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk):=by
  by_contra hlt;push Not at hlt
  have hnn:0≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk:=fun v=>by
   rw[Finsupp.zero_apply,poleDivElem_apply hYk_ne v];omega
  have h0:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk=0:=by
   ext v
   by_contra hne
   have hne':poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v≠0:=by simpa using hne
   have hpos:1≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v:=by
    have:=hnn v;rw[Finsupp.zero_apply] at this;omega
   have hdeg_pos:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
     (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk):=by
    unfold Divisor.deg
    rw[Finsupp.sum]
    have hv_mem:v∈(poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk).support:=
     Finsupp.mem_support_iff.mpr hne'
    have hterm:1≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v *
      (Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) v:ℤ):=
     one_le_mul_of_one_le_of_one_le hpos
      (by exact_mod_cast Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) v)
    have hsum_ge:=Finset.single_le_sum
     (f:=fun w=>poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk w *
      (Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) w:ℤ))
     (fun w _=>mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
    linarith
   omega
  have hYk_rr0:Yk∈rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0:=fun v=>by
   have hv0:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v=0:=by rw[h0];rfl
   rw[poleDivElem_apply hYk_ne v] at hv0
   rw[Finsupp.zero_apply,
    Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hYk_ne 0]
   omega
  have hYk_alg:IsAlgebraic (RatFunc L) Yk:=by
   let A0:Subalgebra (RatFunc L) (FiberX L (CurveK4 C hC)):=
    { carrier:=
       (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0:Set (FiberX L (CurveK4 C hC)))
      add_mem':=(rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0).add_mem
      one_mem':=fun v=>by simp
      mul_mem':=fun hf hg=>by
       simpa using rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK4 C hC)) hf hg
      algebraMap_mem':=fun c v=>by
       change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c)≤WithZero.exp 0
       rw[WithZero.exp_zero]
       rcases eq_or_ne c 0 with rfl | hc
       · simp
       · rw[Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v hc] }
   have:FiniteDimensional (RatFunc L) A0:=
    inferInstanceAs
     (FiniteDimensional (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0))
   exact(IsIntegral.map A0.val (Algebra.IsIntegral.isIntegral (⟨Yk,hYk_rr0⟩:A0))).isAlgebraic
  obtain⟨f,hf0,hfev⟩:=hYk_alg
  let fB:Polynomial BaseField:=f.map baseFieldEquivRatFunc.symm.toRingHom
  have hfB0:fB≠0:=fun hzero=>
   hf0 (Polynomial.map_injective _ baseFieldEquivRatFunc.symm.injective
    (by simpa[fB] using hzero))
  have hev_all:∀g:Polynomial (RatFunc L),
    evalFX hC (Polynomial.aeval (MvPolynomial.X (0:Fin 4))
      (g.map baseFieldEquivRatFunc.symm.toRingHom)) =
     Polynomial.aeval (R:=RatFunc L) Yk g:=fun g=>by
   induction g using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>rw[Polynomial.map_add,map_add,map_add,map_add,h₁,h₂]
   | monomial n c=>
    rw[Polynomial.map_monomial,Polynomial.aeval_monomial,Polynomial.aeval_monomial,
     map_mul,map_pow,MvPolynomial.algebraMap_eq,evalFX_C]
    change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm c))*Yk^n=_
    rw[AlgEquiv.apply_symm_apply]
  have hmemC:Polynomial.aeval (MvPolynomial.X (0:Fin 4)) fB∈C:=by
   rw[←ker_evalFX hC,RingHom.mem_ker,hev_all f,hfev]
  exact hC.dom_Y fB hfB0 hmemC
 exact le_trans hY_pole_pos (Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) hle)
end ForFixedCurve
end Deg4CapBridge
end
end Bezoutian4Cap7014
end
