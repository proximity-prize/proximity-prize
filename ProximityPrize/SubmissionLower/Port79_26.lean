import ProximityPrize.SubmissionLower.Fast029
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.KrullDimension.LocalRing

/-! Split removal for the low window of allocation 01.
The native polynomial ring is over the function field. Only the local
factorization at a mark takes place over its algebraic closure. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Koala6979.Part26

noncomputable section
open K1_13 K1_13_6 MvPolynomial

abbrev NativeJets:=MvPolynomial (Fin 4) GenericField

def extendJets:NativeJets →+* GeoJets:=
  MvPolynomial.map (algebraMap GenericField GeoField)

def nativePoint (S:Polynomial Geom) (i:Fin 4):GenericField:=
  algebraMap (Polynomial Geom) GenericField (jet S i)

def nativeMark (S:Polynomial Geom):Ideal NativeJets:=
  RingHom.ker (MvPolynomial.eval (nativePoint S))

theorem nativeMark_maximal (S:Polynomial Geom): (nativeMark S).IsMaximal:=
  RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval (nativePoint S))
    (fun a => ⟨MvPolynomial.C a,eval_C a⟩)

theorem mark_comap (S:Polynomial Geom) :
    (markIdeal S).comap extendJets = nativeMark S:=by
  have e: (evalGeneric S).comp extendJets =
      (algebraMap GenericField GeoField).comp (MvPolynomial.eval (nativePoint S)):=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [extendJets,evalGeneric]
    · intro i
      simp [extendJets,evalGeneric,genericCoeffs,nativePoint]
  unfold markIdeal nativeMark
  rw [RingHom.comap_ker,e,RingHom.ker_comp_of_injective _ (algebraMap GenericField GeoField).injective]

/-- A rational point has only one geometric lift. -/
theorem mark_map (S:Polynomial Geom) :
    (nativeMark S).map extendJets = markIdeal S:=by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (mark_comap S).ge) ?_
  let J:= (nativeMark S).map extendJets
  let π:=Ideal.Quotient.mk J
  have he:π = (π.comp MvPolynomial.C).comp (evalGeneric S):=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalGeneric]
    · intro i
      change π (MvPolynomial.X i) = π (MvPolynomial.C (MvPolynomial.eval
        (fun j:Fin 4 => genericCoeffs (jet S j)) (MvPolynomial.X i)))
      rw [MvPolynomial.eval_X,← sub_eq_zero,← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hi:MvPolynomial.X i - MvPolynomial.C (nativePoint S i) ∈ nativeMark S:=by
        simp [nativeMark,RingHom.mem_ker]
      have hJ:extendJets (MvPolynomial.X i - MvPolynomial.C (nativePoint S i)) ∈ J:=
        Ideal.mem_map_of_mem extendJets hi
      simpa only [extendJets,map_sub,MvPolynomial.map_X,MvPolynomial.map_C,
        nativePoint,genericCoeffs,RingHom.comp_apply] using hJ
  intro x hx
  change evalGeneric S x = 0 at hx
  change x ∈ J
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π x = 0
  rw [DFunLike.congr_fun he x,RingHom.comp_apply,hx,map_zero]

section Integral
attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem integral_jets:Algebra.IsIntegral NativeJets GeoJets:=by
  constructor
  intro x
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨f,hm,hf⟩:=Algebra.IsIntegral.isIntegral (R:=GenericField) a
    refine ⟨f.map (C:GenericField →+* NativeJets),hm.map _,?_⟩
    have eq: (algebraMap NativeJets GeoJets).comp (C:GenericField →+* NativeJets) =
        (C:GeoField →+* GeoJets).comp (algebraMap GenericField GeoField):=by
      apply RingHom.ext
      intro c
      exact MvPolynomial.map_C _ _
    rw [Polynomial.eval₂_map,eq,← Polynomial.hom_eval₂,hf,map_zero]
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp =>
    apply hp.mul
    have hi: (MvPolynomial.X i:GeoJets) = algebraMap NativeJets GeoJets (MvPolynomial.X i):=by
      rw [MvPolynomial.algebraMap_def,MvPolynomial.map_X]
    rw [hi]
    exact isIntegral_algebraMap

/-- The assigned component need not be the one used in the local calculation. -/
theorem branch_through_mark {«Z» :Ideal GeoJets} {S:Polynomial Geom}
    (h: «Z».comap extendJets ≤ nativeMark S): «Z» ≤ markIdeal S:=by
  have:Algebra.IsIntegral NativeJets GeoJets:=integral_jets
  have: (nativeMark S).IsMaximal:=nativeMark_maximal S
  change «Z».under NativeJets ≤ nativeMark S at h
  obtain ⟨Q,hZQ,hQ,he⟩:=Ideal.exists_ideal_over_prime_of_isIntegral
    (nativeMark S) «Z» h
  change Q.comap extendJets = nativeMark S at he
  have hle:markIdeal S ≤ Q:=by
    rw [← mark_map]
    exact Ideal.map_le_iff_le_comap.mpr he.ge
  have hm: (markIdeal S).IsMaximal:=by
    unfold markIdeal evalGeneric
    exact RingHom.ker_isMaximal_of_surjective
      (MvPolynomial.eval (fun i:Fin 4 => genericCoeffs (jet S i)))
      (fun a => ⟨MvPolynomial.C a,eval_C a⟩)
  exact hZQ.trans_eq (hm.eq_of_le hQ.ne_top hle).symm

theorem assigned_branch {«Z» W:Ideal GeoJets} {S:Polynomial Geom}
    (same: «Z».comap extendJets = W.comap extendJets) (hz: «Z» ≤ markIdeal S) :
    W ≤ markIdeal S:=by
  apply branch_through_mark
  rw [← same,← mark_comap]
  exact Ideal.comap_mono hz

theorem incomparable {«Z» W:Ideal GeoJets} (hz: «Z».IsPrime) (hw:W.IsPrime)
    (same: «Z».comap extendJets = W.comap extendJets) (hne: «Z» ≠ W): ¬ «Z» ≤ W:=by
  have:Algebra.IsIntegral NativeJets GeoJets:=integral_jets
  intro h
  change «Z».under NativeJets = W.under NativeJets at same
  have strict (p q:PrimeSpectrum GeoJets) (hlt:p.asIdeal < q.asIdeal) :
      p.asIdeal.under NativeJets < q.asIdeal.under NativeJets:=
    Ideal.IsIntegral.under_lt_under (R:=NativeJets) hlt
  exact (strict ⟨«Z»,hz⟩ ⟨W,hw⟩ (lt_of_le_of_ne h hne)).ne same

end Integral

/-- No flatness is needed in this direction. A prime over a minimal
native prime is minimal for the extended equations by incomparability. -/
theorem lift_minimal {I P:Ideal NativeJets} {«Z» :Ideal GeoJets}
    (hP:I.IsMinimalPrime P) (hz: «Z».IsPrime) (over: «Z».comap extendJets = P) :
    (I.map extendJets).IsMinimalPrime «Z» :=by
  refine ⟨⟨hz,Ideal.map_le_iff_le_comap.mpr (hP.le.trans_eq over.symm)⟩,?_⟩
  intro W hW hwz
  have h:W.comap extendJets ≤ P:= (Ideal.comap_mono (f:=extendJets) hwz).trans_eq over
  have hw:W.IsPrime:=hW.1
  have he:W.comap extendJets = P:=
    le_antisymm h (hP.2 ⟨hw.comap extendJets,Ideal.map_le_iff_le_comap.mp hW.2⟩ h)
  by_contra hnot
  exact incomparable hw hz (he.trans over.symm) (fun eq => hnot eq.ge) hwz

section Chart
variable {R:Type*} [CommRing R] (M:Ideal R) [M.IsPrime] (g:R)

/-- First localize at the point, then impose the smooth chart equation. -/
abbrev ChartRing:=
  Localization.AtPrime M ⧸ (Ideal.span {g}).map (algebraMap R (Localization.AtPrime M))

def chartMap:R →+* ChartRing M g:=
  (Ideal.Quotient.mk _).comp (algebraMap R (Localization.AtPrime M))

theorem chart_zero:chartMap M g g = 0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime M)) (Ideal.mem_span_singleton_self g))

/-- Distinct branches stay distinct in this chart, even at a crossing. -/
theorem chart_prime {«Z» :Ideal R} (hz: «Z».IsPrime) (hm: «Z» ≤ M) (hg:g ∈ «Z») :
    («Z».map (chartMap M g)).IsPrime ∧ («Z».map (chartMap M g)).comap (chartMap M g) = «Z» :=by
  let L:=Localization.AtPrime M
  let j:=algebraMap R L
  let π:=Ideal.Quotient.mk ((Ideal.span {g}).map j)
  have dis:Disjoint (M.primeCompl:Set R) («Z» :Set R):=
    Set.disjoint_compl_left_iff_subset.mpr hm
  have hj: («Z».map j).IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl L «Z» hz dis
  have hc: («Z».map j).comap j = «Z» :=
    IsLocalization.under_map_of_isPrime_disjoint M.primeCompl L hz dis
  have hk:RingHom.ker π ≤ «Z».map j:=by
    rw [show RingHom.ker π = (Ideal.span {g}).map j from Ideal.mk_ker]
    exact Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  change («Z».map (π.comp j)).IsPrime ∧ («Z».map (π.comp j)).comap (π.comp j) = «Z»
  rw [← Ideal.map_map]
  refine ⟨Ideal.map_isPrime_of_surjective (f:=π) Ideal.Quotient.mk_surjective hk,?_⟩
  rw [← Ideal.comap_comap,Ideal.comap_map_of_surjective π
    Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,sup_eq_left.mpr hk,hc]

theorem chart_order {x:R} {n:ℕ}
    (hx:chartMap M g x ∈ (M.map (chartMap M g)) ^ n) :
    algebraMap R (Localization.AtPrime M) x ∈
      (M ^ n ⊔ Ideal.span {g}).map (algebraMap R (Localization.AtPrime M)):=by
  let L:=Localization.AtPrime M
  let j:=algebraMap R L
  let π:=Ideal.Quotient.mk ((Ideal.span {g}).map j)
  change π (j x) ∈ (M.map (π.comp j)) ^ n at hx
  rw [← Ideal.map_map,← Ideal.map_pow,← Ideal.map_pow,
    ← Ideal.mem_comap,Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot,Ideal.mk_ker,← Ideal.map_sup] at hx
  exact hx

end Chart

section Factors
variable {R T:Type*} [CommRing R] [CommRing T] [IsDomain T]

/-- Produce a prime generator in a factorial chart. The other component
witnesses that the image of the first one is nonzero. -/
private theorem branch_generator [IsNoetherianRing T] [UniqueFactorizationMonoid T]
    (φ:R →+* T) {g q:R} {«Z» W:Ideal R}
    (hg:φ g = 0) (hz: (Ideal.span {g,q}).IsMinimalPrime «Z»)
    (hp: («Z».map φ).IsPrime) (hc: («Z».map φ).comap φ = «Z»)
    (hw: (W.map φ).comap φ = W) (hn: ¬ «Z» ≤ W) :
    ∃ z:T,Prime z ∧ «Z».map φ = Ideal.span {z}:=by
  have hq:q ∈ «Z» :=hz.le (Ideal.subset_span (by simp))
  have hmin: (Ideal.span {φ q}).IsMinimalPrime («Z».map φ):=by
    refine ⟨⟨hp,(Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_map_of_mem φ hq)⟩,?_⟩
    intro A hA hle
    have ha:A.IsPrime:=hA.1
    apply Ideal.map_le_iff_le_comap.mpr
    refine hz.2 ⟨ha.comap φ,?_⟩ ((Ideal.comap_mono (f:=φ) hle).trans_eq hc)
    rw [Ideal.span_insert]
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · change φ g ∈ A
      rw [hg]
      exact A.zero_mem
    · change φ q ∈ A
      exact hA.2 (Ideal.mem_span_singleton_self _)
  have nz: «Z».map φ ≠ ⊥ :=by
    intro h
    have hl: «Z».map φ ≤ W.map φ:=h.trans_le bot_le
    exact hn (hc.symm.trans_le ((Ideal.comap_mono (f:=φ) hl).trans_eq hw))
  have ht: («Z».map φ).height = 1:=
    le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin)
      (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr nz))
  obtain ⟨z,hz',hzp⟩:=Ideal.IsPrime.exists_mem_prime_of_ne_bot hp nz
  exact ⟨z,hzp,Ideal.eq_span_singleton_of_height_eq_one ht hz' hzp⟩

/-- A denominator outside the branch can still vanish at the mark.
Cancel it at the individual prime power, before taking point orders. -/
private theorem branch_power [IsNoetherianRing T] [UniqueFactorizationMonoid T]
    (φ:R →+* T) {«Z» :Ideal R} {z:T}
    (hz:Prime z) (hc: («Z».map φ).comap φ = «Z») (he: «Z».map φ = Ideal.span {z})
    {n:ℕ} {d q:R} (hd:d ∉ «Z») (hq:φ (d * q) ∈ («Z».map φ) ^ n) :
    z ^ n ∣ φ q:=by
  have nd: ¬ z ∣ φ d:=by
    intro h
    apply hd
    rw [← hc,Ideal.mem_comap,he]
    exact Ideal.mem_span_singleton.mpr h
  rw [map_mul,he,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hq
  exact (hz.irreducible.isRelPrime_iff_not_dvd.mpr nd).pow_left.dvd_of_dvd_mul_left hq

theorem order_of_two_components [IsNoetherianRing T] [UniqueFactorizationMonoid T]
    (φ:R →+* T) {M «Z» W:Ideal R} {g q d:R} {n:ℕ}
    (hg:φ g = 0) (hz: (Ideal.span {g,q}).IsMinimalPrime «Z»)
    (hw: (Ideal.span {g,q}).IsMinimalPrime W) (hne: «Z» ≠ W)
    (hzm: «Z» ≤ M) (hwm:W ≤ M)
    (zloc: («Z».map φ).IsPrime ∧ («Z».map φ).comap φ = «Z»)
    (wloc: (W.map φ).IsPrime ∧ (W.map φ).comap φ = W)
    (hdz:d ∉ «Z») (hdw:d ∉ W)
    (qz:φ (d * q) ∈ («Z».map φ) ^ n) (qw:φ (d * q) ∈ (W.map φ) ^ n) :
    φ q ∈ (M.map φ) ^ (n+n):=by
  have nzw: ¬ «Z» ≤ W:=fun h => hne (le_antisymm h (hw.2 hz.1 h))
  have nwz: ¬ W ≤ «Z» :=fun h => hne (le_antisymm (hz.2 hw.1 h) h)
  obtain ⟨a,ha,ea⟩:=branch_generator φ hg hz zloc.1 zloc.2 wloc.2 nzw
  obtain ⟨b,hb,eb⟩:=branch_generator φ hg hw wloc.1 wloc.2 zloc.2 nwz
  have hrel:IsRelPrime a b:=by
    apply ha.irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have hle:W.map φ ≤ «Z».map φ:=by
      rw [ea,eb,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
      exact h
    exact nwz (wloc.2.symm.trans_le ((Ideal.comap_mono (f:=φ) hle).trans_eq zloc.2))
  have hdvd:a ^ n * b ^ n ∣ φ q:= (hrel.pow_left.pow_right).mul_dvd
    (branch_power φ ha zloc.2 ea hdz qz) (branch_power φ hb wloc.2 eb hdw qw)
  have hma:a ∈ M.map φ:= (Ideal.span_singleton_le_iff_mem _).mp
    (ea.symm.trans_le (Ideal.map_mono hzm))
  have hmb:b ∈ M.map φ:= (Ideal.span_singleton_le_iff_mem _).mp
    (eb.symm.trans_le (Ideal.map_mono hwm))
  rw [pow_add]
  exact Ideal.mem_of_dvd _ hdvd (Ideal.mul_mem_mul
    (Ideal.pow_mem_pow hma n) (Ideal.pow_mem_pow hmb n))

end Factors

section Descent

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem jets_flat:Module.Flat NativeJets GeoJets:=by
  have h:Algebra.IsPushout GenericField NativeJets GeoField GeoJets:=inferInstance
  exact Module.Flat.isBaseChange GenericField NativeJets GeoField GeoJets h.out

private theorem descend_local {«Z» :Ideal GeoJets} [«Z».IsPrime] {J:Ideal NativeJets}
    {x:NativeJets}
    (h:algebraMap GeoJets (Localization.AtPrime «Z») (extendJets x) ∈
      (J.map extendJets).map (algebraMap GeoJets (Localization.AtPrime «Z»))) :
    ∃ s ∉ «Z».comap extendJets,s * x ∈ J:=by
  let P:= «Z».comap extendJets
  have:P.IsPrime:=Ideal.comap_isPrime extendJets «Z»
  let A:=Localization.AtPrime P
  let B:=Localization.AtPrime «Z»
  let e:A →+* B:=Localization.localRingHom P «Z» extendJets rfl
  let:Algebra A B:=e.toAlgebra
  have hext:extendJets.Flat:=by
    change (algebraMap NativeJets GeoJets).Flat
    exact RingHom.flat_algebraMap_iff.mpr jets_flat
  have:Module.Flat A B:=hext.localRingHom «Z» P rfl
  have:IsLocalHom (algebraMap A B):=
    Localization.isLocalHom_localRingHom P «Z» extendJets rfl
  have:Module.FaithfullyFlat A B:=Module.FaithfullyFlat.of_flat_of_isLocalHom
  have he (a:NativeJets):e (algebraMap NativeJets A a) = algebraMap GeoJets B (extendJets a):=
    Localization.localRingHom_to_map P «Z» extendJets rfl a
  have hj: (J.map (algebraMap NativeJets A)).map e =
      (J.map extendJets).map (algebraMap GeoJets B):=by
    rw [Ideal.map_map,Ideal.map_map]
    exact congrArg (fun f => J.map f) (RingHom.ext he)
  have ha:algebraMap NativeJets A x ∈ J.map (algebraMap NativeJets A):=by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B:=B) (J.map (algebraMap NativeJets A))]
    change e (algebraMap NativeJets A x) ∈ (J.map (algebraMap NativeJets A)).map e
    rw [he,hj]
    exact h
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A J x).mp ha

open scoped TensorProduct

private theorem flat_cancel {R S:Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {P:Ideal R} [P.IsPrime]
    {d:R} (hd:d ∉ P) {y:S}
    (h:algebraMap R S d * y ∈ P.map (algebraMap R S)) :
    y ∈ P.map (algebraMap R S):=by
  let J:=P.map (algebraMap R S)
  let e:=Algebra.TensorProduct.quotIdealMapEquivTensorQuot S P
  have he (z:S):e (Ideal.Quotient.mk J z) = z ⊗ₜ[R] (1:R ⧸ P):=
    e.commutes z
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

/-- If the generic local extension is already the maximal ideal, one
branch suffices globally. For s outside that branch, lying over supplies
a native denominator in the ideal obtained by adding s. -/
theorem eq_of_unique_branch {P:Ideal NativeJets} {«Z» :Ideal GeoJets}
    (hp:P.IsPrime) (over: «Z».comap extendJets = P)
    (localEq: ∀ y ∈ «Z»,∃ s ∉ «Z»,s * y ∈ P.map extendJets)
    (uniq: ∀ W:Ideal GeoJets,W.IsPrime → W.comap extendJets = P → W = «Z») :
    P.map extendJets = «Z» :=by
  have:Algebra.IsIntegral NativeJets GeoJets:=integral_jets
  have:Module.Flat NativeJets GeoJets:=jets_flat
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr over.ge) ?_
  intro y hy
  obtain ⟨s,hs,hsy⟩:=localEq y hy
  let J:=P.map extendJets
  by_contra bad
  have hle: (J ⊔ Ideal.span {s}).comap extendJets ≤ P:=by
    intro d hd
    by_contra hdp
    apply bad
    change y ∈ P.map (algebraMap NativeJets GeoJets)
    apply flat_cancel (P:=P) (S:=GeoJets) (y:=y) hdp
    change extendJets d * y ∈ J
    change extendJets d ∈ J ⊔ Ideal.span {s} at hd
    obtain ⟨a,ha,b,hb,he⟩:=Submodule.mem_sup.mp hd
    obtain ⟨v,rfl⟩:=Ideal.mem_span_singleton'.mp hb
    rw [← he,add_mul,mul_assoc]
    exact J.add_mem (J.mul_mem_right _ ha) (J.mul_mem_left _ hsy)
  change (J ⊔ Ideal.span {s}).under NativeJets ≤ P at hle
  obtain ⟨V,hV,hv,hvp⟩:=Ideal.exists_ideal_over_prime_of_isIntegral
    P (J ⊔ Ideal.span {s}) hle
  change V.comap extendJets = P at hvp
  have hsv:s ∈ V:=hV (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  exact hs ((uniq V hv hvp).le hsv)

end Descent

private theorem mark_prime (S:Polynomial Geom): (markIdeal S).IsPrime:=
  RingHom.ker_isPrime (evalGeneric S)

attribute [local instance] mark_prime

abbrev MarkChart (g:NativeJets) (S:Polynomial Geom):=
  ChartRing (markIdeal S) (extendJets g)

/-- The usual point order modulo the equation of the chart. -/
def contact (M:Ideal NativeJets) (g:NativeJets) (n:ℕ):Ideal NativeJets:=
  M ^ n ⊔ Ideal.span {g}

theorem native_order {S:Polynomial Geom} {g x:NativeJets} {n:ℕ}
    (h:chartMap (markIdeal S) (extendJets g) (extendJets x) ∈
      ((markIdeal S).map (chartMap (markIdeal S) (extendJets g))) ^ n) :
    x ∈ contact (nativeMark S) g n:=by
  let I:=contact (nativeMark S) g n
  have he:I.map extendJets = (markIdeal S) ^ n ⊔ Ideal.span {extendJets g}:=by
    dsimp only [I,contact]
    rw [Ideal.map_sup,Ideal.map_pow,mark_map,
      Ideal.map_span,Set.image_singleton]
  have hm:=chart_order (markIdeal S) (extendJets g) (x:=extendJets x) (n:=n) h
  rw [← he] at hm
  obtain ⟨s,hs,hsx⟩:=descend_local («Z» :=markIdeal S) (J:=I) (x:=x) hm
  rw [mark_comap] at hs
  have: (nativeMark S).IsMaximal:=nativeMark_maximal S
  have hu:IsUnit (Ideal.Quotient.mk I s):=
    (Ideal.Quotient.isUnit_mk_pow_of_notMem (I:=nativeMark S) (n:=n) hs).map
      (Ideal.Quotient.factor (show nativeMark S ^ n ≤ I from le_sup_left))
  change x ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hu.mul_left_cancel
  rw [← map_mul,mul_zero,Ideal.Quotient.eq_zero_iff_mem]
  exact hsx

private theorem map_contact {R T:Type*} [CommRing R] [CommRing T] (f:R →+* T)
    {P:Ideal R} {V:Ideal T} {g a:R} {n:ℕ}
    (hg:f g = 0) (hle:P.map f ≤ V) (ha:a ∈ P ^ n ⊔ Ideal.span {g}) :
    f a ∈ V ^ n:=by
  have h:=Ideal.mem_map_of_mem f ha
  rw [Ideal.map_sup,Ideal.map_pow,Ideal.map_span,Set.image_singleton,hg,
    Ideal.span_singleton_zero,sup_bot_eq] at h
  exact (Ideal.pow_right_mono hle n) h

/-- Native symbolic order alone suffices for the doubled point order.
Only one branch is required to contain the assigned mark. -/
theorem split_order {P:Ideal NativeJets} {«Z» W:Ideal GeoJets}
    {g q:NativeJets} {n:ℕ} {S:Polynomial Geom}
    [IsDomain (MarkChart g S)] [UniqueFactorizationMonoid (MarkChart g S)]
    (hP: (Ideal.span {g,q}).IsMinimalPrime P)
    (hz: «Z».IsPrime) (hw:W.IsPrime) (hZ: «Z».comap extendJets = P)
    (hW:W.comap extendJets = P) (hne: «Z» ≠ W)
    (hmark: «Z» ≤ markIdeal S) (ord: ∃ d ∉ P,d * q ∈ contact P g n) :
    q ∈ contact (nativeMark S) g (n+n):=by
  let φ:=chartMap (markIdeal S) (extendJets g)
  have hg:φ (extendJets g) = 0:=chart_zero (markIdeal S) (extendJets g)
  have hwm:=assigned_branch (hZ.trans hW.symm) hmark
  have mz:=lift_minimal hP hz hZ
  have mw:=lift_minimal hP hw hW
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at mz mw
  obtain ⟨d,hd,hdq⟩:=ord
  unfold contact at hdq
  have transfer (V:Ideal GeoJets) (hv:V.comap extendJets = P) :
      φ (extendJets d * extendJets q) ∈ (V.map φ) ^ n:=by
    have hle:P.map extendJets ≤ V:=Ideal.map_le_iff_le_comap.mpr hv.ge
    have hmap:P.map (φ.comp extendJets) ≤ V.map φ:=by
      rw [← Ideal.map_map]
      exact Ideal.map_mono hle
    rw [← map_mul]
    exact map_contact (φ.comp extendJets) (g:=g) (a:=d * q) (n:=n) hg hmap hdq
  have hgZ:extendJets g ∈ «Z» :=mz.le (Ideal.subset_span (by simp))
  have hgW:extendJets g ∈ W:=mw.le (Ideal.subset_span (by simp))
  have hz' :extendJets d ∉ «Z» :=fun h => hd (hZ.le (show d ∈ «Z».comap extendJets from h))
  have hw' :extendJets d ∉ W:=fun h => hd (hW.le (show d ∈ W.comap extendJets from h))
  exact native_order (S:=S) (g:=g) (x:=q) (n:=n+n)
    (order_of_two_components (T:=MarkChart g S) φ (d:=extendJets d) (n:=n)
      hg mz mw hne hmark hwm
      (chart_prime (markIdeal S) (extendJets g) hz hmark hgZ)
      (chart_prime (markIdeal S) (extendJets g) hw hwm hgW)
      hz' hw' (transfer «Z» hZ) (transfer W hW))

section Differentiation
abbrev JetDerivation:=Derivation GenericField NativeJets NativeJets

/-- The numerator of the implicit partial in direction i. No inversion
or extension of the physical derivative to the algebraic closure is used. -/
def tangent (g:NativeJets) (i:Fin 4):JetDerivation:=
  (pderiv 3 g) • (pderiv i:JetDerivation) - (pderiv i g) • (pderiv 3:JetDerivation)

theorem tangent_apply (g:NativeJets) (i:Fin 4) (x:NativeJets) :
    tangent g i x = pderiv 3 g * pderiv i x - pderiv i g * pderiv 3 x:=by
  simp only [tangent,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]

theorem tangent_chart (g:NativeJets) (i:Fin 4):tangent g i g = 0:=by
  rw [tangent_apply,mul_comm,sub_self]

private theorem deriv_power {k R:Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D:Derivation k R R) (M:Ideal R) (r:ℕ) :
    ∀ x ∈ M ^ (r+1),D x ∈ M ^ r:=by
  induction r with
  | zero => intro x _; simp [Ideal.one_eq_top]
  | succ r ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [D.leibniz,smul_eq_mul,smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ ha
      · rw [pow_succ,mul_comm b]
        exact Ideal.mul_mem_mul (ih a ha) hb
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb

theorem deriv_contact (D:JetDerivation) {M:Ideal NativeJets} {g x:NativeJets}
    (hg:D g = 0) {r:ℕ} (hx:x ∈ contact M g (r+1)) :
    D x ∈ contact M g r:=by
  unfold contact at hx ⊢
  obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx
  obtain ⟨u,rfl⟩:=Ideal.mem_span_singleton.mp hb
  rw [map_add,D.leibniz,hg,smul_zero,add_zero,smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (deriv_power D M r a ha))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))

theorem iterate_contact (D:JetDerivation) {M:Ideal NativeJets} {g x:NativeJets}
    (hg:D g = 0) (n r:ℕ) (hx:x ∈ contact M g (r+n)) :
    (D^[n]) x ∈ contact M g r:=by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (deriv_contact D hg hx)

/-- A local equation with a parameter t and unit coefficients at the
native prime. Neither coefficient is required to be a unit at the mark. -/
def ParameterForm (P:Ideal NativeJets) (g t q:NativeJets) (n:ℕ):Prop:=
  ∃ d u b:NativeJets,d ∉ P ∧ u ∉ P ∧ d * q = b * g + u * t ^ n

variable {P:Ideal NativeJets} {g t q:NativeJets} {n:ℕ}

theorem ParameterForm.order (h:ParameterForm P g t q n) (ht:t ∈ P) :
    ∃ d ∉ P,d * q ∈ contact P g n:=by
  obtain ⟨d,u,b,hd,_,he⟩:=h
  refine ⟨d,hd,?_⟩
  rw [he,contact]
  exact Ideal.add_mem _
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)))
    (Ideal.mem_sup_left (Ideal.mul_mem_left _ u (Ideal.pow_mem_pow ht n)))

private theorem cast_avoids (hp:P.IsPrime) {k:ℕ} (hk:0 < k) (hlt:k < K1.p) :
    (k:NativeJets) ∉ P:=by
  let c:K1.K →+* NativeJets:=
    C.comp ((algebraMap (Polynomial Geom) GenericField).comp (Polynomial.C.comp embed))
  let ρ:= (Ideal.Quotient.mk P).comp c
  intro h
  have hz:ρ (k:K1.K) = ρ 0:=by
    rw [map_zero,map_natCast]
    simpa only [map_natCast] using
      (show Ideal.Quotient.mk P (k:NativeJets) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hk ((CharP.cast_eq_zero_iff K1.K K1.p k).mp
    (ρ.injective hz)))

/-- Differentiate d*q, then eliminate q again. This squares the denominator
in the witness only. The actual test is the unscaled derivative D q. -/
private theorem ParameterForm.step (h:ParameterForm P g t q (n+1))
    (hp:P.IsPrime) (hn:n+1 < K1.p) (D:JetDerivation)
    (hg:D g = 0) (ht:t ∈ P) (hdt:D t ∉ P) :
    ParameterForm P g t (D q) n:=by
  obtain ⟨d,u,b,hd,hu,he⟩:=h
  have mul_out {a b:NativeJets} (ha:a ∉ P) (hb:b ∉ P):a * b ∉ P:=
    fun hm => hb ((hp.mem_or_mem hm).resolve_left ha)
  let v:=d * u * ((n+1:ℕ):NativeJets) * D t
  have hv:v ∉ P:=mul_out (mul_out (mul_out hd hu) (cast_avoids hp (Nat.succ_pos n) hn)) hdt
  let w:=d * D u - D d * u
  refine ⟨d*d,v + t*w,d * D b - D d * b,mul_out hd hd,?_,?_⟩
  · intro hm
    exact hv (by simpa only [add_sub_cancel_right] using P.sub_mem hm (P.mul_mem_right w ht))
  · calc
      d*d * D q = d * D (d*q) - D d * (d*q):=by
        rw [D.leibniz,smul_eq_mul,smul_eq_mul]
        ring
      _ = _:=by
        rw [he,map_add,D.leibniz,D.leibniz,D.leibniz_pow,hg]
        simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ t n,v,w]
        ring

theorem ParameterForm.proper (h:ParameterForm P g t q n) (hp:P.IsPrime)
    (hn:n < K1.p) (D:JetDerivation) (hg:D g = 0)
    (hgp:g ∈ P) (ht:t ∈ P) (hdt:D t ∉ P) :
    (D^[n]) q ∉ P:=by
  induction n generalizing q with
  | zero =>
    obtain ⟨d,u,b,_,hu,he⟩:=h
    rw [pow_zero,mul_one] at he
    intro hq
    have hm:d * q ∈ P:=P.mul_mem_left d hq
    rw [he] at hm
    exact hu (by simpa only [add_sub_cancel_left] using P.sub_mem hm (P.mul_mem_left b hgp))
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (h.step hp hn D hg ht hdt) (Nat.lt_trans (Nat.lt_succ_self n) hn)

end Differentiation

section NativeLength
open IsLocalRing

private abbrev localizedLength {R:Type*} [CommRing R] (P:Ideal R) [P.IsPrime]
    (I:Ideal R):ℕ∞ :=
  Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))

private theorem pair_coheight {R:Type*} [CommRing R] (P:Ideal R) [P.IsPrime]
    (a b:R) :
    Order.coheight (Ideal.span {algebraMap R (Localization.AtPrime P) a,
      algebraMap R (Localization.AtPrime P) b}) =
      localizedLength P (Ideal.span {a,b}):=by
  rw [localizedLength,Module.length_quotient,Ideal.map_span,Set.image_insert_eq,
    Set.image_singleton]

/-- The native analogue of cycleLength, before choosing a geometric branch. -/
def pairLength (P:Ideal NativeJets) (hp:P.IsPrime) (g q:NativeJets):ℕ∞ :=
  @localizedLength NativeJets _ P hp (Ideal.span {g,q})

variable {P:Ideal NativeJets} {g q:NativeJets}

private theorem local_first_order {k:Type} [Field k] {P:Ideal (MvPolynomial (Fin 4) k)}
    {g:MvPolynomial (Fin 4) k} (hp:P.IsPrime) (hg:g ∈ P)
    (hs:pderiv 3 g ∉ P) :
    algebraMap (MvPolynomial (Fin 4) k) (Localization.AtPrime P) g ∉
      maximalIdeal (Localization.AtPrime P) ^ 2:=by
  let L:=Localization.AtPrime P
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L,← Ideal.map_pow]
  intro hm
  obtain ⟨s,hsp,hsg⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
    P.primeCompl L (P ^ 2) g).mp hm
  have hd:=deriv_power (pderiv 3) P 1 _ hsg
  rw [pow_one,MvPolynomial.pderiv_mul] at hd
  exact hs ((hp.mem_or_mem ((P.add_mem_iff_right (P.mul_mem_left _ hg)).mp hd)).resolve_left hsp)

/-- The domain instance needed at a mark follows from its separant test. -/
theorem mark_domain {S:Polynomial Geom} (hg:extendJets g ∈ markIdeal S)
    (hs:pderiv 3 (extendJets g) ∉ markIdeal S):IsDomain (MarkChart g S):=by
  let M:=markIdeal S
  let L:=Localization.AtPrime M
  let j:=algebraMap GeoJets L
  let f:=j (extendJets g)
  have:UniqueFactorizationMonoid L:=
    UniqueFactorizationMonoid.of_isLocalization M.primeCompl L
  have hm:f ∈ maximalIdeal L:=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L M _).mpr hg
  have hf:f ∉ maximalIdeal L ^ 2:=local_first_order (mark_prime S) hg hs
  have hn:f ≠ 0:=fun h => hf (h.symm ▸ (maximalIdeal L ^ 2).zero_mem)
  have hirr:Irreducible f:=by
    refine ⟨hm,fun a b he => ?_⟩
    by_contra! h
    apply hf
    rw [he,pow_two]
    exact Ideal.mul_mem_mul h.1 h.2
  have: ((Ideal.span {extendJets g}).map j).IsPrime:=by
    rw [Ideal.map_span,Set.image_singleton]
    exact (Ideal.span_singleton_prime hn).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
  change IsDomain (L ⧸ (Ideal.span {extendJets g}).map j)
  infer_instance

/-- The denominator of the parameter occurs to the nth power, while
the denominator of the coefficient occurs just once. -/
private theorem scale_local_power {R L:Type*} [CommRing R] [CommRing L]
    (j:R →+* L) {t a u c:R} {T U:L}
    (ht:T * j a = j t) (hu:U * j c = j u) (q:R) (n:ℕ) :
    j (c * a ^ n * q - u * t ^ n) = j (c * a ^ n) * (j q - U * T ^ n):=by
  simp only [map_sub,map_mul,map_pow,← ht,← hu,mul_pow,mul_sub]
  rw [mul_mul_mul_comm U (j c) (T ^ n) (j a ^ n),mul_comm (U * T ^ n)]

/-- Clear the parameter and its coefficient in the same equation.
The numerator of the parameter still generates together with g locally. -/
private theorem clear_local_order {R:Type*} [CommRing R] (I:Ideal R) [I.IsPrime]
    {g q:R} {n:ℕ} {T U:Localization.AtPrime I}
    (hgen:maximalIdeal (Localization.AtPrime I) =
      Ideal.span {algebraMap R (Localization.AtPrime I) g,T})
    (hU:IsUnit U)
    (hform:algebraMap R (Localization.AtPrime I) q - U * T ^ n ∈
      Ideal.span {algebraMap R (Localization.AtPrime I) g}) :
    ∃ t ∈ I,(∀ x ∈ I,∃ s ∉ I,s * x ∈ Ideal.span {g,t}) ∧
      ∃ d u b:R,d ∉ I ∧ u ∉ I ∧ d * q = b * g + u * t ^ n:=by
  let L:=Localization.AtPrime I
  let j:=algebraMap R L
  change maximalIdeal L = Ideal.span {j g,T} at hgen
  change j q - U * T ^ n ∈ Ideal.span {j g} at hform
  have mem (x:R):j x ∈ maximalIdeal L ↔ x ∈ I:=
    IsLocalization.AtPrime.to_map_mem_maximal_iff L I x
  have unit (x:R):IsUnit (j x) ↔ x ∉ I:=
    IsLocalization.AtPrime.isUnit_to_map_iff L I x
  have fraction (z:L): ∃ x a:R,a ∉ I ∧ z * j a = j x:=by
    obtain ⟨⟨x,a⟩,he⟩:=IsLocalization.surj I.primeCompl z
    exact ⟨x,a.val,a.property,he⟩
  obtain ⟨t,a,ha,ht⟩:=fraction T
  have ha' := (unit a).mpr ha
  have hpair: (Ideal.span {g,t}).map j = maximalIdeal L:=by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,← ht,hgen]
    simp only [Ideal.span_insert,Ideal.span_singleton_mul_right_unit ha'] <;> rfl
  have htI:t ∈ I:=by
    have ht' :t ∈ Ideal.span {g,t}:=Ideal.subset_span (by simp)
    exact (mem t).mp (hpair.le (Ideal.mem_map_of_mem j ht'))
  refine ⟨t,htI,?_,?_⟩
  · intro x hx
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl L
      (Ideal.span {g,t}) x).mp (hpair.ge ((mem x).mpr hx))
  · obtain ⟨u,c,hc,hu⟩:=fraction U
    have hc' := (unit c).mpr hc
    let d:=c * a ^ n
    have hd:IsUnit (j d):=by
      change IsUnit (j (c * a ^ n))
      rw [map_mul,map_pow]
      exact hc'.mul (ha'.pow n)
    have he:j (d * q - u * t ^ n) = j d * (j q - U * T ^ n):=
      scale_local_power j ht hu q n
    have hf:j (d * q - u * t ^ n) ∈ (Ideal.span {g}).map j:=by
      rw [he,Ideal.map_span,Set.image_singleton]
      exact Ideal.mul_mem_left _ _ hform
    obtain ⟨s,hs,hmul⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
      I.primeCompl L (Ideal.span {g}) (d * q - u * t ^ n)).mp hf
    obtain ⟨b,hb⟩:=Ideal.mem_span_singleton'.mp hmul
    have hs' := (unit s).mpr hs
    refine ⟨s * d,s * u,b,(unit (s * d)).mp ?_,(unit (s * u)).mp ?_,?_⟩
    · rw [map_mul]
      exact hs'.mul hd
    · rw [map_mul,← hu]
      exact hs'.mul (hU.mul hc')
    · rw [hb,mul_sub,← mul_assoc s d q,← mul_assoc s u (t ^ n),sub_add_cancel]

private theorem polynomial_order {k:Type} [Field k]
    {I:Ideal (MvPolynomial (Fin 4) k)} {g q:MvPolynomial (Fin 4) k}
    (hi:I.IsPrime) (hg:g ∈ I) (hq:q ∈ I)
    (hrel:IsRelPrime g q) (hs:pderiv 3 g ∉ I)
    {n:ℕ} (hlen:localizedLength I (Ideal.span {g,q}) = (n:ℕ∞)) :
    ∃ t ∈ I,(∀ x ∈ I,∃ s ∉ I,s * x ∈ Ideal.span {g,t}) ∧
      ∃ d u b:MvPolynomial (Fin 4) k,d ∉ I ∧ u ∉ I ∧ d * q = b * g + u * t ^ n:=by
  let L:=Localization.AtPrime I
  let j:=algebraMap (MvPolynomial (Fin 4) k) L
  have mem (x:MvPolynomial (Fin 4) k):j x ∈ maximalIdeal L ↔ x ∈ I:=
    IsLocalization.AtPrime.to_map_mem_maximal_iff L I x
  have proper:j q ∉ Ideal.span {j g}:=by
    intro h
    have hm:j q ∈ (Ideal.span {g}).map j:=by
      rw [Ideal.map_span,Set.image_singleton]
      exact h
    obtain ⟨s,hout,hsq⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
      I.primeCompl L (Ideal.span {g}) q).mp hm
    change s ∉ I at hout
    exact hout (I.mem_of_dvd (hrel.dvd_of_dvd_mul_right (Ideal.mem_span_singleton.mp hsq)) hg)
  have len:Order.coheight (Ideal.span ({j g,j q}:Set L)) = (n:ℕ∞):=
    (pair_coheight I g q).trans hlen
  have hreg:IsRegularLocalRing L:=IsRegularRing.isRegularLocalRing_localization I
  have hufd:UniqueFactorizationMonoid L:=
    UniqueFactorizationMonoid.of_isLocalization I.primeCompl L
  have hdom:IsDomain L:=inferInstance
  obtain ⟨T,U,hgen,hU,hform⟩:= @K1_13_6_1_3_2.local_order L inferInstance
    hdom hreg hufd (j g) (j q) n ((mem g).mpr hg) ((mem q).mpr hq)
    (local_first_order hi hg hs) proper len
  exact clear_local_order I (g:=g) (q:=q) (n:=n) (T:=T) (U:=U) hgen hU hform

/-- If the derivation killed the second generator modulo the prime,
it would kill every element of the prime modulo that prime. -/
private theorem transverse_of_generators {k R:Type*} [CommRing k] [CommRing R]
    [Algebra k R] {I:Ideal R} {g t:R} (hi:I.IsPrime) (hg:g ∈ I) (ht:t ∈ I)
    (gen: ∀ x ∈ I,∃ s ∉ I,s * x ∈ Ideal.span {g,t})
    (D:Derivation k R R) (hdg:D g = 0) (hd: ∃ x ∈ I,D x ∉ I):D t ∉ I:=by
  intro bad
  obtain ⟨x,hx,hdx⟩:=hd
  obtain ⟨s,hs,hsx⟩:=gen x hx
  obtain ⟨r,v,he⟩:=Ideal.mem_span_pair.mp hsx
  have dh:D (s * x) ∈ I:=by
    rw [← he,map_add,D.leibniz,D.leibniz,hdg,smul_zero,zero_add]
    simp only [smul_eq_mul]
    exact I.add_mem (I.mul_mem_right (D r) hg)
      (I.add_mem (I.mul_mem_left v bad) (I.mul_mem_right (D v) ht))
  rw [D.leibniz,smul_eq_mul,smul_eq_mul] at dh
  have hm:s * D x ∈ I:= (I.add_mem_iff_left (I.mul_mem_right _ hx)).mp dh
  exact hdx ((hi.mem_or_mem hm).resolve_left hs)

/-- Clearing the local generator gives a transverse native parameter.
The direction need only be nonzero on one element of P. -/
theorem parameter_of_length (hp:P.IsPrime) (hg:g ∈ P) (hq:q ∈ P)
    (hrel:IsRelPrime g q) (hs:pderiv 3 g ∉ P)
    {n:ℕ} (hlen:pairLength P hp g q = (n:ℕ∞))
    (D:JetDerivation) (hdg:D g = 0) (hd: ∃ x ∈ P,D x ∉ P) :
    ∃ t ∈ P,D t ∉ P ∧ ParameterForm P g t q n:=by
  change localizedLength P (Ideal.span {g,q}) = (n:ℕ∞) at hlen
  obtain ⟨t,ht,gen,form⟩:=polynomial_order (k:=GenericField) (I:=P)
    (g:=g) (q:=q) (n:=n) hp hg hq hrel hs hlen
  exact ⟨t,ht,transverse_of_generators (k:=GenericField) (R:=NativeJets)
    hp hg ht gen D hdg hd,form⟩

end NativeLength

/-- The same bound covers both total degree and jet index. Each iteration
costs at most one copy of the cap on g. -/
theorem tangent_weight (g q:NativeJets) (i:Fin 4) (n:ℕ) (w:Fin 4 → ℕ) :
    weightedTotalDegree w ((tangent g i)^[n] q) ≤
      weightedTotalDegree w q + n * weightedTotalDegree w g:=by
  have pd (x:NativeJets) (k:Fin 4) :
      weightedTotalDegree w (pderiv k x) ≤ weightedTotalDegree w x:=
    (weightedTotalDegree_pderiv_le_sub w k x).trans (Nat.sub_le _ _)
  have step (x:NativeJets):weightedTotalDegree w (tangent g i x) ≤
      weightedTotalDegree w g + weightedTotalDegree w x:=by
    rw [tangent_apply]
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.sub_mem
    · exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
        ((weightedTotalDegree_mul_le w _ _).trans (Nat.add_le_add (pd g 3) (pd x i)))
    · exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
        ((weightedTotalDegree_mul_le w _ _).trans (Nat.add_le_add (pd g i) (pd x 3)))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    exact (step ((tangent g i)^[n] q)).trans (by omega)

/-- A single native polynomial works for all rational marks assigned to Z.
The geometric local ring must be factorial only at the marks being used. -/
structure SplitCut (P:Ideal NativeJets) («Z» :Ideal GeoJets)
    (g q:NativeJets) (n:ℕ) (r:NativeJets):Prop where
  proper:r ∉ P
  weight: ∀ w:Fin 4 → ℕ,weightedTotalDegree w r ≤
    weightedTotalDegree w q + n * weightedTotalDegree w g
  assigned: ∀ (S:Polynomial Geom) [IsDomain (MarkChart g S)]
    [UniqueFactorizationMonoid (MarkChart g S)],«Z» ≤ markIdeal S →
      r ∈ contact (nativeMark S) g n

section Assignment
variable {P:Ideal NativeJets} {«Z» W:Ideal GeoJets} {g q r:NativeJets} {n:ℕ}

/-- The cutter is also proper on the chosen geometric branch, and there
its point order can be used directly in the quotient by that branch. -/
theorem SplitCut.geometric (h:SplitCut P «Z» g q n r)
    (over: «Z».comap extendJets = P) (hg:g ∈ P)
    {S:Polynomial Geom} [IsDomain (MarkChart g S)]
    [UniqueFactorizationMonoid (MarkChart g S)] (hm: «Z» ≤ markIdeal S) :
    extendJets r ∉ «Z» ∧ extendJets r ∈ markIdeal S ^ n ⊔ «Z» :=by
  have hp:P.map extendJets ≤ «Z» :=Ideal.map_le_iff_le_comap.mpr over.ge
  have hs:Ideal.span {g} ≤ P:= (Ideal.span_singleton_le_iff_mem _).mpr hg
  have hr:=Ideal.mem_map_of_mem extendJets (h.assigned S hm)
  rw [contact,Ideal.map_sup,Ideal.map_pow,mark_map] at hr
  have hle:markIdeal S ^ n ⊔ (Ideal.span {g}).map extendJets ≤ markIdeal S ^ n ⊔ «Z» :=
    sup_le_sup le_rfl ((Ideal.map_mono hs).trans hp)
  exact ⟨fun he => h.proper (over.le (show r ∈ «Z».comap extendJets from he)),hle hr⟩

/-- Removal on either positive-top chart. For the singular stratum, use
the predecessor as g and its own pair length with q. -/
theorem split_cut (hP: (Ideal.span {g,q}).IsMinimalPrime P)
    (hrel:IsRelPrime g q) (hs:pderiv 3 g ∉ P)
    (hlen:pairLength P hP.isPrime g q = (n:ℕ∞)) (hn:n < K1.p)
    (i:Fin 4) (hdir: ∃ x ∈ P,tangent g i x ∉ P)
    (hz: «Z».IsPrime) (hw:W.IsPrime) (hZ: «Z».comap extendJets = P)
    (hW:W.comap extendJets = P) (hne: «Z» ≠ W) :
    SplitCut P «Z» g q n ((tangent g i)^[n] q):=by
  have hg:g ∈ P:=hP.le (Ideal.subset_span (by simp))
  have hq:q ∈ P:=hP.le (Ideal.subset_span (by simp))
  obtain ⟨t,ht,hdt,form⟩:=parameter_of_length hP.isPrime hg hq hrel hs hlen
    (tangent g i) (tangent_chart g i) hdir
  refine ⟨form.proper hP.isPrime hn (tangent g i) (tangent_chart g i) hg ht hdt,
    tangent_weight g q i n,?_⟩
  intro S hdom hfac hmark
  exact iterate_contact (tangent g i) (tangent_chart g i) n n
    (split_order (S:=S) (g:=g) (q:=q) (n:=n) hP hz hw hZ hW hne hmark (form.order ht))

open IsLocalRing

private theorem finite_pair {I:Ideal GeoJets} (hz:I.IsMinimalPrime «Z») :
    cycleLength I «Z» hz.isPrime ≠ ⊤ :=by
  have: «Z».IsPrime:=hz.isPrime
  let L:=Localization.AtPrime «Z»
  let J:=I.map (algebraMap GeoJets L)
  have hm:maximalIdeal L ∈ J.minimalPrimes:=by
    dsimp only [J]
    rw [IsLocalization.minimalPrimes_map «Z».primeCompl L,Set.mem_preimage,
      IsLocalization.AtPrime.under_maximalIdeal L «Z»]
    exact hz
  have:IsArtinianRing (L ⧸ J):=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J hm
  change Module.length L (L ⧸ J) ≠ ⊤
  exact Module.length_ne_top_iff.mpr (isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_quotient J,isArtinian_of_surjective_algebraMap
      (Ideal.Quotient.mk_surjective (I:=J))⟩)

/-- Modulo the first generator, a nonzero linear term forces the
coefficient of the second generator to be a unit. -/
private theorem replace_parameter {L:Type*} [CommRing L] [IsLocalRing L]
    {f t x:L} (hgen:maximalIdeal L = Ideal.span {f,t})
    (hx:x ∈ maximalIdeal L) (hfirst:x ∉ maximalIdeal L ^ 2 ⊔ Ideal.span {f}) :
    maximalIdeal L ≤ Ideal.span {f,x}:=by
  have ht:t ∈ maximalIdeal L:=by
    rw [hgen]
    exact Ideal.subset_span (by simp)
  rw [hgen] at hx
  obtain ⟨a,b,he⟩:=Ideal.mem_span_pair.mp hx
  have hu:IsUnit b:=by
    by_contra hb
    have hbt:b * t ∈ maximalIdeal L ^ 2:=by
      rw [pow_two]
      exact Ideal.mul_mem_mul (show b ∈ maximalIdeal L from hb) ht
    apply hfirst
    rw [← he]
    have haf:a * f ∈ Ideal.span {f}:=Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self f)
    exact Ideal.add_mem _ (Ideal.mem_sup_right haf) (Ideal.mem_sup_left hbt)
  let I:Ideal L:=Ideal.span {f,x}
  have hf:f ∈ I:=Ideal.subset_span (by simp)
  have hsum:a * f + b * t ∈ I:=by
    rw [he]
    exact Ideal.subset_span (by simp)
  have hbt:b * t ∈ I:= (I.add_mem_iff_right (I.mul_mem_left a hf)).mp hsum
  have ht' :t ∈ I:=by
    obtain ⟨u,rfl⟩:=hu
    simpa only [← mul_assoc,Units.inv_mul,one_mul] using
      I.mul_mem_left ((u⁻¹:Lˣ):L) hbt
  rw [hgen]
  exact Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨hf,Set.singleton_subset_iff.mpr ht'⟩)

/-- At the generic geometric point the transverse test x replaces the
second parameter. This uses no comparison between branch and native lengths. -/
private theorem local_generators {G Q x:GeoJets}
    (hz: (Ideal.span {G,Q}).IsMinimalPrime «Z»)
    (hs:pderiv 3 G ∉ «Z») (D:Derivation GeoField GeoJets GeoJets)
    (hg:D G = 0) (hx:x ∈ «Z») (hdx:D x ∉ «Z»)
    (hq:letI:=hz.isPrime
          let j:=algebraMap GeoJets (Localization.AtPrime «Z»)
          j Q ∉ Ideal.span {j G}) :
    ∀ y ∈ «Z»,∃ s ∉ «Z»,s * y ∈ Ideal.span {G,x}:=by
  have: «Z».IsPrime:=hz.isPrime
  let L:=Localization.AtPrime «Z»
  let j:=algebraMap GeoJets L
  let m:=maximalIdeal L
  have:IsRegularLocalRing L:=IsRegularRing.isRegularLocalRing_localization «Z»
  have:UniqueFactorizationMonoid L:=
    UniqueFactorizationMonoid.of_isLocalization «Z».primeCompl L
  have mem (a:GeoJets):j a ∈ m ↔ a ∈ «Z» :=
    IsLocalization.AtPrime.to_map_mem_maximal_iff L «Z» _
  have hG:G ∈ «Z» :=hz.le (Ideal.subset_span (by simp))
  have hQ:Q ∈ «Z» :=hz.le (Ideal.subset_span (by simp))
  let v:= (cycleLength (Ideal.span {G,Q}) «Z» hz.isPrime).toNat
  have hlen:localizedLength «Z» (Ideal.span {G,Q}) = (v:ℕ∞):=
    (ENat.natCast_toNat (finite_pair hz)).symm
  have len:Order.coheight (Ideal.span ({j G,j Q}:Set L)) = (v:ℕ∞):=
    (pair_coheight «Z» G Q).trans hlen
  change j Q ∉ Ideal.span {j G} at hq
  obtain ⟨T,_,hgen,_,_⟩:=K1_13_6_1_3_2.local_order
    (A:=L) (f:=j G) (q:=j Q) (v:=v)
    ((mem G).mpr hG) ((mem Q).mpr hQ) (local_first_order hz.isPrime hG hs) hq len
  have hfirst:j x ∉ m ^ 2 ⊔ Ideal.span {j G}:=by
    intro h
    have ha:j x ∈ («Z» ^ 2 ⊔ Ideal.span {G}).map j:=by
      have hm: «Z».map j = m:=IsLocalization.AtPrime.map_eq_maximalIdeal «Z» L
      rw [Ideal.map_sup,Ideal.map_pow,Ideal.map_span,Set.image_singleton,hm]
      exact h
    obtain ⟨s,hsz,hsx⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
      «Z».primeCompl L _ x).mp ha
    obtain ⟨p,hp,b,hb,he⟩:=Submodule.mem_sup.mp hsx
    obtain ⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hb
    have hd:D (s*x) ∈ «Z» :=by
      rw [← he,map_add,D.leibniz,hg,smul_zero,add_zero,smul_eq_mul]
      exact «Z».add_mem (by simpa only [pow_one] using deriv_power D «Z» 1 p hp)
        («Z».mul_mem_right _ hG)
    rw [D.leibniz,smul_eq_mul,smul_eq_mul] at hd
    exact hdx ((hz.isPrime.mem_or_mem ((«Z».add_mem_iff_left («Z».mul_mem_right _ hx)).mp hd)).resolve_left hsz)
  have hle:m ≤ Ideal.span {j G,j x}:=
    replace_parameter hgen ((mem x).mpr hx) hfirst
  intro y hy
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff «Z».primeCompl L
    (Ideal.span {G,x}) y).mp
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  exact hle ((mem y).mpr hy)

theorem branch_local_eq (hP: (Ideal.span {g,q}).IsMinimalPrime P)
    (hrel:IsRelPrime g q) (hs:pderiv 3 g ∉ P)
    (i:Fin 4) (hdir: ∃ x ∈ P,tangent g i x ∉ P)
    (hz: «Z».IsPrime) (hZ: «Z».comap extendJets = P) :
    ∀ y ∈ «Z»,∃ s ∉ «Z»,s * y ∈ P.map extendJets:=by
  obtain ⟨x,hx,hdx⟩:=hdir
  have hg:g ∈ P:=hP.le (Ideal.subset_span (by simp))
  have hpre (a:NativeJets):extendJets a ∈ «Z» ↔ a ∈ P:=by
    rw [← Ideal.mem_comap,hZ]
  have mz:=lift_minimal hP hz hZ
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at mz
  let G:=extendJets g
  let D:Derivation GeoField GeoJets GeoJets:=
    pderiv 3 G • (pderiv i:Derivation GeoField GeoJets GeoJets) -
    pderiv i G • (pderiv 3:Derivation GeoField GeoJets GeoJets)
  have comm (a:NativeJets):D (extendJets a) = extendJets (tangent g i a):=by
    simp only [D,G,tangent_apply,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,
      extendJets,pderiv_map,map_sub,map_mul]
  have hsg:pderiv 3 (extendJets g) ∉ «Z» :=by
    change pderiv 3 (MvPolynomial.map (algebraMap GenericField GeoField) g) ∉ «Z»
    rw [pderiv_map]
    exact mt (hpre _).mp hs
  have proper:algebraMap GeoJets (Localization.AtPrime «Z») (extendJets q) ∉
      Ideal.span {algebraMap GeoJets (Localization.AtPrime «Z») (extendJets g)}:=by
    intro h
    obtain ⟨s,hsp,hsq⟩:=descend_local («Z» := «Z») (J:=Ideal.span {g}) (x:=q)
      (by rw [Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton]; exact h)
    rw [hZ] at hsp
    exact hsp (P.mem_of_dvd (hrel.dvd_of_dvd_mul_right (Ideal.mem_span_singleton.mp hsq)) hg)
  have hle:Ideal.span {extendJets g,extendJets x} ≤ P.map extendJets:=by
    rw [Ideal.span_insert]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem extendJets hg))
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem extendJets hx))
  intro y hy
  obtain ⟨s,hsz,hsy⟩:=local_generators (G:=extendJets g) (Q:=extendJets q)
    (x:=extendJets x) mz hsg D
    (by rw [comm,tangent_chart,map_zero]) ((hpre x).mpr hx)
    (by rw [comm]; exact mt (hpre _).mp hdx) proper y hy
  exact ⟨s,hsz,hle hsy⟩

/-- A nonsplit survivor is the entire extended native prime. -/
theorem assigned_dichotomy (hP: (Ideal.span {g,q}).IsMinimalPrime P)
    (hrel:IsRelPrime g q) (hs:pderiv 3 g ∉ P)
    (hlen:pairLength P hP.isPrime g q = (n:ℕ∞)) (hn:n < K1.p)
    (i:Fin 4) (hdir: ∃ x ∈ P,tangent g i x ∉ P)
    (hz: «Z».IsPrime) (hZ: «Z».comap extendJets = P) :
    P.map extendJets = «Z» ∨ SplitCut P «Z» g q n ((tangent g i)^[n] q):=by
  by_cases h: ∃ W:Ideal GeoJets,W.IsPrime ∧ W.comap extendJets = P ∧ «Z» ≠ W
  · obtain ⟨V,hv,hV,hne⟩:=h
    exact Or.inr (split_cut hP hrel hs hlen hn i hdir hz hv hZ hV hne)
  · left
    apply eq_of_unique_branch hP.isPrime hZ (branch_local_eq hP hrel hs i hdir hz hZ)
    intro V hv hV
    by_contra hne
    exact h ⟨V,hv,hV,Ne.symm hne⟩

end Assignment

section Rates

/-- Low-window constants for allocation 01 at agreement 179643. -/
def lowLambda:ℚ:=262144 * 133500 / 179643

def q0 (b j:ℕ):ℚ:=max (32160 / (b:ℚ)) (13920 / ((max 1 j:ℕ):ℚ))

theorem q0_lower {b:ℕ} (hb:0 < b) (hb' :b ≤ 311) (j:ℕ) :
    100 ≤ q0 b j:=by
  unfold q0
  refine le_trans ?_ (le_max_left _ _)
  rw [le_div_iff₀ (by exact_mod_cast hb: (0:ℚ) < b)]
  have h: (b:ℚ) ≤ 311:=by exact_mod_cast hb'
  linarith

theorem length_guard {n:ℕ} (hn:n ≤ 311 * 32160):n < K1.p:=
  lt_of_le_of_lt hn (by decide)

theorem regular_price {n e:ℕ} {c:ℚ} (hc:2 ≤ c) (he:11 ≤ e) (hn:e < 2*n) :
    2 * lowLambda * (c + 2*(n:ℚ)) / (n:ℚ)^2 ≤
      2 * lowLambda * (c + 2) / ((e:ℚ)-1):=by
  have he' : (11:ℚ) ≤ e:=by exact_mod_cast he
  have hn' : (e:ℚ) + 1 ≤ 2*(n:ℚ):=by
    exact_mod_cast (show e+1 ≤ 2*n from hn)
  have pos: (0:ℚ) < n:=by linarith
  have a:0 ≤ (c-2) * (((n:ℚ)-1)^2 + 1):=
    mul_nonneg (sub_nonneg.mpr hc) (by positivity)
  have b:0 ≤ (2*(n:ℚ)-1-(e:ℚ)) * (c+2*(n:ℚ)):=
    mul_nonneg (by linarith) (by linarith)
  have basic: (c+2*(n:ℚ)) * ((e:ℚ)-1) ≤ (c+2) * (n:ℚ)^2:=by
    apply sub_nonneg.mp
    calc
      0 ≤ (c-2) * (((n:ℚ)-1)^2 + 1) + 4 +
        (2*(n:ℚ)-1-(e:ℚ)) * (c+2*(n:ℚ)):=
        add_nonneg (add_nonneg a (by norm_num)) b
      _ = _:=by ring
  rw [div_le_div_iff₀ (pow_pos pos _) (by linarith),mul_assoc (2*lowLambda),
    mul_assoc (2*lowLambda)]
  exact mul_le_mul_of_nonneg_left basic (by norm_num [lowLambda])

/-- n here is the length of the predecessor pair. No factor from the
length of the original singular pair is used. -/
theorem singular_price {n:ℕ} {c:ℚ} (hn:0 < n) (hc:100 ≤ c) :
    2 * lowLambda * (1 + 2*(n:ℚ)) / (n:ℚ) ≤ 6 * lowLambda ∧
    6 * lowLambda ≤ 2 * lowLambda * c / 4:=by
  have h: (1:ℚ) ≤ n:=by exact_mod_cast (show 1 ≤ n from hn)
  constructor
  · rw [div_le_iff₀ (by linarith: (0:ℚ) < n)]
    unfold lowLambda
    linarith
  · unfold lowLambda
    linarith

end Rates


end
end Koala6979.Part26
