import ProximityPrize.SubmissionLower.Fast029

/-!
Split removal for native four-jet surfaces, allocation 01, §8.

The two geometric primes are only required to be distinct and to contract to the
same native prime. Neither a geometric intersection length nor a derivation on
the algebraic closure is used in computing the native cut.
-/

namespace Koala6979.Part25

noncomputable section

open K1_13 K1_13_6

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

abbrev NativeJets:=MvPolynomial (Fin 4) GenericField

def base:NativeJets →+* GeoJets:=
  MvPolynomial.map (algebraMap GenericField GeoField)

def nativeRow:Row 4 →+* NativeJets:=
  MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)

theorem base_row (f:Row 4):base (nativeRow f) = toGeneric f:=by
  rw [base,nativeRow,MvPolynomial.map_map]
  rfl

def nativeMark (S:Polynomial Geom):Ideal NativeJets:= (markIdeal S).comap base

/-- The whole geometric ideal of a rational mark is generated over the base. -/
theorem map_nativeMark (S:Polynomial Geom) :
    (nativeMark S).map base = markIdeal S:=by
  refine le_antisymm Ideal.map_comap_le ?_
  let J:= (nativeMark S).map base
  let π:=Ideal.Quotient.mk J
  have coord (i:Fin 4) :
      MvPolynomial.X i - MvPolynomial.C (genericCoeffs (jet S i)) ∈ J:=by
    let a:=algebraMap (Polynomial Geom) GenericField (jet S i)
    have h:base (MvPolynomial.X i - MvPolynomial.C a) =
        MvPolynomial.X i - MvPolynomial.C (genericCoeffs (jet S i)):=by
      rw [map_sub,base,MvPolynomial.map_X,MvPolynomial.map_C]
      rfl
    rw [← h]
    apply Ideal.mem_map_of_mem
    change base (MvPolynomial.X i - MvPolynomial.C a) ∈ markIdeal S
    rw [h]
    apply RingHom.mem_ker.mpr
    simp [evalGeneric]
  have hπ: (π.comp MvPolynomial.C).comp (evalGeneric S) = π:=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalGeneric]
    · intro i
      have hi:=Ideal.Quotient.eq_zero_iff_mem.mpr (coord i)
      rw [map_sub,sub_eq_zero] at hi
      simpa [π,evalGeneric] using hi.symm
  intro x hx
  have hx' :evalGeneric S x = 0:=RingHom.mem_ker.mp hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π x = 0
  exact (RingHom.congr_fun hπ x).symm.trans (by rw [RingHom.comp_apply,hx',map_zero])

section Descent

open MvPolynomial

variable {k E:Type*} [Field k] [Field E] [Algebra k E]

/-- Apply a linear functional coefficientwise. It need not be multiplicative
on the extension field. -/
private def projectCoeffs (φ:E →ₗ[k] k) (p:MvPolynomial (Fin 4) E) :
    MvPolynomial (Fin 4) k:=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) p.coeff)

private theorem coeff_projectCoeffs (φ:E →ₗ[k] k) (p:MvPolynomial (Fin 4) E)
    (m:Fin 4 →₀ ℕ): (projectCoeffs φ p).coeff m = φ (p.coeff m):=
  Finsupp.mapRange_apply (hf:=map_zero φ)

private theorem projectCoeffs_mul (φ:E →ₗ[k] k) (p:MvPolynomial (Fin 4) k)
    (q:MvPolynomial (Fin 4) E) :
    projectCoeffs φ (MvPolynomial.map (algebraMap k E) p * q) = p * projectCoeffs φ q:=by
  ext m
  simp only [coeff_projectCoeffs,coeff_mul,coeff_map,map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

/-- Carry the extra multiplier through span induction so the scalar step
requires no linearity over E. -/
private theorem projectCoeffs_mem (φ:E →ₗ[k] k) {I:Ideal (MvPolynomial (Fin 4) k)}
    {p:MvPolynomial (Fin 4) E} (hp:p ∈ I.map (MvPolynomial.map (algebraMap k E))) :
    ∀ q:MvPolynomial (Fin 4) E,projectCoeffs φ (p*q) ∈ I:=by
  rw [Ideal.map,Ideal.span] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,ha,rfl⟩:=hp
    intro q
    rw [projectCoeffs_mul]
    exact I.mul_mem_right _ ha
  | zero =>
    intro q
    have hz:projectCoeffs φ 0 = 0:=by
      ext m
      simp only [coeff_projectCoeffs,MvPolynomial.coeff_zero,Finsupp.zero_apply,map_zero]
    rw [zero_mul,hz]
    exact I.zero_mem
  | add p r _ _ hp hr =>
    intro q
    have hadd:projectCoeffs φ (p*q + r*q) =
        projectCoeffs φ (p*q) + projectCoeffs φ (r*q):=by
      ext m
      simp only [coeff_projectCoeffs,MvPolynomial.coeff_add,map_add]
    rw [add_mul,hadd]
    exact I.add_mem (hp q) (hr q)
  | smul c p _ hp =>
    intro q
    rw [smul_eq_mul,mul_comm c p,mul_assoc]
    exact hp (c*q)

private theorem mem_of_map_field
    {I:Ideal (MvPolynomial (Fin 4) k)} {x:MvPolynomial (Fin 4) k}
    (h:MvPolynomial.map (algebraMap k E) x ∈ I.map (MvPolynomial.map (algebraMap k E))) :
    x ∈ I:=by
  classical
  obtain ⟨φ,hφ⟩:=Module.Projective.exists_dual_ne_zero k (one_ne_zero: (1:E) ≠ 0)
  have hc (a:E):projectCoeffs φ (MvPolynomial.C a) = MvPolynomial.C (φ a):=by
    ext m
    rw [coeff_projectCoeffs]
    by_cases hm:0 = m <;> simp [MvPolynomial.coeff_C,hm]
  have hu:IsUnit (MvPolynomial.C (φ 1):MvPolynomial (Fin 4) k):=
    (isUnit_iff_ne_zero.mpr hφ).map MvPolynomial.C
  have hx:=projectCoeffs_mem φ h (MvPolynomial.C 1)
  rw [projectCoeffs_mul,hc 1] at hx
  exact (Ideal.mul_unit_mem_iff_mem I hu).mp hx

end Descent

/-- Descent of ideal membership also works for nonreduced quotients,
including powers at marks. -/
theorem mem_of_base_mem {I:Ideal NativeJets} {x:NativeJets}
    (h:base x ∈ I.map base):x ∈ I:=
  mem_of_map_field (k:=GenericField) (E:=GeoField) (I:=I) (x:=x) h

section Integral

local instance baseAlgebra:Algebra NativeJets GeoJets:=base.toAlgebra

private theorem base_integral:Algebra.IsIntegral NativeJets GeoJets:=by
  refine ⟨fun q => ?_⟩
  induction q using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨g,hm,he⟩:=
      ((AlgebraicClosure.isAlgebraic GenericField).isAlgebraic a).isIntegral
    refine ⟨g.map (MvPolynomial.C:GenericField →+* NativeJets),hm.map _,?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ (base.comp MvPolynomial.C) (MvPolynomial.C a) g = 0
    have hc:base.comp MvPolynomial.C =
        MvPolynomial.C.comp (algebraMap GenericField GeoField):=by
      apply RingHom.ext
      intro b
      simp [base]
    rw [hc,← Polynomial.hom_eval₂ g (algebraMap GenericField GeoField)
      MvPolynomial.C a,he,map_zero]
  | add a b ha hb => exact ha.add hb
  | mul_X a i ha =>
    apply ha.mul
    have h:=isIntegral_algebraMap (R:=NativeJets) (A:=GeoJets)
      (x:=MvPolynomial.X i)
    change IsIntegral NativeJets (MvPolynomial.map (algebraMap GenericField GeoField)
      (MvPolynomial.X i)) at h
    rwa [MvPolynomial.map_X] at h

/-- Lying over on any one branch gives the *same* geometric mark. -/
theorem branch_le_mark {S:Polynomial Geom} {P:Ideal NativeJets} {B:Ideal GeoJets}
    (hB:B.comap base = P) (hm:P ≤ nativeMark S):B ≤ markIdeal S:=by
  let:Algebra.IsIntegral NativeJets GeoJets:=base_integral
  let: (markIdeal S).IsPrime:=RingHom.ker_isPrime _
  let: (nativeMark S).IsPrime:=Ideal.comap_isPrime base (markIdeal S)
  have hle:B.under NativeJets ≤ nativeMark S:=hB.trans_le hm
  obtain ⟨C,hBC,hC,hCm⟩:=
    Ideal.exists_ideal_over_prime_of_isIntegral (nativeMark S) B hle
  let:C.IsPrime:=hC
  have hMC:markIdeal S ≤ C:=by
    rw [← map_nativeMark,Ideal.map_le_iff_le_comap]
    exact hCm.ge
  have eq:markIdeal S = C:=by
    by_contra h
    have hlt:=Ideal.IsIntegral.under_lt_under (R:=NativeJets) (lt_of_le_of_ne hMC h)
    exact hlt.ne hCm.symm
  exact hBC.trans_eq eq.symm

private theorem separate_branches {B C:Ideal GeoJets} (hb:B.IsPrime) (_hc:C.IsPrime)
    (he:B.comap base = C.comap base) (hne:B ≠ C): ¬ B ≤ C:=by
  let:Algebra.IsIntegral NativeJets GeoJets:=base_integral
  let:B.IsPrime:=hb
  intro hle
  exact (Ideal.IsIntegral.under_lt_under (R:=NativeJets) (lt_of_le_of_ne hle hne)).ne he

end Integral

section Algebra

variable {R:Type*} [CommRing R]

/-- Order on the hypersurface, with the equation kept in the ambient ring. -/
def contact (M:Ideal R) (f:R) (n:ℕ):Ideal R:=
  M ^ n ⊔ Ideal.span {f}

private theorem deriv_pow (D:R →+ R) (prod: ∀ x y,D (x*y) = D x*y + x*D y)
    (M:Ideal R) (n:ℕ): ∀ x ∈ M ^ (n+1),D x ∈ M ^ n:=by
  induction n with
  | zero => intro x _; simp [Ideal.one_eq_top]
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [prod]
      apply Ideal.add_mem
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih a ha) hb
      · exact Ideal.mul_mem_right (D b) _ ha
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb

theorem iterate_contact (D:R →+ R) (prod: ∀ x y,D (x*y) = D x*y + x*D y)
    (M:Ideal R) {f:R} (hf:D f = 0) (k n:ℕ) {x:R}
    (hx:x ∈ contact M f (n+k)): (D^[k]) x ∈ contact M f n:=by
  induction k generalizing x with
  | zero => simpa only [Nat.add_zero,Function.iterate_zero_apply] using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩:=Ideal.mem_span_singleton.mp hb
    rw [← hab,map_add,prod,hf,zero_mul,zero_add]
    exact Ideal.add_mem _
      (Ideal.mem_sup_left (deriv_pow D prod M (n+k) a ha))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))

/-- A transverse derivative witnesses order one in the ambient local ring. -/
private theorem not_square (M:Ideal R) [hM:M.IsPrime] {f:R} (hf:f ∈ M)
    (D:R →+ R) (prod: ∀ x y,D (x*y) = D x*y + x*D y) (hd:D f ∉ M) :
    algebraMap R (Localization.AtPrime M) f ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime M) ^ 2:=by
  intro h
  rw [← Localization.AtPrime.map_eq_maximalIdeal,← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl (Localization.AtPrime M)] at h
  obtain ⟨s,hs,hsf⟩:=h
  have dh:=deriv_pow D prod M 1 _ hsf
  rw [prod,pow_one] at dh
  have hm:= (M.add_mem_iff_right (M.mul_mem_left (D s) hf)).mp dh
  exact (hM.mem_or_mem hm).elim hs hd

/-- If the mark is smooth then the chart ring is a domain. -/
private theorem chart_prime (M:Ideal R) [M.IsPrime]
    [IsDomain R] [UniqueFactorizationMonoid R]
    {f:R} (hf:f ∈ M) (D:R →+ R)
    (prod: ∀ x y,D (x*y) = D x*y + x*D y) (hd:D f ∉ M) :
    (Ideal.span {algebraMap R (Localization.AtPrime M) f}).IsPrime:=by
  let L:=Localization.AtPrime M
  let:UniqueFactorizationMonoid L:=
    UniqueFactorizationMonoid.of_isLocalization M.primeCompl L
  let a:=algebraMap R L f
  have h:a ∉ IsLocalRing.maximalIdeal L ^ 2:=not_square M hf D prod hd
  have hirr:Irreducible a:=by
    refine ⟨(IsLocalization.AtPrime.to_map_mem_maximal_iff L M f).mpr hf,?_⟩
    intro u v huv
    by_contra! hn
    apply h
    rw [huv,pow_two]
    exact Ideal.mul_mem_mul hn.1 hn.2
  exact Ideal.isPrime_span_singleton_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)

variable (M:Ideal R) [M.IsPrime] (f:R)

abbrev Chart:=Localization.AtPrime M ⧸
  Ideal.span {algebraMap R (Localization.AtPrime M) f}

def onChart:R →+* Chart M f:=
  (Ideal.Quotient.mk _).comp (algebraMap R (Localization.AtPrime M))

private theorem branch_image {B:Ideal R} (hb:B.IsPrime) (hl:B ≤ M) (hf:f ∈ B) :
    (B.map (onChart M f)).IsPrime ∧ (B.map (onChart M f)).comap (onChart M f) = B:=by
  let L:=Localization.AtPrime M
  let ι:=algebraMap R L
  let J:=Ideal.span {ι f}
  let π:=Ideal.Quotient.mk J
  let hprime: (B.map ι).IsPrime:=
    IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl L B hb
      (Set.disjoint_left.mpr fun x hx hxB => hx (hl hxB))
  have hk:RingHom.ker π ≤ B.map ι:=by
    rw [show RingHom.ker π = J from Ideal.mk_ker]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hf)
  change (B.map (π.comp ι)).IsPrime ∧ (B.map (π.comp ι)).comap (π.comp ι) = B
  rw [← Ideal.map_map,← Ideal.comap_comap]
  refine ⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hk,?_⟩
  rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot,sup_eq_left.mpr hk]
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  obtain ⟨s,hs,hsx⟩:=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl L B x).mp hx
  exact (hb.mem_or_mem hsx).resolve_left (fun h => hs (hl h))

private theorem chart_clear {n:ℕ} {x:R}
    (hx:onChart M f x ∈ (M.map (onChart M f)) ^ n) :
    ∃ s:R,s ∉ M ∧ s*x ∈ contact M f n:=by
  let L:=Localization.AtPrime M
  let ι:=algebraMap R L
  let J:=Ideal.span {ι f}
  let π:=Ideal.Quotient.mk J
  change (π.comp ι) x ∈ (M.map (π.comp ι)) ^ n at hx
  rw [← Ideal.map_pow,← Ideal.map_map] at hx
  change ι x ∈ (((M ^ n).map ι).map π).comap π at hx
  rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot,show RingHom.ker π = J from Ideal.mk_ker] at hx
  have hh:ι x ∈ (contact M f n).map ι:=by
    rw [contact,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
    exact hx
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl L
    (contact M f n) x).mp hh

end Algebra

section Product

variable {R:Type*} [CommRing R] [IsDomain R]

private theorem cancel_power {B:Ideal R} (hb:B.IsPrime) {a:R}
    (gen:B = Ideal.span {a}) (ha:a ≠ 0) {s:R} (hs:s ∉ B)
    (n:ℕ) {x:R} (hx:a ^ n ∣ s*x):a ^ n ∣ x:=by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hsx:s*x ∈ B:=by
      rw [gen,Ideal.mem_span_singleton]
      exact (dvd_pow_self _ (Nat.succ_ne_zero n)).trans hx
    have hax:= (hb.mem_or_mem hsx).resolve_left hs
    rw [gen,Ideal.mem_span_singleton] at hax
    obtain ⟨y,rfl⟩:=hax
    obtain ⟨z,hz⟩:=hx
    rw [pow_succ'] at hz ⊢
    apply mul_dvd_mul_left
    apply ih
    refine ⟨z,mul_left_cancel₀ ha ?_⟩
    rw [mul_left_comm a s,hz,mul_assoc]

/-- No comaximality at the mark is required. Cancel the other local equation
one prime at a time, using incomparability. -/
theorem two_prime_powers {B C M:Ideal R} (hb:B.IsPrime) (hc:C.IsPrime)
    (hBM:B ≤ M) (hCM:C ≤ M) (hBC: ¬ B ≤ C) (hCB: ¬ C ≤ B)
    (gb: ∃ a,B = Ideal.span {a}) (gc: ∃ b,C = Ideal.span {b})
    {s x:R} (hsb:s ∉ B) (hsc:s ∉ C) {n:ℕ}
    (hbx:s*x ∈ B ^ n) (hcx:s*x ∈ C ^ n) :
    x ∈ M ^ (n+n):=by
  obtain ⟨a,ha⟩:=gb
  obtain ⟨b,hbb⟩:=gc
  have hab:a ∈ B:=ha.symm ▸ Ideal.mem_span_singleton_self _
  have hbc:b ∈ C:=hbb.symm ▸ Ideal.mem_span_singleton_self _
  have hac:a ∉ C:=fun h =>
    hBC (ha.trans_le ((Ideal.span_singleton_le_iff_mem C).mpr h))
  have hba:b ∉ B:=fun h =>
    hCB (hbb.trans_le ((Ideal.span_singleton_le_iff_mem B).mpr h))
  have ha0:a ≠ 0:=fun h => hac (h.symm ▸ C.zero_mem)
  have hb0:b ≠ 0:=fun h => hba (h.symm ▸ B.zero_mem)
  rw [ha,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hbx
  rw [hbb,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hcx
  obtain ⟨y,hy⟩:=cancel_power hb ha ha0 hsb n hbx
  have hby:=cancel_power hc hbb hb0 hsc n hcx
  rw [hy] at hby
  have hpow:a ^ n ∉ C:=fun h => hac (hc.mem_of_pow_mem n h)
  obtain ⟨z,hz⟩:=cancel_power hc hbb hb0 hpow n hby
  rw [hy,hz,pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hBM hab) n)
    (Ideal.mul_mem_right z _ (Ideal.pow_mem_pow (hCM hbc) n))

end Product

local instance markPrime (S:Polynomial Geom): (markIdeal S).IsPrime:=
  RingHom.ker_isPrime _

/-- Local principality of the indicated branch in the geometric chart.
This is the local factoriality input in the paper. -/
def PrincipalAt (S:Polynomial Geom) (f:GeoJets) (B:Ideal GeoJets):Prop:=
  ∃ a,B.map (onChart (markIdeal S) f) = Ideal.span {a}

private theorem forget_denominator {S:Polynomial Geom} {d x f:GeoJets}
    (hd:d ∉ markIdeal S) (n:ℕ) (hx:d*x ∈ contact (markIdeal S) f n) :
    x ∈ contact (markIdeal S) f n:=by
  let M:=markIdeal S
  let u:GeoJets:=MvPolynomial.C ((evalGeneric S d)⁻¹)
  have hn:evalGeneric S d ≠ 0:=fun h => hd (RingHom.mem_ker.mpr h)
  have hu:1 - u*d ∈ M:=by
    apply RingHom.mem_ker.mpr
    rw [map_sub,map_one,map_mul]
    have he:evalGeneric S u = (evalGeneric S d)⁻¹:=MvPolynomial.eval_C _
    rw [he,inv_mul_cancel₀ hn,sub_self]
  induction n with
  | zero => simp [contact,Ideal.one_eq_top]
  | succ n ih =>
    have step:contact M f (n+1) ≤ contact M f n:=
      sup_le_sup (Ideal.pow_le_pow_right (Nat.le_succ n)) le_rfl
    obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp (ih (step hx))
    have hrem: (1 - u*d)*x ∈ contact M f (n+1):=by
      rw [← hab,mul_add]
      apply Ideal.add_mem
      · apply Ideal.mem_sup_left
        rw [pow_succ']
        exact Ideal.mul_mem_mul hu ha
      · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hb)
    have hsum:= (contact M f (n+1)).add_mem hrem
      ((contact M f (n+1)).mul_mem_left u hx)
    rwa [show (1 - u*d)*x + u*(d*x) = x by ring] at hsum

private theorem chart_order {S:Polynomial Geom} {f x:GeoJets} {n:ℕ}
    (h:onChart (markIdeal S) f x ∈
      ((markIdeal S).map (onChart (markIdeal S) f)) ^ n) :
    x ∈ contact (markIdeal S) f n:=by
  obtain ⟨d,hd,hdx⟩:=chart_clear _ _ h
  exact forget_denominator hd n hdx

/-- The coordinate derivative as an additive map. -/
def coord {F:Type*} [Field F] (i:Fin 4) :
    MvPolynomial (Fin 4) F →+ MvPolynomial (Fin 4) F where
  toFun:=MvPolynomial.pderiv i
  map_zero' :=map_zero (MvPolynomial.pderiv i)
  map_add' :=map_add (MvPolynomial.pderiv i)

private theorem coord_prod {F:Type*} [Field F] (i:Fin 4)
    (x y:MvPolynomial (Fin 4) F) :
    coord i (x*y) = coord i x*y + x*coord i y:=by
  change MvPolynomial.pderiv i (x*y) =
    MvPolynomial.pderiv i x*y + x*MvPolynomial.pderiv i y
  rw [MvPolynomial.pderiv_mul]

/-- Local order at a native prime along a chart, expressed with a denominator
that need not be invertible at the assigned mark. -/
def NativeOrder (P:Ideal NativeJets) (f Q:NativeJets) (n:ℕ):Prop:=
  ∃ s:NativeJets,s ∉ P ∧ s*Q ∈ contact P f n

/-- Two geometric branches over one native prime force twice the native
divisor order at every smooth rational mark incident on that prime. -/
theorem split_order {P:Ideal NativeJets} {B C:Ideal GeoJets}
    (hb:B.IsPrime) (hc:C.IsPrime) (hB:B.comap base = P) (hC:C.comap base = P)
    (hne:B ≠ C) {f Q:NativeJets} {n:ℕ} (hf:f ∈ P)
    (ho:NativeOrder P f Q n) {S:Polynomial Geom} (hm:P ≤ nativeMark S)
    (hs:MvPolynomial.pderiv 3 (base f) ∉ markIdeal S)
    (gb:PrincipalAt S (base f) B) (gc:PrincipalAt S (base f) C) :
    Q ∈ contact (nativeMark S) f (n+n):=by
  let M:=markIdeal S
  let F:=base f
  let ρ:=onChart M F
  have hBM:B ≤ M:=branch_le_mark hB hm
  have hCM:C ≤ M:=branch_le_mark hC hm
  have hfB:F ∈ B:=show f ∈ B.comap base from hB.symm ▸ hf
  have hfC:F ∈ C:=show f ∈ C.comap base from hC.symm ▸ hf
  have hfm:F ∈ M:=hBM hfB
  let: (Ideal.span {algebraMap GeoJets (Localization.AtPrime M) F}).IsPrime:=
    chart_prime M hfm (coord 3) (coord_prod 3) hs
  obtain ⟨hb',hbcomp⟩:=branch_image M F hb hBM hfB
  obtain ⟨hc',hccomp⟩:=branch_image M F hc hCM hfC
  have hBC: ¬ B.map ρ ≤ C.map ρ:=by
    intro h
    have hle:=Ideal.map_le_iff_le_comap.mp h
    exact separate_branches hb hc (hB.trans hC.symm) hne (hle.trans_eq hccomp)
  have hCB: ¬ C.map ρ ≤ B.map ρ:=by
    intro h
    have hle:=Ideal.map_le_iff_le_comap.mp h
    exact separate_branches hc hb (hC.trans hB.symm) hne.symm (hle.trans_eq hbcomp)
  obtain ⟨s,hsp,hsq⟩:=ho
  have offB:ρ (base s) ∉ B.map ρ:=by
    intro h
    have h' :base s ∈ (B.map ρ).comap ρ:=h
    rw [hbcomp] at h'
    exact hsp (hB ▸ (show s ∈ B.comap base from h'))
  have offC:ρ (base s) ∉ C.map ρ:=by
    intro h
    have h' :base s ∈ (C.map ρ).comap ρ:=h
    rw [hccomp] at h'
    exact hsp (hC ▸ (show s ∈ C.comap base from h'))
  have zeroF:ρ F = 0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have along (T:Ideal GeoJets) (ht:T.comap base = P) :
      ρ (base s) * ρ (base Q) ∈ (T.map ρ) ^ n:=by
    have hle:P.map base ≤ T:=Ideal.map_le_iff_le_comap.mpr ht.ge
    obtain ⟨a,ha,b,hb0,hab⟩:=Submodule.mem_sup.mp hsq
    obtain ⟨c,rfl⟩:=Ideal.mem_span_singleton.mp hb0
    have hmem:=Ideal.mem_map_of_mem ρ (Ideal.mem_map_of_mem base ha)
    rw [Ideal.map_pow,Ideal.map_pow] at hmem
    rw [← map_mul,← map_mul,← hab,map_add,map_mul,map_add,map_mul,
      show ρ (base f) = 0 from zeroF,zero_mul,add_zero]
    have incl: (P.map base).map ρ ≤ T.map ρ:=Ideal.map_mono hle
    exact (pow_le_pow_left' incl n) hmem
  have h:=two_prime_powers (M:=M.map ρ) hb' hc' (Ideal.map_mono hBM) (Ideal.map_mono hCM)
    hBC hCB gb gc offB offC (along B hB) (along C hC)
  apply mem_of_base_mem
  rw [contact,Ideal.map_sup,Ideal.map_pow,map_nativeMark,Ideal.map_span,Set.image_singleton]
  exact chart_order h

/-- Polynomial numerator of an implicit coordinate derivative, with the last
coordinate eliminated. Iterating this numerator suffices for the divisor test. -/
def implicitPartial (f:NativeJets) (i:Fin 4):NativeJets →+ NativeJets where
  toFun x:=MvPolynomial.pderiv 3 f * MvPolynomial.pderiv i x -
    MvPolynomial.pderiv i f * MvPolynomial.pderiv 3 x
  map_zero' :=by simp
  map_add' :=by intro x y; simp only [map_add]; ring

theorem implicit_apply (f:NativeJets) (i:Fin 4) (x:NativeJets) :
    implicitPartial f i x = MvPolynomial.pderiv 3 f * MvPolynomial.pderiv i x -
      MvPolynomial.pderiv i f * MvPolynomial.pderiv 3 x:=rfl

theorem implicit_prod (f:NativeJets) (i:Fin 4) (x y:NativeJets) :
    implicitPartial f i (x*y) = implicitPartial f i x*y + x*implicitPartial f i y:=by
  simp only [implicit_apply,MvPolynomial.pderiv_mul]
  ring

theorem implicit_self (f:NativeJets) (i:Fin 4):implicitPartial f i f = 0:=by
  change MvPolynomial.pderiv 3 f * MvPolynomial.pderiv i f -
    MvPolynomial.pderiv i f * MvPolynomial.pderiv 3 f = 0
  ring

/-- At a transverse intersection the two geometric primes cannot be distinct.
In particular a smooth graph chart with a Jacobian minor nonzero at its
assigned mark needs no split charge. -/
theorem branches_coincide_of_transverse {P:Ideal NativeJets} {B C:Ideal GeoJets}
    (hb:B.IsPrime) (hc:C.IsPrime) (hB:B.comap base = P) (hC:C.comap base = P)
    {f Q:NativeJets} (hf:f ∈ P) (hq:Q ∈ P) {S:Polynomial Geom}
    (hm:P ≤ nativeMark S) (hs:MvPolynomial.pderiv 3 (base f) ∉ markIdeal S)
    (gb:PrincipalAt S (base f) B) (gc:PrincipalAt S (base f) C)
    (i:Fin 4) (hi:implicitPartial f i Q ∉ nativeMark S):B = C:=by
  by_contra hne
  have ho:NativeOrder P f Q 1:=by
    refine ⟨1,?_,?_⟩
    · intro h
      have h1: (1:GeoJets) ∈ B:=by
        have:base 1 ∈ B:=show (1:NativeJets) ∈ B.comap base from hB.symm ▸ h
        rwa [map_one] at this
      exact hb.ne_top ((Ideal.eq_top_iff_one B).mpr h1)
    · rw [one_mul,contact,pow_one]
      exact Ideal.mem_sup_left hq
  have h2:=split_order hb hc hB hC hne hf ho hm hs gb gc
  have h1:=iterate_contact _ (implicit_prod f i) _ (implicit_self f i) 1 1 h2
  rw [contact,pow_one,sup_eq_left.mpr
    ((Ideal.span_singleton_le_iff_mem (nativeMark S)).mpr (hm hf))] at h1
  exact hi h1

/-- The polynomial cutter can be formed before adjoining rational coefficients. -/
def rowPartial (f:Row 4) (i:Fin 4) (x:Row 4):Row 4:=
  separant f * MvPolynomial.pderiv i x - MvPolynomial.pderiv i f * separant x

theorem nativeRow_iterate (f Q:Row 4) (i:Fin 4) (n:ℕ) :
    nativeRow ((rowPartial f i)^[n] Q) =
      (implicitPartial (nativeRow f) i)^[n] (nativeRow Q):=by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih,implicit_apply]
    simp only [nativeRow,rowPartial,separant,map_sub,map_mul,MvPolynomial.pderiv_map]

/-- Cleared native normal form for a divisor of order n. -/
def Leading (P:Ideal NativeJets) (f Q t:NativeJets) (n:ℕ):Prop:=
  ∃ d u b:NativeJets,d ∉ P ∧ u ∉ P ∧ d*Q = b*f + u*t^n

theorem Leading.order {P:Ideal NativeJets} {f Q t:NativeJets} {n:ℕ}
    (h:Leading P f Q t n) (ht:t ∈ P):NativeOrder P f Q n:=by
  obtain ⟨d,u,b,hd,_,he⟩:=h
  refine ⟨d,hd,?_⟩
  rw [he]
  exact Ideal.add_mem _
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)))
    (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow ht n)))

private theorem small_cast {P:Ideal NativeJets} [P.IsPrime]
    {k:ℕ} (hk:0 < k) (hlt:k < K1.p): (k:NativeJets) ∉ P:=by
  let φ:K1.K →+* NativeJets ⧸ P:= (Ideal.Quotient.mk P).comp
    (MvPolynomial.C.comp ((algebraMap (Polynomial Geom) GenericField).comp
      (Polynomial.C.comp embed)))
  intro h
  have hz: (k:K1.K) = 0:=by
    apply φ.injective
    rw [map_natCast,map_zero]
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr h
  exact hlt.not_ge (Nat.le_of_dvd hk ((CharP.cast_eq_zero_iff K1.K K1.p k).mp hz))

private theorem deriv_power {R:Type*} [CommRing R] (D:R →+ R)
    (prod: ∀ x y,D (x*y) = D x*y + x*D y) (t:R) (n:ℕ) :
    D (t^(n+1)) = ((n+1:ℕ):R) * D t * t^n:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ t (n+1),prod,ih,pow_succ t n]
    push_cast
    ring

/-- Differentiate the cleared equation and eliminate the original numerator.
The new denominator is d² and the new leading unit reduces to d u (n+1) D t. -/
theorem Leading.step {P:Ideal NativeJets} [hp:P.IsPrime]
    {f Q t:NativeJets} {n:ℕ} (h:Leading P f Q t (n+1))
    (D:NativeJets →+ NativeJets) (prod: ∀ x y,D (x*y) = D x*y + x*D y)
    (df:D f = 0) (ht:t ∈ P) (hdt:D t ∉ P) (hn:n+1 < K1.p) :
    Leading P f (D Q) t n:=by
  obtain ⟨d,u,b,hd,hu,he⟩:=h
  refine ⟨d*d,(d*D u-D d*u)*t + d*u*((n+1:ℕ):NativeJets)*D t,
    d*D b-D d*b,hp.mul_notMem hd hd,?_,?_⟩
  · intro hmem
    have hu' := (P.add_mem_iff_right (P.mul_mem_left (d*D u-D d*u) ht)).mp hmem
    exact hp.mul_notMem (hp.mul_notMem (hp.mul_notMem hd hu)
      (small_cast (Nat.succ_pos n) hn)) hdt hu'
  · have dh:=congrArg D he
    rw [prod,map_add,prod,df,mul_zero,add_zero,prod,deriv_power D prod] at dh
    rw [pow_succ' t n] at he dh
    linear_combination d * dh - D d * he

theorem Leading.proper {P:Ideal NativeJets} [hp:P.IsPrime]
    {f Q t:NativeJets} {n:ℕ} (h:Leading P f Q t n)
    (D:NativeJets →+ NativeJets) (prod: ∀ x y,D (x*y) = D x*y + x*D y)
    (hf:f ∈ P) (df:D f = 0) (ht:t ∈ P) (hdt:D t ∉ P) (hn:n < K1.p) :
    (D^[n]) Q ∉ P:=by
  induction n generalizing Q with
  | zero =>
    obtain ⟨d,u,b,_,hu,he⟩:=h
    rw [pow_zero,mul_one] at he
    intro hq
    have hmem:b*f + u ∈ P:=he ▸ P.mul_mem_left d (show Q ∈ P from hq)
    exact hu ((P.add_mem_iff_right (P.mul_mem_left b hf)).mp hmem)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    · exact h.step D prod df ht hdt hn
    · exact Nat.lt_of_succ_lt hn

/-- The local length on the native ring, in the coheight presentation used by
the public local parameter theorem. -/
def nativeLength (P:Ideal NativeJets) [P.IsPrime] (f Q:NativeJets):ℕ∞ :=
  let L:=Localization.AtPrime P
  Order.coheight (Ideal.span {algebraMap NativeJets L f,algebraMap NativeJets L Q})

private abbrev quotientLengthAt {R:Type*} [CommRing R] (P:Ideal R) [P.IsPrime]
    (J:Ideal R):ℕ∞ :=
  let L:=Localization.AtPrime P
  Module.length L (L ⧸ J.map (algebraMap R L))

private theorem quotientLengthAt_pair {R:Type*} [CommRing R] (P:Ideal R) [P.IsPrime]
    (f Q:R) :
    quotientLengthAt P (Ideal.span {f,Q}) =
      Order.coheight (Ideal.span {algebraMap R (Localization.AtPrime P) f,
        algebraMap R (Localization.AtPrime P) Q}):=by
  simp only [quotientLengthAt,Module.length_quotient,Ideal.map_span,
    Set.image_insert_eq,Set.image_singleton]

theorem nativeLength_eq_length (P:Ideal NativeJets) [P.IsPrime] (f Q:NativeJets) :
    nativeLength P f Q = quotientLengthAt P (Ideal.span {f,Q}):=
  (quotientLengthAt_pair P f Q).symm

/-- The transverse direction is needed on just one element of P. The local
parameter produced by the length calculation then works in that direction. -/
theorem leading_of_length {P:Ideal NativeJets} [hp:P.IsPrime]
    {f Q:NativeJets} {n:ℕ} (hf:f ∈ P) (hq:Q ∈ P)
    (hs:MvPolynomial.pderiv 3 f ∉ P)
    (hproper: ∀ d:NativeJets,d ∉ P → ¬ f ∣ d*Q)
    (hlen:nativeLength P f Q = (n:ℕ∞))
    (i:Fin 4) (hdir: ∃ a ∈ P,implicitPartial f i a ∉ P) :
    ∃ t ∈ P,implicitPartial f i t ∉ P ∧ Leading P f Q t n:=by
  let L:=Localization.AtPrime P
  let ι:=algebraMap NativeJets L
  let m:=IsLocalRing.maximalIdeal L
  have hmem (x:NativeJets):ι x ∈ m ↔ x ∈ P:=
    IsLocalization.AtPrime.to_map_mem_maximal_iff L P x
  have hunit (x:NativeJets):IsUnit (ι x) ↔ x ∉ P:=
    IsLocalization.AtPrime.isUnit_to_map_iff L P x
  have clearDen {J:Ideal NativeJets} {x:NativeJets} (h:ι x ∈ J.map ι) :
      ∃ d:NativeJets,d ∉ P ∧ d*x ∈ J:=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L J x).mp h
  have notdiv:ι Q ∉ Ideal.span {ι f}:=by
    intro h
    have h' :ι Q ∈ (Ideal.span {f}).map ι:=by
      rw [Ideal.map_span,Set.image_singleton]
      exact h
    obtain ⟨d,hd,hx⟩:=clearDen h'
    exact hproper d hd (Ideal.mem_span_singleton.mp hx)
  have reg:IsRegularLocalRing L:=IsRegularRing.isRegularLocalRing_localization P
  have fac:UniqueFactorizationMonoid L:=
    UniqueFactorizationMonoid.of_isLocalization P.primeCompl L
  have dom:IsDomain L:=inferInstance
  have hsq:ι f ∉ m ^ 2:=not_square P hf (coord 3) (coord_prod 3) hs
  obtain ⟨T,U,hm,hu,hqT⟩:=
    @K1_13_6_1_3_2.local_order L inferInstance dom reg fac (ι f) (ι Q) n
      ((hmem _).mpr hf) ((hmem _).mpr hq) hsq notdiv hlen
  change m = Ideal.span {ι f,T} at hm
  obtain ⟨⟨t,dt⟩,ht⟩:=IsLocalization.surj P.primeCompl T
  obtain ⟨⟨u,du⟩,hu'⟩:=IsLocalization.surj P.primeCompl U
  change T * ι dt.val = ι t at ht
  change U * ι du.val = ι u at hu'
  have htM:T ∈ m:=hm.symm ▸ Ideal.subset_span (by simp)
  have htp:t ∈ P:= (hmem t).mp (ht ▸ m.mul_mem_right _ htM)
  have hup:u ∉ P:= (hunit u).mp (hu' ▸ hu.mul ((hunit du.val).mpr du.property))
  refine ⟨t,htp,?_,?_⟩
  · have gen: (Ideal.span {f,t}).map ι = m:=by
      rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,← ht]
      rw [hm]
      simp only [Ideal.span_insert,Ideal.span_singleton_mul_right_unit
        ((hunit dt.val).mpr dt.property)]
    obtain ⟨a,ha,hda⟩:=hdir
    have hl:ι a ∈ (Ideal.span {f,t}).map ι:=gen.symm ▸ (hmem a).mpr ha
    obtain ⟨e,he,hea⟩:=clearDen hl
    obtain ⟨c,w,heq⟩:=Ideal.mem_span_pair.mp hea
    intro hdt
    let D:=implicitPartial f i
    have dh:D e*a + e*D a = D c*f + c*D f + (D w*t + w*D t):=by
      have eq:=congrArg (implicitPartial f i) heq.symm
      simpa only [D,implicit_prod,map_add] using eq
    have df:D f ∈ P:= (implicit_self f i).symm ▸ P.zero_mem
    have rhs:D e*a + e*D a ∈ P:=by
      rw [dh]
      exact P.add_mem (P.add_mem (P.mul_mem_left _ hf) (P.mul_mem_left _ df))
        (P.add_mem (P.mul_mem_left _ htp) (P.mul_mem_left _ hdt))
    exact hp.mul_notMem he hda ((P.add_mem_iff_right (P.mul_mem_left _ ha)).mp rhs)
  · let d:=du.val * dt.val ^ n
    have hd:d ∉ P:=hp.mul_notMem du.property
      (fun h => dt.property (hp.mem_of_pow_mem n h))
    have hx:ι (d*Q - u*t^n) = ι d * (ι Q - U*T^n):=by
      simp only [d,map_sub,map_mul,map_pow,← ht,← hu',mul_pow]
      ring
    have hmem' :ι (d*Q - u*t^n) ∈ (Ideal.span {f}).map ι:=by
      rw [Ideal.map_span,Set.image_singleton,hx]
      exact Ideal.mul_mem_left _ _ hqT
    obtain ⟨s,hsp,hsd⟩:=clearDen hmem'
    obtain ⟨b,hb⟩:=Ideal.mem_span_singleton.mp hsd
    refine ⟨s*d,s*u,b,hp.mul_notMem hsp hd,hp.mul_notMem hsp hup,?_⟩
    linear_combination hb

section Direction

open MvPolynomial

/-- First order Taylor expansion between two sections equal modulo a
square-zero ideal. It is valid over the imperfect native field. -/
private theorem first_order {k A:Type*} [Field k] [CommRing A] [Algebra k A]
    (φ ψ:MvPolynomial (Fin 4) k →ₐ[k] A) (J:Ideal A)
    (sq:J ^ 2 = ⊥) (hd: ∀ x,φ x - ψ x ∈ J) (x:MvPolynomial (Fin 4) k) :
    φ x = ψ x + ∑ i:Fin 4,(φ (MvPolynomial.X i) - ψ (MvPolynomial.X i)) *
      ψ (pderiv i x):=by
  induction x using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
    rw [← MvPolynomial.algebraMap_eq,φ.commutes,ψ.commutes]
  | add a b ha hb =>
    simp only [map_add,mul_add,Finset.sum_add_distrib]
    rw [ha,hb]
    ring
  | mul_X x j ih =>
    have hz: (φ x - ψ x) * (φ (MvPolynomial.X j) - ψ (MvPolynomial.X j)) = 0:=by
      apply Ideal.mem_bot.mp
      rw [← sq,pow_two]
      exact Ideal.mul_mem_mul (hd _) (hd _)
    have left: (∑ i,(φ (MvPolynomial.X i) - ψ (MvPolynomial.X i)) *
        (ψ (pderiv i x) * ψ (MvPolynomial.X j))) =
        (∑ i,(φ (MvPolynomial.X i) - ψ (MvPolynomial.X i)) * ψ (pderiv i x)) *
          ψ (MvPolynomial.X j):=by
      simp only [Finset.sum_mul,mul_assoc]
    have right: (∑ i,(φ (MvPolynomial.X i) - ψ (MvPolynomial.X i)) *
        (ψ x * ψ (pderiv i (MvPolynomial.X j)))) =
        (φ (MvPolynomial.X j) - ψ (MvPolynomial.X j)) * ψ x:=by
      rw [Finset.sum_eq_single j]
      · rw [pderiv_X_self,map_one,mul_one]
      · intro i _ hij
        rw [pderiv_X_of_ne hij.symm,map_zero,mul_zero,mul_zero]
      · exact fun hj => (hj (Finset.mem_univ j)).elim
    simp only [map_mul,pderiv_mul,map_add,mul_add,Finset.sum_add_distrib]
    rw [left,right]
    linear_combination ψ (MvPolynomial.X j) * ih + hz

private theorem conormal_sq {k A:Type*} [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    (loc:MvPolynomial (Fin 4) k →ₐ[k] A) (x:MvPolynomial (Fin 4) k)
    (hx:loc x ∈ IsLocalRing.maximalIdeal A)
    (hd: ∀ i,loc (pderiv i x) ∈ IsLocalRing.maximalIdeal A) :
    loc x ∈ IsLocalRing.maximalIdeal A ^ 2:=by
  let m:=IsLocalRing.maximalIdeal A
  let K:=IsLocalRing.ResidueField A
  have hm:m ^ 2 ≤ m:=Ideal.pow_le_self (by decide)
  let ρ: (A ⧸ m ^ 2) →ₐ[k] K:=Ideal.Quotient.factorₐ k hm
  have sur:Function.Surjective ρ:=Ideal.Quotient.factor_surjective hm
  let J:=RingHom.ker ρ.toRingHom
  have sq:J ^ 2 = ⊥ :=by
    change (RingHom.ker (Ideal.Quotient.factor hm)) ^ 2 = ⊥
    rw [Ideal.Quotient.factor_ker,← Ideal.map_pow,Ideal.map_quotient_self]
  have nil:IsNilpotent J:= ⟨2,sq⟩
  let s:=Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k K) ρ sur nil
  have hs (y:K):ρ (s y) = y:=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k K) ρ sur nil y
  let φ:= (Ideal.Quotient.mkₐ k (m ^ 2)).comp loc
  let ψ:=s.comp (ρ.comp φ)
  have diff (y):φ y - ψ y ∈ J:=by
    change ρ (φ y - s (ρ (φ y))) = 0
    rw [map_sub,hs,sub_self]
  have kill (y) (hy:loc y ∈ m):ψ y = 0:=by
    have e:ρ (φ y) = 0:=Ideal.Quotient.eq_zero_iff_mem.mpr hy
    change s (ρ (φ y)) = 0
    rw [e,map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ x = 0
  rw [first_order φ ψ J sq diff,kill x hx,zero_add]
  exact Finset.sum_eq_zero fun i _ => by rw [kill _ (hd i),mul_zero]

private theorem conormal_sq_at_prime {k:Type*} [Field k]
    (P:Ideal (MvPolynomial (Fin 4) k)) [P.IsPrime]
    (hsm:Algebra.FormallySmooth k (IsLocalRing.ResidueField (Localization.AtPrime P)))
    (y:MvPolynomial (Fin 4) k) (hy:y ∈ P) (hdy: ∀ i,pderiv i y ∈ P) :
    algebraMap (MvPolynomial (Fin 4) k) (Localization.AtPrime P) y ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ 2:=by
  let L:=Localization.AtPrime P
  let loc:MvPolynomial (Fin 4) k →ₐ[k] L:=
    IsScalarTower.toAlgHom k (MvPolynomial (Fin 4) k) L
  have mem (z:MvPolynomial (Fin 4) k) (hz:z ∈ P) :
      loc z ∈ IsLocalRing.maximalIdeal L:=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L P z).mpr hz
  exact @conormal_sq k L inferInstance inferInstance inferInstance inferInstance
    hsm loc y (mem y hy) (fun i => mem _ (hdy i))

private theorem le_of_le_sup_square {A:Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (I:Ideal A)
    (h:IsLocalRing.maximalIdeal A ≤ I ⊔ IsLocalRing.maximalIdeal A ^ 2) :
    IsLocalRing.maximalIdeal A ≤ I:=by
  let m:=IsLocalRing.maximalIdeal A
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I:=m) (IsNoetherian.noetherian _)
  · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  · change m ≤ I ⊔ m • m
    rw [smul_eq_mul,← pow_two]
    exact h

/-- If all the minors vanish, the local maximal ideal is generated by f.
Clear the denominator of Q in that ideal. -/
private theorem dvd_of_vanishing_minors {k:Type*} [Field k]
    {P:Ideal (MvPolynomial (Fin 4) k)} [P.IsPrime] {f Q:MvPolynomial (Fin 4) k}
    (hf:f ∈ P) (hq:Q ∈ P) (hs:pderiv 3 f ∉ P)
    (hsm:Algebra.FormallySmooth k (IsLocalRing.ResidueField (Localization.AtPrime P)))
    (hall: ∀ j:Fin 4,∀ x ∈ P,
      pderiv 3 f * pderiv j x - pderiv j f * pderiv 3 x ∈ P) :
    ∃ d:MvPolynomial (Fin 4) k,d ∉ P ∧ f ∣ d*Q:=by
  let L:=Localization.AtPrime P
  let m:=IsLocalRing.maximalIdeal L
  let ι:=algebraMap (MvPolynomial (Fin 4) k) L
  let I:=Ideal.span {ι f}
  have hu:= (IsLocalization.AtPrime.isUnit_to_map_iff L P (pderiv 3 f)).mpr hs
  have hle:m ≤ I ⊔ m ^ 2:=by
    have hm:P.map ι = m:=Localization.AtPrime.map_eq_maximalIdeal
    refine hm.symm.trans_le (Ideal.map_le_iff_le_comap.mpr ?_)
    intro x hx
    let y:=pderiv 3 f * x - pderiv 3 x * f
    have hy:y ∈ P:=P.sub_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ hf)
    have hdy (j:Fin 4):pderiv j y ∈ P:=by
      have e:pderiv j y =
          pderiv j (pderiv 3 f) * x - pderiv j (pderiv 3 x) * f +
            (pderiv 3 f * pderiv j x - pderiv j f * pderiv 3 x):=by
        dsimp only [y]
        rw [map_sub,pderiv_mul,pderiv_mul]
        ring
      rw [e]
      exact P.add_mem (P.sub_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ hf))
        (hall j x hx)
    have hy2:ι y ∈ m ^ 2:=conormal_sq_at_prime P hsm y hy hdy
    change ι x ∈ I ⊔ m ^ 2
    apply (Ideal.unit_mul_mem_iff_mem (I ⊔ m ^ 2) hu).mp
    have hif:ι (pderiv 3 x * f) ∈ I:=by
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hh:ι y + ι (pderiv 3 x * f) ∈ I ⊔ m ^ 2:=
      Ideal.add_mem _ (Ideal.mem_sup_right hy2) (Ideal.mem_sup_left hif)
    rw [← map_add,show y + pderiv 3 x * f = pderiv 3 f * x from sub_add_cancel _ _,
      map_mul] at hh
    exact hh
  have nak:m ≤ I:=le_of_le_sup_square I hle
  have hmQ:ι Q ∈ (Ideal.span {f}).map ι:=by
    rw [Ideal.map_span,Set.image_singleton]
    exact nak ((IsLocalization.AtPrime.to_map_mem_maximal_iff L P Q).mpr hq)
  obtain ⟨d,hd,hdq⟩:=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L
      (Ideal.span {f}) Q).mp hmQ
  exact ⟨d,hd,Ideal.mem_span_singleton.mp hdq⟩

/-- If every implicit direction killed P, the cotangent space would be
generated by the chart alone. Nakayama then contradicts proper intersection. -/
theorem exists_direction {P:Ideal NativeJets} [P.IsPrime] {f Q:NativeJets}
    (hf:f ∈ P) (hq:Q ∈ P) (hs:pderiv 3 f ∉ P)
    (hproper: ∀ d:NativeJets,d ∉ P → ¬ f ∣ d*Q)
    (hsm:Algebra.FormallySmooth GenericField
      (IsLocalRing.ResidueField (Localization.AtPrime P))) :
    ∃ i:Fin 4,∃ a ∈ P,implicitPartial f i a ∉ P:=by
  by_contra! hall
  have minors (j:Fin 4) (x:NativeJets) (hx:x ∈ P) :
      pderiv 3 f * pderiv j x - pderiv j f * pderiv 3 x ∈ P:=by
    rw [← implicit_apply f j x]
    exact hall j x hx
  obtain ⟨d,hd,hdq⟩:=dvd_of_vanishing_minors (k:=GenericField)
    (P:=P) (f:=f) (Q:=Q) hf hq hs hsm minors
  exact hproper d hd hdq

end Direction

/-- One standard geometric input, independent of the chosen two primes. -/
def FactorialAt (S:Polynomial Geom) (f:GeoJets):Prop:=
  ∃ h:IsDomain (Chart (markIdeal S) f),
    letI:=h
    UniqueFactorizationMonoid (Chart (markIdeal S) f)

private theorem prime_factor {R:Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {P:Ideal R} (hp:P.IsPrime)
    (x:R) (hx:x ≠ 0) (h:x ∈ P) :
    ∃ y:R,Prime y ∧ y ∣ x ∧ y ∈ P:=by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hx rfl).elim
  | h₂ x hu => exact (hp.ne_top (P.eq_top_of_isUnit_mem h hu)).elim
  | h₃ a b ha hb ih =>
    rcases hp.mem_or_mem h with h' | h'
    · exact ⟨b,hb,dvd_mul_right b a,h'⟩
    · obtain ⟨y,hy,hya,hyP⟩:=ih ha h'
      exact ⟨y,hy,hya.trans (dvd_mul_left a b),hyP⟩

theorem principal_of_factorial {B:Ideal GeoJets} {S:Polynomial Geom}
    {f Q:GeoJets} (hb: (Ideal.span {f,Q}).IsMinimalPrime B)
    (hm:B ≤ markIdeal S) (hfac:FactorialAt S f):PrincipalAt S f B:=by
  obtain ⟨dom,fac⟩:=hfac
  let:IsDomain (Chart (markIdeal S) f):=dom
  let:UniqueFactorizationMonoid (Chart (markIdeal S) f):=fac
  let ρ:=onChart (markIdeal S) f
  have hf:f ∈ B:=hb.le (Ideal.subset_span (by simp))
  have hq:Q ∈ B:=hb.le (Ideal.subset_span (by simp))
  obtain ⟨hp,he⟩:=branch_image (markIdeal S) f hb.isPrime hm hf
  have zero:ρ f = 0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have minimal {T:Ideal (Chart (markIdeal S) f)} (ht:T.IsPrime)
      (hqt:ρ Q ∈ T) (hle:T ≤ B.map ρ):B.map ρ ≤ T:=by
    let:T.IsPrime:=ht
    rw [Ideal.map_le_iff_le_comap]
    have hsub:Ideal.span {f,Q} ≤ T.comap ρ:=by
      have hfT:f ∈ T.comap ρ:=by
        change ρ f ∈ T
        rw [zero]
        exact T.zero_mem
      have hqT:Q ∈ T.comap ρ:=hqt
      exact Ideal.span_le.mpr
        (Set.insert_subset_iff.mpr ⟨hfT,Set.singleton_subset_iff.mpr hqT⟩)
    exact hb.2 ⟨Ideal.IsPrime.comap ρ,hsub⟩ ((Ideal.comap_mono hle).trans_eq he)
  by_cases hz:ρ Q = 0
  · have h0:B.map ρ ≤ ⊥ :=
      minimal (T:= ⊥) (by infer_instance) (Ideal.mem_bot.mpr hz) bot_le
    exact ⟨0,(le_bot_iff.mp h0).trans (Ideal.span_singleton_eq_bot.mpr rfl).symm⟩
  obtain ⟨a,ha,hdiv,haB⟩:=prime_factor hp (ρ Q) hz (Ideal.mem_map_of_mem _ hq)
  have hle:= (Ideal.span_singleton_le_iff_mem (B.map ρ)).mpr haB
  exact ⟨a,le_antisymm (minimal (Ideal.isPrime_span_singleton_of_prime ha)
    (Ideal.mem_span_singleton.mpr hdiv) hle) hle⟩

section Weights

open MvPolynomial

/-- Each differentiation adds at most one copy of the equation's weight.
Taking weights 1 and Fin.val gives simultaneous total and index bounds. -/
theorem implicit_weight (w:Fin 4 → ℕ) (f Q:NativeJets) (i:Fin 4) (n:ℕ) :
    MvPolynomial.weightedTotalDegree w ((implicitPartial f i)^[n] Q) ≤
    MvPolynomial.weightedTotalDegree w Q + n * MvPolynomial.weightedTotalDegree w f:=by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',implicit_apply]
      have hprod (j k:Fin 4) :
          weightedTotalDegree w (pderiv j f * pderiv k ((implicitPartial f i)^[n] Q)) ≤
            weightedTotalDegree w Q + (n+1) * weightedTotalDegree w f:=by
        apply (weightedTotalDegree_mul_le w _ _).trans
        apply (Nat.add_le_add (weightedTotalDegree_pderiv_le w j f)
          ((weightedTotalDegree_pderiv_le w k _).trans ih)).trans
        rw [Nat.succ_mul]
        omega
      apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      exact Submodule.sub_mem _
        (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr (hprod 3 i))
        (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr (hprod i 3))

end Weights

/-- A single cut, proper on the native prime, with order at each assigned
mark on the chart. It also cuts every prime over P properly. -/
structure AssignedCut (P:Ideal NativeJets) (f Q:NativeJets) (n:ℕ)
    (Γ:Finset K1.K) (s:K1.K → Polynomial K1.K) (T:NativeJets):Prop where
  proper:T ∉ P
  geometric: ∀ B:Ideal GeoJets,B.comap base = P → base T ∉ B
  weights: ∀ w:Fin 4 → ℕ,MvPolynomial.weightedTotalDegree w T ≤
    MvPolynomial.weightedTotalDegree w Q + n * MvPolynomial.weightedTotalDegree w f
  native: ∀ γ ∈ Γ,T ∈ contact (nativeMark (extend (s γ))) f n
  extended: ∀ γ ∈ Γ,base T ∈ contact (markIdeal (extend (s γ))) (base f) n

/-- Native interface when a nonzero conormal minor is already available. -/
theorem assigned_split_cut {P:Ideal NativeJets} [P.IsPrime] {B C:Ideal GeoJets}
    {f Q:NativeJets} {n:ℕ} {Γ:Finset K1.K} {s:K1.K → Polynomial K1.K}
    (hb:B.IsPrime) (hc:C.IsPrime) (hB:B.comap base = P) (hC:C.comap base = P)
    (hne:B ≠ C) (hf:f ∈ P) (hq:Q ∈ P) (hs:MvPolynomial.pderiv 3 f ∉ P)
    (hproper: ∀ d:NativeJets,d ∉ P → ¬ f ∣ d*Q)
    (hlen:nativeLength P f Q = (n:ℕ∞)) (hn:n < K1.p)
    (hminor: ∃ i:Fin 4,∃ a ∈ P,implicitPartial f i a ∉ P)
    (hm: ∀ γ ∈ Γ,P ≤ nativeMark (extend (s γ)))
    (hreg: ∀ γ ∈ Γ,MvPolynomial.pderiv 3 (base f) ∉ markIdeal (extend (s γ)))
    (hgen: ∀ γ ∈ Γ,PrincipalAt (extend (s γ)) (base f) B ∧
      PrincipalAt (extend (s γ)) (base f) C) :
    ∃ i:Fin 4,AssignedCut P f Q n Γ s ((implicitPartial f i)^[n] Q):=by
  obtain ⟨i,hdir⟩:=hminor
  obtain ⟨t,ht,hdt,he⟩:=leading_of_length hf hq hs hproper hlen i hdir
  let T:= (implicitPartial f i)^[n] Q
  have htP:T ∉ P:=he.proper _ (implicit_prod f i) hf (implicit_self f i) ht hdt hn
  have hord (γ) (hγ:γ ∈ Γ):T ∈ contact (nativeMark (extend (s γ))) f n:=by
    obtain ⟨gb,gc⟩:=hgen γ hγ
    have hdouble:=split_order hb hc hB hC hne hf (he.order ht)
      (hm γ hγ) (hreg γ hγ) gb gc
    exact iterate_contact _ (implicit_prod f i) _ (implicit_self f i) n n hdouble
  refine ⟨i,⟨htP,?_,fun w => implicit_weight w f Q i n,hord,?_⟩⟩
  · intro A hA hmem
    exact htP (hA ▸ (show T ∈ A.comap base from hmem))
  · intro γ hγ
    have h:=Ideal.mem_map_of_mem base (hord γ hγ)
    rw [contact,Ideal.map_sup,Ideal.map_pow,map_nativeMark,Ideal.map_span,
      Set.image_singleton] at h
    exact h

/-- Incidence with an assigned branch. Different labels may have been assigned
different geometric primes over the same P. -/
def Assigned (P:Ideal NativeJets) (S:Polynomial Geom):Prop:=
  ∃ A:Ideal GeoJets,A.IsPrime ∧ A.comap base = P ∧ A ≤ markIdeal S

theorem Assigned.native {P:Ideal NativeJets} {S:Polynomial Geom}
    (h:Assigned P S):P ≤ nativeMark S:=by
  obtain ⟨A,_,e,hA⟩:=h
  exact e.symm.trans_le (Ideal.comap_mono hA)

private theorem regular_row {f:Row 4} {S:Polynomial Geom}
    (h:atJet (separant f) S ≠ 0) :
    MvPolynomial.pderiv 3 (base (nativeRow f)) ∉ markIdeal S:=by
  rw [base_row,toGeneric,MvPolynomial.pderiv_map]
  intro hx
  have he:=RingHom.mem_ker.mp hx
  change MvPolynomial.eval _ (MvPolynomial.map genericCoeffs (separant f)) = 0 at he
  rw [MvPolynomial.eval_map] at he
  change MvPolynomial.eval₂ genericCoeffs (⇑genericCoeffs ∘ jet S) (separant f) = 0 at he
  rw [← MvPolynomial.eval₂_comp] at he
  exact h ((map_eq_zero_iff _ K1_13_7_1.genericCoeffs_injective).mp he)

/-- Physical row interface to split removal. The two minimal primes of the
geometric pair need not be the original assignments. The length is native.
No comparison with the length of a simple curve on one branch is made. -/
theorem assigned_split_removal {P:Ideal NativeJets} [P.IsPrime] {B C:Ideal GeoJets}
    {f Q:Row 4} {n:ℕ} {Γ:Finset K1.K} {s:K1.K → Polynomial K1.K}
    (hb: (intersectionIdeal f Q).IsMinimalPrime B)
    (hc: (intersectionIdeal f Q).IsMinimalPrime C)
    (hB:B.comap base = P) (hC:C.comap base = P) (hne:B ≠ C)
    (hirr:Irreducible f) (hnd: ¬ f ∣ Q)
    (hlen:nativeLength P (nativeRow f) (nativeRow Q) = (n:ℕ∞))
    (hn:n < K1.p)
    (hsm:Algebra.FormallySmooth GenericField
      (IsLocalRing.ResidueField (Localization.AtPrime P)))
    (hneΓ:Γ.Nonempty) (hm: ∀ γ ∈ Γ,Assigned P (extend (s γ)))
    (hreg: ∀ γ ∈ Γ,atJet (separant f) (extend (s γ)) ≠ 0)
    (hfac: ∀ γ ∈ Γ,FactorialAt (extend (s γ)) (toGeneric f)) :
    ∃ i:Fin 4,AssignedCut P (nativeRow f) (nativeRow Q) n Γ s
      ((implicitPartial (nativeRow f) i)^[n] (nativeRow Q)):=by
  have hf:toGeneric f ∈ B:=hb.le (Ideal.subset_span (by simp))
  have hq:toGeneric Q ∈ B:=hb.le (Ideal.subset_span (by simp))
  have hp (x:Row 4) (hx:toGeneric x ∈ B):nativeRow x ∈ P:=by
    rw [← hB,Ideal.mem_comap,base_row]
    exact hx
  have hproper (d:NativeJets) (hd:d ∉ P) (hdv:nativeRow f ∣ d * nativeRow Q) :
      False:=by
    have hdv' :=map_dvd base hdv
    rw [map_mul,base_row,base_row] at hdv'
    have hdB:=B.mem_of_dvd
      ((K1_13_7_1.proper_generic f Q hirr hnd).dvd_of_dvd_mul_right hdv') hf
    exact hd (hB ▸ (show d ∈ B.comap base from hdB))
  have hs:MvPolynomial.pderiv 3 (nativeRow f) ∉ P:=by
    obtain ⟨γ,hγ⟩:=hneΓ
    intro h
    have hmem:= (hm γ hγ).native h
    apply regular_row (hreg γ hγ)
    rw [base,MvPolynomial.pderiv_map]
    exact hmem
  have hminor:=exists_direction (hp f hf) (hp Q hq) hs hproper hsm
  refine assigned_split_cut hb.isPrime hc.isPrime hB hC hne (hp f hf) (hp Q hq)
    hs hproper hlen hn hminor (fun γ hγ => (hm γ hγ).native)
    (fun γ hγ => regular_row (hreg γ hγ)) ?_
  intro γ hγ
  rw [base_row]
  have hnM:= (hm γ hγ).native
  exact ⟨principal_of_factorial hb (branch_le_mark hB hnM) (hfac γ hγ),
    principal_of_factorial hc (branch_le_mark hC hnM) (hfac γ hγ)⟩

section Prices

/-- Low window for 6979. -/
def lowLambda:ℚ:= (262144 * 133500:ℚ) / 179643

def q₀ (b j:ℕ):ℚ:=
  max (32160 / (b:ℚ)) (13920 / ((max 1 j:ℕ):ℚ))

theorem q₀_lower {b:ℕ} (hb:0 < b) (hcap:b ≤ 311) (j:ℕ) :
    100 ≤ q₀ b j:=by
  unfold q₀
  refine le_trans ?_ (le_max_left _ _)
  apply (le_div_iff₀ (Nat.cast_pos.mpr hb: (0:ℚ) < b)).mpr
  have h: (b:ℚ) ≤ 311:=by exact_mod_cast hcap
  linarith

/-- Total and index degree in a common slope. -/
def FitsSlope (x:NativeJets) (b j:ℕ) (c:ℚ):Prop:=
  ((MvPolynomial.weightedTotalDegree 1 x:ℕ):ℚ) ≤ c*b ∧
    ((MvPolynomial.weightedTotalDegree Fin.val x:ℕ):ℚ) ≤ c*j

theorem fits_regular {Q:NativeJets} {b j:ℕ} (hb:0 < b)
    (ht:MvPolynomial.weightedTotalDegree 1 Q ≤ 32160)
    (hi:MvPolynomial.weightedTotalDegree Fin.val Q ≤ 13920) :
    FitsSlope Q b (j+1) (q₀ b j):=by
  constructor
  · have ht' : ((MvPolynomial.weightedTotalDegree 1 Q:ℕ):ℚ) ≤ 32160:=by
      exact_mod_cast ht
    have h:32160 / (b:ℚ) ≤ q₀ b j:=by
      unfold q₀
      exact le_max_left _ _
    exact ht'.trans ((div_le_iff₀ (Nat.cast_pos.mpr hb: (0:ℚ) < b)).mp h)
  · have hi' : ((MvPolynomial.weightedTotalDegree Fin.val Q:ℕ):ℚ) ≤ 13920:=by
      exact_mod_cast hi
    have hj: (0:ℚ) < ((max 1 j:ℕ):ℚ):=Nat.cast_pos.mpr (by omega)
    have h:13920 / ((max 1 j:ℕ):ℚ) ≤ q₀ b j:=by
      unfold q₀
      exact le_max_right _ _
    have hq:0 ≤ q₀ b j:=le_trans (by positivity) h
    have hj' : ((max 1 j:ℕ):ℚ) ≤ ((j+1:ℕ):ℚ):=by
      exact_mod_cast (show max 1 j ≤ j+1 by omega)
    exact hi'.trans (((div_le_iff₀ hj).mp h).trans
      (mul_le_mul_of_nonneg_left hj' hq))

variable {P:Ideal NativeJets} {f Q T:NativeJets} {n b j:ℕ}
    {Γ:Finset K1.K} {s:K1.K → Polynomial K1.K} {mass:ℚ}

theorem AssignedCut.fits (cut:AssignedCut P f Q n Γ s T) {q:ℚ}
    (hf:FitsSlope f b j 1) (hq:FitsSlope Q b j q) :
    FitsSlope T b j (q + 2*(n:ℚ)):=by
  have aux {a c t d:ℕ} (h:t ≤ c + n*a)
      (ha: (a:ℚ) ≤ 1*(d:ℚ)) (hc: (c:ℚ) ≤ q*(d:ℚ)) :
      (t:ℚ) ≤ (q + 2*(n:ℚ))*(d:ℚ):=by
    have h' : (t:ℚ) ≤ (c:ℚ) + (n:ℚ)*(a:ℚ):=by exact_mod_cast h
    have hn: (0:ℚ) ≤ n:=Nat.cast_nonneg _
    rw [one_mul] at ha
    calc
      (t:ℚ) ≤ (c:ℚ) + (n:ℚ)*a:=h'
      _ ≤ q*(d:ℚ) + (n:ℚ)*d:=add_le_add hc (mul_le_mul_of_nonneg_left ha hn)
      _ = (q + (n:ℚ))*d:= (add_mul _ _ _).symm
      _ ≤ _:=mul_le_mul_of_nonneg_right (by linarith only [hn]) (Nat.cast_nonneg d)
  exact ⟨aux (d:=b) (cut.weights 1) hf.1 hq.1,
    aux (d:=j) (cut.weights Fin.val) hf.2 hq.2⟩

/-- Input from the proper-section and one-site estimates. It concerns arbitrary
proper cutters, and measures contact modulo the surface ideal itself. -/
def SectionEstimate (P:Ideal NativeJets) (Γ:Finset K1.K) (s:K1.K → Polynomial K1.K)
    (b j:ℕ) (mass:ℚ):Prop:=
  ∀ x:NativeJets,x ∉ P → ∀ r:ℕ,0 < r →
    (∀ γ ∈ Γ,x ∈ nativeMark (extend (s γ)) ^ r ⊔ P) →
    ∀ c:ℚ,0 ≤ c → FitsSlope x b j c →
      (r:ℚ)*Γ.card ≤ 2*lowLambda*c*mass

theorem AssignedCut.charge (cut:AssignedCut P f Q n Γ s T) (hf:f ∈ P)
    (hn:0 < n) (site:SectionEstimate P Γ s b j mass) {q:ℚ} (h0:0 ≤ q)
    (h1:FitsSlope f b j 1) (h2:FitsSlope Q b j q) :
    (n:ℚ)*Γ.card ≤ 2*lowLambda*(q+2*(n:ℚ))*mass:=by
  refine site T cut.proper n hn ?_ (q + 2*(n:ℚ)) (by positivity) (cut.fits h1 h2)
  intro γ hγ
  have le:contact (nativeMark (extend (s γ))) f n ≤
      nativeMark (extend (s γ)) ^ n ⊔ P:=
    sup_le_sup le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr hf)
  exact le (cut.native γ hγ)

/-- The regular split comparison, including the smallest permitted large length.
The gap at e = 2n-1 is (q-2)((n-1)²+1) + 4. -/
theorem regular_comparison {q:ℚ} (hq:2 ≤ q) {e n:ℕ} (he:e < 2*n) :
    ((e:ℚ)-1)*(q+2*(n:ℚ)) ≤ (n:ℚ)^2*(q+2):=by
  have h: (e:ℚ)+1 ≤ 2*(n:ℚ):=by exact_mod_cast (Nat.succ_le_of_lt he)
  have hq' :0 ≤ q + 2*(n:ℚ):=by
    have:0 ≤ q:=by linarith
    positivity
  have h₁:=mul_le_mul_of_nonneg_right h hq'
  have h₂:=mul_nonneg (sub_nonneg.mpr hq)
    (add_nonneg (sq_nonneg ((n:ℚ)-1)) (by norm_num: (0:ℚ) ≤ 1))
  nlinarith only [h₁,h₂]

theorem AssignedCut.regular_bound (cut:AssignedCut P f Q n Γ s T) {e:ℕ}
    (hf:f ∈ P) (he:11 ≤ e) (hl:e < 2*n) (hb:0 < b) (hc:b ≤ 311)
    (h1:FitsSlope f b (j+1) 1)
    (ht:MvPolynomial.weightedTotalDegree 1 Q ≤ 32160)
    (hi:MvPolynomial.weightedTotalDegree Fin.val Q ≤ 13920)
    (hm:0 ≤ mass) (site:SectionEstimate P Γ s b (j+1) mass) :
    (Γ.card:ℚ) ≤ 2*lowLambda*(q₀ b j+2)*((n:ℚ)*mass) / ((e:ℚ)-1):=by
  have hn:0 < n:=by omega
  have hn' : (0:ℚ) < n:=Nat.cast_pos.mpr hn
  have he' :0 < (e:ℚ)-1:=sub_pos.mpr (by exact_mod_cast (show 1 < e by omega))
  have hq:=q₀_lower hb hc j
  have price:=cut.charge hf hn site (by linarith only [hq]:0 ≤ q₀ b j) h1
    (fits_regular hb ht hi)
  have compare:=regular_comparison (by linarith only [hq]:2 ≤ q₀ b j) hl
  have hlam:0 ≤ lowLambda:=by unfold lowLambda; positivity
  apply (le_div_iff₀ he').mpr
  refine le_of_mul_le_mul_left ?_ hn'
  calc
    _ = ((e:ℚ)-1) * ((n:ℚ)*Γ.card):=by ring
    _ ≤ ((e:ℚ)-1) * (2*lowLambda*(q₀ b j+2*(n:ℚ))*mass):=
      mul_le_mul_of_nonneg_left price he'.le
    _ = (2*lowLambda*mass) * (((e:ℚ)-1)*(q₀ b j+2*(n:ℚ))):=by ring
    _ ≤ (2*lowLambda*mass) * ((n:ℚ)^2*(q₀ b j+2)):=
      mul_le_mul_of_nonneg_left compare (mul_nonneg (mul_nonneg (by norm_num) hlam) hm)
    _ = _:=by ring

/-- Here n is the length of the predecessor pair, independent of the length
used in the singular size budget. -/
theorem AssignedCut.singular_bound (cut:AssignedCut P f Q n Γ s T)
    (hf:f ∈ P) (hn:0 < n) (h1:FitsSlope f b j 1) (h2:FitsSlope Q b j 1)
    (hm:0 ≤ mass) (site:SectionEstimate P Γ s b j mass) :
    (Γ.card:ℚ) ≤ 6*lowLambda*mass:=by
  have price:=cut.charge hf hn site zero_le_one h1 h2
  have hlam:0 ≤ lowLambda:=by unfold lowLambda; positivity
  have hn' : (1:ℚ) ≤ n:=by exact_mod_cast (show 1 ≤ n from hn)
  refine le_of_mul_le_mul_left (price.trans ?_) (Nat.cast_pos.mpr hn: (0:ℚ) < n)
  calc
    _ ≤ 2*lowLambda*(3*(n:ℚ))*mass:=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hn']) (mul_nonneg (by norm_num) hlam)) hm
    _ = _:=by ring

end Prices


end

end Koala6979.Part25
