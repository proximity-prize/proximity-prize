import ProximityPrize.SubmissionLower.Merge03Cycle
import ProximityPrize.SubmissionLower.Port79_19

/-! Selected geometry from Jet4_Step1Cut, Jet4_Step3Descent, Jet4_Subcase2bCertBase. -/

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000
namespace Koala6978.Jet4.Descent
section AlgClosureBridge
noncomputable section
open Polynomial MvPolynomial
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators
abbrev genericToAlg : K1_13_6.GenericField →+* K1_13_6.GeoField :=
  algebraMap K1_13_6.GenericField K1_13_6.GeoField
def toAlg5 : GeoJets5 →+* GeoJets5Alg :=
  MvPolynomial.map genericToAlg
def jetPoint5Alg (S : Polynomial K1_13.Geom) : Fin 5 → K1_13_6.GeoField :=
  fun i => genericToAlg (jetPoint5 S i)
def evalAlg5 (S : Polynomial K1_13.Geom) : GeoJets5Alg →+* K1_13_6.GeoField :=
  MvPolynomial.eval (jetPoint5Alg S)
theorem evalAlg5_toAlg5 (S : Polynomial K1_13.Geom) (Q : GeoJets5) :
    evalAlg5 S (toAlg5 Q) = genericToAlg (evalGeneric5 S Q) := by
  unfold evalAlg5 toAlg5 evalGeneric5 jetPoint5Alg
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ Q (RingHom.id _) genericToAlg (jetPoint5 S)).symm
end
end AlgClosureBridge
end Koala6978.Jet4.Descent
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000
namespace Koala6978.Jet4.Descent
section Subcase2cCert
open Finset K1_13
open scoped BigOperators
abbrev taylorLen77 : ℕ := K1_13.taylorLength
end Subcase2cCert
section Subcase2cPool
noncomputable section
open Polynomial Finset MvPolynomial
open P3 (I K)
open K1_13 (Geom Row shape embed atJet)
open K1_13_2_2 (JetExp)
open K1_13_6 (GeoJets GenericField GeoField genericCoeffs toGeneric separant intersectionIdeal cycleLength CanonicalChart Invariant markIdeal)
open scoped BigOperators
private theorem local_ring_2d_reg_gen (ZP : Ideal GeoJets) [ZP.IsPrime] (hZht : ZP.height = 2) :
    ∃ x y : Localization.AtPrime ZP,
      Ideal.span ({x, y} : Set (Localization.AtPrime ZP)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime ZP) ∧
      x ≠ 0 ∧ (∀ a : Localization.AtPrime ZP, x ∣ y * a → x ∣ a) := by
  classical
  let R := Localization.AtPrime ZP
  let m := IsLocalRing.maximalIdeal R
  obtain ⟨d, hd2, g, hg⟩ :=
    Koala6978.Jet4.AlgGeo.exists_generators_maximalIdeal_of_height_le ZP (h := 2) (by rw [hZht]; exact le_rfl)
  change Ideal.span (Set.range g) = m at hg
  have hkrull : ringKrullDim R = (2 : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height ZP R, hZht]; rfl
  have hm_not_princ : ∀ p : R, m ≠ Ideal.span {p} := by
    intro p hmp

    obtain ⟨c, hclast, hclen⟩ := Ideal.exists_ltSeries_length_eq_height ZP
    rw [hZht] at hclen
    have hcl2 : c.length = 2 := by exact_mod_cast hclen
    let Q0 := (c ⟨1, by omega⟩).asIdeal
    have hQ0_prime : Q0.IsPrime := (c ⟨1, by omega⟩).isPrime
    have hbot_lt_Q0 : (⊥ : Ideal GeoJets) < Q0 := by
      have h01 : (c ⟨0, by omega⟩).asIdeal < Q0 := c.step ⟨0, by omega⟩
      exact lt_of_le_of_lt bot_le h01
    have hQ0_lt_ZP : Q0 < ZP := by
      have h12 : Q0 < (c ⟨2, by omega⟩).asIdeal := c.step ⟨1, by omega⟩
      have hlast2 : (c ⟨2, by omega⟩).asIdeal = ZP := by
        have hidx : (⟨2, by omega⟩ : Fin (c.length + 1)) = Fin.last c.length := Fin.ext (by simp [hcl2])
        rw [hidx]
        exact congrArg PrimeSpectrum.asIdeal hclast
      exact hlast2 ▸ h12
    let Q := Q0.map (algebraMap GeoJets R)
    have hQ_disj : Disjoint (ZP.primeCompl : Set GeoJets) (Q0 : Set GeoJets) :=
      Set.disjoint_left.mpr fun s hs hsQ => hs (hQ0_lt_ZP.le hsQ)
    have hQ_prime : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint ZP.primeCompl R Q0 hQ0_prime hQ_disj
    have hQ_lt_m : Q < m := by
      refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hQ_prime.ne_top) fun heq => hQ0_lt_ZP.ne ?_
      have hcom : Q.comap (algebraMap GeoJets R) = Q0 := by
        apply le_antisymm
        · intro u hu
          rw [Ideal.mem_comap] at hu
          obtain ⟨⟨⟨w, hwQ0⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff ZP.primeCompl R).mp hu
          have hmem : s.1 * u ∈ Q0 := by
            have hmul : algebraMap GeoJets R (s.1 * u) = algebraMap GeoJets R w := by
              rw [map_mul]
              exact (mul_comm _ _).trans hs
            have hinj := IsLocalization.injective R (fun t ht => mem_nonZeroDivisors_of_ne_zero fun ht0 =>
              (Ideal.mem_primeCompl_iff.mp ht) (ht0 ▸ ZP.zero_mem))
            exact (hinj hmul) ▸ hwQ0
          exact (hQ0_prime.mem_or_mem hmem).resolve_left fun hsQ0 => s.2 (hQ0_lt_ZP.le hsQ0)
        · exact Ideal.le_comap_map
      rw [← hcom, heq]
      apply le_antisymm
      · intro u hu; by_contra hnot
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
          (Ideal.eq_top_of_isUnit_mem m hu (IsLocalization.map_units R (⟨u, hnot⟩ : ZP.primeCompl)))
      · intro u hu
        rw [Ideal.mem_comap, show m = ZP.map (algebraMap GeoJets R) from (Localization.AtPrime.map_eq_maximalIdeal (I := ZP)).symm]
        exact Ideal.mem_map_of_mem _ hu
    have hQ_ne_bot : Q ≠ ⊥ := by
      obtain ⟨u, huQ, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot_lt_Q0.ne'
      intro hbot
      have h0 : algebraMap GeoJets R u = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ huQ)
      exact hu0 (IsLocalization.injective R (fun s hs => mem_nonZeroDivisors_of_ne_zero fun hs0 =>
        (Ideal.mem_primeCompl_iff.mp hs) (hs0 ▸ ZP.zero_mem)) (h0.trans (map_zero _).symm))
    have hp_not_Q : p ∉ Q := fun hpQ => hQ_lt_m.not_ge (hmp ▸ (Ideal.span_singleton_le_iff_mem Q).mpr hpQ)
    have hQ_le_pow : ∀ n : ℕ, Q ≤ m ^ n := by
      intro n; induction n with
      | zero => simp [Ideal.one_eq_top]
      | succ n ih =>
        intro z hz
        have hzm : z ∈ Ideal.span {p} := hmp ▸ hQ_lt_m.le hz
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hzm
        have hwQ : w ∈ Q := (hQ_prime.mem_or_mem hz).resolve_left hp_not_Q
        rw [pow_succ']
        exact Ideal.mul_mem_mul (hmp ▸ Ideal.mem_span_singleton_self p) (ih hwQ)
    have hQ_bot : Q ≤ ⊥ := by
      rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal R).ne_top]
      exact le_iInf hQ_le_pow
    exact hQ_ne_bot (le_bot_iff.mp hQ_bot)
  have hd_eq2 : d = 2 := by
    by_contra hne
    have hd1 : d ≤ 1 := by omega
    cases d with
    | zero =>
      have : m = Ideal.span {(0 : R)} := by
        rw [← hg]; simp [Set.range_eq_empty_iff.mpr inferInstance]
      exact hm_not_princ 0 this
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0
      have hrange : Set.range g = {g 0} := by
        ext z; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ => by rw [Fin.eq_zero i] at hi; exact hi.symm, fun h => ⟨0, h.symm⟩⟩
      exact hm_not_princ (g 0) (by rw [← hg, hrange])
  subst hd_eq2
  let x := g 0
  let y := g 1
  have hspan : Ideal.span ({x, y} : Set R) = m := by
    rw [← hg]; congr 1; ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hxne : x ≠ 0 := by
    intro hx0; apply hm_not_princ y
    rw [← hspan, hx0]
    exact le_antisymm (Ideal.span_le.mpr (by rintro z (rfl | rfl); exact Ideal.zero_mem _; exact Ideal.subset_span rfl))
      (Ideal.span_mono (by intro z hz; exact Or.inr hz))

  refine ⟨x, y, hspan, hxne, ?_⟩
  intro a ⟨b, hab⟩
  obtain ⟨⟨x₀, sx⟩, hx_eq⟩ := IsLocalization.mk'_surjective ZP.primeCompl x
  obtain ⟨⟨y₀, sy⟩, hy_eq⟩ := IsLocalization.mk'_surjective ZP.primeCompl y
  obtain ⟨⟨a₀, sa⟩, ha_eq⟩ := IsLocalization.mk'_surjective ZP.primeCompl a
  obtain ⟨⟨b₀, sb⟩, hb_eq⟩ := IsLocalization.mk'_surjective ZP.primeCompl b
  dsimp only at hx_eq hy_eq ha_eq hb_eq
  rw [← hx_eq, ← hy_eq, ← ha_eq, ← hb_eq] at hab
  rw [← hx_eq, ← ha_eq]
  rw [← hx_eq] at hxne
  rw [← hx_eq, ← hy_eq] at hspan
  have hφ_inj : Function.Injective (algebraMap GeoJets R) :=
    IsLocalization.injective R (fun s hs => mem_nonZeroDivisors_of_ne_zero fun hs0 =>
      (Ideal.mem_primeCompl_iff.mp hs) (hs0 ▸ ZP.zero_mem))
  have hx₀ne : x₀ ≠ 0 := fun h0 => hxne (by rw [h0, IsLocalization.mk'_zero])

  have heqG : y₀ * a₀ * (sx.1 * sb.1) = x₀ * b₀ * (sy.1 * sa.1) := by
    apply hφ_inj
    have hsx : IsLocalization.mk' R x₀ sx * algebraMap GeoJets R sx.1 = algebraMap GeoJets R x₀ := IsLocalization.mk'_spec R x₀ sx
    have hsy : IsLocalization.mk' R y₀ sy * algebraMap GeoJets R sy.1 = algebraMap GeoJets R y₀ := IsLocalization.mk'_spec R y₀ sy
    have hsa : IsLocalization.mk' R a₀ sa * algebraMap GeoJets R sa.1 = algebraMap GeoJets R a₀ := IsLocalization.mk'_spec R a₀ sa
    have hsb : IsLocalization.mk' R b₀ sb * algebraMap GeoJets R sb.1 = algebraMap GeoJets R b₀ := IsLocalization.mk'_spec R b₀ sb
    simp only [map_mul]
    calc algebraMap GeoJets R y₀ * algebraMap GeoJets R a₀ * (algebraMap GeoJets R sx.1 * algebraMap GeoJets R sb.1)
        = (IsLocalization.mk' R y₀ sy * IsLocalization.mk' R a₀ sa) *
            (algebraMap GeoJets R sy.1 * algebraMap GeoJets R sa.1 * algebraMap GeoJets R sx.1 * algebraMap GeoJets R sb.1) := by
          rw [← hsy, ← hsa]; ring
      _ = (IsLocalization.mk' R x₀ sx * IsLocalization.mk' R b₀ sb) *
            (algebraMap GeoJets R sy.1 * algebraMap GeoJets R sa.1 * algebraMap GeoJets R sx.1 * algebraMap GeoJets R sb.1) := by rw [hab]
      _ = algebraMap GeoJets R x₀ * algebraMap GeoJets R b₀ * (algebraMap GeoJets R sy.1 * algebraMap GeoJets R sa.1) := by
          rw [← hsx, ← hsb]; ring

  have hno_common : ∀ p : GeoJets, Prime p → p ∈ ZP → p ∣ x₀ → ¬ p ∣ y₀ := by
    intro p hp hpZ hpx hpy
    have hpxR : algebraMap GeoJets R p ∣ IsLocalization.mk' R x₀ sx := by
      obtain ⟨q, rfl⟩ := hpx
      refine ⟨IsLocalization.mk' R q sx, ?_⟩
      have hu := IsLocalization.map_units R sx
      apply hu.mul_right_cancel
      rw [IsLocalization.mk'_spec, mul_assoc, IsLocalization.mk'_spec, map_mul]
    have hpyR : algebraMap GeoJets R p ∣ IsLocalization.mk' R y₀ sy := by
      obtain ⟨q, rfl⟩ := hpy
      refine ⟨IsLocalization.mk' R q sy, ?_⟩
      have hu := IsLocalization.map_units R sy
      apply hu.mul_right_cancel
      rw [IsLocalization.mk'_spec, mul_assoc, IsLocalization.mk'_spec, map_mul]
    have hmle : m ≤ Ideal.span {algebraMap GeoJets R p} := by
      rw [← hspan, Ideal.span_le]
      rintro z (rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr hpxR
      · exact Ideal.mem_span_singleton.mpr hpyR
    have hpm : algebraMap GeoJets R p ∈ m :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R ZP p).mpr hpZ
    exact hm_not_princ (algebraMap GeoJets R p) (le_antisymm hmle ((Ideal.span_singleton_le_iff_mem m).mpr hpm))

  have hfin : algebraMap GeoJets R x₀ ∣ algebraMap GeoJets R a₀ := by
    have hgen : ∀ (s : Multiset GeoJets) (a₁ : GeoJets),
        (∀ p ∈ s, Prime p) →
        (∀ p : GeoJets, Prime p → p ∈ ZP → p ∣ s.prod → ¬ p ∣ y₀) →
        s.prod ∣ y₀ * a₁ * (sx.1 * sb.1) → algebraMap GeoJets R s.prod ∣ algebraMap GeoJets R a₁ := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro a₁ _ _ _
        simp
      | cons p s ih =>
        intro a₁ hprimes hnc hdvd
        rw [Multiset.prod_cons] at hnc hdvd ⊢
        have hp_prime : Prime p := hprimes p (Multiset.mem_cons_self p s)
        have hs_primes : ∀ q ∈ s, Prime q := fun q hq => hprimes q (Multiset.mem_cons_of_mem hq)
        have hs_nc : ∀ q : GeoJets, Prime q → q ∈ ZP → q ∣ s.prod → ¬ q ∣ y₀ :=
          fun q hqp hqZ hqw => hnc q hqp hqZ (dvd_mul_of_dvd_right hqw p)
        by_cases hpZ : p ∈ ZP
        · have hp_not_y : ¬ p ∣ y₀ := hnc p hp_prime hpZ (dvd_mul_right p s.prod)
          have hp_not_s : ¬ p ∣ sx.1 * sb.1 := fun hd =>
            (ZP.primeCompl.mul_mem sx.2 sb.2) (ZP.mem_of_dvd hd hpZ)
          have hp_dvd_a : p ∣ a₁ := by
            rcases hp_prime.dvd_or_dvd (dvd_trans (dvd_mul_right p s.prod) hdvd) with hya | hsx_b
            · exact (hp_prime.dvd_or_dvd hya).resolve_left hp_not_y
            · exact absurd hsx_b hp_not_s
          obtain ⟨a', rfl⟩ := hp_dvd_a
          have hdvd' : s.prod ∣ y₀ * a' * (sx.1 * sb.1) := by
            obtain ⟨q, hq⟩ := hdvd
            refine ⟨q, mul_left_cancel₀ hp_prime.ne_zero ?_⟩
            linear_combination hq
          have hih := ih a' hs_primes hs_nc hdvd'
          rw [map_mul, map_mul]; exact mul_dvd_mul_left _ hih
        · have hpu : IsUnit (algebraMap GeoJets R p) := IsLocalization.map_units R (⟨p, hpZ⟩ : ZP.primeCompl)
          have hih := ih a₁ hs_primes hs_nc (dvd_trans (dvd_mul_left s.prod p) hdvd)
          rw [map_mul]; exact hpu.mul_left_dvd.mpr hih
    obtain ⟨f, hf_prime, hf_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors x₀ hx₀ne
    have hprod_dvd : algebraMap GeoJets R f.prod ∣ algebraMap GeoJets R a₀ :=
      hgen f a₀ hf_prime
        (fun p hp hpZ hpf => hno_common p hp hpZ (hpf.trans hf_assoc.dvd))
        (hf_assoc.dvd.trans ⟨b₀ * (sy.1 * sa.1), by linear_combination heqG⟩)
    exact (hf_assoc.symm.map (algebraMap GeoJets R)).dvd.trans hprod_dvd
  obtain ⟨q, hq⟩ := hfin
  have hsx_u := IsLocalization.map_units R sx
  obtain ⟨ua, hua⟩ := IsLocalization.map_units R sa
  refine ⟨q * algebraMap GeoJets R sx.1 * ((ua⁻¹ : Rˣ) : R), ?_⟩
  apply (hua ▸ ua.isUnit).mul_right_cancel
  rw [IsLocalization.mk'_spec, mul_assoc, mul_assoc, ← hua, Units.inv_mul, mul_one]
  have hsx := IsLocalization.mk'_spec R x₀ sx
  calc algebraMap GeoJets R a₀ = algebraMap GeoJets R x₀ * q := hq
    _ = (IsLocalization.mk' R x₀ sx * algebraMap GeoJets R sx.1) * q := by rw [hsx]
    _ = IsLocalization.mk' R x₀ sx * (q * algebraMap GeoJets R sx.1) := by ring
private theorem span_two_pow_decomp {R : Type*} [CommRing R] (x y : R) :
    ∀ d : ℕ, ∀ z ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1),
      ∃ u ∈ (Ideal.span ({x, y} : Set R)) ^ d, ∃ r : R, z = x * u + r * y ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro z hz
    rw [pow_one, Ideal.mem_span_pair] at hz
    obtain ⟨a, b, rfl⟩ := hz
    exact ⟨a, by simp, b, by ring⟩
  | succ d ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro w hw t ht
      rw [Ideal.mem_span_pair] at ht
      obtain ⟨a, b, rfl⟩ := ht
      obtain ⟨u, hu, r, rfl⟩ := ih w hw
      refine ⟨(a * x + b * y) * u + a * r * y ^ (d + 1), ?_, b * r, by ring⟩
      apply Ideal.add_mem
      · rw [pow_succ']; exact Ideal.mul_mem_mul (Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩) hu
      · have hy : y ^ (d + 1) ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1) :=
          Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) (d + 1)
        exact Ideal.mul_mem_left _ (a * r) hy
    · rintro _ _ ⟨u1, hu1, r1, rfl⟩ ⟨u2, hu2, r2, rfl⟩
      exact ⟨u1 + u2, Ideal.add_mem _ hu1 hu2, r1 + r2, by ring⟩
private theorem reg_seq_homog_vanish {R : Type*} [CommRing R] [IsDomain R]
    {x y : R} (hx : x ≠ 0) (hreg : ∀ a : R, x ∣ y * a → x ∣ a) :
    ∀ (d : ℕ) (c : Fin (d + 1) → R),
      (∑ i : Fin (d + 1), c i * x ^ (d - i.val) * y ^ i.val) ∈
        (Ideal.span ({x, y} : Set R)) ^ (d + 1) →
      ∀ i : Fin (d + 1), c i ∈ Ideal.span ({x, y} : Set R) := by
  have hreg_pow : ∀ (k : ℕ) (a : R), x ∣ y ^ k * a → x ∣ a := by
    intro k
    induction k with
    | zero => intro a h; simpa using h
    | succ k ih => intro a h; apply ih; apply hreg; rwa [pow_succ', mul_assoc] at h
  intro d
  induction d with
  | zero =>
    intro c hc i
    rw [Fin.eq_zero i]
    simpa [pow_one] using hc
  | succ d ih =>
    intro c hc
    obtain ⟨u, hu, r, hdecomp⟩ := span_two_pow_decomp x y (d + 1) _ hc

    rw [Fin.sum_univ_castSucc] at hdecomp
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc] at hdecomp
    have hfront_dvd : ∃ w : R, ∑ i : Fin (d + 1), c i.castSucc * x ^ (d + 1 - i.val) * y ^ i.val = x * w := by
      refine ⟨∑ i : Fin (d + 1), c i.castSucc * x ^ (d - i.val) * y ^ i.val, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      have hsub : d + 1 - i.val = (d - i.val) + 1 := by omega
      rw [hsub, pow_succ]; ring
    obtain ⟨w, hw⟩ := hfront_dvd
    have hdvd_last : x ∣ y ^ (d + 1) * (c (Fin.last (d + 1)) - r * y) := by
      refine ⟨u - w, ?_⟩
      have h1 : x * w + c (Fin.last (d + 1)) * y ^ (d + 1) = x * u + r * y ^ (d + 2) := hw ▸ hdecomp
      have h2 : y ^ (d + 2) = y ^ (d + 1) * y := pow_succ y (d + 1)
      rw [h2] at h1
      linear_combination h1
    have hlast_sub : x ∣ c (Fin.last (d + 1)) - r * y := hreg_pow (d + 1) _ hdvd_last
    obtain ⟨p, hp⟩ := hlast_sub
    have hclast_eq : c (Fin.last (d + 1)) = x * p + r * y := by linear_combination hp
    have hclast_mem : c (Fin.last (d + 1)) ∈ Ideal.span ({x, y} : Set R) := by
      rw [hclast_eq]; exact Ideal.mem_span_pair.mpr ⟨p, r, by ring⟩

    have hw_eq : w = u - p * y ^ (d + 1) := by
      apply mul_left_cancel₀ hx
      have h1 : x * w + c (Fin.last (d + 1)) * y ^ (d + 1) = x * u + r * y ^ (d + 2) := hw ▸ hdecomp
      rw [hclast_eq, show y ^ (d + 2) = y ^ (d + 1) * y from pow_succ y (d + 1)] at h1
      linear_combination h1
    have hw_mem : w ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1) := by
      rw [hw_eq]
      exact Ideal.sub_mem _ hu (Ideal.mul_mem_left _ p (Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) (d + 1)))

    have hw_def : w = ∑ i : Fin (d + 1), c i.castSucc * x ^ (d - i.val) * y ^ i.val := by
      apply mul_left_cancel₀ hx
      rw [← hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      have hsub : d + 1 - i.val = (d - i.val) + 1 := by omega
      rw [hsub, pow_succ]; ring
    have hih := ih (fun i => c i.castSucc) (hw_def ▸ hw_mem)
    intro i
    refine Fin.lastCases hclast_mem (fun j => hih j) i
private theorem mem_span_two_pow_iff {R : Type*} [CommRing R] (x y : R) :
    ∀ (d : ℕ) (z : R), z ∈ (Ideal.span ({x, y} : Set R)) ^ d ↔
      ∃ c : Fin (d + 1) → R, z = ∑ i : Fin (d + 1), c i * x ^ (d - i.val) * y ^ i.val := by
  intro d
  induction d with
  | zero =>
    intro z; simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_iff]
    exact ⟨fun _ => z, by simp⟩
  | succ d ih =>
    intro z
    constructor
    · intro hz
      obtain ⟨u, hu, r, rfl⟩ := span_two_pow_decomp x y d z hz
      obtain ⟨c, rfl⟩ := (ih u).mp hu
      refine ⟨Fin.lastCases r c, ?_⟩
      rw [Finset.mul_sum]
      symm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last,
        Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      have hsub : d + 1 - i.val = (d - i.val) + 1 := by omega
      rw [hsub, pow_succ]; ring
    · rintro ⟨c, rfl⟩
      apply Ideal.sum_mem
      intro i _
      have hx : x ^ (d + 1 - i.val) ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1 - i.val) :=
        Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl)) _
      have hy : y ^ i.val ∈ (Ideal.span ({x, y} : Set R)) ^ i.val :=
        Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) _
      have hm := Ideal.mul_mem_mul hx hy
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.isLt)] at hm
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ (c i) hm
private theorem reg_seq_2d_order_mul {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {x y : R} (hm : Ideal.span ({x, y} : Set R) = IsLocalRing.maximalIdeal R)
    (hx : x ≠ 0) (hreg : ∀ a : R, x ∣ y * a → x ∣ a)
    {u v : ℕ} {a b : R}
    (ha : a ∈ (IsLocalRing.maximalIdeal R) ^ u) (han : a ∉ (IsLocalRing.maximalIdeal R) ^ (u + 1))
    (hb : b ∈ (IsLocalRing.maximalIdeal R) ^ v) (hbn : b ∉ (IsLocalRing.maximalIdeal R) ^ (v + 1)) :
    a * b ∉ (IsLocalRing.maximalIdeal R) ^ (u + v + 1) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let κ := IsLocalRing.ResidueField R
  let π : R →+* κ := IsLocalRing.residue R
  have hkerπ (r : R) : π r = 0 ↔ r ∈ m := IsLocalRing.residue_eq_zero_iff r
  rw [← hm] at ha han hb hbn ⊢
  obtain ⟨ca, rfl⟩ := (mem_span_two_pow_iff x y u a).mp ha
  obtain ⟨cb, rfl⟩ := (mem_span_two_pow_iff x y v b).mp hb

  let Pa : Polynomial κ := ∑ i : Fin (u + 1), Polynomial.monomial i.val (π (ca i))
  let Pb : Polynomial κ := ∑ j : Fin (v + 1), Polynomial.monomial j.val (π (cb j))
  have hPa_ne : Pa ≠ 0 := by
    intro h0; apply han
    have hca : ∀ i : Fin (u + 1), ca i ∈ Ideal.span ({x, y} : Set R) := by
      intro i; rw [hm, ← hkerπ]
      have hc := congrArg (fun P : Polynomial κ => P.coeff i.val) h0
      simp only [Pa, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa using hc
      · intro j _ hji; simp [Fin.val_ne_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    apply Ideal.sum_mem; intro i _
    have h1 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl) : x ∈ Ideal.span ({x, y} : Set R)) (u - i.val)
    have h2 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl) : y ∈ Ideal.span ({x, y} : Set R)) i.val
    have h3 := Ideal.mul_mem_mul (Ideal.mul_mem_mul (hca i) h1) h2
    rwa [← pow_succ', ← pow_add, show u - i.val + 1 + i.val = u + 1 by have := i.isLt; omega] at h3
  have hPb_ne : Pb ≠ 0 := by
    intro h0; apply hbn
    have hcb : ∀ j : Fin (v + 1), cb j ∈ Ideal.span ({x, y} : Set R) := by
      intro j; rw [hm, ← hkerπ]
      have hc := congrArg (fun P : Polynomial κ => P.coeff j.val) h0
      simp only [Pb, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single j] at hc
      · simpa using hc
      · intro k _ hkj; simp [Fin.val_ne_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    apply Ideal.sum_mem; intro j _
    have h1 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl) : x ∈ Ideal.span ({x, y} : Set R)) (v - j.val)
    have h2 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl) : y ∈ Ideal.span ({x, y} : Set R)) j.val
    have h3 := Ideal.mul_mem_mul (Ideal.mul_mem_mul (hcb j) h1) h2
    rwa [← pow_succ', ← pow_add, show v - j.val + 1 + j.val = v + 1 by have := j.isLt; omega] at h3

  let cc (k : Fin (u + v + 1)) : R :=
    ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))).filter (fun p => p.1.val + p.2.val = k.val),
      ca p.1 * cb p.2
  have hprod_eq : (∑ i : Fin (u + 1), ca i * x ^ (u - i.val) * y ^ i.val) *
      (∑ j : Fin (v + 1), cb j * x ^ (v - j.val) * y ^ j.val) =
      ∑ k : Fin (u + v + 1), cc k * x ^ (u + v - k.val) * y ^ k.val := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hmaps : ∀ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))),
        (⟨p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩ : Fin (u + v + 1)) ∈ Finset.univ :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cc, Finset.sum_mul]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p; simp [Fin.ext_iff]
    · have hpk : p.1.val + p.2.val = k.val := (Finset.mem_filter.mp hp).2
      have h1 : u - p.1.val + (v - p.2.val) = u + v - k.val := by
        have := p.1.isLt; have := p.2.isLt; omega
      calc ca p.1 * x ^ (u - p.1.val) * y ^ p.1.val * (cb p.2 * x ^ (v - p.2.val) * y ^ p.2.val)
          = ca p.1 * cb p.2 * (x ^ (u - p.1.val) * x ^ (v - p.2.val)) * (y ^ p.1.val * y ^ p.2.val) := by ring
        _ = ca p.1 * cb p.2 * x ^ (u + v - k.val) * y ^ k.val := by rw [← pow_add, ← pow_add, h1, hpk]
  intro hmem
  rw [hprod_eq] at hmem
  have hcc_mem := reg_seq_homog_vanish hx hreg (u + v) cc hmem

  have hPaPb0 : Pa * Pb = 0 := by
    have hmul : Pa * Pb = ∑ k : Fin (u + v + 1), Polynomial.monomial k.val (π (cc k)) := by
      dsimp only [Pa, Pb]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hmaps : ∀ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (u + 1) × Fin (v + 1))),
          (⟨p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩ : Fin (u + v + 1)) ∈ Finset.univ :=
        fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmono_sum : ∀ (S : Finset (Fin (u + 1) × Fin (v + 1))) (f : Fin (u + 1) × Fin (v + 1) → R ⧸ m),
          Polynomial.monomial k.val (∑ p ∈ S, f p) = ∑ p ∈ S, Polynomial.monomial k.val (f p) :=
        fun S f => map_sum (Polynomial.monomial k.val) f S
      simp only [cc, map_sum, map_mul, hmono_sum]
      refine Finset.sum_congr ?_ fun p hp => ?_
      · ext p; simp [Fin.ext_iff]
      · have hpk : p.1.val + p.2.val = k.val := (Finset.mem_filter.mp hp).2
        rw [Polynomial.monomial_mul_monomial, hpk]
    rw [hmul]
    exact Finset.sum_eq_zero fun k _ => by
      have hck : cc k ∈ m := by change cc k ∈ IsLocalRing.maximalIdeal R; rw [← hm]; exact hcc_mem k
      rw [(hkerπ _).mpr hck, Polynomial.monomial_zero_right]
  exact mul_ne_zero hPa_ne hPb_ne hPaPb0
private theorem exists_not_mem_maxPow (ZP : Ideal GeoJets) [ZP.IsPrime] {P : GeoJets} (hP : P ≠ 0) :
    ∃ n : ℕ, algebraMap GeoJets (Localization.AtPrime ZP) P ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ (n + 1) := by
  by_contra hno; push_neg at hno
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing
    (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : algebraMap GeoJets (Localization.AtPrime ZP) P ∈
      ⨅ n : ℕ, (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ n := by
    rw [Ideal.mem_iInf]; intro n
    cases n with
    | zero => simp [Ideal.one_eq_top]
    | succ k => exact hno k
  rw [hbot, Ideal.mem_bot] at hmem
  exact hP (IsLocalization.injective (Localization.AtPrime ZP)
    (fun s hs => mem_nonZeroDivisors_of_ne_zero fun h0 => (Ideal.mem_primeCompl_iff.mp hs) (h0 ▸ ZP.zero_mem))
    (hmem.trans (map_zero _).symm))
noncomputable def orderAtPrime (ZP : Ideal GeoJets) [ZP.IsPrime] (P : GeoJets) : ℕ := by
  classical
  exact if hP : P = 0 then 0 else Nat.find (exists_not_mem_maxPow ZP hP)
theorem mem_maxPow_orderAtPrime (ZP : Ideal GeoJets) [ZP.IsPrime] {P : GeoJets} (hP : P ≠ 0) :
    algebraMap GeoJets (Localization.AtPrime ZP) P ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ (orderAtPrime ZP P) := by
  classical
  unfold orderAtPrime; rw [dif_neg hP]
  cases hv : Nat.find (exists_not_mem_maxPow ZP hP) with
  | zero => simp [Ideal.one_eq_top]
  | succ k =>
    have hlt : k < Nat.find (exists_not_mem_maxPow ZP hP) := by omega
    have hnot := Nat.find_min (exists_not_mem_maxPow ZP hP) hlt
    push_neg at hnot
    exact hnot
theorem not_mem_maxPow_orderAtPrime_succ (ZP : Ideal GeoJets) [ZP.IsPrime] {P : GeoJets} (hP : P ≠ 0) :
    algebraMap GeoJets (Localization.AtPrime ZP) P ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ (orderAtPrime ZP P + 1) := by
  classical
  unfold orderAtPrime; rw [dif_neg hP]
  exact Nat.find_spec (exists_not_mem_maxPow ZP hP)
theorem le_orderAtPrime_of_mem_maxPow (ZP : Ideal GeoJets) [ZP.IsPrime] {P : GeoJets} (hP : P ≠ 0)
    {v : ℕ} (hmem : algebraMap GeoJets (Localization.AtPrime ZP) P ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ v) :
    v ≤ orderAtPrime ZP P := by
  by_contra hlt
  have hle : orderAtPrime ZP P + 1 ≤ v := by omega
  exact not_mem_maxPow_orderAtPrime_succ ZP hP (Ideal.pow_le_pow_right hle hmem)
theorem orderAtPrime_mul (ZP : Ideal GeoJets) [ZP.IsPrime] (hZht : ZP.height = 2)
    {P Q : GeoJets} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    orderAtPrime ZP (P * Q) = orderAtPrime ZP P + orderAtPrime ZP Q := by
  obtain ⟨x, y, hm, hx, hreg⟩ := local_ring_2d_reg_gen ZP hZht
  have hle : orderAtPrime ZP P + orderAtPrime ZP Q ≤ orderAtPrime ZP (P * Q) := by
    apply le_orderAtPrime_of_mem_maxPow ZP (mul_ne_zero hP hQ)
    rw [map_mul, pow_add]
    exact Ideal.mul_mem_mul (mem_maxPow_orderAtPrime ZP hP) (mem_maxPow_orderAtPrime ZP hQ)
  have hge : orderAtPrime ZP (P * Q) ≤ orderAtPrime ZP P + orderAtPrime ZP Q := by
    by_contra hgt
    have hmem := Ideal.pow_le_pow_right (show orderAtPrime ZP P + orderAtPrime ZP Q + 1 ≤ orderAtPrime ZP (P * Q) by omega)
      (mem_maxPow_orderAtPrime ZP (mul_ne_zero hP hQ))
    rw [map_mul] at hmem
    exact reg_seq_2d_order_mul hm hx hreg
      (mem_maxPow_orderAtPrime ZP hP) (not_mem_maxPow_orderAtPrime_succ ZP hP)
      (mem_maxPow_orderAtPrime ZP hQ) (not_mem_maxPow_orderAtPrime_succ ZP hQ) hmem
  omega
private theorem length_mod_maxPow_2d (ZP : Ideal GeoJets) [ZP.IsPrime] (hZht : ZP.height = 2) :
    ∀ M : ℕ, Module.length (Localization.AtPrime ZP)
      ((Localization.AtPrime ZP) ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ M) =
      ((M * (M + 1) / 2 : ℕ) : ℕ∞) := by
  classical
  let R := Localization.AtPrime ZP
  let m := IsLocalRing.maximalIdeal R
  let κ := IsLocalRing.ResidueField R
  obtain ⟨x, y, hm, hx, hreg⟩ := local_ring_2d_reg_gen ZP hZht
  change Ideal.span ({x, y} : Set R) = m at hm
  intro M
  induction M with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    simp [Module.length_eq_zero_iff.mpr this]
  | succ M ih =>

    let K : Submodule R (R ⧸ m ^ (M + 1)) := Submodule.map (m ^ (M + 1)).mkQ (m ^ M)
    have hquot : Nonempty (((R ⧸ m ^ (M + 1)) ⧸ K) ≃ₗ[R] (R ⧸ m ^ M)) := by
      have hle : m ^ (M + 1) ≤ m ^ M := Ideal.pow_le_pow_right (Nat.le_succ M)
      exact ⟨Submodule.quotientQuotientEquivQuotient (m ^ (M + 1)) (m ^ M) hle⟩
    have hadd : Module.length R (R ⧸ m ^ (M + 1)) =
        Module.length R K + Module.length R (R ⧸ m ^ M) := by
      have h := Module.length_eq_add_of_exact (K.subtype) (K.mkQ)
        (Submodule.subtype_injective K) (Submodule.mkQ_surjective K)
        (LinearMap.exact_subtype_mkQ K)
      rw [h, (LinearEquiv.length_eq (Classical.choice hquot))]

    have hK_len : Module.length R K = ((M + 1 : ℕ) : ℕ∞) := by
      let f : (Fin (M + 1) → R) →ₗ[R] K :=
        { toFun := fun c => ⟨(m ^ (M + 1)).mkQ (∑ i : Fin (M + 1), c i * x ^ (M - i.val) * y ^ i.val),
            Submodule.mem_map_of_mem (by
              rw [← hm]; exact (mem_span_two_pow_iff x y M _).mpr ⟨c, rfl⟩)⟩
          map_add' := fun a b => by
            apply Subtype.ext; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]; rfl
          map_smul' := fun r a => by
            apply Subtype.ext
            change (m ^ (M + 1)).mkQ (∑ i : Fin (M + 1), (r * a i) * x ^ (M - i.val) * y ^ i.val) =
              r • (m ^ (M + 1)).mkQ (∑ i : Fin (M + 1), a i * x ^ (M - i.val) * y ^ i.val)
            simp_rw [mul_assoc, ← Finset.mul_sum, ← smul_eq_mul, map_smul] }
      have hfsurj : Function.Surjective f := by
        rintro ⟨z, hz⟩
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
        rw [← hm] at hw
        obtain ⟨c, rfl⟩ := (mem_span_two_pow_iff x y M w).mp hw
        exact ⟨c, rfl⟩
      have hfker : LinearMap.ker f = Submodule.pi Set.univ (fun _ : Fin (M + 1) => m) := by
        ext c
        dsimp only [f]
        simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff, ZeroMemClass.coe_zero,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_pi, Set.mem_univ, true_implies]
        constructor
        · intro hc i
          rw [← hm] at hc ⊢
          exact reg_seq_homog_vanish hx hreg M c hc i
        · intro hc
          rw [← hm]
          apply Ideal.sum_mem; intro i _
          have h1 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl) : x ∈ Ideal.span ({x, y} : Set R)) (M - i.val)
          have h2 := Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl) : y ∈ Ideal.span ({x, y} : Set R)) i.val
          have h3 := Ideal.mul_mem_mul (Ideal.mul_mem_mul (hm.symm ▸ hc i) h1) h2
          rwa [← pow_succ', ← pow_add, show M - i.val + 1 + i.val = M + 1 by have := i.isLt; omega] at h3
      let qPi : ((Fin (M + 1) → R) ⧸ Submodule.pi Set.univ (fun _ : Fin (M + 1) => m)) ≃ₗ[R]
          (Fin (M + 1) → R ⧸ m) := by
        let φ : (Fin (M + 1) → R) →ₗ[R] (Fin (M + 1) → R ⧸ m) :=
          { toFun := fun c i => m.mkQ (c i)
            map_add' := fun a b => by ext i; exact map_add m.mkQ (a i) (b i)
            map_smul' := fun r a => by ext i; exact map_smul m.mkQ r (a i) }
        have hkerφ : LinearMap.ker φ = Submodule.pi Set.univ (fun _ : Fin (M + 1) => m) := by
          ext c
          rw [LinearMap.mem_ker, Submodule.mem_pi, _root_.funext_iff]
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Set.mem_univ, forall_true_left,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hsurjφ : Function.Surjective φ := fun d => by
          choose c hc using fun i => Submodule.mkQ_surjective m (d i)
          exact ⟨c, funext hc⟩
        exact (Submodule.quotEquivOfEq _ _ hkerφ.symm).trans (φ.quotKerEquivOfSurjective hsurjφ)
      let g : (Fin (M + 1) → R ⧸ m) ≃ₗ[R] K :=
        ((Submodule.quotEquivOfEq _ _ hfker).trans qPi).symm.trans
          (f.quotKerEquivOfSurjective hfsurj)
      rw [← LinearEquiv.length_eq g]
      have hsimple : IsSimpleModule R (R ⧸ m) := by
        letI : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
        letI : Field (R ⧸ m) := Ideal.Quotient.field m
        haveI : Nontrivial (Submodule R (R ⧸ m)) :=
          ⟨⟨⊥, ⊤, fun h => by
            have h1 : (1 : R ⧸ m) ∈ (⊥ : Submodule R (R ⧸ m)) := by rw [h]; trivial
            exact one_ne_zero ((Submodule.mem_bot R).mp h1)⟩⟩
        haveI : IsSimpleOrder (Submodule R (R ⧸ m)) := ⟨fun N => by
        by_cases hN : N = ⊥
        · exact Or.inl hN
        · right
          obtain ⟨z, hzN, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
          rw [eq_top_iff]
          intro w _
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (w * z⁻¹)
          have hrz : r • z = w := by
            change Ideal.Quotient.mk m r * z = w
            rw [hr, inv_mul_cancel_right₀ hz0]
          exact hrz ▸ N.smul_mem r hzN⟩
        exact ⟨⟩
      have hlen_fin : ∀ n : ℕ, Module.length R (Fin n → R ⧸ m) = (n : ℕ∞) := by
        intro n; induction n with
        | zero =>
          haveI : Subsingleton (Fin 0 → R ⧸ m) := ⟨fun a b => funext fun i => i.elim0⟩
          simp [Module.length_eq_zero_iff]
        | succ n ihn =>
          let finj : (R ⧸ m) →ₗ[R] (Fin (n + 1) → R ⧸ m) :=
            { toFun := fun x => Fin.cons x 0
              map_add' := fun a b => by ext i; refine Fin.cases ?_ ?_ i <;> simp
              map_smul' := fun r a => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
          let gproj : (Fin (n + 1) → R ⧸ m) →ₗ[R] (Fin n → R ⧸ m) :=
            { toFun := fun v => Fin.tail v
              map_add' := fun a b => by ext i; simp [Fin.tail]
              map_smul' := fun r a => by ext i; simp [Fin.tail] }
          have hfinj : Function.Injective finj := fun a b h => by
            have := congrFun h 0; simpa [finj] using this
          have hgsurj : Function.Surjective gproj := fun v => ⟨Fin.cons 0 v, by ext i; simp [gproj]⟩
          have hex : Function.Exact finj gproj := fun v => by
            constructor
            · intro hv
              refine ⟨v 0, ?_⟩
              ext i; refine Fin.cases (by simp [finj]) (fun j => ?_) i
              have := congrFun hv j; simpa [finj, gproj, Fin.tail] using this.symm
            · rintro ⟨x, rfl⟩; ext i; simp [finj, gproj]
          rw [Module.length_eq_add_of_exact finj gproj hfinj hgsurj hex,
            Module.length_eq_one_iff.mpr hsimple, ihn]
          push_cast; ring
      exact hlen_fin (M + 1)
    rw [hadd, hK_len, ih]
    norm_cast
    have htri : (M + 1) + M * (M + 1) / 2 = (M + 1) * (M + 2) / 2 := by
      have hev : 2 ∣ M * (M + 1) := (Nat.even_mul_succ_self M).two_dvd
      obtain ⟨k, hk⟩ := hev
      have h1 : M * (M + 1) / 2 = k := by rw [hk, Nat.mul_div_cancel_left k (by decide)]
      have h2 : (M + 1) * (M + 2) = 2 * (k + M + 1) := by linarith
      rw [h1, h2, Nat.mul_div_cancel_left _ (by decide)]; omega
    exact htri
theorem cycleLength_ge_mul_orderAtPrime (ZP : Ideal GeoJets) (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (f Q' : Row 4) (hf0 : toGeneric f ≠ 0) (hQ'0 : toGeneric Q' ≠ 0) :
    ((orderAtPrime ZP (toGeneric f) * orderAtPrime ZP (toGeneric Q') : ℕ) : ℕ∞) ≤
      cycleLength (intersectionIdeal f Q') ZP hZ := by
  classical
  letI : ZP.IsPrime := hZ
  let R := Localization.AtPrime ZP
  let m := IsLocalRing.maximalIdeal R
  let φ := algebraMap GeoJets R
  let a := φ (toGeneric f)
  let b := φ (toGeneric Q')
  set v := orderAtPrime ZP (toGeneric f)
  set k := orderAtPrime ZP (toGeneric Q')
  by_cases hv0 : v = 0
  · simp [hv0]
  by_cases hk0 : k = 0
  · simp [hk0]

  have hlen_a (M : ℕ) (hMv : v ≤ M) :
      Module.length R (R ⧸ (Ideal.span {a} ⊔ m ^ M)) = ((v * M - v * (v - 1) / 2 : ℕ) : ℕ∞) := by

    have hcolon_iff (r : R) : r ∈ (m ^ M).colon (Ideal.span {a}) ↔ r * a ∈ m ^ M := by
      rw [Submodule.mem_colon]
      constructor
      · intro h; simpa [smul_eq_mul] using h a (Ideal.mem_span_singleton_self a)
      · intro h p hp; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
        rw [smul_eq_mul, show r * (a * q) = (r * a) * q by ring]; exact Ideal.mul_mem_right q _ h
    have hcolon : (m ^ M).colon (Ideal.span {a}) = m ^ (M - v) := by
      apply le_antisymm
      · intro r hr
        rw [hcolon_iff] at hr
        by_contra hnot

        obtain ⟨⟨u, s⟩, hr_def⟩ := IsLocalization.mk'_surjective ZP.primeCompl r
        dsimp only at hr_def; subst hr_def
        have hu0 : u ≠ 0 := by
          intro h0; apply hnot; rw [h0, IsLocalization.mk'_zero]; exact Ideal.zero_mem _
        have hsu : IsUnit (φ s.1) := IsLocalization.map_units R s
        have hr_eq : IsLocalization.mk' R u s * φ s.1 = φ u := IsLocalization.mk'_spec R u s
        have hu_not : φ u ∉ m ^ (M - v) := by
          intro hu; apply hnot
          obtain ⟨us, hus⟩ := hsu
          have hmul : IsLocalization.mk' R u s = φ u * ((us⁻¹ : Rˣ) : R) := by
            rw [← hr_eq, mul_assoc, ← hus, Units.mul_inv, mul_one]
          rw [hmul]; exact Ideal.mul_mem_right _ _ hu
        have hord_u : orderAtPrime ZP u < M - v := by
          by_contra hge
          exact hu_not (Ideal.pow_le_pow_right (by omega) (mem_maxPow_orderAtPrime ZP hu0))
        have hprod_mem : φ (u * toGeneric f) ∈ m ^ M := by
          rw [map_mul, ← hr_eq, mul_right_comm]
          exact Ideal.mul_mem_right _ _ (by simpa [mul_comm] using hr)
        have hord_prod := le_orderAtPrime_of_mem_maxPow ZP (mul_ne_zero hu0 hf0) hprod_mem
        rw [orderAtPrime_mul ZP hZht hu0 hf0] at hord_prod
        omega
      · intro r hr
        rw [hcolon_iff, show M = (M - v) + v by omega, pow_add]
        exact Ideal.mul_mem_mul hr (mem_maxPow_orderAtPrime ZP hf0)

    let mul_a : R →ₗ[R] (R ⧸ m ^ M) :=
      (m ^ M).mkQ.comp (LinearMap.mulRight R a)
    have hker : LinearMap.ker mul_a = m ^ (M - v) := by
      ext r
      rw [LinearMap.mem_ker, ← hcolon, hcolon_iff]
      change (m ^ M).mkQ (r * a) = 0 ↔ r * a ∈ m ^ M
      exact Submodule.Quotient.mk_eq_zero (m ^ M)
    have hrange : LinearMap.range mul_a = Submodule.map (m ^ M).mkQ (Ideal.span {a} ⊔ m ^ M) := by
      ext z; obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (m ^ M) z
      simp only [mul_a, LinearMap.mem_range, LinearMap.comp_apply, LinearMap.mulRight_apply,
        Submodule.mem_map, Submodule.mkQ_apply, Submodule.Quotient.eq]
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨r * a, Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨r, mul_comm r a⟩), hr⟩
      · rintro ⟨w', hw', hww'⟩
        rw [Submodule.mem_sup] at hw'
        obtain ⟨u, hu, t, ht, rfl⟩ := hw'
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
        refine ⟨r, ?_⟩
        have heq : a * r - w = (a * r + t - w) - t := by ring
        rw [mul_comm r a, heq]
        exact Ideal.sub_mem _ hww' ht
    have hquot_eq : Nonempty (((R ⧸ m ^ M) ⧸ LinearMap.range mul_a) ≃ₗ[R] (R ⧸ (Ideal.span {a} ⊔ m ^ M))) := by
      rw [hrange]
      exact ⟨Submodule.quotientQuotientEquivQuotient (m ^ M) (Ideal.span {a} ⊔ m ^ M) le_sup_right⟩
    have hrange_eq : Nonempty ((R ⧸ m ^ (M - v)) ≃ₗ[R] LinearMap.range mul_a) :=
      ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans mul_a.quotKerEquivRange⟩
    have hadd := Module.length_eq_add_of_exact (LinearMap.range mul_a).subtype (LinearMap.range mul_a).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    rw [← LinearEquiv.length_eq (Classical.choice hrange_eq),
      LinearEquiv.length_eq (Classical.choice hquot_eq),
      length_mod_maxPow_2d ZP hZht M, length_mod_maxPow_2d ZP hZht (M - v)] at hadd

    have hsub : (M - v) * (M - v + 1) / 2 + (v * M - v * (v - 1) / 2) = M * (M + 1) / 2 := by
      have he1 : 2 ∣ M * (M + 1) := (Nat.even_mul_succ_self M).two_dvd
      have he2 : 2 ∣ (M - v) * (M - v + 1) := (Nat.even_mul_succ_self (M - v)).two_dvd
      have he3 : 2 ∣ v * (v - 1) := (Nat.even_mul_pred_self v).two_dvd
      obtain ⟨c1, hc1⟩ := he1; obtain ⟨c2, hc2⟩ := he2; obtain ⟨c3, hc3⟩ := he3
      have h1 : M * (M + 1) / 2 = c1 := by rw [hc1, Nat.mul_div_cancel_left _ (by decide)]
      have h2 : (M - v) * (M - v + 1) / 2 = c2 := by rw [hc2, Nat.mul_div_cancel_left _ (by decide)]
      have h3 : v * (v - 1) / 2 = c3 := by rw [hc3, Nat.mul_div_cancel_left _ (by decide)]
      rw [h1, h2, h3]
      have hcast : ((M - v : ℕ) : ℤ) = (M : ℤ) - (v : ℤ) := by omega
      have hcastv : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
      have h2z : 2 * ((c2 : ℤ) + ((v : ℤ) * (M : ℤ) - (c3 : ℤ))) = 2 * (c1 : ℤ) := by
        have hz1 : (M : ℤ) * ((M : ℤ) + 1) = 2 * (c1 : ℤ) := by exact_mod_cast hc1
        have hz2 : ((M : ℤ) - (v : ℤ)) * ((M : ℤ) - (v : ℤ) + 1) = 2 * (c2 : ℤ) := by
          rw [← hcast]; exact_mod_cast hc2
        have hz3 : (v : ℤ) * ((v : ℤ) - 1) = 2 * (c3 : ℤ) := by rw [← hcastv]; exact_mod_cast hc3
        linarith
      have hc3le : c3 ≤ v * M := by
        have : 2 * c3 ≤ 2 * (v * M) := by nlinarith [hc3]
        omega
      omega
    have hfin : Module.length R (R ⧸ (Ideal.span {a} ⊔ m ^ M)) ≠ ⊤ := by
      intro htop; rw [htop, add_top] at hadd; exact ENat.coe_ne_top _ hadd
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hfin
    change Module.length R (R ⧸ (Ideal.span {a} ⊔ m ^ M)) = (n : ℕ∞) at hn
    rw [hn] at hadd ⊢
    norm_cast at hadd ⊢
    omega

  let I := Ideal.span {a} ⊔ m ^ (v + k)
  let J := Ideal.span {a, b} ⊔ m ^ (v + k)
  let L := (intersectionIdeal f Q').map φ
  have hL_eq : L = Ideal.span {a, b} := by
    unfold L intersectionIdeal
    rw [Ideal.map_span]; congr 1; simp [a, b, φ]
  have hL_le_J : L ≤ J := by rw [hL_eq]; exact le_sup_left

  have hlen_J_le : Module.length R (R ⧸ J) ≤ cycleLength (intersectionIdeal f Q') ZP hZ := by
    change Module.length R (R ⧸ J) ≤ Module.length R (R ⧸ L)
    exact Module.length_le_of_surjective (Submodule.factor hL_le_J) (Submodule.factor_surjective hL_le_J)

  have hI_le_J : I ≤ J := sup_le_sup (Ideal.span_mono (by intro z hz; exact Or.inl hz)) le_rfl
  let K' : Submodule R (R ⧸ I) := Submodule.map I.mkQ J
  have hquot' : Nonempty (((R ⧸ I) ⧸ K') ≃ₗ[R] (R ⧸ J)) :=
    ⟨Submodule.quotientQuotientEquivQuotient I J hI_le_J⟩
  have hadd' : Module.length R (R ⧸ I) = Module.length R K' + Module.length R (R ⧸ J) := by
    have h := Module.length_eq_add_of_exact K'.subtype K'.mkQ
      (Submodule.subtype_injective K') (Submodule.mkQ_surjective K') (LinearMap.exact_subtype_mkQ K')
    rw [h, LinearEquiv.length_eq (Classical.choice hquot')]

  let mul_b : R →ₗ[R] K' :=
    { toFun := fun r => ⟨I.mkQ (r * b), Submodule.mem_map_of_mem (Ideal.mem_sup_left
        (Ideal.mem_span_pair.mpr ⟨0, r, by ring⟩))⟩
      map_add' := fun r1 r2 => by apply Subtype.ext; simp [add_mul]
      map_smul' := fun c r => by
        apply Subtype.ext
        change I.mkQ ((c * r) * b) = c • I.mkQ (r * b)
        rw [mul_assoc, ← smul_eq_mul, map_smul] }
  have hmulb_surj : Function.Surjective mul_b := by
    rintro ⟨z, hz⟩
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    rw [Submodule.mem_sup] at hw
    obtain ⟨u, hu, t, ht, rfl⟩ := hw
    rw [Ideal.mem_span_pair] at hu
    obtain ⟨p, q, rfl⟩ := hu
    refine ⟨q, Subtype.ext ?_⟩
    change I.mkQ (q * b) = I.mkQ (p * a + q * b + t)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hdiff : q * b - (p * a + q * b + t) = -(p * a) - t := by ring
    rw [hdiff]
    exact Ideal.sub_mem _ (Submodule.neg_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨p, mul_comm p a⟩)))
      (Ideal.mem_sup_right ht)
  have hmulb_ker : Ideal.span {a} ⊔ m ^ v ≤ LinearMap.ker mul_b := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, Subtype.ext_iff]
      change I.mkQ (a * b) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨b, rfl⟩)
    · intro r hr
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change I.mkQ (r * b) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_sup_right (by rw [pow_add]; exact Ideal.mul_mem_mul hr (mem_maxPow_orderAtPrime ZP hQ'0))
  let surjK' : (R ⧸ (Ideal.span {a} ⊔ m ^ v)) →ₗ[R] K' :=
    Submodule.liftQ (Ideal.span {a} ⊔ m ^ v) mul_b hmulb_ker
  have hsurjK' : Function.Surjective surjK' := fun z => by
    obtain ⟨r, rfl⟩ := hmulb_surj z; exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  have hK'_le : Module.length R K' ≤ Module.length R (R ⧸ (Ideal.span {a} ⊔ m ^ v)) :=
    Module.length_le_of_surjective surjK' hsurjK'

  rw [hlen_a (v + k) (by omega)] at hadd'
  rw [hlen_a v le_rfl] at hK'_le
  have hfinJ : Module.length R (R ⧸ J) ≠ ⊤ := by
    intro htop; rw [htop, add_top] at hadd'; exact ENat.coe_ne_top _ hadd'
  have hfinK' : Module.length R K' ≠ ⊤ := by
    intro htop; rw [htop, top_add] at hadd'; exact ENat.coe_ne_top _ hadd'
  obtain ⟨nJ, hnJ⟩ := Option.ne_none_iff_exists'.mp hfinJ
  obtain ⟨nK, hnK⟩ := Option.ne_none_iff_exists'.mp hfinK'
  change Module.length R (R ⧸ J) = (nJ : ℕ∞) at hnJ
  change Module.length R K' = (nK : ℕ∞) at hnK
  rw [hnJ, hnK] at hadd'
  rw [hnK] at hK'_le
  rw [hnJ] at hlen_J_le
  norm_cast at hadd' hK'_le
  have hv_le : v * (v - 1) / 2 ≤ v * v := by
    have : v * (v - 1) ≤ v * v := Nat.mul_le_mul_left v (Nat.sub_le v 1)
    exact (Nat.div_le_self _ 2).trans this
  have hvk_le : v * k ≤ nJ := by
    have hmul : v * (v + k) = v * v + v * k := Nat.mul_add v v k
    omega
  exact le_trans (by exact_mod_cast hvk_le) hlen_J_le
theorem canonical_chart_of_irred_on_noncyl {F f : Row 4} {ZP : Ideal GeoJets}
    (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (hFZ : toGeneric F ∈ ZP) (hsepFZ : toGeneric (separant F) ∉ ZP)
    (hf : Irreducible f) (ht1 : 1 ≤ (shape f).t) (htp : (shape f).t < K1.p)
    (hfZ : toGeneric f ∈ ZP) :
    ∃ r < (shape f).t, K1_13_6.CanonicalChart f ZP r := by
  classical
  letI : ZP.IsPrime := hZ
  by_contra hno

  have hall : ∀ j ≤ (shape f).t, toGeneric ((separant^[j]) f) ∈ ZP := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      cases j with
      | zero => simpa using hfZ
      | succ r =>
        by_contra hnot
        apply hno
        refine ⟨r, by omega, by omega, fun k hk => ih k (by omega) (by omega), ?_⟩
        simpa only [← Function.iterate_succ_apply'] using hnot

  let e3 : GeoJets ≃ₐ[GeoField] Polynomial (MvPolynomial (Fin 3) GeoField) :=
    (MvPolynomial.renameEquiv GeoField (finSuccEquivLast (n := 3))).trans
      (MvPolynomial.optionEquivLeft GeoField (Fin 3))
  let incl3 : MvPolynomial (Fin 3) GeoField →ₐ[GeoField] GeoJets :=
    MvPolynomial.rename Fin.castSucc
  have he3_incl (c : MvPolynomial (Fin 3) GeoField) : e3 (incl3 c) = Polynomial.C c := by
    dsimp only [e3, incl3]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
    have hcomp : (finSuccEquivLast (n := 3)) ∘ Fin.castSucc = Option.some := by
      funext i; exact finSuccEquivLast_castSucc i
    rw [hcomp]
    induction c using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.optionEquivLeft_C]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i iha => simp [map_mul, iha, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some]
  have he3_X3 : e3 (MvPolynomial.X (3 : Fin 4)) = Polynomial.X := by
    dsimp only [e3]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    change MvPolynomial.optionEquivLeft GeoField (Fin 3) (MvPolynomial.X (finSuccEquivLast (Fin.last 3))) = _
    rw [finSuccEquivLast_last]; exact MvPolynomial.optionEquivLeft_X_none _ _
  have he3_pderiv (P : GeoJets) : e3 (MvPolynomial.pderiv (3 : Fin 4) P) = (e3 P).derivative := by
    dsimp only [e3]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.renameEquiv_apply, ← MvPolynomial.pderiv_rename (finSuccEquivLast (n := 3)).injective]
    change MvPolynomial.optionEquivLeft GeoField (Fin 3)
      (MvPolynomial.pderiv (finSuccEquivLast (Fin.last 3)) _) = _
    rw [finSuccEquivLast_last]; exact MvPolynomial.optionEquivLeft_pderiv_none _
  have he3_iter (n : ℕ) (P : GeoJets) :
      e3 (((MvPolynomial.pderiv (3 : Fin 4))^[n]) P) = (Polynomial.derivative^[n]) (e3 P) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he3_pderiv, ih]

  let Z3 : Ideal (MvPolynomial (Fin 3) GeoField) := ZP.comap incl3.toRingHom
  have hZ3_prime : Z3.IsPrime := Ideal.IsPrime.comap incl3.toRingHom
  have hpf_deg : (e3 (toGeneric f)).natDegree ≤ (shape f).t := by
    change (MvPolynomial.optionEquivLeft GeoField (Fin 3)
      (MvPolynomial.rename (finSuccEquivLast (n := 3)) (toGeneric f))).natDegree ≤ f.degreeOf 3
    have hnone : (finSuccEquivLast (n := 3)) (Fin.last 3) = none := finSuccEquivLast_last
    rw [MvPolynomial.natDegree_optionEquivLeft, ← hnone,
      MvPolynomial.degreeOf_rename_of_injective (finSuccEquivLast (n := 3)).injective (Fin.last 3)]
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => Finset.le_sup (f := fun s : JetExp => s 3) (MvPolynomial.support_map_subset genericCoeffs f hm)
  have hchar : CharP GeoField K1.p := by
    let emb : K →+* GeoField :=
      (algebraMap GenericField GeoField).comp
        ((algebraMap (Polynomial Geom) GenericField).comp (Polynomial.C.comp K1_13.embed))
    have hemb : Function.Injective emb :=
      (algebraMap GenericField GeoField).injective.comp
        ((IsFractionRing.injective (Polynomial Geom) GenericField).comp
          (Polynomial.C_injective.comp K1_13.embed.injective))
    exact charP_of_injective_ringHom hemb K1.p
  have hfac_ne (k : ℕ) (hk : k ≤ (shape f).t) : ((k.factorial : ℕ) : GeoField) ≠ 0 := by
    have hp : Nat.Prime K1.p := Koala6978.Jet4.AlgGeo.k1_p_prime
    have hndvd : ¬ K1.p ∣ k.factorial := by
      rw [hp.dvd_factorial]; omega
    intro h0; exact hndvd ((CharP.cast_eq_zero_iff GeoField K1.p k.factorial).mp h0)
  have hC_e3 (a : GeoField) : e3 (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
    simp [e3, MvPolynomial.renameEquiv_apply]
  have hcoeff_mem : ∀ k ≤ (shape f).t, (e3 (toGeneric f)).coeff k ∈ Z3 := by

    have hstrong : ∀ d : ℕ, ∀ k ≤ (shape f).t, (shape f).t - k = d → (e3 (toGeneric f)).coeff k ∈ Z3 := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro k hk hd
        have hkm : toGeneric ((separant^[k]) f) ∈ ZP := hall k hk
        have hiter : toGeneric ((separant^[k]) f) =
            ((MvPolynomial.pderiv (3 : Fin 4))^[k]) (toGeneric f) := by
          clear hkm hall hno hk hd ih
          induction k with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            change toGeneric (MvPolynomial.pderiv 3 _) = _
            change MvPolynomial.map genericCoeffs (MvPolynomial.pderiv 3 ((separant^[n]) f)) = _
            rw [← MvPolynomial.pderiv_map]
            change MvPolynomial.pderiv 3 (toGeneric ((separant^[n]) f)) = _
            rw [ihn]
        rw [hiter] at hkm

        have hexp : ((MvPolynomial.pderiv (3 : Fin 4))^[k]) (toGeneric f) =
            MvPolynomial.C ((k.factorial : ℕ) : GeoField) * incl3 ((e3 (toGeneric f)).coeff k) +
            ∑ j ∈ Finset.Icc (k + 1) (shape f).t,
              MvPolynomial.C ((j.descFactorial k : ℕ) : GeoField) *
                incl3 ((e3 (toGeneric f)).coeff j) * (MvPolynomial.X (3 : Fin 4)) ^ (j - k) := by
          apply e3.injective
          rw [he3_iter, map_add, map_mul, hC_e3, he3_incl, map_sum]
          apply Polynomial.ext; intro m
          rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
          simp only [map_mul, map_pow, hC_e3, he3_incl, he3_X3, mul_assoc,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          cases m with
          | zero =>
            simp only [zero_add, Nat.descFactorial_self, Polynomial.coeff_C, ite_true]
            rw [Finset.sum_eq_zero (fun j hj => by
              have := (Finset.mem_Icc.mp hj).1; rw [if_neg (by omega), mul_zero, mul_zero]), add_zero,
              nsmul_eq_mul, MvPolynomial.C_eq_natCast]
          | succ m' =>
            simp only [Polynomial.coeff_C, Nat.succ_ne_zero, ite_false, mul_zero, zero_add]
            by_cases hle : m' + 1 + k ≤ (shape f).t
            · rw [Finset.sum_eq_single (m' + 1 + k)]
              · simp only [Nat.add_sub_cancel, ite_true, mul_one, nsmul_eq_mul, MvPolynomial.C_eq_natCast]
              · intro j hj hne; rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero, mul_zero]
              · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, hle⟩)).elim
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
              exact (Finset.sum_eq_zero fun j hj => by
                have := (Finset.mem_Icc.mp hj).2; rw [if_neg (by omega), mul_zero, mul_zero]).symm
        rw [hexp] at hkm
        have htail : (∑ j ∈ Finset.Icc (k + 1) (shape f).t,
            MvPolynomial.C ((j.descFactorial k : ℕ) : GeoField) *
              incl3 ((e3 (toGeneric f)).coeff j) * (MvPolynomial.X (3 : Fin 4)) ^ (j - k)) ∈ ZP := by
          apply Ideal.sum_mem; intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
          have hcj : incl3 ((e3 (toGeneric f)).coeff j) ∈ ZP :=
            ih ((shape f).t - j) (by omega) j hj2 rfl
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hcj)
        have hlead : MvPolynomial.C ((k.factorial : ℕ) : GeoField) * incl3 ((e3 (toGeneric f)).coeff k) ∈ ZP :=
          (ZP.add_mem_iff_left htail).mp hkm
        have hu : IsUnit (MvPolynomial.C ((k.factorial : ℕ) : GeoField) : GeoJets) :=
          (isUnit_iff_ne_zero.mpr (hfac_ne k hk)).map MvPolynomial.C
        exact (hZ.mem_or_mem hlead).resolve_left fun hc => hZ.ne_top (ZP.eq_top_of_isUnit_mem hc hu)
    intro k hk; exact hstrong ((shape f).t - k) k hk rfl

  have hZ3_ht_le1 : Z3.height ≤ 1 := by
    by_contra hgt
    have hZ3_ge2 : (2 : ℕ∞) ≤ Z3.height := by
      have h1 : (1 : ℕ∞) < Z3.height := lt_of_not_ge hgt
      exact Order.add_one_le_of_lt h1

    let cyl := Z3.map incl3.toRingHom
    have hcyl_le : cyl ≤ ZP := Ideal.map_le_iff_le_comap.mpr le_rfl
    have hcyl_prime : cyl.IsPrime := by

      let qMap : GeoJets →+* Polynomial (MvPolynomial (Fin 3) GeoField ⧸ Z3) :=
        (Polynomial.mapRingHom (Ideal.Quotient.mk Z3)).comp e3.toRingHom
      have hker : RingHom.ker qMap = cyl := by
        apply le_antisymm
        · intro P hP
          rw [RingHom.mem_ker] at hP

          have hPeq : P = ∑ k ∈ (e3 P).support, incl3 ((e3 P).coeff k) * (MvPolynomial.X (3 : Fin 4)) ^ k := by
            apply e3.injective
            rw [map_sum]; conv_lhs => rw [(e3 P).as_sum_support]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, map_pow, he3_incl, he3_X3, Polynomial.C_mul_X_pow_eq_monomial]
          rw [hPeq]
          apply Ideal.sum_mem; intro k _
          have hck : (e3 P).coeff k ∈ Z3 := by
            have := congrArg (fun U => U.coeff k) hP
            simp only [qMap, RingHom.comp_apply, RingHom.coe_coe,
              Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
              Ideal.Quotient.eq_zero_iff_mem] at this
            exact this
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hck)
        · rw [Ideal.map_le_iff_le_comap]; intro c hc
          rw [Ideal.mem_comap, RingHom.mem_ker]
          change Polynomial.map (Ideal.Quotient.mk Z3) (e3 (incl3 c)) = 0
          rw [he3_incl, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
      rw [← hker]
      exact RingHom.ker_isPrime qMap

    have hcyl_ht : Z3.height ≤ cyl.height := by

      have hmap_prime (Q : Ideal (MvPolynomial (Fin 3) GeoField)) (hQ : Q.IsPrime) :
          (Q.map incl3.toRingHom).IsPrime ∧ (Q.map incl3.toRingHom).comap incl3.toRingHom = Q := by
        letI : Q.IsPrime := hQ
        let qM : GeoJets →+* Polynomial (MvPolynomial (Fin 3) GeoField ⧸ Q) :=
          (Polynomial.mapRingHom (Ideal.Quotient.mk Q)).comp e3.toRingHom
        have hk : RingHom.ker qM = Q.map incl3.toRingHom := by
          apply le_antisymm
          · intro P hP
            have hPeq : P = ∑ k ∈ (e3 P).support, incl3 ((e3 P).coeff k) * (MvPolynomial.X (3 : Fin 4)) ^ k := by
              apply e3.injective; rw [map_sum]; conv_lhs => rw [(e3 P).as_sum_support]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_mul, map_pow, he3_incl, he3_X3, Polynomial.C_mul_X_pow_eq_monomial]
            rw [hPeq]; apply Ideal.sum_mem; intro k _
            have hck : (e3 P).coeff k ∈ Q := by
              have := congrArg (fun U => U.coeff k) (RingHom.mem_ker.mp hP)
              simpa [qM, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using this
            exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hck)
          · rw [Ideal.map_le_iff_le_comap]; intro c hc
            rw [Ideal.mem_comap, RingHom.mem_ker]
            change Polynomial.map (Ideal.Quotient.mk Q) (e3 (incl3 c)) = 0
            rw [he3_incl, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
        refine ⟨hk ▸ RingHom.ker_isPrime qM, ?_⟩
        ext c
        rw [Ideal.mem_comap, ← hk, RingHom.mem_ker]
        change Polynomial.map (Ideal.Quotient.mk Q) (e3 (incl3 c)) = 0 ↔ c ∈ Q
        rw [he3_incl, Polynomial.map_C, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

      obtain ⟨s, hslast, hslen⟩ := Ideal.exists_ltSeries_length_eq_height Z3
      let liftS : LTSeries (PrimeSpectrum GeoJets) :=
        { length := s.length
          toFun := fun i => ⟨(s i).asIdeal.map incl3.toRingHom, (hmap_prime _ (s i).isPrime).1⟩
          step := fun i => by
            have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
            refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
            have := congrArg (Ideal.comap incl3.toRingHom) heq
            rwa [(hmap_prime _ (s i.castSucc).isPrime).2, (hmap_prime _ (s i.succ).isPrime).2] at this }
      have hlast : liftS.last = ⟨cyl, hcyl_prime⟩ := PrimeSpectrum.ext (by
        change (liftS (Fin.last liftS.length)).asIdeal = cyl
        exact congrArg (fun p : PrimeSpectrum (MvPolynomial (Fin 3) GeoField) => p.asIdeal.map incl3.toRingHom) hslast)
      have h1 : (liftS.length : ℕ∞) ≤ cyl.height := by
        rw [PrimeSpectrum.height_eq_orderHeight ⟨cyl, hcyl_prime⟩]
        exact Order.length_le_height (x := (⟨cyl, hcyl_prime⟩ : PrimeSpectrum GeoJets)) hlast.le
      rw [← hslen]
      exact h1

    have hcyl_eq : cyl = ZP := by
      by_contra hne
      letI : cyl.IsPrime := hcyl_prime
      have hlt : cyl < ZP := lt_of_le_of_ne hcyl_le hne
      have hlt_ht : cyl.height < ZP.height := Ideal.height_strict_mono_of_isPrime hlt
      have : (2 : ℕ∞) < 2 := lt_of_le_of_lt (hZ3_ge2.trans hcyl_ht) (hZht ▸ hlt_ht)
      exact lt_irrefl _ this

    rw [← hcyl_eq] at hFZ hsepFZ
    apply hsepFZ
    have hF_coeffs : ∀ k, (e3 (toGeneric F)).coeff k ∈ Z3 := by
      intro k

      let qMap : GeoJets →+* Polynomial (MvPolynomial (Fin 3) GeoField ⧸ Z3) :=
        (Polynomial.mapRingHom (Ideal.Quotient.mk Z3)).comp e3.toRingHom
      have h0 : qMap (toGeneric F) = 0 := by
        have hle : cyl ≤ RingHom.ker qMap := by
          rw [Ideal.map_le_iff_le_comap]; intro c hc
          rw [Ideal.mem_comap, RingHom.mem_ker]
          change Polynomial.map (Ideal.Quotient.mk Z3) (e3 (incl3 c)) = 0
          rw [he3_incl, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
        exact RingHom.mem_ker.mp (hle hFZ)
      have := congrArg (fun U => U.coeff k) h0
      simpa [qMap, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using this
    have hsep_eq : toGeneric (separant F) =
        ∑ k ∈ (e3 (toGeneric (separant F))).support,
          incl3 ((e3 (toGeneric (separant F))).coeff k) * (MvPolynomial.X (3 : Fin 4)) ^ k := by
      apply e3.injective; rw [map_sum]; conv_lhs => rw [(e3 _).as_sum_support]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, he3_incl, he3_X3, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hsep_eq]
    apply Ideal.sum_mem; intro k _
    have hck : (e3 (toGeneric (separant F))).coeff k ∈ Z3 := by
      change (e3 (MvPolynomial.map genericCoeffs (MvPolynomial.pderiv 3 F))).coeff k ∈ Z3
      rw [← MvPolynomial.pderiv_map, he3_pderiv, Polynomial.coeff_derivative]
      exact Z3.mul_mem_right _ (hF_coeffs (k + 1))
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hck)

  let toG : Row 4 →+* MvPolynomial (Fin 4) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  let e3G : MvPolynomial (Fin 4) GenericField ≃ₐ[GenericField] Polynomial (MvPolynomial (Fin 3) GenericField) :=
    (MvPolynomial.renameEquiv GenericField (finSuccEquivLast (n := 3))).trans
      (MvPolynomial.optionEquivLeft GenericField (Fin 3))
  let alg3 : MvPolynomial (Fin 3) GenericField →+* MvPolynomial (Fin 3) GeoField :=
    MvPolynomial.map (algebraMap GenericField GeoField)
  exfalso

  have hZ3_ne_bot : Z3 ≠ ⊥ := by
    intro hbot
    have h0 : toGeneric f = 0 := by
      apply e3.injective; rw [map_zero]; apply Polynomial.ext; intro k
      rw [Polynomial.coeff_zero]
      by_cases hk : k ≤ (shape f).t
      · have := hcoeff_mem k hk; rwa [hbot, Ideal.mem_bot] at this
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero h0

  obtain ⟨r0, hr0Z, hr0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ3_ne_bot
  have hr0_nu : ¬ IsUnit r0 := fun hu => hZ3_prime.ne_top (Z3.eq_top_of_isUnit_mem hr0Z hu)
  obtain ⟨q, hq_irr, hq_dvd_r0⟩ := WfDvdMonoid.exists_irreducible_factor hr0_nu hr0ne

  have hex_q : ∃ q ∈ Z3, Irreducible q := by
    letI : StrongNormalizationMonoid (MvPolynomial (Fin 3) GeoField) :=
      UniqueFactorizationMonoid.strongNormalizationMonoid
    have hdvd := (UniqueFactorizationMonoid.prod_normalizedFactors hr0ne).symm.dvd
    have hprod : (UniqueFactorizationMonoid.normalizedFactors r0).prod ∈ Z3 := Z3.mem_of_dvd hdvd hr0Z
    have hexp : ∃ q ∈ UniqueFactorizationMonoid.normalizedFactors r0, q ∈ Z3 := by
      have hgen : ∀ s : Multiset (MvPolynomial (Fin 3) GeoField), s.prod ∈ Z3 → ∃ q ∈ s, q ∈ Z3 := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro h1; exact absurd (Z3.eq_top_of_isUnit_mem h1 isUnit_one) hZ3_prime.ne_top
        | cons a s ih =>
          rw [Multiset.prod_cons]
          intro hmem
          rcases hZ3_prime.mem_or_mem hmem with ha | hs
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
          · obtain ⟨q, hqs, hqZ⟩ := ih hs
            exact ⟨q, Multiset.mem_cons_of_mem hqs, hqZ⟩
      exact hgen _ hprod
    obtain ⟨q, hqM, hqZ⟩ := hexp
    exact ⟨q, hqZ, UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqM⟩
  obtain ⟨q, hqZ, hq_irr⟩ := hex_q
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hspan_q_prime : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq_prime.ne_zero).mpr hq_prime
  have hZ3_eq : Z3 = Ideal.span {q} := by
    by_contra hne
    letI : (Ideal.span {q}).IsPrime := hspan_q_prime
    letI : Z3.IsPrime := hZ3_prime
    have hlt : Ideal.span {q} < Z3 := lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem Z3).mpr hqZ) (Ne.symm hne)
    have hbot_lt : (⊥ : Ideal (MvPolynomial (Fin 3) GeoField)) < Ideal.span {q} :=
      bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hq_prime.ne_zero)
    have hht1 : (1 : ℕ∞) ≤ (Ideal.span {q}).height := by
      have := Ideal.height_strict_mono_of_isPrime hbot_lt
      exact Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) this)
    have hht2 : (2 : ℕ∞) ≤ Z3.height := by
      have := Ideal.height_strict_mono_of_isPrime hlt
      exact Order.add_one_le_of_lt (lt_of_le_of_lt hht1 this)
    exact not_lt_of_ge hZ3_ht_le1 (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hht2)

  have hfield_ext_dvd : ∀ (p g : MvPolynomial (Fin 3) GenericField),
      Irreducible p → q ∣ alg3 p → q ∣ alg3 g → p ∣ g := by
    intro p g hp_irr hqp hqg
    by_contra hndvd

    have hv_ex : ∃ v : Fin 3, 0 < q.degreeOf v := by
      by_contra h0; push_neg at h0
      have hdeg0 : q.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree_eq_zero_iff]
        intro m hm i; have := MvPolynomial.le_degreeOf_of_mem_support i hm; have := h0 i; omega
      have hqC : q = MvPolynomial.C (q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc0 : q.coeff 0 ≠ 0 := fun h => hq_irr.ne_zero (by rw [hqC, h, map_zero])
      exact hq_irr.not_isUnit (by rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    obtain ⟨v, hv_pos⟩ := hv_ex

    let σ : Fin 3 ≃ Option (Fin 2) := (Equiv.swap v (Fin.last 2)).trans (finSuccEquivLast (n := 2))
    have hσv : σ v = none := by
      change finSuccEquivLast (Equiv.swap v (Fin.last 2) v) = none
      rw [Equiv.swap_apply_left, finSuccEquivLast_last]
    let toPolyG : MvPolynomial (Fin 3) GenericField ≃ₐ[GenericField] Polynomial (MvPolynomial (Fin 2) GenericField) :=
      (MvPolynomial.renameEquiv GenericField σ).trans (MvPolynomial.optionEquivLeft GenericField (Fin 2))
    let toPolyGeo : MvPolynomial (Fin 3) GeoField ≃ₐ[GeoField] Polynomial (MvPolynomial (Fin 2) GeoField) :=
      (MvPolynomial.renameEquiv GeoField σ).trans (MvPolynomial.optionEquivLeft GeoField (Fin 2))
    let K2G := FractionRing (MvPolynomial (Fin 2) GenericField)

    have hp_degv : 0 < (toPolyG p).natDegree := by
      have hq_deg : 0 < (toPolyGeo q).natDegree := by
        change 0 < (MvPolynomial.optionEquivLeft GeoField (Fin 2) (MvPolynomial.rename σ q)).natDegree
        rw [MvPolynomial.natDegree_optionEquivLeft]
        have : (MvPolynomial.rename σ q).degreeOf none = q.degreeOf v := by
          rw [← hσv]; exact MvPolynomial.degreeOf_rename_of_injective σ.injective v
        omega
      have hcomm (u : MvPolynomial (Fin 3) GenericField) :
          toPolyGeo (alg3 u) = (toPolyG u).map (MvPolynomial.map (algebraMap GenericField GeoField)) := by
        induction u using MvPolynomial.induction_on with
        | C a => simp [toPolyGeo, toPolyG, alg3]
        | add u1 u2 ih1 ih2 => simp [map_add, Polynomial.map_add, ih1, ih2]
        | mul_X u i ih =>
          rw [map_mul, map_mul, map_mul, ih, Polynomial.map_mul]
          congr 1
          cases hsi : σ i with
          | none =>
            simp [toPolyGeo, toPolyG, alg3, MvPolynomial.renameEquiv_apply, hsi]
          | some j =>
            simp [toPolyGeo, toPolyG, alg3, MvPolynomial.renameEquiv_apply, hsi]
      obtain ⟨r, hr⟩ := hqp
      have hmul := congrArg toPolyGeo hr
      rw [map_mul, hcomm p] at hmul
      have hr_ne : toPolyGeo r ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hmul
        have : alg3 p = 0 := toPolyGeo.injective (by rw [map_zero, hcomm p]; exact hmul)
        exact hp_irr.ne_zero (MvPolynomial.map_injective _ (algebraMap GenericField GeoField).injective
          (this.trans (map_zero _).symm))
      have hq_ne : toPolyGeo q ≠ 0 := by simpa using hq_irr.ne_zero
      have hdeg_le : (toPolyGeo q).natDegree ≤ ((toPolyG p).map (MvPolynomial.map (algebraMap GenericField GeoField))).natDegree := by
        rw [hmul, Polynomial.natDegree_mul hq_ne hr_ne]; omega
      exact lt_of_lt_of_le hq_deg (hdeg_le.trans Polynomial.natDegree_map_le)

    let ιG := algebraMap (MvPolynomial (Fin 2) GenericField) K2G
    have hp_prim : (toPolyG p).IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r ⟨u, hu⟩
      have hfac : p = toPolyG.symm (Polynomial.C r) * toPolyG.symm u := by
        apply toPolyG.injective; rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; exact hu
      rcases hp_irr.isUnit_or_isUnit hfac with h1 | h2
      · exact Polynomial.isUnit_C.mp (by simpa using h1.map toPolyG.toRingHom)
      · exfalso
        have hu_u : IsUnit u := by simpa using h2.map toPolyG.toRingHom
        have hu_deg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_u
        have hdeg0 : (toPolyG p).natDegree ≤ 0 := by
          rw [hu]; exact (Polynomial.natDegree_C_mul_le r u).trans hu_deg.le
        omega
    have hp_irr_poly : Irreducible (toPolyG p) := (MulEquiv.irreducible_iff toPolyG.toMulEquiv).mpr hp_irr
    have hpK_irr : Irreducible ((toPolyG p).map ιG) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hp_prim).mp hp_irr_poly
    have hpK_ndvd : ¬ ((toPolyG p).map ιG) ∣ ((toPolyG g).map ιG) := by
      intro hdvd
      have hdvd' : toPolyG p ∣ toPolyG g :=
        (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K2G hp_prim).mpr hdvd
      obtain ⟨u, hu⟩ := hdvd'
      exact hndvd ⟨toPolyG.symm u, by
        apply toPolyG.injective; rw [map_mul, AlgEquiv.apply_symm_apply]; exact hu⟩
    have hcop : IsCoprime ((toPolyG p).map ιG) ((toPolyG g).map ιG) :=
      hpK_irr.coprime_iff_not_dvd.mpr hpK_ndvd
    obtain ⟨AK, BK, hABK⟩ := hcop

    have hex_clear (U : Polynomial K2G) :
        ∃ (D : nonZeroDivisors (MvPolynomial (Fin 2) GenericField))
          (U0 : Polynomial (MvPolynomial (Fin 2) GenericField)),
          U0.map ιG = Polynomial.C (ιG D.1) * U := by
      have hcoeff (n : ℕ) : ∃ num : MvPolynomial (Fin 2) GenericField,
          ∃ den : nonZeroDivisors (MvPolynomial (Fin 2) GenericField),
            U.coeff n = IsLocalization.mk' K2G num den := by
        obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin 2) GenericField)) (U.coeff n)
        exact ⟨a, b, h.symm⟩
      choose num den hden using hcoeff
      let D : nonZeroDivisors (MvPolynomial (Fin 2) GenericField) :=
        ⟨∏ n ∈ U.support, (den n).1,
          mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun n _ => nonZeroDivisors.ne_zero (den n).2)⟩
      let U0 : Polynomial (MvPolynomial (Fin 2) GenericField) :=
        ∑ n ∈ U.support, Polynomial.monomial n (num n * ∏ m ∈ U.support.erase n, (den m).1)
      refine ⟨D, U0, ?_⟩
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hn : n ∈ U.support
      · simp only [U0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single n]
        · rw [Finsupp.single_eq_same]
          have hden_ne : ιG (den n).1 ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ K2G)).mpr (nonZeroDivisors.ne_zero (den n).2)
          apply mul_right_cancel₀ hden_ne
          have hD_split : D.1 = (den n).1 * ∏ m ∈ U.support.erase n, (den m).1 :=
            (Finset.mul_prod_erase U.support (fun m => (den m).1) hn).symm
          rw [hden n]
          calc ιG (num n * ∏ m ∈ U.support.erase n, (den m).1) * ιG (den n).1
              = ιG (num n) * (ιG (den n).1 * ιG (∏ m ∈ U.support.erase n, (den m).1)) := by rw [map_mul]; ring
            _ = ιG (num n) * ιG D.1 := by rw [← map_mul, ← hD_split]
            _ = ιG D.1 * (ιG (den n).1 * IsLocalization.mk' K2G (num n) (den n)) := by
                dsimp only [ιG]; rw [IsLocalization.mk'_spec' K2G (num n) (den n)]; ring
            _ = _ := by ring
        · intro m _ hmn; exact Finsupp.single_eq_of_ne hmn.symm
        · intro h; exact (h hn).elim
      · have h0 : U.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        rw [h0, mul_zero]
        simp only [U0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_zero (fun m hm => Finsupp.single_eq_of_ne (fun (h : n = m) => hn (h ▸ hm))), map_zero]
    obtain ⟨DA, A0, hA0⟩ := hex_clear AK
    obtain ⟨DB, B0, hB0⟩ := hex_clear BK
    let D : MvPolynomial (Fin 2) GenericField := DA.1 * DB.1
    have hD_ne : D ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero DA.2) (nonZeroDivisors.ne_zero DB.2)
    have hbez : Polynomial.C DB.1 * A0 * toPolyG p + Polynomial.C DA.1 * B0 * toPolyG g = Polynomial.C D := by
      apply Polynomial.map_injective ιG (IsFractionRing.injective _ K2G)
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA0, hB0, D, map_mul]
      calc Polynomial.C (ιG DB.1) * (Polynomial.C (ιG DA.1) * AK) * (toPolyG p).map ιG +
            Polynomial.C (ιG DA.1) * (Polynomial.C (ιG DB.1) * BK) * (toPolyG g).map ιG
          = (Polynomial.C (ιG DA.1) * Polynomial.C (ιG DB.1)) *
              (AK * (toPolyG p).map ιG + BK * (toPolyG g).map ιG) := by ring
        _ = (Polynomial.C (ιG DA.1) * Polynomial.C (ιG DB.1)) * 1 := by rw [hABK]
        _ = Polynomial.C (ιG DA.1) * Polynomial.C (ιG DB.1) := mul_one _

    let alg2 : MvPolynomial (Fin 2) GenericField →+* MvPolynomial (Fin 2) GeoField :=
      MvPolynomial.map (algebraMap GenericField GeoField)
    have hcomm (u : MvPolynomial (Fin 3) GenericField) :
        toPolyGeo (alg3 u) = (toPolyG u).map alg2 := by
      induction u using MvPolynomial.induction_on with
      | C a => simp [toPolyGeo, toPolyG, alg3, alg2]
      | add u1 u2 ih1 ih2 => simp [map_add, Polynomial.map_add, ih1, ih2]
      | mul_X u i ih =>
        rw [map_mul, map_mul, map_mul, ih, Polynomial.map_mul]
        congr 1
        cases hsi : σ i <;> simp [toPolyGeo, toPolyG, alg3, alg2, MvPolynomial.renameEquiv_apply, hsi]
    have hbezGeo := congrArg (Polynomial.map alg2) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← hcomm] at hbezGeo
    have hqdvd_C : toPolyGeo q ∣ Polynomial.C (alg2 D) := by
      rw [← hbezGeo]
      exact dvd_add (dvd_mul_of_dvd_right (map_dvd toPolyGeo.toRingHom hqp) _)
        (dvd_mul_of_dvd_right (map_dvd toPolyGeo.toRingHom hqg) _)
    obtain ⟨w, hw⟩ := hqdvd_C
    have hDgeo_ne : alg2 D ≠ 0 :=
      (map_ne_zero_iff alg2 (MvPolynomial.map_injective _ (algebraMap GenericField GeoField).injective)).mpr hD_ne
    have hw_ne : w ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hw; exact (Polynomial.C_ne_zero.mpr hDgeo_ne) hw
    have hq_ne : toPolyGeo q ≠ 0 := by simpa using hq_irr.ne_zero
    have hdeg_le : (toPolyGeo q).natDegree ≤ (Polynomial.C (alg2 D)).natDegree := by
      rw [hw, Polynomial.natDegree_mul hq_ne hw_ne]; omega
    rw [Polynomial.natDegree_C] at hdeg_le
    have hq_deg : 0 < (toPolyGeo q).natDegree := by
      change 0 < (MvPolynomial.optionEquivLeft GeoField (Fin 2) (MvPolynomial.rename σ q)).natDegree
      rw [MvPolynomial.natDegree_optionEquivLeft]
      have : (MvPolynomial.rename σ q).degreeOf none = q.degreeOf v := by
        rw [← hσv]; exact MvPolynomial.degreeOf_rename_of_injective σ.injective v
      omega
    omega

  have hcomm3 (u : MvPolynomial (Fin 4) GenericField) :
      e3 (MvPolynomial.map (algebraMap GenericField GeoField) u) = (e3G u).map alg3 := by
    induction u using MvPolynomial.induction_on with
    | C a => simp [e3, e3G, alg3]
    | add u1 u2 ih1 ih2 => simp [map_add, Polynomial.map_add, ih1, ih2]
    | mul_X u i ih =>
      rw [map_mul, map_mul, map_mul, ih, Polynomial.map_mul]
      congr 1
      cases i using Fin.lastCases with
      | last =>
        rw [MvPolynomial.map_X]
        have hl : e3 (MvPolynomial.X (Fin.last 3)) = Polynomial.X := he3_X3
        have hr : e3G (MvPolynomial.X (Fin.last 3)) = Polynomial.X := by
          dsimp only [e3G]
          rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            finSuccEquivLast_last]
          exact MvPolynomial.optionEquivLeft_X_none _ _
        rw [hl, hr, Polynomial.map_X]
      | cast j =>
        rw [MvPolynomial.map_X]
        have hl : e3 (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
          rw [← MvPolynomial.rename_X Fin.castSucc j]
          exact he3_incl (MvPolynomial.X j)
        have hr : e3G (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
          simp [e3G, MvPolynomial.renameEquiv_apply, finSuccEquivLast_castSucc,
            MvPolynomial.optionEquivLeft_X_some]
        rw [hl, hr, Polynomial.map_C, MvPolynomial.map_X]
  have htoG_geo : toGeneric f = MvPolynomial.map (algebraMap GenericField GeoField) (toG f) := by
    simp [toGeneric, toG, MvPolynomial.map_map, K1_13_6.genericCoeffs]
  have hqdvd_all : ∀ k : ℕ, q ∣ alg3 ((e3G (toG f)).coeff k) := by
    intro k
    have hck_eq : alg3 ((e3G (toG f)).coeff k) = (e3 (toGeneric f)).coeff k := by
      rw [htoG_geo, hcomm3, Polynomial.coeff_map]
    rw [hck_eq]
    by_cases hk : k ≤ (shape f).t
    · exact Ideal.mem_span_singleton.mp (hZ3_eq ▸ hcoeff_mem k hk)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero q
  have hdeg_toG (U : Row 4) : (toG U).degreeOf 3 = U.degreeOf 3 := by
    simp only [toG, MvPolynomial.degreeOf_eq_sup,
      MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)]
  have hct_ne : (e3G (toG f)).coeff (shape f).t ≠ 0 := by
    have hdeg_eq : (e3G (toG f)).natDegree = (shape f).t := by
      change (MvPolynomial.optionEquivLeft GenericField (Fin 3)
        (MvPolynomial.rename (finSuccEquivLast (n := 3)) (toG f))).natDegree = f.degreeOf 3
      have hnone : (finSuccEquivLast (n := 3)) (Fin.last 3) = none := finSuccEquivLast_last
      rw [MvPolynomial.natDegree_optionEquivLeft, ← hnone,
        MvPolynomial.degreeOf_rename_of_injective (finSuccEquivLast (n := 3)).injective (Fin.last 3)]
      exact hdeg_toG f
    rw [← hdeg_eq]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; exact hf.ne_zero (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
        (e3G.injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm)))

  have hex_p : ∃ p : MvPolynomial (Fin 3) GenericField, Irreducible p ∧ q ∣ alg3 p := by
    let _ : StrongNormalizationMonoid (MvPolynomial (Fin 3) GenericField) :=
      UniqueFactorizationMonoid.strongNormalizationMonoid
    have hct_nu : ¬ IsUnit ((e3G (toG f)).coeff (shape f).t) := by
      intro hu
      exact hq_irr.not_isUnit (isUnit_of_dvd_unit (hqdvd_all (shape f).t) (hu.map alg3))
    have hdvd := (UniqueFactorizationMonoid.prod_normalizedFactors hct_ne).symm.dvd
    have hqprod : q ∣ ((UniqueFactorizationMonoid.normalizedFactors ((e3G (toG f)).coeff (shape f).t)).map alg3).prod := by
      rw [← map_multiset_prod]; exact (hqdvd_all (shape f).t).trans (map_dvd alg3 hdvd)
    have hprime_mset : ∀ (s : Multiset (MvPolynomial (Fin 3) GeoField)), q ∣ s.prod → ∃ r ∈ s, q ∣ r := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro h; exact (hq_irr.not_isUnit (isUnit_of_dvd_one h)).elim
      | cons a s ih =>
        rw [Multiset.prod_cons]; intro h
        rcases hq_prime.dvd_or_dvd h with ha | hs
        · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
        · obtain ⟨r, hr, hqr⟩ := ih hs
          exact ⟨r, Multiset.mem_cons_of_mem hr, hqr⟩
    obtain ⟨r, hr, hqr⟩ := hprime_mset _ hqprod
    obtain ⟨p, hpM, rfl⟩ := Multiset.mem_map.mp hr
    exact ⟨p, UniqueFactorizationMonoid.irreducible_of_normalized_factor p hpM, hqr⟩
  obtain ⟨p, hp_irr, hqp⟩ := hex_p

  have hp_dvd_all : ∀ k : ℕ, p ∣ (e3G (toG f)).coeff k := fun k => hfield_ext_dvd p _ hp_irr hqp (hqdvd_all k)

  have hp_dvd_fG : MvPolynomial.rename Fin.castSucc p ∣ toG f := by
    choose gK hgK using hp_dvd_all
    let Qpoly : Polynomial (MvPolynomial (Fin 3) GenericField) :=
      ∑ k ∈ (e3G (toG f)).support, Polynomial.monomial k (gK k)
    have hfac : Polynomial.C p * Qpoly = e3G (toG f) := by
      apply Polynomial.ext; intro k
      rw [Polynomial.coeff_C_mul]
      simp only [Qpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k ∈ (e3G (toG f)).support
      · rw [Finset.sum_eq_single k]
        · simp [← hgK k]
        · intro m _ hmk; simp [hmk]
        · intro h; exact (h hk).elim
      · rw [Finset.sum_eq_zero (fun m hm => by simp [show m ≠ k from fun h => hk (h ▸ hm)]), mul_zero]
        exact (Polynomial.notMem_support_iff.mp hk).symm
    refine ⟨e3G.symm Qpoly, ?_⟩
    apply e3G.injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    have hren_all : ∀ q : MvPolynomial (Fin 3) GenericField, e3G (MvPolynomial.rename Fin.castSucc q) = Polynomial.C q := by
      intro q
      dsimp only [e3G]
      rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
      have hcomp : (finSuccEquivLast (n := 3)) ∘ Fin.castSucc = Option.some := by
        funext i; exact finSuccEquivLast_castSucc i
      rw [hcomp]
      induction q using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.optionEquivLeft_C]
      | add a b iha ihb => rw [map_add, map_add, iha, ihb, map_add]
      | mul_X a i iha => rw [map_mul, map_mul, iha, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some, map_mul]
    have hren := hren_all p
    rw [hren, hfac]

  obtain ⟨uG, huG⟩ := hp_dvd_fG

  have hclear4 (U : MvPolynomial (Fin 4) GenericField) :
      ∃ (c : Polynomial Geom) (U0 : Row 4), c ≠ 0 ∧ toG U0 = MvPolynomial.C (algebraMap _ GenericField c) * U := by
    have hcoeff (m : JetExp) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
        U.coeff m = IsLocalization.mk' GenericField num den := by
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (U.coeff m)
      exact ⟨a, b, h.symm⟩
    choose num den hden using hcoeff
    let c : Polynomial Geom := ∏ m ∈ U.support, (den m).1
    have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => nonZeroDivisors.ne_zero (den m).2
    let U0 : Row 4 := ∑ m ∈ U.support, MvPolynomial.monomial m (num m * ∏ k ∈ U.support.erase m, (den k).1)
    refine ⟨c, U0, hc_ne, ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ U.support
    · simp only [U0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp only [ite_true]
        have hdn : algebraMap (Polynomial Geom) GenericField (den m).1 ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ GenericField)).mpr (nonZeroDivisors.ne_zero (den m).2)
        apply mul_right_cancel₀ hdn
        have hc_sp : c = (den m).1 * ∏ k ∈ U.support.erase m, (den k).1 :=
          (Finset.mul_prod_erase U.support (fun k => (den k).1) hm).symm
        rw [hden m]
        calc algebraMap _ GenericField (num m * ∏ k ∈ U.support.erase m, (den k).1) *
              algebraMap _ GenericField (den m).1
            = algebraMap _ GenericField (num m) *
                (algebraMap _ GenericField (den m).1 *
                  algebraMap _ GenericField (∏ k ∈ U.support.erase m, (den k).1)) := by rw [map_mul]; ring
          _ = algebraMap _ GenericField (num m) * algebraMap _ GenericField c := by rw [← map_mul, ← hc_sp]
          _ = algebraMap _ GenericField c * (algebraMap _ GenericField (den m).1 *
                IsLocalization.mk' GenericField (num m) (den m)) := by
              rw [IsLocalization.mk'_spec' GenericField (num m) (den m)]; ring
          _ = _ := by ring
      · intro k _ hkm; simp [hkm]
      · intro h; exact (h hm).elim
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      simp only [U0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_zero (fun k hk => by simp [show k ≠ m from fun h => hm (h ▸ hk)]), map_zero]
  obtain ⟨cp, p0, hcp_ne, hp0⟩ := hclear4 (MvPolynomial.rename Fin.castSucc p)
  obtain ⟨cu, u0, hcu_ne, hu0⟩ := hclear4 uG
  have hmul_row : MvPolynomial.C (cp * cu) * f = p0 * u0 := by
    apply MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
    have htoG_mul (A B : Row 4) : toG (A * B) = toG A * toG B := map_mul toG A B
    have htoG_C : toG (MvPolynomial.C (cp * cu)) = MvPolynomial.C (algebraMap _ GenericField (cp * cu)) :=
      MvPolynomial.map_C _ _
    change toG (MvPolynomial.C (cp * cu) * f) = toG (p0 * u0)
    rw [htoG_mul, htoG_mul, htoG_C, hp0, hu0, huG, map_mul, MvPolynomial.C_mul]; ring

  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  have hfdvd : f ∣ p0 ∨ f ∣ u0 := hf_prime.dvd_or_dvd ⟨MvPolynomial.C (cp * cu), by rw [← hmul_row, mul_comm]⟩
  rcases hfdvd with ⟨w, hw⟩ | ⟨w, hw⟩
  ·
    have hw_ne : w ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hw
      have : toG p0 = 0 := by rw [hw, map_zero]
      rw [this] at hp0
      have hcpG : (MvPolynomial.C (algebraMap _ GenericField cp) : MvPolynomial (Fin 4) GenericField) ≠ 0 := by
        simpa [MvPolynomial.C_eq_zero] using
          (map_ne_zero_iff _ (IsFractionRing.injective _ GenericField)).mpr hcp_ne
      have hp_ne : MvPolynomial.rename Fin.castSucc p ≠ 0 := by
        simpa using (MvPolynomial.rename_injective _ (Fin.castSucc_injective 3)).ne hp_irr.ne_zero
      exact mul_ne_zero hcpG hp_ne hp0.symm
    have hdeg_p0 : p0.degreeOf 3 = 0 := by
      have h1 : (toG p0).degreeOf 3 = p0.degreeOf 3 := hdeg_toG p0
      rw [← h1, hp0]
      have h2 := MvPolynomial.degreeOf_mul_le (3 : Fin 4) (MvPolynomial.C (algebraMap _ GenericField cp))
        (MvPolynomial.rename Fin.castSucc p)
      have h3 : (MvPolynomial.rename Fin.castSucc p).degreeOf 3 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => by
          rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3)] at hm
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hm
          rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨j, hj⟩; exact (Fin.castSucc_ne_last j) hj)])
      rw [MvPolynomial.degreeOf_C, h3] at h2; omega
    have hdeg_ge : (shape f).t ≤ p0.degreeOf 3 := by
      have hdeg_eq (U : Row 4) : (e3G (toG U)).natDegree = U.degreeOf 3 := by
        change (MvPolynomial.optionEquivLeft GenericField (Fin 3)
          (MvPolynomial.rename (finSuccEquivLast (n := 3)) (toG U))).natDegree = U.degreeOf 3
        have hnone : (finSuccEquivLast (n := 3)) (Fin.last 3) = none := finSuccEquivLast_last
        rw [MvPolynomial.natDegree_optionEquivLeft, ← hnone,
          MvPolynomial.degreeOf_rename_of_injective (finSuccEquivLast (n := 3)).injective (Fin.last 3)]
        exact hdeg_toG U
      rw [← hdeg_eq p0, hw, map_mul, map_mul]
      have hfG : e3G (toG f) ≠ 0 := by
        intro h0; exact hf.ne_zero (MvPolynomial.map_injective _ (IsFractionRing.injective _ GenericField)
          (e3G.injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
      have hwG : e3G (toG w) ≠ 0 := by
        intro h0; exact hw_ne (MvPolynomial.map_injective _ (IsFractionRing.injective _ GenericField)
          (e3G.injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
      rw [Polynomial.natDegree_mul hfG hwG, hdeg_eq f]
      change f.degreeOf 3 ≤ f.degreeOf 3 + _; omega
    omega
  ·
    have hcuG_ne : algebraMap (Polynomial Geom) GenericField cu ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ GenericField)).mpr hcu_ne
    have hmul1 : MvPolynomial.rename Fin.castSucc p *
        (MvPolynomial.C (algebraMap _ GenericField cu)⁻¹ * toG w) = 1 := by
      have hfG_ne : toG f ≠ 0 :=
        (map_ne_zero_iff toG (MvPolynomial.map_injective _ (IsFractionRing.injective _ GenericField))).mpr hf.ne_zero
      apply mul_right_cancel₀ hfG_ne
      calc MvPolynomial.rename Fin.castSucc p *
              (MvPolynomial.C (algebraMap _ GenericField cu)⁻¹ * toG w) * toG f
          = MvPolynomial.rename Fin.castSucc p *
              (MvPolynomial.C (algebraMap _ GenericField cu)⁻¹ * (toG f * toG w)) := by ring
        _ = MvPolynomial.rename Fin.castSucc p *
              (MvPolynomial.C (algebraMap _ GenericField cu)⁻¹ * toG u0) := by rw [← map_mul, ← hw]
        _ = MvPolynomial.rename Fin.castSucc p *
              ((MvPolynomial.C (algebraMap _ GenericField cu)⁻¹ *
                MvPolynomial.C (algebraMap _ GenericField cu)) * uG) := by rw [hu0]; ring
        _ = MvPolynomial.rename Fin.castSucc p * uG := by
              rw [← map_mul, inv_mul_cancel₀ hcuG_ne, map_one, one_mul]
        _ = 1 * toG f := by rw [one_mul, ← huG]
    have hp_unit : IsUnit (MvPolynomial.rename Fin.castSucc p) :=
      isUnit_iff_exists_inv.mpr ⟨_, hmul1⟩

    let ev0 : MvPolynomial (Fin 4) GenericField →+* MvPolynomial (Fin 3) GenericField :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)
    have hev_ren : ∀ u : MvPolynomial (Fin 3) GenericField, ev0 (MvPolynomial.rename Fin.castSucc u) = u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C a => simp [ev0]
      | add a b ih1 ih2 => rw [map_add, map_add, ih1, ih2]
      | mul_X a i ih => rw [map_mul, map_mul, ih, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', Fin.lastCases_castSucc]
    exact hp_irr.not_isUnit (hev_ren p ▸ hp_unit.map ev0)
theorem surface_dimension_77 {f Q : Row 4} (hf : Irreducible f) (hQ : ¬ f ∣ Q)
    {P : K1_13_6_3.JetIdeal} (hP : (intersectionIdeal f Q).IsMinimalPrime P) :
    K1_13_6_3.dimension P = 2 := by
  let F : Ideal GeoJets := Ideal.span {toGeneric f}
  have heq : intersectionIdeal f Q = F ⊔ Ideal.span {toGeneric Q} := by
    simp only [intersectionIdeal, F, ← Ideal.span_union, Set.singleton_union]
  have hFP : F ≤ P := le_sup_left.trans (heq ▸ hP.le)
  have := hP.isPrime
  obtain ⟨A, hA, hAP⟩ := Ideal.exists_minimalPrimes_le hFP
  have hn : toGeneric Q ∉ A := by
    intro h
    obtain ⟨y, hy, hxy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hA h
    exact hy (Ideal.Quotient.eq_zero_iff_mem.mp (P0_9_6_2_3.geometric_regular hf hQ (by
      change Ideal.Quotient.mk F (toGeneric Q) * Ideal.Quotient.mk F y =
        Ideal.Quotient.mk F (toGeneric Q) * 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hxy, mul_zero])))
  have hsub : A ⊔ Ideal.span {toGeneric Q} ≤ P :=
    sup_le hAP (le_sup_right.trans (heq ▸ hP.le))
  have hmin : P ∈ (A ⊔ Ideal.span {toGeneric Q}).minimalPrimes := by
    refine ⟨⟨hP.isPrime, hsub⟩, fun B hB hBP => hP.2 ⟨hB.1, ?_⟩ hBP⟩
    rw [heq]
    exact sup_le ((hA.le.trans le_sup_left).trans hB.2) (le_sup_right.trans hB.2)
  have h₁ := natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton
    (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero) hA
  have := hA.isPrime
  have h₂ := principalCut_natDegree_affineHilbertPolynomial_add_one hn hmin
  rw [Nat.card_fin] at h₁
  change (affineHilbertPolynomial P).natDegree = 2
  omega
private theorem intersection_hilbert_77 {f Q : Row 4} (hf : Irreducible f)
    (htop : 0 < (shape f).t) (hQ : ¬ f ∣ Q) :
    K1_13_6_3.dimension (intersectionIdeal f Q) ≤ 2 ∧
      2 * (affineHilbertPolynomial (intersectionIdeal f Q)).coeff 2 ≤
        (shape f).b * (shape Q).b := by
  let F : Ideal GeoJets := Ideal.span {toGeneric f}
  have heq : intersectionIdeal f Q = F ⊔ Ideal.span {toGeneric Q} := by
    simp only [intersectionIdeal, F, ← Ideal.span_union, Set.singleton_union]
  have hF : F ≠ ⊤ := by
    intro ht
    have hg : IsUnit (toGeneric f) := Ideal.span_singleton_eq_top.mp ht
    have hdeg := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hg).2
    have ht' : (shape f).t ≤ f.totalDegree := MvPolynomial.degreeOf_le_totalDegree _ _
    rw [K1_13_6_3_6.totalDegree_toGeneric] at hdeg
    omega
  have hdeg := natDegree_affineHilbertPolynomial_span_singleton_add_one
    (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero) hF
  rw [Nat.card_fin] at hdeg
  have hthree : (affineHilbertPolynomial (Ideal.span {toGeneric f})).natDegree = 3 := by omega
  have hcoeff : 6 * (affineHilbertPolynomial F).leadingCoeff = (shape f).b := by
    have hd := affineDegree_span_singleton (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero)
    rw [affineDegree, hthree, K1_13_6_3_6.totalDegree_toGeneric] at hd
    norm_num at hd
    exact hd
  have hc := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le
    (P0_9_6_2_3.geometric_regular hf hQ) (K1_13_6_3_6.totalDegree_toGeneric Q).le
  rw [← heq, hthree] at hc
  norm_num at hc
  refine ⟨hc.1, ?_⟩
  change 2 * (affineHilbertPolynomial (intersectionIdeal f Q)).coeff 2 ≤
    (f.totalDegree : ℚ) * (Q.totalDegree : ℚ)
  change 6 * (affineHilbertPolynomial F).leadingCoeff = (f.totalDegree : ℚ) at hcoeff
  nlinarith only [hc.2, congrArg (fun x : ℚ => x * Q.totalDegree) hcoeff]
theorem cutCycle_bounds_77 {f Q : Row 4} (hf : Irreducible f)
    (htop : 0 < (shape f).t) (hQ : ¬ f ∣ Q) :
    (∀ P (hp : (intersectionIdeal f Q).IsMinimalPrime P),
      K1_13_6_3.dimension P = 2 ∧
      (1 : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P hp.isPrime ∧
      cycleLength (intersectionIdeal f Q) P hp.isPrime ≤ ((shape f).b * (shape Q).b : ℕ)) ∧
    (∑ P ∈ (intersectionIdeal f Q).minimalPrimesFinset,
      (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P : ℚ) * affineDegree P ≤
        ((shape f).b * (shape Q).b : ℕ)) := by
  classical
  let J := intersectionIdeal f Q
  obtain ⟨hj, hd⟩ := intersection_hilbert_77 hf htop hQ
  obtain ⟨hfin, hcoeff⟩ := P0_9_6_3.coefficient_budget J hj
  have hdim (P : K1_13_6_3.JetIdeal) (hp : J.IsMinimalPrime P) : K1_13_6_3.dimension P = 2 :=
    surface_dimension_77 hf hQ hp
  have hw : ∑ P ∈ J.minimalPrimesFinset, (K1_13_6_3.cycleWeight J P : ℚ) * affineDegree P ≤
      ((shape f).b * (shape Q).b : ℕ) := by
    calc
      _ = 2 * ∑ P ∈ J.minimalPrimesFinset,
          (K1_13_6_3.cycleWeight J P : ℚ) * (affineHilbertPolynomial P).coeff 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun P hP => ?_
        have hp := hdim P (Ideal.mem_minimalPrimesFinset.mp hP)
        simp only [affineDegree, Polynomial.leadingCoeff, hp]
        norm_num
        ring
      _ ≤ ((shape f).b : ℚ) * ((shape Q).b : ℚ) :=
        (mul_le_mul_of_nonneg_left hcoeff (by norm_num)).trans hd
      _ = ((shape f).b * (shape Q).b : ℕ) := by push_cast; rfl
  refine ⟨?_, hw⟩
  intro P hp
  refine ⟨hdim P hp, K1_13_6_3_6.length_pos hp.isPrime hp.le, ?_⟩
  have hsingle := Finset.single_le_sum
    (f := fun P => (K1_13_6_3.cycleWeight J P : ℚ) * affineDegree P)
    (fun P _ => mul_nonneg (by positivity) (affineDegree_nonneg P))
    (Ideal.mem_minimalPrimesFinset.mpr hp)
  have hnat : K1_13_6_3.cycleWeight J P ≤ (shape f).b * (shape Q).b := by
    exact_mod_cast (le_mul_of_one_le_right (by positivity : 0 ≤ (K1_13_6_3.cycleWeight J P : ℚ))
      (K1_13_6_3_6.degree_at_least_one P hp.isPrime.ne_top (hdim P hp))).trans (hsingle.trans hw)
  have hen : (K1_13_6_3.cycleWeight J P : ℕ∞) = cycleLength J P hp.isPrime := by
    simp only [K1_13_6_3.cycleWeight, dite_eq_left hp.isPrime]
    exact ENat.natCast_toNat (hfin P hp)
  rw [← hen]
  exact_mod_cast hnat
def ContinuedMark77 (F Q1 : Row 4) (l : ℕ) (S : Polynomial Geom) : Prop :=
  ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
    (l : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
    Invariant F ZP ∧ ZP ≤ markIdeal S ∧ atJet (separant F) S ≠ 0 ∧
    (toGeneric (K1_13_6.membershipTest F) ∈ ZP ∨
      ∃ C : K1_13_6_3.JetIdeal, K1_13_6_3.SimpleCut F ZP C ∧ C ≤ markIdeal S)
theorem noncyl_comap3_height_le_one {F : Row 4} {ZP : Ideal GeoJets}
    (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (hFZ : toGeneric F ∈ ZP) (hsepFZ : toGeneric (separant F) ∉ ZP) :
    (ZP.comap (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom).height ≤ 1 := by
  classical
  letI : ZP.IsPrime := hZ
  let e3 : GeoJets ≃ₐ[GeoField] Polynomial (MvPolynomial (Fin 3) GeoField) :=
    (MvPolynomial.renameEquiv GeoField (finSuccEquivLast (n := 3))).trans
      (MvPolynomial.optionEquivLeft GeoField (Fin 3))
  let incl3 : MvPolynomial (Fin 3) GeoField →ₐ[GeoField] GeoJets :=
    MvPolynomial.rename Fin.castSucc
  have he3_incl (c : MvPolynomial (Fin 3) GeoField) : e3 (incl3 c) = Polynomial.C c := by
    dsimp only [e3, incl3]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
    have hcomp : (finSuccEquivLast (n := 3)) ∘ Fin.castSucc = Option.some := by
      funext i; exact finSuccEquivLast_castSucc i
    rw [hcomp]
    induction c using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.optionEquivLeft_C]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i iha => simp [map_mul, iha, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some]
  have he3_X3 : e3 (MvPolynomial.X (3 : Fin 4)) = Polynomial.X := by
    dsimp only [e3]; rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    change MvPolynomial.optionEquivLeft GeoField (Fin 3) (MvPolynomial.X (finSuccEquivLast (Fin.last 3))) = _
    rw [finSuccEquivLast_last]; exact MvPolynomial.optionEquivLeft_X_none _ _
  have he3_pderiv (P : GeoJets) : e3 (MvPolynomial.pderiv (3 : Fin 4) P) = (e3 P).derivative := by
    dsimp only [e3]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.renameEquiv_apply, ← MvPolynomial.pderiv_rename (finSuccEquivLast (n := 3)).injective]
    change MvPolynomial.optionEquivLeft GeoField (Fin 3)
      (MvPolynomial.pderiv (finSuccEquivLast (Fin.last 3)) _) = _
    rw [finSuccEquivLast_last]; exact MvPolynomial.optionEquivLeft_pderiv_none _
  let Z3 : Ideal (MvPolynomial (Fin 3) GeoField) := ZP.comap incl3.toRingHom
  have hZ3_prime : Z3.IsPrime := Ideal.IsPrime.comap incl3.toRingHom
  change Z3.height ≤ 1
  by_contra hgt
  have hZ3_ge2 : (2 : ℕ∞) ≤ Z3.height := Order.add_one_le_of_lt (lt_of_not_ge hgt)
  let cyl := Z3.map incl3.toRingHom
  have hcyl_le : cyl ≤ ZP := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hmap_prime (Q : Ideal (MvPolynomial (Fin 3) GeoField)) (hQ : Q.IsPrime) :
      (Q.map incl3.toRingHom).IsPrime ∧ (Q.map incl3.toRingHom).comap incl3.toRingHom = Q := by
    letI : Q.IsPrime := hQ
    let qM : GeoJets →+* Polynomial (MvPolynomial (Fin 3) GeoField ⧸ Q) :=
      (Polynomial.mapRingHom (Ideal.Quotient.mk Q)).comp e3.toRingHom
    have hk : RingHom.ker qM = Q.map incl3.toRingHom := by
      apply le_antisymm
      · intro P hP
        have hPeq : P = ∑ k ∈ (e3 P).support, incl3 ((e3 P).coeff k) * (MvPolynomial.X (3 : Fin 4)) ^ k := by
          apply e3.injective; rw [map_sum]; conv_lhs => rw [(e3 P).as_sum_support]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow, he3_incl, he3_X3, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hPeq]; apply Ideal.sum_mem; intro k _
        have hck : (e3 P).coeff k ∈ Q := by
          have := congrArg (fun U => U.coeff k) (RingHom.mem_ker.mp hP)
          simpa [qM, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using this
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hck)
      · rw [Ideal.map_le_iff_le_comap]; intro c hc
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change Polynomial.map (Ideal.Quotient.mk Q) (e3 (incl3 c)) = 0
        rw [he3_incl, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
    refine ⟨hk ▸ RingHom.ker_isPrime qM, ?_⟩
    ext c; rw [Ideal.mem_comap, ← hk, RingHom.mem_ker]
    change Polynomial.map (Ideal.Quotient.mk Q) (e3 (incl3 c)) = 0 ↔ c ∈ Q
    rw [he3_incl, Polynomial.map_C, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
  have hcyl_prime : cyl.IsPrime := (hmap_prime Z3 hZ3_prime).1
  have hcyl_ht : Z3.height ≤ cyl.height := by
    obtain ⟨s, hslast, hslen⟩ := Ideal.exists_ltSeries_length_eq_height Z3
    let liftS : LTSeries (PrimeSpectrum GeoJets) :=
      { length := s.length
        toFun := fun i => ⟨(s i).asIdeal.map incl3.toRingHom, (hmap_prime _ (s i).isPrime).1⟩
        step := fun i => by
          have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
          refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
          have := congrArg (Ideal.comap incl3.toRingHom) heq
          rwa [(hmap_prime _ (s i.castSucc).isPrime).2, (hmap_prime _ (s i.succ).isPrime).2] at this }
    have hlast : liftS.last = ⟨cyl, hcyl_prime⟩ := by
      apply PrimeSpectrum.ext
      change (s.last.asIdeal).map incl3.toRingHom = Z3.map incl3.toRingHom
      rw [hslast]
    have h1 : (liftS.length : ℕ∞) ≤ cyl.height := by
      rw [PrimeSpectrum.height_eq_orderHeight ⟨cyl, hcyl_prime⟩]
      exact Order.length_le_height (x := (⟨cyl, hcyl_prime⟩ : PrimeSpectrum GeoJets)) hlast.le
    rw [← hslen]
    exact h1
  have hcyl_eq : cyl = ZP := by
    by_contra hne
    letI : cyl.IsPrime := hcyl_prime
    have hlt_ht : cyl.height < ZP.height := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hcyl_le hne)
    exact lt_irrefl _ (lt_of_le_of_lt (hZ3_ge2.trans hcyl_ht) (hZht ▸ hlt_ht))
  rw [← hcyl_eq] at hFZ hsepFZ
  apply hsepFZ
  have hF_coeffs : ∀ k, (e3 (toGeneric F)).coeff k ∈ Z3 := by
    intro k
    let qMap : GeoJets →+* Polynomial (MvPolynomial (Fin 3) GeoField ⧸ Z3) :=
      (Polynomial.mapRingHom (Ideal.Quotient.mk Z3)).comp e3.toRingHom
    have h0 : qMap (toGeneric F) = 0 := by
      have hle : cyl ≤ RingHom.ker qMap := by
        rw [Ideal.map_le_iff_le_comap]; intro c hc
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change Polynomial.map (Ideal.Quotient.mk Z3) (e3 (incl3 c)) = 0
        rw [he3_incl, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
      exact RingHom.mem_ker.mp (hle hFZ)
    have := congrArg (fun U => U.coeff k) h0
    simpa [qMap, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using this
  have hsep_eq : toGeneric (separant F) =
      ∑ k ∈ (e3 (toGeneric (separant F))).support,
        incl3 ((e3 (toGeneric (separant F))).coeff k) * (MvPolynomial.X (3 : Fin 4)) ^ k := by
    apply e3.injective; rw [map_sum]; conv_lhs => rw [(e3 _).as_sum_support]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, he3_incl, he3_X3, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hsep_eq]; apply Ideal.sum_mem; intro k _
  have hck : (e3 (toGeneric (separant F))).coeff k ∈ Z3 := by
    change (e3 (MvPolynomial.map genericCoeffs (MvPolynomial.pderiv 3 F))).coeff k ∈ Z3
    rw [← MvPolynomial.pderiv_map, he3_pderiv, Polynomial.coeff_derivative]
    exact Z3.mul_mem_right _ (hF_coeffs (k + 1))
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hck)
end
end Subcase2cPool
end Koala6978.Jet4.Descent
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000
namespace Koala6978.Jet4.Subcase2bCertBase
open Finset
open K1_13 (Shape)
open Koala6978.Jet4.Subcase2bCore (B_A ambientMixZ ambientMix_eq_toNat bentGraph77 bentLift77)
open scoped BigOperators
def chShape (p : Shape) : Shape := ⟨max p.b p.j, p.j, p.t⟩
private def s3Pers (a2 a3 a4 b2 b3 b4 c2 c3 c4 : ℤ) : ℤ :=
  a2 * b3 * c4 + a2 * b4 * c3 + a3 * b2 * c4 + a3 * b4 * c2 + a4 * b2 * c3 + a4 * b3 * c2
private def chamberMixZPers (pb pj pt qb qj qt u2 v2 w2 h2 u3 v3 w3 h3 u4 v4 w4 h4 : ℤ) : ℤ :=
  let cBJ := 15360 * (h2 * h3 * h4) +
    7680 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    2880 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * s3Pers v2 v3 v4 w2 w3 w4 h2 h3 h4
  let cBT := 3840 * (h2 * h3 * h4) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2)
  let cBJJJ := 21120 * (h2 * h3 * h4) +
    10560 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    3360 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    960 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    480 * s3Pers v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3Pers u2 u3 u4 w2 w3 w4 h2 h3 h4
  let cJT := 21120 * (h2 * h3 * h4) +
    3840 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    7680 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    1920 * s3Pers v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    480 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2) +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3Pers u2 u3 u4 v2 v3 v4 h2 h3 h4
  let uq := qb - qj
  let vq := qj - 3 * qt
  pb * (cBJ * qj + cBT * qt) +
  pj * (cBJ * uq + cBJJJ * qj + cJT * qt) +
  pt * (cBT * uq + (cBT + cJT) * vq + 2 * cBT * qt)
def baFast (g0 p q : Shape) : ℕ :=
  let c2 := bentGraph77 g0
  let c3 := bentLift77 (K1_13.taylorLength - 4) g0
  let c4 := bentLift77 (K1_13.taylorLength - 3) g0
  (chamberMixZPers p.b p.j p.t q.b q.j q.t
    ((c2.1.b : ℤ) - c2.1.j) ((c2.1.j : ℤ) - 3 * c2.1.t) ((c2.1.t : ℤ) - 2 * c2.2) c2.2
    ((c3.1.b : ℤ) - c3.1.j) ((c3.1.j : ℤ) - 3 * c3.1.t) ((c3.1.t : ℤ) - 2 * c3.2) c3.2
    ((c4.1.b : ℤ) - c4.1.j) ((c4.1.j : ℤ) - 3 * c4.1.t) ((c4.1.t : ℤ) - 2 * c4.2) c4.2).toNat
private def dStepPers (dB dJ dT dH : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) (b j t h : ℤ) : ℤ :=
  f (b + dB) (j + dJ) (t + dT) (h + dH) - f b j t h
private theorem dStepPers_comm (b1 j1 t1 h1 b2 j2 t2 h2 : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) :
    dStepPers b1 j1 t1 h1 (dStepPers b2 j2 t2 h2 f) = dStepPers b2 j2 t2 h2 (dStepPers b1 j1 t1 h1 f) := by
  funext b j t h; unfold dStepPers
  have hb : b + b1 + b2 = b + b2 + b1 := by ring
  have hj : j + j1 + j2 = j + j2 + j1 := by ring
  have ht : t + t1 + t2 = t + t2 + t1 := by ring
  have hh : h + h1 + h2 = h + h2 + h1 := by ring
  rw [hb, hj, ht, hh]; ring
private theorem ambientMixZ_eq_d5Pers (c0 c1 c2 c3 c4 : Contact83Low48Price.BentCap) :
    ambientMixZ c0 c1 c2 c3 c4 =
      dStepPers c0.1.b c0.1.j c0.1.t c0.2
        (dStepPers c1.1.b c1.1.j c1.1.t c1.2
          (dStepPers c2.1.b c2.1.j c2.1.t c2.2
            (dStepPers c3.1.b c3.1.j c3.1.t c3.2
              (dStepPers c4.1.b c4.1.j c4.1.t c4.2 Contact83Low48Price.bentIntegral)))) 0 0 0 0 := by
  unfold ambientMixZ
  have hsub : [c0, c1, c2, c3, c4].sublists =
      [[], [c0], [c1], [c0, c1], [c2], [c0, c2], [c1, c2], [c0, c1, c2],
       [c3], [c0, c3], [c1, c3], [c0, c1, c3], [c2, c3], [c0, c2, c3], [c1, c2, c3], [c0, c1, c2, c3],
       [c4], [c0, c4], [c1, c4], [c0, c1, c4], [c2, c4], [c0, c2, c4], [c1, c2, c4], [c0, c1, c2, c4],
       [c3, c4], [c0, c3, c4], [c1, c3, c4], [c0, c1, c3, c4], [c2, c3, c4], [c0, c2, c3, c4],
       [c1, c2, c3, c4], [c0, c1, c2, c3, c4]] := rfl
  rw [hsub]
  rcases c0 with ⟨⟨b0, j0, t0⟩, h0⟩
  rcases c1 with ⟨⟨b1, j1, t1⟩, h1⟩
  rcases c2 with ⟨⟨b2, j2, t2⟩, h2⟩
  rcases c3 with ⟨⟨b3, j3, t3⟩, h3⟩
  rcases c4 with ⟨⟨b4, j4, t4⟩, h4⟩
  simp only [List.foldl, List.length, Contact83Low48Price.addBent, K1_13.Shape.plus, dStepPers,
    Nat.cast_add, Nat.cast_zero, zero_add]
  norm_num only
  ring
theorem baFast_eq_B_A (g0 p q : Shape) : baFast g0 p q = B_A g0 p q := by
  unfold baFast B_A
  rw [ambientMix_eq_toNat]
  congr 1
  set c2 := bentGraph77 g0
  set c3 := bentLift77 (K1_13.taylorLength - 4) g0
  set c4 := bentLift77 (K1_13.taylorLength - 3) g0
  symm
  rw [ambientMixZ_eq_d5Pers]

  have hgen (pb pj pt qb qj qt b2 j2 t2 h2 b3 j3 t3 h3 b4 j4 t4 h4 : ℤ) :
      dStepPers pb pj pt 0
        (dStepPers qb qj qt 0
          (dStepPers b2 j2 t2 h2
            (dStepPers b3 j3 t3 h3
              (dStepPers b4 j4 t4 h4 Contact83Low48Price.bentIntegral)))) 0 0 0 0 =
      chamberMixZPers pb pj pt qb qj qt
        (b2 - j2) (j2 - 3 * t2) (t2 - 2 * h2) h2
        (b3 - j3) (j3 - 3 * t3) (t3 - 2 * h3) h3
        (b4 - j4) (j4 - 3 * t4) (t4 - 2 * h4) h4 := by
    have hcomm :
        dStepPers pb pj pt 0 (dStepPers qb qj qt 0 (dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 Contact83Low48Price.bentIntegral)))) =
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (dStepPers pb pj pt 0 (dStepPers qb qj qt 0 Contact83Low48Price.bentIntegral)))) := by
      rw [dStepPers_comm qb qj qt 0 b2 j2 t2 h2, dStepPers_comm qb qj qt 0 b3 j3 t3 h3, dStepPers_comm qb qj qt 0 b4 j4 t4 h4]
      rw [dStepPers_comm pb pj pt 0 b2 j2 t2 h2, dStepPers_comm pb pj pt 0 b3 j3 t3 h3, dStepPers_comm pb pj pt 0 b4 j4 t4 h4]
    rw [hcomm]
    have h2step : ∀ b j t h : ℤ,
        dStepPers pb pj pt 0 (dStepPers qb qj qt 0 Contact83Low48Price.bentIntegral) b j t h =
        (pb * qj + pj * qb) * (640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 +
          960 * j * t * h) +
        (pb * qt + pt * qb) * (640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 -
          2880 * j * t * h + 480 * j ^ 2 * h) +
        (pj * qj) * (-960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 -
          1440 * j * t * h - 960 * b * h ^ 2 + 960 * b * t * h) +
        (pj * qt + pt * qj) * (-320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 +
          3360 * j * t * h - 720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h) +
        (pt * qt) * (320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 -
          7200 * j * t * h + 1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h) +
        ((2160 * pt * qt ^ 3 - 3600 * pt * qj * qt ^ 2 + 1680 * pt * qj ^ 2 * qt -
          240 * pt * qj ^ 3 + 4320 * pt * qb * qt ^ 2 - 2880 * pt * qb * qj * qt +
          480 * pt * qb * qj ^ 2 + 3240 * pt ^ 2 * qt ^ 2 - 3600 * pt ^ 2 * qj * qt +
          840 * pt ^ 2 * qj ^ 2 + 4320 * pt ^ 2 * qb * qt - 1440 * pt ^ 2 * qb * qj +
          2160 * pt ^ 3 * qt - 1200 * pt ^ 3 * qj + 1440 * pt ^ 3 * qb - 1200 * pj * qt ^ 3 +
          1680 * pj * qj * qt ^ 2 - 720 * pj * qj ^ 2 * qt - 1440 * pj * qb * qt ^ 2 +
          960 * pj * qb * qj * qt - 3600 * pj * pt * qt ^ 2 + 3360 * pj * pt * qj * qt -
          720 * pj * pt * qj ^ 2 - 2880 * pj * pt * qb * qt + 960 * pj * pt * qb * qj -
          3600 * pj * pt ^ 2 * qt + 1680 * pj * pt ^ 2 * qj - 1440 * pj * pt ^ 2 * qb +
          840 * pj ^ 2 * qt ^ 2 - 720 * pj ^ 2 * qj * qt + 480 * pj ^ 2 * qb * qt +
          1680 * pj ^ 2 * pt * qt - 720 * pj ^ 2 * pt * qj + 480 * pj ^ 2 * pt * qb -
          240 * pj ^ 3 * qt + 1440 * pb * qt ^ 3 - 1440 * pb * qj * qt ^ 2 +
          480 * pb * qj ^ 2 * qt + 4320 * pb * pt * qt ^ 2 - 2880 * pb * pt * qj * qt +
          480 * pb * pt * qj ^ 2 + 4320 * pb * pt ^ 2 * qt - 1440 * pb * pt ^ 2 * qj -
          1440 * pb * pj * qt ^ 2 + 960 * pb * pj * qj * qt - 2880 * pb * pj * pt * qt +
          960 * pb * pj * pt * qj + 480 * pb * pj ^ 2 * qt) * h +
         (-1440 * pt * qt ^ 2 + 1920 * pt * qj * qt - 480 * pt * qj ^ 2 -
          2880 * pt * qb * qt + 960 * pt * qb * qj - 1440 * pt ^ 2 * qt + 960 * pt ^ 2 * qj -
          1440 * pt ^ 2 * qb + 960 * pj * qt ^ 2 - 960 * pj * qj * qt + 720 * pj * qj ^ 2 +
          960 * pj * qb * qt - 960 * pj * qb * qj + 1920 * pj * pt * qt - 960 * pj * pt * qj +
          960 * pj * pt * qb - 480 * pj ^ 2 * qt + 720 * pj ^ 2 * qj - 480 * pj ^ 2 * qb -
          1440 * pb * qt ^ 2 + 960 * pb * qj * qt - 480 * pb * qj ^ 2 - 2880 * pb * pt * qt +
          960 * pb * pt * qj + 960 * pb * pj * qt - 960 * pb * pj * qj) * h ^ 2 +
         (6480 * pt * qt ^ 2 - 7200 * pt * qj * qt + 1680 * pt * qj ^ 2 + 8640 * pt * qb * qt -
          2880 * pt * qb * qj + 6480 * pt ^ 2 * qt - 3600 * pt ^ 2 * qj + 4320 * pt ^ 2 * qb -
          3600 * pj * qt ^ 2 + 3360 * pj * qj * qt - 720 * pj * qj ^ 2 - 2880 * pj * qb * qt +
          960 * pj * qb * qj - 7200 * pj * pt * qt + 3360 * pj * pt * qj - 2880 * pj * pt * qb +
          1680 * pj ^ 2 * qt - 720 * pj ^ 2 * qj + 480 * pj ^ 2 * qb + 4320 * pb * qt ^ 2 -
          2880 * pb * qj * qt + 480 * pb * qj ^ 2 + 8640 * pb * pt * qt - 2880 * pb * pt * qj -
          2880 * pb * pj * qt + 960 * pb * pj * qj) * t * h +
         (-3600 * pt * qt ^ 2 + 3360 * pt * qj * qt - 720 * pt * qj ^ 2 - 2880 * pt * qb * qt +
          960 * pt * qb * qj - 3600 * pt ^ 2 * qt + 1680 * pt ^ 2 * qj - 1440 * pt ^ 2 * qb +
          1680 * pj * qt ^ 2 - 1440 * pj * qj * qt + 960 * pj * qb * qt + 3360 * pj * pt * qt -
          1440 * pj * pt * qj + 960 * pj * pt * qb - 720 * pj ^ 2 * qt - 1440 * pb * qt ^ 2 +
          960 * pb * qj * qt - 2880 * pb * pt * qt + 960 * pb * pt * qj + 960 * pb * pj * qt) * j * h +
         (4320 * pt * qt ^ 2 - 2880 * pt * qj * qt + 480 * pt * qj ^ 2 + 4320 * pt ^ 2 * qt -
          1440 * pt ^ 2 * qj - 1440 * pj * qt ^ 2 + 960 * pj * qj * qt - 2880 * pj * pt * qt +
          960 * pj * pt * qj + 480 * pj ^ 2 * qt) * b * h) := by
      intro b j t h; unfold dStepPers Contact83Low48Price.bentIntegral; ring
    have hfun : dStepPers pb pj pt 0 (dStepPers qb qj qt 0 Contact83Low48Price.bentIntegral) = _ :=
      funext fun b => funext fun j => funext fun t => funext fun h => h2step b j t h
    rw [hfun]
    have hd3_add (f₁ f₂ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun b j t h => f₁ b j t h + f₂ b j t h))) 0 0 0 0 =
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 f₁)) 0 0 0 0 +
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 f₂)) 0 0 0 0 := by
      simp only [dStepPers]; ring
    have hd3_mul (c : ℤ) (f₁ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun b j t h => c * f₁ b j t h))) 0 0 0 0 =
        c * dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 f₁)) 0 0 0 0 := by
      simp only [dStepPers]; ring
    have hd3_rem (ch chh cth cjh cbh : ℤ) :
        dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4
          (fun b j t h => ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h))) 0 0 0 0 = 0 := by
      simp only [dStepPers]; ring
    rw [hd3_add, hd3_add, hd3_add, hd3_add, hd3_add, hd3_rem, add_zero,
      hd3_mul, hd3_mul, hd3_mul, hd3_mul, hd3_mul]
    have hp1 : dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 + 960 * j * t * h))) 0 0 0 0 =
      15360 * (h2 * h3 * h4) +
      7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
        (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * s3Pers (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 := by
      simp only [dStepPers, s3Pers]; ring
    have hp2 : dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 - 2880 * j * t * h +
          480 * j ^ 2 * h))) 0 0 0 0 =
      3840 * (h2 * h3 * h4) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
        (j3 - 3 * t3) * (j4 - 3 * t4) * h2) := by
      simp only [dStepPers]; ring
    have hp3 : dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun b j t h =>
        -960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 - 1440 * j * t * h -
          960 * b * h ^ 2 + 960 * b * t * h))) 0 0 0 0 =
      (21120 * (h2 * h3 * h4) +
        10560 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        3360 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
          (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        960 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        480 * s3Pers (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
        1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
        960 * s3Pers (b2 - j2) (b3 - j3) (b4 - j4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) -
      (15360 * (h2 * h3 * h4) +
        7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
          (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * s3Pers (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) := by
      simp only [dStepPers, s3Pers]; ring
    have hp4 : dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun b j t h =>
        -320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 + 3360 * j * t * h -
          720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h))) 0 0 0 0 =
      21120 * (h2 * h3 * h4) +
      3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      1920 * s3Pers (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
      480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
        (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
      1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
      960 * s3Pers (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4 := by
      simp only [dStepPers, s3Pers]; ring
    have hp5 : dStepPers b2 j2 t2 h2 (dStepPers b3 j3 t3 h3 (dStepPers b4 j4 t4 h4 (fun b j t h =>
        320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 - 7200 * j * t * h +
          1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h))) 0 0 0 0 =
      2 * (3840 * (h2 * h3 * h4) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
          (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) -
      3 * ((3840 * (h2 * h3 * h4) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
          (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) +
        (21120 * (h2 * h3 * h4) +
          3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
          7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
          1920 * s3Pers (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
          480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
            (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
          1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
          960 * s3Pers (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4)) := by
      simp only [dStepPers, s3Pers]; ring
    rw [hp1, hp2, hp3, hp4, hp5]
    unfold chamberMixZPers
    ring
  dsimp only
  apply congrArg Int.toNat
  simpa only [Nat.cast_zero] using hgen p.b p.j p.t q.b q.j q.t
    c2.1.b c2.1.j c2.1.t c2.2 c3.1.b c3.1.j c3.1.t c3.2 c4.1.b c4.1.j c4.1.t c4.2
end Koala6978.Jet4.Subcase2bCertBase
end

#print axioms Koala6978.Jet4.Descent.evalAlg5_toAlg5
#print axioms Koala6978.Jet4.Descent.cutCycle_bounds_77
#print axioms Koala6978.Jet4.Descent.surface_dimension_77
