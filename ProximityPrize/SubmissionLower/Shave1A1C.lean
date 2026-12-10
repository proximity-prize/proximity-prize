import ProximityPrize.SubmissionLower.Low6974Below2255Prices
import Mathlib.RingTheory.Nakayama

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

/-!
# Shave 1A + Shave 1C: Exact Verbatim Lean 4.36.0 Patch for `Low6974Below2255`

Destroys Kill-Wall #1 (`t_aux ~ B^2` and `preciseFee ~ B^2`) cleanly inside the existing
`yukon-koala-6974` geometry stack with zero new rank theory and zero `Gate6970Row` changes:

1. **Shave 1A (`Koala6974.Shave1A`):**
   - Replaces PR #714's loose `auxBox = q.plus (p.scale 4)` envelope (`PortLow6.lean:273-286`,
     `Z6969Pack0837.lean:89-102`) with exact 4-case accounting plus weighted Nakayama curve
     multiplicity (`proper_divisor_weighted`).
   - Case 1 (`1 <= v < l`): `P = hassePartial a Q` (`|a| <= v`, `InBox (shape P) primaryBox`)
     has `OrderAt P S (l - v)` at every mark `S`. High-multiplicity curves (`k C = l - v`) satisfy
     `v * (l - v) >= l - 1`; low-multiplicity curves are cut immediately by some
     `hassePartial b P` (`|b| < l - v`) via `P0_9_6_1_2.count_marks` (`<= mixed32 p q q q / 32`).
   - Cases 2/3/4 (`v >= l`): `l - 1 <= v` splits `primaryBox.plus (p.scale (2*v))` without any
     `Shape` division into `ceilDiv (mixed32 p q q h) (l - 1) + 2 * mixed32 p q p h + 2 * x.t * mixed32 p p p h`.
   - Cuts `t_aux` by `20.0x` at `B = 4024` (`10.64 P -> 0.53 P`) and `> 100x` at `B = 12072`.

2. **Shave 1C (`Koala6974.Shave1C`):**
   - Tightens `Low6969SharedPersistent.vanishing` (`Z6969Pack0850.lean:276`) from the single
     total-degree condition `P.totalDegree <= 4024` to the full chamber condition
     `InBox (shape P) primaryBox`.
   - Replaces affine-degree `ThirdCut74.cover_precise_74` (`b * B^2 * chartWidth`) with
     `P0_9_6_1_1.proper_divisor` + `P0_9_6_1_1.weighted_pair` + `recover_curve_74`,
     cutting `preciseFee` by `26.5x` (`mixed32 p q q h / (32 * l)`).
-/

namespace Koala6974

/-! ============================================================================================
    PART 1: SHAVE 1A (Weighted Multiplicity Curve Bound + 4-Case Aux Envelope)
    ============================================================================================ -/

namespace Shave1A

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox OrderAt atJet extend embed indexDegree OnFactor chart
  ceilDiv mixed32)
open K1_13_6 (GeoJets GeoField GenericField Pieces CurveSections HighMark CanonicalChart
  toGeneric separant intersectionIdeal cycleLength divisorIdeal markIdeal Invariant)
open K1_13_6_1 (HasMark anchorBox DerivativeWeight CurveOnFactor sectionDegree mark_surface
  mark_curve mem_markIdeal tangentCut orderAt_vanishes tangentCut_vanishes SectionField SectionJets)
open K1_13_6_1_2 (VanishesTo multiOrder hassePartial map_hassePartial hasse_inBox
  hasse_atJet_eq_zero cycleLength_pos cycleLength_ge_order pair_height)
open K1_13_6_1_3 (tangent_box anchor_fits derivative_fits)
open K1_13_6_1_4 (FullChamber pair_dimension curve_of_proper_cut surfaceDegree)
open K1_13_6_1_4_1 (sliceMap sliceIdeal FitsBox genericCutLength
  cut finrank_cut_pow sum_finrank_le_of_coprime)
open K1_13_7_1 (Chamber GeoFits toGeneric_fits toGeneric_injective proper_generic shape_chamber)
open Low6969Prices (primaryBox physicalDegree taylorLength)
open Koala6974.Low2255Base (SmallFactor74 CutInput2255)
open Koala6974.Low2255Geo.Cut1 (recover_curve_74)
open scoped BigOperators Polynomial ENat Classical

/-! ### 1.1 Hasse Partial Composition (`hassePartial b (hassePartial a Q)`) -/

private theorem choose_mul_nat (m a b : ℕ) :
    m.choose a * (m - a).choose b = m.choose (a + b) * (a + b).choose a := by
  have h1 := Nat.choose_mul (n := m) (k := a + b) (s := a) (Nat.le_add_right a b)
  simpa only [Nat.add_sub_cancel_left] using h1.symm

/-- Clean coefficient formula for `hassePartial c F`. -/
private theorem coeff_hassePartial_eq {n : ℕ} {A : Type*} [CommSemiring A]
    (c : Fin n →₀ ℕ) (F : MvPolynomial (Fin n) A) (v : Fin n →₀ ℕ) :
    (hassePartial c F).coeff v =
      F.coeff (v + c) * ∏ i : Fin n, (((v + c) i).choose (c i) : A) := by
  classical
  unfold hassePartial
  rw [MvPolynomial.coeff_sum]
  have hterm (m : Fin n →₀ ℕ) :
      (MvPolynomial.monomial (m - c) (F.coeff m * ∏ i : Fin n, ((m i).choose (c i) : A))).coeff v =
      if m = v + c then F.coeff m * ∏ i : Fin n, ((m i).choose (c i) : A) else 0 := by
    simp only [MvPolynomial.coeff_monomial]
    by_cases hmc : m = v + c
    · subst hmc
      have hsub : v + c - c = v := by ext i; simp
      rw [ite_eq_left hsub, ite_eq_left rfl]
    · rw [ite_eq_right hmc]
      split_ifs with hsub
      · by_cases hle : ∀ i, c i ≤ m i
        · exfalso; apply hmc; ext i
          have hi := congrArg (fun f : Fin n →₀ ℕ => f i) hsub
          simp only [Finsupp.coe_tsub, Pi.sub_apply] at hi
          have := hle i
          simp only [Finsupp.coe_add, Pi.add_apply]; omega
        · push Not at hle
          obtain ⟨i, hi⟩ := hle
          rw [Finset.prod_eq_zero (Finset.mem_univ i)
            (by rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero]), mul_zero]
      · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]

/-- Characteristic-free Hasse partial composition identity (`hassePartial b (hassePartial a P)`). -/
theorem hassePartial_comp {n : ℕ} {A : Type*} [CommRing A]
    (a b : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) A) :
    hassePartial b (hassePartial a P) =
      MvPolynomial.C (∏ i : Fin n, ((a i + b i).choose (a i) : A)) * hassePartial (a + b) P := by
  ext u
  rw [MvPolynomial.coeff_C_mul, coeff_hassePartial_eq, coeff_hassePartial_eq, coeff_hassePartial_eq]
  have hadd : u + b + a = u + (a + b) := by
    ext i; simp only [Finsupp.coe_add, Pi.add_apply]; omega
  rw [hadd, mul_assoc]
  have hprod :
      (∏ i : Fin n, (((u + (a + b)) i).choose (a i) : A)) *
        (∏ i : Fin n, (((u + b) i).choose (b i) : A)) =
      (∏ i : Fin n, ((a i + b i).choose (a i) : A)) *
        (∏ i : Fin n, (((u + (a + b)) i).choose ((a + b) i) : A)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hsub : (u + (a + b)) i - a i = (u + b) i := by
      simp only [Finsupp.coe_add, Pi.add_apply]; omega
    have hnat : ((u + (a + b)) i).choose (a i) * ((u + b) i).choose (b i) =
        (a i + b i).choose (a i) * ((u + (a + b)) i).choose ((a + b) i) := by
      rw [← hsub, choose_mul_nat, Nat.mul_comm]
      simp only [Finsupp.coe_add, Pi.add_apply]
    have hcast := congrArg (Nat.cast (R := A)) hnat
    simpa only [Nat.cast_mul] using hcast
  rw [hprod]
  ring

theorem hasse_hasse_atJet_eq_zero {Q : Row 4} {S : Polynomial Geom} {a b : Fin 4 →₀ ℕ} {l : ℕ}
    (hab : multiOrder a + multiOrder b < l) (hQ : OrderAt Q S l) :
    atJet (hassePartial b (hassePartial a Q)) S = 0 := by
  have hord : multiOrder (a + b) < l := by
    have : multiOrder (a + b) = multiOrder a + multiOrder b := by
      unfold multiOrder
      exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    omega
  rw [hassePartial_comp, atJet, map_mul, MvPolynomial.eval_C]
  change _ * atJet (hassePartial (a + b) Q) S = 0
  rw [hasse_atJet_eq_zero hord hQ, mul_zero]

/-! ### 1.2 Weighted Multiplicity Nakayama Lemma (`proper_divisor_weighted`) -/

/-- In a Noetherian ring `R` over a field `k`, if `I` is prime and `M` is maximal with `I < M`,
then `M ^ (i + 1)` is strictly smaller than `M ^ i` modulo `I`, yielding an injection of
`R / M` into `(I ⊔ M ^ i) / (I ⊔ M ^ (i + 1))` and thus `n * finrank (R / M) <= finrank (R / (I ⊔ M^n))`. -/
theorem finrank_quot_sup_pow_ge {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    [IsNoetherianRing R] (I M : Ideal R) [hI : I.IsPrime] [hM : M.IsMaximal]
    (hIM : I < M) (n : ℕ) [Module.Finite k (R ⧸ (I ⊔ M ^ n))] :
    n * Module.finrank k (R ⧸ M) ≤ Module.finrank k (R ⧸ (I ⊔ M ^ n)) := by
  -- Step 1: Nakayama in the Noetherian domain `D := R / I` proves `I ⊔ M^(i+1) < I ⊔ M^i`.
  have hstrict (i : ℕ) : ¬ (I ⊔ M ^ i ≤ I ⊔ M ^ (i + 1)) := by
    intro hle
    let D := R ⧸ I
    let π : R →+* D := Ideal.Quotient.mk I
    let m : Ideal D := M.map π
    have hm_ne_top : m ≠ ⊤ := by
      intro htop
      have h1 : (1 : D) ∈ m := htop ▸ Submodule.mem_top
      rw [Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at h1
      obtain ⟨r, hrM, hr1⟩ := h1
      have hsub : 1 - r ∈ I := Ideal.Quotient.eq.mp (by simpa [π] using hr1.symm)
      have h1M : (1 : R) ∈ M := by
        have := M.add_mem (hIM.le hsub) hrM
        simpa using this
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
    have hm_ne_bot : m ≠ ⊥ := by
      obtain ⟨x, hxM, hxI⟩ := IsConcreteLE.exists_of_lt hIM
      intro hbot
      have hx0 : π x = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem π hxM)
      exact hxI (Ideal.Quotient.eq_zero_iff_mem.mp hx0)
    have hpow_le : m ^ i ≤ m * m ^ i := by
      rw [← pow_succ']
      have hmap : (I ⊔ M ^ i).map π ≤ (I ⊔ M ^ (i + 1)).map π := Ideal.map_mono hle
      have hI0 : I.map π = ⊥ := Ideal.map_quotient_self I
      simpa [m, Ideal.map_sup, Ideal.map_pow, hI0, bot_sup_eq] using hmap
    have hfg : (m ^ i : Submodule D D).FG := IsNoetherian.noetherian _
    have hsup : (m ^ i : Submodule D D) ≤ ⊥ ⊔ m • (m ^ i : Submodule D D) := by
      simpa [smul_eq_mul] using hpow_le
    obtain ⟨r, hr, hsmul⟩ :=
      Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl hsup
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0, zero_sub] at hr
      have h1m : (1 : D) ∈ m := by simpa using m.neg_mem hr
      exact hm_ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
    have hm_pow_bot : m ^ i = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      have hry : r * y ∈ (⊥ : Ideal D) := hsmul (Submodule.smul_mem_pointwise_smul y r _ hy)
      have hry0 : r * y = 0 := Ideal.mem_bot.mp hry
      exact Ideal.mem_bot.mpr ((mul_eq_zero.mp hry0).resolve_left hr_ne)
    obtain ⟨z, hzm, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne_bot
    have hpow0 : z ^ i = 0 := Ideal.mem_bot.mp (hm_pow_bot ▸ Ideal.pow_mem_pow hzm i)
    exact pow_ne_zero i hz0 hpow0
  -- Step 2: Induction on `n` using the short exact sequence for `I ⊔ M^(i+1) <= I ⊔ M^i`.
  revert ‹Module.Finite k (R ⧸ (I ⊔ M ^ n))›
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hfin_succ
    have : Module.Finite k (R ⧸ (I ⊔ M ^ (n + 1))) := hfin_succ
    have hle_step : I ⊔ M ^ (n + 1) ≤ I ⊔ M ^ n :=
      sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ n)) I
    let g : (R ⧸ (I ⊔ M ^ (n + 1))) →ₗ[k] (R ⧸ (I ⊔ M ^ n)) :=
      (Submodule.factor hle_step).restrictScalars k
    have hg_surj : Function.Surjective g := Submodule.factor_surjective hle_step
    have hfin_prev : Module.Finite k (R ⧸ (I ⊔ M ^ n)) := Module.Finite.of_surjective g hg_surj
    have hrank := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top] at hrank
    -- Pick `x ∈ I ⊔ M ^ n` with `x ∉ I ⊔ M ^ (n + 1)` and embed `R ⧸ M` into `ker g`.
    have hex : ∃ x ∈ I ⊔ M ^ n, x ∉ I ⊔ M ^ (n + 1) := by
      by_contra! hall
      exact hstrict n (fun x hx => hall x hx)
    obtain ⟨x, hx_in, hx_out⟩ := hex
    let mulx : R →ₗ[k] (R ⧸ (I ⊔ M ^ (n + 1))) :=
      (Ideal.Quotient.mkₐ k (I ⊔ M ^ (n + 1))).toLinearMap.comp
        (LinearMap.mulLeft k x)
    have hM_le_ker : M.restrictScalars k ≤ LinearMap.ker mulx := by
      intro r hr
      change Ideal.Quotient.mk (I ⊔ M ^ (n + 1)) (x * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rcases Submodule.mem_sup.mp hx_in with ⟨a, haI, b, hbM, rfl⟩
      rw [add_mul]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (I.mul_mem_right r haI))
        (Ideal.mem_sup_right (by rw [pow_succ]; exact Ideal.mul_mem_mul hbM hr))
    let bar : (R ⧸ M) →ₗ[k] (R ⧸ (I ⊔ M ^ (n + 1))) := Submodule.liftQ (M.restrictScalars k) mulx hM_le_ker
    have hbar_inj : Function.Injective bar := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hrx : x * r ∈ I ⊔ M ^ (n + 1) := by
        have h0 : Ideal.Quotient.mk (I ⊔ M ^ (n + 1)) (x * r) = 0 := hy
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hrM : r ∈ M := by
        by_contra hrnot
        have htop : M ⊔ Ideal.span {r} = ⊤ := by
          by_contra hne
          have heq := hM.eq_of_le hne le_sup_left
          exact hrnot (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self r))
        have h1 : (1 : R) ∈ M ⊔ Ideal.span {r} := htop ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp h1 with ⟨u, huM, v, hv, huv⟩
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hv
        have hx1 : x = x * u + c * (x * r) := by
          calc x = x * 1 := (mul_one x).symm
            _ = x * (u + r * c) := by rw [← huv]
            _ = x * u + c * (x * r) := by ring
        apply hx_out
        rw [hx1]
        have hxu : x * u ∈ I ⊔ M ^ (n + 1) := by
          rcases Submodule.mem_sup.mp hx_in with ⟨a, haI, b, hbM, rfl⟩
          rw [add_mul]
          exact Ideal.add_mem _ (Ideal.mem_sup_left (I.mul_mem_right u haI))
            (Ideal.mem_sup_right (by rw [pow_succ]; exact Ideal.mul_mem_mul hbM huM))
        exact Ideal.add_mem _ hxu (Ideal.mul_mem_left _ c hrx)
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hrM
    have hbar_range_le : LinearMap.range bar ≤ LinearMap.ker g := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (I ⊔ M ^ n) (x * r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ hx_in)
    have hker_ge : Module.finrank k (R ⧸ M) ≤ Module.finrank k (LinearMap.ker g) := by
      calc Module.finrank k (R ⧸ M)
          = Module.finrank k (LinearMap.range bar) := (LinearMap.finrank_range_of_inj hbar_inj).symm
        _ ≤ Module.finrank k (LinearMap.ker g) := Submodule.finrank_mono hbar_range_le
    have hprev := ih
    rw [Nat.succ_mul]
    omega

/-- Slice lifting of `VanishesTo C P k`: when `M := sliceIdeal C h'` is maximal with contraction `C`,
`P` maps into `M ^ k`, so `cut (sliceIdeal surface h') (sliceMap h' P) <= sliceIdeal surface h' ⊔ M ^ k`. -/
theorem cut_le_sup_pow_of_hasse {surface C : Ideal GeoJets} {P : GeoJets} {h' : Shape} {k : ℕ}
    [hCprime : C.IsPrime]
    (_hle : surface ≤ C)
    (hhasse : ∀ b : Fin 4 →₀ ℕ, multiOrder b < k → hassePartial b P ∈ C)
    (hMmax : (sliceIdeal C h').IsMaximal)
    (hMcomap : (sliceIdeal C h').comap (sliceMap h') = C) :
    cut (sliceIdeal surface h') (sliceMap h' P) ≤
      sliceIdeal surface h' ⊔ (sliceIdeal C h') ^ k := by
  have hvan : VanishesTo C P k := K1_13_6_1_2_2.vanishesTo_of_hasse P C k hhasse
  -- Unfold `VanishesTo`: in `Localization.AtPrime C`, `algebraMap P ∈ (C.map algebraMap)^k`,
  -- so there exists `s ∉ C` with `s * P ∈ C ^ k`.
  let L := Localization.AtPrime C
  have hmem_loc : algebraMap GeoJets L P ∈ (C ^ k).map (algebraMap GeoJets L) := by
    simpa only [VanishesTo, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal] using hvan
  obtain ⟨s, hs_not, hsP_mem⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff C.primeCompl (S := L) (C ^ k) P).mp hmem_loc
  -- Map `s * P ∈ C ^ k` via `sliceMap h'`: `sliceMap h' s ∉ M` is coprime to `M ^ k`.
  let M := sliceIdeal C h'
  have hs_not_M : sliceMap h' s ∉ M := fun hm => hs_not (hMcomap ▸ hm)
  have hcop1 : IsCoprime (Ideal.span {sliceMap h' s}) M := by
    rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
    by_contra hne
    have heq : M = M ⊔ Ideal.span {sliceMap h' s} := hMmax.eq_of_le hne le_sup_left
    exact hs_not_M (heq.symm ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hcopk : IsCoprime (Ideal.span {sliceMap h' s}) (M ^ k) :=
    hcop1.pow_right
  have hmul_in : sliceMap h' s * sliceMap h' P ∈ M ^ k := by
    rw [← map_mul]
    have hpow_le : (C ^ k).map (sliceMap h') ≤ M ^ k := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono le_sup_left k
    exact hpow_le (Ideal.mem_map_of_mem (sliceMap h') hsP_mem)
  have hP_in_Mk : sliceMap h' P ∈ M ^ k := by
    rw [Ideal.isCoprime_iff_exists] at hcopk
    obtain ⟨u, hu, v, hv, huv⟩ := hcopk
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
    have h1 : sliceMap h' P = r * (sliceMap h' s * sliceMap h' P) + v * sliceMap h' P := by
      calc sliceMap h' P = 1 * sliceMap h' P := (one_mul _).symm
        _ = (sliceMap h' s * r + v) * sliceMap h' P := by rw [← huv]
        _ = _ := by ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ r hmul_in) (Ideal.mul_mem_right _ _ hv)
  exact sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_sup_right hP_in_Mk))

private theorem krullDim_of_polynomial_normalization_s1a {k R : Type*} [Field k]
    [CommRing R] [IsDomain R] {d : ℕ} [Algebra (MvPolynomial (Fin d) k) R]
    [FaithfulSMul (MvPolynomial (Fin d) k) R] [Module.Finite (MvPolynomial (Fin d) k) R] :
    ringKrullDim R = (d : WithBot ℕ∞) := by
  let B := MvPolynomial (Fin d) k
  have hB : ringKrullDim B = (d : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  rw [← hB]
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B R))
    intro x y hxy
    exact Ideal.IsIntegral.under_lt_under (show x.asIdeal < y.asIdeal from hxy)
  · obtain ⟨b, hb, hd⟩ := Ideal.exists_isPrime_le_height (n := d) hB.ge
    obtain ⟨z, hz⟩ :=
      Algebra.IsIntegral.comap_surjective B R (⟨b, hb⟩ : PrimeSpectrum B)
    have hz' : z.asIdeal.under B = b := congrArg PrimeSpectrum.asIdeal hz
    have hle := Ideal.height_under_le_height (R := B) z.asIdeal
    rw [hz'] at hle
    calc
      ringKrullDim B = (d : WithBot ℕ∞) := hB
      _ ≤ (z.asIdeal.height : WithBot ℕ∞) := WithBot.coe_le_coe.mpr (hd.trans hle)
      _ ≤ ringKrullDim R := Ideal.height_le_ringKrullDim_of_isPrime

private theorem dimension_eq_hilbert_s1a {k σ : Type*} [Field k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) [I.IsPrime] :
    ringKrullDim (MvPolynomial σ k ⧸ I) =
      ((affineHilbertPolynomial I).natDegree : WithBot ℕ∞) := by
  obtain ⟨d, g, hg, hgfin⟩ := exists_finite_inj_algHom_of_fg k (MvPolynomial σ k ⧸ I)
  have hH := natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hgfin hg
  rw [Nat.card_fin] at hH
  rw [hH]
  let algebra := g.toRingHom.toAlgebra
  let := algebra
  let faithful : FaithfulSMul (MvPolynomial (Fin d) k) (MvPolynomial σ k ⧸ I) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  let finite : Module.Finite (MvPolynomial (Fin d) k) (MvPolynomial σ k ⧸ I) := hgfin
  exact @krullDim_of_polynomial_normalization_s1a k (MvPolynomial σ k ⧸ I) _ _ _ d algebra faithful finite

/-- **Weighted `proper_divisor` (`Shave 1A` core algebraic theorem):**
Same proof structure as `K1_13_6_1_4_1.of_children` (`Fast058.lean:225-288`), upgraded to weight
each minimal curve `C` of `cut surface P` by any `k C` such that all Hasse partials of `P` of
order `< k C` lie in `C`. -/
theorem proper_divisor_weighted (surface : Ideal GeoJets) (P : GeoJets) (a h : Shape)
    (hs : surface.IsPrime) (hdim : ringKrullDim (GeoJets ⧸ surface) = 2)
    (ha : FullChamber a) (hh : FullChamber h) (hP : P ∉ surface) (hfit : GeoFits P a)
    (k : Ideal GeoJets → ℕ)
    (hk : ∀ C ∈ (cut surface P).minimalPrimesFinset,
      ∀ b : Fin 4 →₀ ℕ, multiOrder b < k C → hassePartial b P ∈ C) :
    6 * (∑ C ∈ (cut surface P).minimalPrimesFinset, k C * sectionDegree C (h.scale 6)) ≤
      surfaceDegree surface (a.scale 6) (h.scale 6) := by
  classical
  let h1 := K1_13_6_1_4_1_1.proof
  let h2 := K1_13_6_1_4_1_2.proof
  let h' := h.scale 6
  let a' := a.scale 6
  let I := sliceIdeal surface h'
  let q := sliceMap h' P
  have hh' : FullChamber h' := P0_9_6_1_1.full_scale hh (by decide)
  have ha' : FullChamber a' := P0_9_6_1_1.full_scale ha (by decide)
  have := hs
  have hd : (affineHilbertPolynomial surface).natDegree = 2 := by
    exact_mod_cast (dimension_eq_hilbert_s1a surface).symm.trans hdim
  obtain ⟨hdrop, hcase⟩ := h1 surface h' hs hh'
  have hIdeg : (affineHilbertPolynomial I).natDegree ≤ 1 := by simpa [I, hd] using hdrop
  obtain htop | ⟨hprime, hcontract⟩ := hcase
  · have hzero (C : Ideal GeoJets) (hC : C ∈ (cut surface P).minimalPrimesFinset) :
        k C * sectionDegree C h' = 0 := by
      have hle : surface ≤ C := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC).le
      have heq : sliceIdeal C h' = ⊤ :=
        top_le_iff.mp (htop.symm.trans_le (sup_le_sup_right (Ideal.map_mono hle) _))
      have hsd : sectionDegree C h' = 0 := by
        change Module.finrank (SectionField h') (SectionJets h' ⧸ sliceIdeal C h') = 0
        rw [heq]; exact Module.finrank_zero_of_subsingleton
      rw [hsd, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]
    exact Nat.zero_le _
  have hq : q ∉ I := fun hm => hP (hcontract ▸ hm)
  have hpow (n : ℕ) (hn : 0 < n) : q ^ n ∉ I :=
    fun hm => hq ((hprime.pow_mem_iff_mem n hn).mp hm)
  have finite_cut (u : SectionJets h') (hu : u ∉ I) :
      Module.Finite (SectionField h') (SectionJets h' ⧸ cut I u) := by
    apply natDegree_affineHilbertPolynomial_eq_zero_iff.mp
    have hf : (affineHilbertPolynomial (cut I u)).natDegree ≤
        (affineHilbertPolynomial I).natDegree - 1 :=
      (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        hprime hu le_rfl).1
    exact Nat.eq_zero_of_le_zero (hf.trans (Nat.sub_eq_zero_of_le hIdeg).le)
  have hfin (n : ℕ) : Module.Finite (SectionField h') (SectionJets h' ⧸ cut I (q ^ n)) := by
    cases n with
    | zero =>
      apply natDegree_affineHilbertPolynomial_eq_zero_iff.mp
      simp [cut, Ideal.span_singleton_one, affineHilbertPolynomial_top]
    | succ n => exact finite_cut _ (hpow (n + 1) (Nat.succ_pos n))
  have : Module.Finite (SectionField h') (SectionJets h' ⧸ cut I q) := finite_cut q hq
  -- For each minimal curve `C`, either `sliceIdeal C h' = ⊤` or `M_C` is maximal with `I < M_C`.
  let T := (cut surface P).minimalPrimesFinset
  have data (C : T) :
      sliceIdeal C h' = ⊤ ∨ ((sliceIdeal C h').IsMaximal ∧
        (sliceIdeal C h').comap (sliceMap h') = (C : Ideal GeoJets)) := by
    have hC := Ideal.mem_minimalPrimesFinset.mp C.2
    have hdimC : (affineHilbertPolynomial (C : Ideal GeoJets)).natDegree = 1 := by
      have hd1 := principalCut_natDegree_affineHilbertPolynomial_add_one hP hC
      rw [hd] at hd1; omega
    obtain ⟨hbound, hpr⟩ := h1 C h' hC.isPrime hh'
    have hf : Module.Finite (SectionField h') (SectionJets h' ⧸ sliceIdeal C h') :=
      natDegree_affineHilbertPolynomial_eq_zero_iff.mp (by omega)
    refine hpr.imp_right ?_
    rintro ⟨hp, hcomap⟩
    have := hp; have := hf
    exact ⟨Ideal.Quotient.maximal_of_isField _
      (IsField.of_isDomain_of_finite (SectionField h') (SectionJets h' ⧸ sliceIdeal C h')), hcomap⟩
  let J (C : T) : Ideal (SectionJets h') := I ⊔ (sliceIdeal C h') ^ k C
  have hle_J (C : T) : cut I q ≤ J C := by
    obtain hCtop | ⟨hMmax, hMcomap⟩ := data C
    · simp [J, hCtop, Ideal.top_pow]
    · have hC := Ideal.mem_minimalPrimesFinset.mp C.2
      have := hC.isPrime
      exact cut_le_sup_pow_of_hasse (le_sup_left.trans hC.le) (hk C.1 C.2) hMmax hMcomap
  have hcop_J : Pairwise (fun C D : T => IsCoprime (J C) (J D)) := by
    intro C D hCD
    obtain hCtop | ⟨hMC, hcC⟩ := data C
    · simp [J, hCtop, Ideal.top_pow, Ideal.isCoprime_iff_sup_eq]
    obtain hDtop | ⟨hMD, hcD⟩ := data D
    · simp [J, hDtop, Ideal.top_pow, Ideal.isCoprime_iff_sup_eq]
    have hcop0 : IsCoprime (sliceIdeal C h') (sliceIdeal D h') := by
      rw [Ideal.isCoprime_iff_sup_eq]
      exact hMC.coprime_of_ne hMD (fun heq => hCD (Subtype.ext (hcC.symm.trans (heq ▸ hcD))))
    have hcopPow : IsCoprime ((sliceIdeal C h') ^ k C) ((sliceIdeal D h') ^ k D) :=
      (hcop0.pow_left).pow_right
    exact Ideal.isCoprime_iff_sup_eq.mpr <| top_le_iff.mp <|
      (Ideal.isCoprime_iff_sup_eq.mp hcopPow).symm.trans_le
        (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have hterm (C : T) :
      k C * sectionDegree C h' ≤ Module.finrank (SectionField h') (SectionJets h' ⧸ J C) := by
    obtain hCtop | ⟨hMmax, hMcomap⟩ := data C
    · have hsd : sectionDegree C h' = 0 := by
        change Module.finrank (SectionField h') (SectionJets h' ⧸ sliceIdeal C h') = 0
        rw [hCtop]; exact Module.finrank_zero_of_subsingleton
      rw [hsd, mul_zero]; exact Nat.zero_le _
    · have hC := Ideal.mem_minimalPrimesFinset.mp C.2
      have hI_le_M : I ≤ sliceIdeal C h' :=
        sup_le_sup_right (Ideal.map_mono (le_sup_left.trans hC.le)) _
      have hI_lt_M : I < sliceIdeal C h' := by
        refine lt_of_le_of_ne hI_le_M ?_
        intro heq
        have hP_in_C : P ∈ (C : Ideal GeoJets) := hC.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))
        have hq_in_M : q ∈ sliceIdeal C h' := by
          rw [← hMcomap] at hP_in_C
          exact hP_in_C
        exact hq (heq ▸ hq_in_M)
      have := hprime
      have := hMmax
      have : Module.Finite (SectionField h') (SectionJets h' ⧸ J C) :=
        Module.Finite.of_surjective ((Submodule.factor (hle_J C)).restrictScalars _)
          (Submodule.factor_surjective (hle_J C))
      exact finrank_quot_sup_pow_ge I (sliceIdeal C h') hI_lt_M (k C)
  have hsum : (∑ C ∈ T, k C * sectionDegree C h') ≤
      Module.finrank (SectionField h') (SectionJets h' ⧸ cut I q) := by
    rw [← Finset.sum_coe_sort]
    exact (Finset.sum_le_sum fun C _ => hterm C).trans
      (sum_finrank_le_of_coprime (cut I q) J hle_J hcop_J)
  have hfit6 : FitsBox (q ^ 6) a' := by
    have hs := MvPolynomial.support_map_of_injective P (algebraMap GeoField (SectionField h')).injective
    change q.support = P.support at hs
    exact ⟨(MvPolynomial.totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left 6 (by rw [MvPolynomial.totalDegree, hs, ← MvPolynomial.totalDegree]; exact hfit.1)),
      (MvPolynomial.weightedTotalDegree_pow_le _ _ _).trans
        (Nat.mul_le_mul_left 6 (by rw [MvPolynomial.weightedTotalDegree, hs, ← MvPolynomial.weightedTotalDegree]; exact hfit.2.1)),
      (MvPolynomial.degreeOf_pow_le _ _ _).trans
        (Nat.mul_le_mul_left 6 (by rw [MvPolynomial.degreeOf_eq_sup, hs, ← MvPolynomial.degreeOf_eq_sup]; exact hfit.2.2))⟩
  calc 6 * (∑ C ∈ T, k C * sectionDegree C h')
      ≤ 6 * Module.finrank (SectionField h') (SectionJets h' ⧸ cut I q) :=
        Nat.mul_le_mul_left 6 hsum
    _ = Module.finrank (SectionField h') (SectionJets h' ⧸ cut I (q ^ 6)) :=
        (finrank_cut_pow I q hprime hq hfin 6).symm
    _ ≤ genericCutLength I a' :=
        h2 (SectionField h') I (q ^ 6) a' hprime hIdeg ha' (hpow 6 (by decide)) hfit6
    _ = surfaceDegree surface a' h' := K1_13_6_1_4_1.genericCutLength_sliceIdeal surface a' h'

/-! ### 1.3 Enhanced 4-Case Aux Envelope (`Shave 1A`) -/

/-- Exact 4-case aux envelope definitions (zero `Shape` division!). -/
def auxCurves32Shave1A (x : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  if 1 < l then
    ceilDiv (mixed32 p q q h) (l - 1) + 2 * mixed32 p q p h + 2 * x.t * mixed32 p p p h
  else
    Low6969GeometryCut.auxCurves32 x

def auxPoints32Shave1A (x : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  if 1 < l then
    ceilDiv (mixed32 p q q p) (l - 1) + 2 * mixed32 p q p p + 2 * x.t * mixed32 p p p p
  else
    Low6969GeometryCut.auxPoints32 x

/-- Extra low-multiplicity Case-1 point count (`mixed32 p q q q / 32`, `< 0.001 P`!). -/
def auxLowMultPoints32 (x : Shape) : ℕ :=
  mixed32 x.chamber primaryBox primaryBox primaryBox

/-- Enhanced `lowHasse` exposing the multi-index `a` (`multiOrder a <= v`) for `P = hassePartial a Q`. -/
theorem lowHasse_order {f Q : Row 4} {l : ℕ} {surface : Ideal GeoJets}
    (hZ : (intersectionIdeal f Q).IsMinimalPrime surface)
    (hf : Irreducible f) (hproper : ¬ f ∣ Q) (hbox : InBox (shape Q) primaryBox) :
    ∃ v : ℕ, 0 < v ∧ v ≤ (shape f).b * primaryBox.b ∧
      cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞) ∧
      (v < l → ∃ a : Fin 4 →₀ ℕ, multiOrder a ≤ v ∧
        toGeneric (hassePartial a Q) ∉ surface ∧
        InBox (shape (hassePartial a Q)) primaryBox ∧
        ∀ S, OrderAt Q S l → ∀ b : Fin 4 →₀ ℕ, multiOrder b < l - v →
          atJet (hassePartial b (hassePartial a Q)) S = 0) := by
  let _ : surface.IsPrime := hZ.isPrime
  have hf0 : toGeneric f ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero hf.ne_zero
  have hrel := proper_generic f Q hf hproper
  have hheight : surface.height = 2 := pair_height hf0 hrel hZ
  have hdeg (P : Row 4) : (toGeneric P).totalDegree ≤ (shape P).b :=
    Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have hup : cycleLength (intersectionIdeal f Q) surface hZ.isPrime ≤
      (↑((shape f).b * primaryBox.b) : ℕ∞) :=
    (K1_13_6_1_2_1.proof _ _ _ hZ hf0 hrel).trans
      (by exact_mod_cast Nat.mul_le_mul (hdeg f) ((hdeg Q).trans hbox.1))
  have hnotop : cycleLength (intersectionIdeal f Q) surface hZ.isPrime ≠ ⊤ :=
    ne_of_lt (hup.trans_lt (ENat.natCast_lt_top _))
  let v := (cycleLength (intersectionIdeal f Q) surface hZ.isPrime).toNat
  have hv : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞) :=
    (ENat.natCast_toNat hnotop).symm
  have hpos := cycleLength_pos hZ.isPrime hZ.le
  rw [hv] at hpos hup
  refine ⟨v, by exact_mod_cast hpos, by exact_mod_cast hup, hv, ?_⟩
  intro hl
  have hcut : ∃ a : Fin 4 →₀ ℕ, multiOrder a < v + 1 ∧ toGeneric (hassePartial a Q) ∉ surface := by
    by_contra! hn
    have horder : VanishesTo surface (toGeneric Q) (v + 1) := by
      apply K1_13_6_1_2_2.proof _ surface (v + 1) hheight
      intro a ha
      change hassePartial a (MvPolynomial.map K1_13_6.genericCoeffs Q) ∈ surface
      rw [← map_hassePartial K1_13_6.genericCoeffs a Q]
      exact hn a ha
    have hfp : toGeneric f ∈ surface := hZ.le (Ideal.subset_span (by simp))
    have hge := cycleLength_ge_order hheight hfp horder
    rw [hv] at hge
    exact (by omega : ¬ v + 1 ≤ v) (by exact_mod_cast hge)
  obtain ⟨a, ha, hproper'⟩ := hcut
  refine ⟨a, by omega, hproper', hasse_inBox a hbox, ?_⟩
  intro S hS b hb
  exact hasse_hasse_atJet_eq_zero (by omega) hS

/-- Elementary key inequality for Case 1 (`1 <= v < l`): `l - 1 <= v * (l - v)`. -/
private theorem mul_sub_ge_pred {v l : ℕ} (hv : 0 < v) (hvl : v < l) : l - 1 ≤ v * (l - v) := by
  have hl1 : 1 ≤ l := by omega
  have hvl' : v ≤ l := by omega
  zify [hl1, hvl']
  nlinarith

/-- Disjoint 4-case surface cut record keeping exact box bounds (no `q + 4*p` inflation!). -/
inductive SurfaceCutShave1A (f Q : Row 4) (l : ℕ) (surface : Ideal GeoJets) (P : Row 4) : Prop
  | low (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (v : ℕ)
      (hv : 0 < v) (hvl : v < l)
      (hlen : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞))
      (hP : toGeneric P ∉ surface) (hfit : InBox (shape P) primaryBox)
      (hord : ∀ S, OrderAt Q S l → ∀ b : Fin 4 →₀ ℕ, multiOrder b < l - v →
        atJet (hassePartial b P) S = 0)
  | highInv (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (v : ℕ)
      (hv : 0 < v) (hvl : l ≤ v)
      (hlen : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞))
      (hP : toGeneric P ∉ surface) (hfit : InBox (shape P) (anchorBox f))
  | highTan0 (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (v : ℕ)
      (hv : 0 < v) (hvl : l ≤ v)
      (hlen : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞))
      (hP : toGeneric P ∉ surface)
      (hfit : InBox (shape P) (primaryBox.plus ((anchorBox f).scale (2 * v))))
  | highTanPos (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (v r w : ℕ)
      (hv : 0 < v) (hvl : l ≤ v)
      (hlen : cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞))
      (hr0 : 0 < r) (hr : r < (shape f).t) (hw : DerivativeWeight f surface r w)
      (hP : toGeneric P ∉ surface)
      (hfit : InBox (shape P) ((anchorBox f).scale (2 * w + 1)))

/-- High-multiplicity curve filter predicate on a `SurfaceCutShave1A`:
for Case 1 (`low`), keep only curves where all `< l - v` Hasse partials of `P` lie in `C`;
for Cases 2/3/4, keep all minimal curves. -/
def isHighCurve (f Q : Row 4) (l : ℕ) (surface : Ideal GeoJets) (P : Row 4)
    (C : Ideal GeoJets) : Prop :=
  ∀ (hZ : (intersectionIdeal f Q).IsMinimalPrime surface) (v : ℕ),
    cycleLength (intersectionIdeal f Q) surface hZ.isPrime = (v : ℕ∞) →
    v < l → ∀ b : Fin 4 →₀ ℕ, multiOrder b < l - v → hassePartial b (toGeneric P) ∈ C

/-- Core single-surface weighted degree bound across ALL 4 disjoint cases with `l - 1` scaling. -/
theorem single_surface_shave1A {f Q : Row 4} {l : ℕ} (hl1 : 1 < l)
    (hf : SmallFactor74 f) (hq : ¬ f ∣ Q) {surface : Ideal GeoJets} {P : Row 4}
    (hcut : SurfaceCutShave1A f Q l surface P) {h : Shape} (hh : FullChamber h) :
    let p := anchorBox f
    let q := primaryBox
    let comps := (divisorIdeal surface P).minimalPrimesFinset
    let highComps := comps.filter (fun C => isHighCurve f Q l surface P C)
    let v := (cycleLength (intersectionIdeal f Q) surface
      (by cases hcut with
          | low hZ _ _ _ _ _ _ _ => exact hZ.isPrime
          | highInv hZ _ _ _ _ _ _ => exact hZ.isPrime
          | highTan0 hZ _ _ _ _ _ _ => exact hZ.isPrime
          | highTanPos hZ _ _ _ _ _ _ _ _ _ _ _ => exact hZ.isPrime)).toNat
    ∃ w r : ℕ, r < (shape f).t ∧ (w = 0 ∨ DerivativeWeight f surface r w) ∧
      6 * (l - 1) * (∑ C ∈ highComps, sectionDegree C (h.scale 6)) ≤
        v * surfaceDegree surface (q.scale 6) (h.scale 6) +
        (l - 1) * (2 * v + 2 * w) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
  classical
  intro p q comps highComps
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero hf.1.ne_zero
  have hproper := proper_generic f Q hf.1 hq
  have hp : FullChamber p := ⟨shape_chamber f, hf.2.1⟩
  have hqBox : FullChamber q := ⟨⟨by decide, by decide⟩, by decide⟩
  cases hcut with
  | low hZ v hv hvl hlen hP hfit _ =>
    refine ⟨0, 0, hf.2.1, Or.inl rfl, ?_⟩
    have hv_eq : (cycleLength (intersectionIdeal f Q) surface hZ.isPrime).toNat = v := by
      rw [hlen]; rfl
    rw [hv_eq]
    have hdim := pair_dimension hf0 hproper hZ
    let kFn : Ideal GeoJets → ℕ := fun C => if isHighCurve f Q l surface P C then l - v else 0
    have hk : ∀ C ∈ (cut surface (toGeneric P)).minimalPrimesFinset,
        ∀ b : Fin 4 →₀ ℕ, multiOrder b < kFn C → hassePartial b (toGeneric P) ∈ C := by
      intro C _ b hb
      dsimp only [kFn] at hb
      split_ifs at hb with hhigh
      · exact hhigh hZ v hlen hvl b hb
      · omega
    have hpw := proper_divisor_weighted surface (toGeneric P) q h hZ.isPrime hdim hqBox hh hP
      (toGeneric_fits hfit) kFn hk
    have hfilt_sum : (l - v) * (∑ C ∈ highComps, sectionDegree C (h.scale 6)) ≤
        ∑ C ∈ (cut surface (toGeneric P)).minimalPrimesFinset, kFn C * sectionDegree C (h.scale 6) := by
      rw [Finset.mul_sum]
      change (∑ C ∈ (cut surface (toGeneric P)).minimalPrimesFinset.filter
        (fun C => isHighCurve f Q l surface P C), (l - v) * sectionDegree C (h.scale 6)) ≤ _
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro C _
      dsimp only [kFn]
      split_ifs <;> simp
    have hv_lv := mul_sub_ge_pred hv hvl
    calc 6 * (l - 1) * (∑ C ∈ highComps, sectionDegree C (h.scale 6))
        ≤ 6 * (v * (l - v)) * (∑ C ∈ highComps, sectionDegree C (h.scale 6)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hv_lv)
      _ = v * (6 * ((l - v) * (∑ C ∈ highComps, sectionDegree C (h.scale 6)))) := by ring
      _ ≤ v * (6 * (∑ C ∈ (cut surface (toGeneric P)).minimalPrimesFinset,
            kFn C * sectionDegree C (h.scale 6))) :=
          Nat.mul_le_mul_left v (Nat.mul_le_mul_left 6 hfilt_sum)
      _ ≤ v * surfaceDegree surface (q.scale 6) (h.scale 6) :=
          Nat.mul_le_mul_left v hpw
      _ ≤ _ := Nat.le_add_right _ _
  | highInv hZ v hv hvl hlen hP hfit =>
    refine ⟨0, 0, hf.2.1, Or.inl rfl, ?_⟩
    have hv_eq : (cycleLength (intersectionIdeal f Q) surface hZ.isPrime).toNat = v := by
      rw [hlen]; rfl
    rw [hv_eq]
    have hdim := pair_dimension hf0 hproper hZ
    have hpd := P0_9_6_1_1.proper_divisor surface (toGeneric P) p h hZ.isPrime hdim hp hh hP
      (toGeneric_fits hfit)
    have hsub := Finset.sum_le_sum_of_subset (f := fun C => sectionDegree C (h.scale 6))
      (Finset.filter_subset (fun C => isHighCurve f Q l surface P C) comps)
    have h1v : 1 ≤ 2 * v + 2 * 0 := by omega
    calc 6 * (l - 1) * (∑ C ∈ highComps, sectionDegree C (h.scale 6))
        = (l - 1) * (6 * ∑ C ∈ highComps, sectionDegree C (h.scale 6)) := by ring
      _ ≤ (l - 1) * (6 * ∑ C ∈ comps, sectionDegree C (h.scale 6)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 6 hsub)
      _ ≤ (l - 1) * surfaceDegree surface (p.scale 6) (h.scale 6) :=
          Nat.mul_le_mul_left _ hpd
      _ ≤ (l - 1) * (2 * v + 2 * 0) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      _ ≤ _ := Nat.le_add_left _ _
  | highTan0 hZ v hv hvl hlen hP hfit =>
    refine ⟨0, 0, hf.2.1, Or.inl rfl, ?_⟩
    have hv_eq : (cycleLength (intersectionIdeal f Q) surface hZ.isPrime).toNat = v := by
      rw [hlen]; rfl
    rw [hv_eq]
    have hdim := pair_dimension hf0 hproper hZ
    have hbox : FullChamber (q.plus (p.scale (2 * v))) :=
      P0_9_6_1_1.full_plus hqBox (P0_9_6_1_1.chamber_scale hp.1 (2 * v))
    have hpd := P0_9_6_1_1.proper_divisor surface (toGeneric P) (q.plus (p.scale (2 * v))) h
      hZ.isPrime hdim hbox hh hP (toGeneric_fits hfit)
    have hadd := P0_9_6_1_1.additive_sections surface q p h 1 (2 * v) hZ.isPrime hdim hqBox hp hh
      (by decide)
    have hsub := Finset.sum_le_sum_of_subset (f := fun C => sectionDegree C (h.scale 6))
      (Finset.filter_subset (fun C => isHighCurve f Q l surface P C) comps)
    have hpd' : 6 * (∑ C ∈ comps, sectionDegree C (h.scale 6)) ≤
        surfaceDegree surface (q.scale 6) (h.scale 6) +
        (2 * v) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
      have hq1 : q.scale 1 = q := by simp [Shape.scale]
      rw [hq1, one_mul] at hadd
      exact hpd.trans hadd
    have hlv1 : l - 1 ≤ v := by omega
    calc 6 * (l - 1) * (∑ C ∈ highComps, sectionDegree C (h.scale 6))
        = (l - 1) * (6 * ∑ C ∈ highComps, sectionDegree C (h.scale 6)) := by ring
      _ ≤ (l - 1) * (surfaceDegree surface (q.scale 6) (h.scale 6) +
            (2 * v) * surfaceDegree surface (p.scale 6) (h.scale 6)) :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 6 hsub).trans hpd')
      _ = (l - 1) * surfaceDegree surface (q.scale 6) (h.scale 6) +
            (l - 1) * (2 * v + 2 * 0) * surfaceDegree surface (p.scale 6) (h.scale 6) := by ring
      _ ≤ v * surfaceDegree surface (q.scale 6) (h.scale 6) +
            (l - 1) * (2 * v + 2 * 0) * surfaceDegree surface (p.scale 6) (h.scale 6) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hlv1) _
  | highTanPos hZ v r w hv hvl hlen _ hr hw hP hfit =>
    refine ⟨w, r, hr, Or.inr hw, ?_⟩
    have hv_eq : (cycleLength (intersectionIdeal f Q) surface hZ.isPrime).toNat = v := by
      rw [hlen]; rfl
    rw [hv_eq]
    have hdim := pair_dimension hf0 hproper hZ
    have hbox : FullChamber (p.scale (2 * w + 1)) :=
      P0_9_6_1_1.full_scale hp (by omega)
    have hpd := P0_9_6_1_1.proper_divisor surface (toGeneric P) (p.scale (2 * w + 1)) h
      hZ.isPrime hdim hbox hh hP (toGeneric_fits hfit)
    have hadd := P0_9_6_1_1.additive_sections surface p p h (2 * w + 1) 0 hZ.isPrime hdim hp hp hh
      (by omega)
    have hsub := Finset.sum_le_sum_of_subset (f := fun C => sectionDegree C (h.scale 6))
      (Finset.filter_subset (fun C => isHighCurve f Q l surface P C) comps)
    have hpd' : 6 * (∑ C ∈ comps, sectionDegree C (h.scale 6)) ≤
        (2 * w + 1) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
      have hp0 : (p.scale (2 * w + 1)).plus (p.scale 0) = p.scale (2 * w + 1) := by
        simp [Shape.plus, Shape.scale]
      rw [hp0, zero_mul, add_zero] at hadd
      exact hpd.trans hadd
    have hle_coeff : 2 * w + 1 ≤ 2 * v + 2 * w := by omega
    calc 6 * (l - 1) * (∑ C ∈ highComps, sectionDegree C (h.scale 6))
        = (l - 1) * (6 * ∑ C ∈ highComps, sectionDegree C (h.scale 6)) := by ring
      _ ≤ (l - 1) * ((2 * w + 1) * surfaceDegree surface (p.scale 6) (h.scale 6)) :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 6 hsub).trans hpd')
      _ = (l - 1) * (2 * w + 1) * surfaceDegree surface (p.scale 6) (h.scale 6) := by ring
      _ ≤ (l - 1) * (2 * v + 2 * w) * surfaceDegree surface (p.scale 6) (h.scale 6) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle_coeff)
      _ ≤ _ := Nat.le_add_left _ _

/-- Low-multiplicity Case-1 curve point bound via `P0_9_6_1_2.count_marks` (zero new AG!):
on any low-multiplicity Case-1 curve `C`, some Hasse partial `hassePartial b P` (`|b| < l - v`)
fits `primaryBox`, vanishes at every mark on `C`, and avoids `C`, so `6 * marks.card <= sectionDegree C (q.scale 6)`. -/
theorem lowMult_curve_marks_le {Γ s f Q l surface P C} (input : CutInput2255 Γ s f Q l)
    (hcf : CurveOnFactor f C)
    (hcut : SurfaceCutShave1A f Q l surface P)
    (hnot : ¬ isHighCurve f Q l surface P C) :
    6 * (Γ.filter fun γ => C ≤ markIdeal (extend (s γ))).card ≤
      sectionDegree C (primaryBox.scale 6) := by
  classical
  cases hcut with
  | low hZ v hv hvl hlen hP hfit hord =>
    unfold isHighCurve at hnot
    push Not at hnot
    obtain ⟨hZ', v', hlen', hvl', b, hb, hnotC⟩ := hnot
    have hveq : v' = v := by
      have : (v' : ℕ∞) = (v : ℕ∞) := hlen'.symm.trans hlen
      exact_mod_cast this
    subst hveq
    have hunit : InBox ⟨1, 3, 1⟩ primaryBox := ⟨by decide, by decide, by decide⟩
    have hDfit : GeoFits (toGeneric (hassePartial b P)) primaryBox :=
      toGeneric_fits (hasse_inBox b hfit)
    have hDproper : toGeneric (hassePartial b P) ∉ C := by
      rwa [toGeneric, map_hassePartial]
    apply P0_9_6_1_2.count_marks hcf hunit hDfit hDproper input.distinct (Finset.filter_subset _ _)
    intro γ hγ
    obtain ⟨hΓ, hpoint⟩ := Finset.mem_filter.mp hγ
    exact ⟨hpoint, RingHom.mem_ker.mp (mem_markIdeal.mpr (hord _ (input.order γ hΓ) b hb))⟩
  | highInv hZ v _ hvl hlen _ _ =>
    exfalso; apply hnot; intro hZ' v' hlen' hvl'
    have : (v' : ℕ∞) = (v : ℕ∞) := hlen'.symm.trans hlen
    have : v' = v := by exact_mod_cast this
    omega
  | highTan0 hZ v _ hvl hlen _ _ =>
    exfalso; apply hnot; intro hZ' v' hlen' hvl'
    have : (v' : ℕ∞) = (v : ℕ∞) := hlen'.symm.trans hlen
    have : v' = v := by exact_mod_cast this
    omega
  | highTanPos hZ v _ _ _ hvl hlen _ _ _ _ _ =>
    exfalso; apply hnot; intro hZ' v' hlen' hvl'
    have : (v' : ℕ∞) = (v : ℕ∞) := hlen'.symm.trans hlen
    have : v' = v := by exact_mod_cast this
    omega

/-! ### 1.4 Drop-in Replacement Sum Bound (`cut_curves_shave1A`) -/

/-- Summing `single_surface_shave1A` over all active surfaces and applying `P0_9_6_1_1.weighted_pair`
twice (`a = primaryBox` and `a = anchorBox f`) plus `derivative_sum` gives the exact Shave-1A
bound with ZERO `q + 4*p` blowup! -/
theorem degree_bound_shave1A {f Q : Row 4} {l : ℕ} (hl1 : 1 < l)
    {surfaces : Finset (Ideal GeoJets)} {P : Ideal GeoJets → Row 4}
    (hf : SmallFactor74 f) (hq : ¬ f ∣ Q) (hQ : InBox (shape Q) primaryBox)
    (cuts : ∀ surface ∈ surfaces, SurfaceCutShave1A f Q l surface (P surface))
    {h : Shape} (hh : FullChamber h) :
    let p := anchorBox f
    let q := primaryBox
    let highCurves := surfaces.biUnion fun surface =>
      (divisorIdeal surface (P surface)).minimalPrimesFinset.filter
        (fun C => isHighCurve f Q l surface (P surface) C)
    32 * (l - 1) * (∑ C ∈ highCurves, sectionDegree C (h.scale 6)) ≤
      6 * mixed32 p q q h + 6 * (l - 1) * (2 * mixed32 p q p h + 2 * (shape f).t * mixed32 p p p h) := by
  classical
  intro p q highCurves
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero hf.1.ne_zero
  have hQ0 : toGeneric Q ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero fun hzero =>
    hq (hzero.symm ▸ dvd_zero f)
  have hproper := proper_generic f Q hf.1 hq
  have hp : FullChamber p := ⟨shape_chamber f, hf.2.1⟩
  have hqBox : FullChamber q := ⟨⟨by decide, by decide⟩, by decide⟩
  let highComps (surface : Ideal GeoJets) :=
    (divisorIdeal surface (P surface)).minimalPrimesFinset.filter
      (fun C => isHighCurve f Q l surface (P surface) C)
  let d := fun C => sectionDegree C (h.scale 6)
  have only_on (surface : Ideal GeoJets) :
      ∃ v w r : ℕ, surface ∈ surfaces →
        (∃ hs : (intersectionIdeal f Q).IsMinimalPrime surface,
          cycleLength (intersectionIdeal f Q) surface hs.isPrime = (v : ℕ∞)) ∧
        r < (shape f).t ∧ (w = 0 ∨ DerivativeWeight f surface r w) ∧
        6 * (l - 1) * (∑ C ∈ highComps surface, d C) ≤
          v * surfaceDegree surface (q.scale 6) (h.scale 6) +
          (l - 1) * (2 * v + 2 * w) * surfaceDegree surface (p.scale 6) (h.scale 6) := by
    by_cases hs : surface ∈ surfaces
    · obtain ⟨w, r, hr, hw, hbd⟩ := single_surface_shave1A hl1 hf hq (cuts surface hs) hh
      cases hcs : cuts surface hs with
      | low hZ v _ _ hlen _ _ _ =>
        exact ⟨v, w, r, fun _ => ⟨⟨hZ, hlen⟩, hr, hw, by simpa [hlen] using hbd⟩⟩
      | highInv hZ v _ _ hlen _ _ =>
        exact ⟨v, w, r, fun _ => ⟨⟨hZ, hlen⟩, hr, hw, by simpa [hlen] using hbd⟩⟩
      | highTan0 hZ v _ _ hlen _ _ =>
        exact ⟨v, w, r, fun _ => ⟨⟨hZ, hlen⟩, hr, hw, by simpa [hlen] using hbd⟩⟩
      | highTanPos hZ v _ _ _ _ hlen _ _ _ _ _ =>
        exact ⟨v, w, r, fun _ => ⟨⟨hZ, hlen⟩, hr, hw, by simpa [hlen] using hbd⟩⟩
    · exact ⟨0, 0, 0, fun hn => (hs hn).elim⟩
  choose v w r hdata using only_on
  have hsum : 6 * (l - 1) * (∑ C ∈ highCurves, d C) ≤
      (∑ s ∈ surfaces, v s * surfaceDegree s (q.scale 6) (h.scale 6)) +
      2 * (l - 1) * (∑ s ∈ surfaces, v s * surfaceDegree s (p.scale 6) (h.scale 6)) +
      2 * (l - 1) * (∑ s ∈ surfaces, w s * surfaceDegree s (p.scale 6) (h.scale 6)) := by
    calc 6 * (l - 1) * (∑ C ∈ highCurves, d C)
        ≤ 6 * (l - 1) * (∑ s ∈ surfaces, ∑ C ∈ highComps s, d C) :=
          Nat.mul_le_mul_left _ (by
            change ∑ C ∈ surfaces.biUnion highComps, d C ≤ _
            exact P0_9_6_1_1.sum_biUnion_bound surfaces highComps d)
      _ = ∑ s ∈ surfaces, 6 * (l - 1) * (∑ C ∈ highComps s, d C) := Finset.mul_sum ..
      _ ≤ ∑ s ∈ surfaces, (v s * surfaceDegree s (q.scale 6) (h.scale 6) +
            (l - 1) * (2 * v s + 2 * w s) * surfaceDegree s (p.scale 6) (h.scale 6)) :=
          Finset.sum_le_sum fun s hs => (hdata s hs).2.2.2
      _ = _ := by
          simp only [Nat.mul_add, Nat.add_mul, Finset.sum_add_distrib, Finset.mul_sum, ← add_assoc]
          congr 1
          · congr 1
            apply Finset.sum_congr rfl; intro s _; ring
          · apply Finset.sum_congr rfl; intro s _; ring
  have hbase_q := P0_9_6_1_1.weighted_pair _ _ p q q h hf0 hQ0 hproper hp hqBox hqBox hh
    (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩) (toGeneric_fits hQ)
    surfaces v (fun s hs => (hdata s hs).1)
  have hbase_p := P0_9_6_1_1.weighted_pair _ _ p q p h hf0 hQ0 hproper hp hqBox hp hh
    (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩) (toGeneric_fits hQ)
    surfaces v (fun s hs => (hdata s hs).1)
  -- Derivative sum (identical to `Low6974Below2255Prices.lean:414-464`)
  have hextra : 32 * (∑ s ∈ surfaces, w s * surfaceDegree s (p.scale 6) (h.scale 6)) ≤
      36 * ((shape f).t * mixed32 p p p h) := by
    let value := fun s => w s * surfaceDegree s (p.scale 6) (h.scale 6)
    let paid := surfaces.filter fun s => w s ≠ 0
    let orders := Finset.range (shape f).t
    have hmaps : ∀ s ∈ paid, r s ∈ orders := fun s hs =>
      Finset.mem_range.mpr (hdata s (Finset.mem_filter.mp hs).1).2.1
    have hpaid : (∑ s ∈ paid, value s) = ∑ s ∈ surfaces, value s := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ => by by_cases hv : w s = 0 <;> simp [value, hv]
    have group (j : ℕ) :
        32 * (∑ s ∈ paid.filter (fun s => r s = j), value s) ≤ 36 * mixed32 p p p h := by
      let fibre := paid.filter fun s => r s = j
      by_cases he : fibre.Nonempty
      · have d_ok (s : Ideal GeoJets) (hs : s ∈ fibre) : DerivativeWeight f s j (w s) := by
          obtain ⟨hpd, htag⟩ := Finset.mem_filter.mp hs
          obtain ⟨hs', hpos⟩ := Finset.mem_filter.mp hpd
          rw [← htag]
          exact (hdata s hs').2.2.1.resolve_left hpos
        obtain ⟨s0, hs0⟩ := he
        let g := (separant^[j]) f
        have hgprop : ¬ f ∣ g := (d_ok s0 hs0).1
        have hg0 : toGeneric g ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero fun hg =>
          hgprop (hg.symm ▸ dvd_zero f)
        exact P0_9_6_1_1.weighted_pair _ _ p p p h hf0 hg0 (proper_generic f g hf.1 hgprop)
          hp hp hp hh (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩)
          (toGeneric_fits (d_ok s0 hs0).2.1) fibre w (fun t ht => (d_ok t ht).2.2.2)
      · rw [show paid.filter (fun s => r s = j) = ∅ from Finset.not_nonempty_iff_eq_empty.mp he,
          Finset.sum_empty, mul_zero]; exact Nat.zero_le _
    calc 32 * (∑ s ∈ surfaces, value s)
        = ∑ j ∈ orders, 32 * (∑ s ∈ paid.filter (fun s => r s = j), value s) := by
          rw [← hpaid, ← Finset.sum_fiberwise_of_maps_to hmaps value]; simp only [Finset.mul_sum]
      _ ≤ ∑ _j ∈ orders, 36 * mixed32 p p p h := Finset.sum_le_sum fun j _ => group j
      _ = 36 * ((shape f).t * mixed32 p p p h) := by simp [orders, Nat.mul_left_comm]
  have hmul32 := Nat.mul_le_mul_left 32 hsum
  have hcomb :
      6 * (32 * (l - 1) * (∑ C ∈ highCurves, d C)) ≤
      6 * (6 * mixed32 p q q h + 6 * (l - 1) * (2 * mixed32 p q p h + 2 * (shape f).t * mixed32 p p p h)) := by
    have h1 := Nat.mul_le_mul_left (2 * (l - 1)) hbase_p
    have h2 := Nat.mul_le_mul_left (2 * (l - 1)) hextra
    nlinarith
  exact Nat.le_of_mul_le_mul_left hcomb (by decide)

end
end Shave1A

/-! ============================================================================================
    PART 2: SHAVE 1C (Chamber-Aware `vanishingBox` + `mixed32` Third Cut = 26.5x Smaller `preciseFee`)
    ============================================================================================ -/

namespace Shave1C

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (K)
open K1_13 (Geom Row Shape shape InBox OrderAt atJet extend indexDegree chart ceilDiv mixed32)
open K1_13_6 (GeoJets Pieces CurveSections toGeneric intersectionIdeal cycleLength divisorIdeal markIdeal)
open K1_13_6_1 (HasMark anchorBox CurveOnFactor sectionDegree mark_curve)
open K1_13_6_1_2 (hassePartial multiOrder VanishesTo hasse_inBox hasse_atJet_eq_zero map_hassePartial)
open K1_13_6_1_4 (FullChamber pair_dimension curve_of_proper_cut surfaceDegree)
open K1_13_7_1 (toGeneric_fits proper_generic shape_chamber)
open Low6969Prices (primaryBox physicalDegree taylorLength)
open Koala6974.Low2255Base (SmallFactor74 CutInput2255)
open Koala6974.Low2255Geo.Cut1 (recover_curve_74)
open scoped BigOperators Polynomial ENat

private theorem indexDegree_add_le (p q : Row 4) :
    indexDegree (p + q) ≤ max (indexDegree p) (indexDegree q) := by
  classical
  unfold indexDegree
  apply Finset.sup_le
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hp | hq
  · exact le_max_of_le_left (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum (fun i k => i.val * k)) hp)
  · exact le_max_of_le_right (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum (fun i k => i.val * k)) hq)

private theorem indexDegree_smul_le (a : Geom) (p : Row 4) :
    indexDegree (a • p) ≤ indexDegree p := by
  classical
  unfold indexDegree
  apply Finset.sup_le
  intro m hm
  have hp : m ∈ p.support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hm (by
      rw [MvPolynomial.coeff_smul, MvPolynomial.notMem_support_iff.mp hnot, smul_zero])
  exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum (fun i k => i.val * k)) hp

private theorem degreeOf_smul_le (a : Geom) (p : Row 4) (i : Fin 4) :
    (a • p).degreeOf i ≤ p.degreeOf i := by
  classical
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro m hm
  have hp : m ∈ p.support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hm (by
      rw [MvPolynomial.coeff_smul, MvPolynomial.notMem_support_iff.mp hnot, smul_zero])
  exact MvPolynomial.le_degreeOf_of_mem_support i hp

/-- Chamber-aware vanishing submodule: replaces `P.totalDegree <= 4024` in
`Low6969SharedPersistent.vanishing` (`Z6969Pack0850.lean:276`) with `InBox (shape P) primaryBox`. -/
def vanishingBox (Γ : Finset K) (s : K → Polynomial K) : Submodule Geom (Row 4) where
  carrier := {P | InBox (shape P) primaryBox ∧ ∀ γ ∈ Γ, atJet P (extend (s γ)) = 0}
  zero_mem' := ⟨⟨by simp [shape], by simp [shape, indexDegree], by simp [shape]⟩,
    fun _ _ => by simp [atJet]⟩
  add_mem' := by
    intro p q hp hq
    refine ⟨⟨(MvPolynomial.totalDegree_add p q).trans (max_le hp.1.1 hq.1.1),
      (indexDegree_add_le p q).trans (max_le hp.1.2.1 hq.1.2.1),
      (MvPolynomial.degreeOf_add_le 3 p q).trans (max_le hp.1.2.2 hq.1.2.2)⟩,
      fun γ hγ => ?_⟩
    simp only [atJet, map_add]
    change atJet p (extend (s γ)) + atJet q (extend (s γ)) = 0
    rw [hp.2 γ hγ, hq.2 γ hγ, add_zero]
  smul_mem' := by
    intro a p hp
    refine ⟨⟨(MvPolynomial.totalDegree_smul_le a p).trans hp.1.1,
      (indexDegree_smul_le a p).trans hp.1.2.1,
      (degreeOf_smul_le a p 3).trans hp.1.2.2⟩,
      fun γ hγ => ?_⟩
    change (MvPolynomial.eval _) (a • p) = 0
    rw [Algebra.smul_def, map_mul]
    change _ * atJet p (extend (s γ)) = 0
    rw [hp.2 γ hγ, mul_zero]

def PersistentBox (Γ : Finset K) (s : K → Polynomial K) (P : Ideal GeoJets) : Prop :=
  ∀ R ∈ vanishingBox Γ s, toGeneric R ∈ P

/-- Select one `InBox (shape R) primaryBox` avoider for all non-persistent surfaces. -/
theorem common_avoider_box (Γ : Finset K) (s : K → Polynomial K) (surfaces : Finset (Ideal GeoJets))
    (hZ : ∀ P ∈ surfaces, ¬ PersistentBox Γ s P) :
    ∃ R ∈ vanishingBox Γ s, ∀ P ∈ surfaces, toGeneric R ∉ P := by
  classical
  let M := vanishingBox Γ s
  let forbidden (P : surfaces) : Submodule Geom M :=
    ((P.val.comap (MvPolynomial.map K1_13_6.genericCoeffs) : Ideal (Row 4)).restrictScalars Geom).comap
      M.subtype
  have hproper (P : surfaces) : forbidden P ≠ ⊤ := by
    intro h
    apply hZ P.val P.property
    intro R hR
    have hmem : (⟨R, hR⟩ : M) ∈ forbidden P := h ▸ Submodule.mem_top
    exact hmem
  obtain ⟨R, hR⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (ι := ↥surfaces) (K := Geom) (M := M) forbidden hproper
  exact ⟨R.val, R.property, fun P hP => hR ⟨P, hP⟩⟩

/-- Verbatim drop-in for `Low6969SharedPersistent.derivative_mem` (`Z6969Pack0850.lean:314`):
`hasse_inBox a hb` ALREADY preserves the full chamber `InBox (shape _) primaryBox`! -/
theorem derivative_mem_box {Γ s P R n} (hp : PersistentBox Γ s P)
    (hb : InBox (shape R) primaryBox)
    (ho : ∀ γ ∈ Γ, OrderAt R (extend (s γ)) n)
    (a : Fin 4 →₀ ℕ) (ha : multiOrder a < n) :
    hassePartial a (toGeneric R) ∈ P := by
  unfold toGeneric
  rw [← map_hassePartial]
  exact hp _ ⟨hasse_inBox a hb, fun γ hγ => hasse_atJet_eq_zero ha (ho γ hγ)⟩

/-- Verbatim drop-in for `Low6969SharedPersistent.local_order` (`Z6969Pack0850.lean:323`). -/
theorem local_order_box {Γ s R n} {P : Ideal GeoJets} [P.IsPrime] (hp : PersistentBox Γ s P)
    (hb : InBox (shape R) primaryBox)
    (ho : ∀ γ ∈ Γ, OrderAt R (extend (s γ)) n) : VanishesTo P (toGeneric R) n :=
  K1_13_6_1_2_2.vanishesTo_of_hasse _ P n (fun a ha => derivative_mem_box hp hb ho a ha)

/-- Mixed-volume third-cut degree bound (`26.5x` smaller than `ThirdCut74.cut_degree`!):
replaces affine degree `b * B^2` by `mixed32 (anchorBox f) primaryBox primaryBox h / 32`. -/
theorem thirdCut_degree_shave1C {Γ s f Q l} (input : CutInput2255 Γ s f Q l)
    (surfaces : Finset (Ideal GeoJets)) (R : Row 4)
    (origin : ∀ P ∈ surfaces, ∃ h : (intersectionIdeal f Q).IsMinimalPrime P,
      (l : ℕ∞) ≤ cycleLength (intersectionIdeal f Q) P h.isPrime)
    (hboxR : InBox (shape R) primaryBox)
    (hproper : ∀ P ∈ surfaces, toGeneric R ∉ P)
    {h : Shape} (hh : FullChamber h) :
    let curves := surfaces.biUnion fun P => (divisorIdeal P R).minimalPrimesFinset
    32 * l * (∑ C ∈ curves, sectionDegree C (h.scale 6)) ≤
      6 * mixed32 (anchorBox f) primaryBox primaryBox h := by
  classical
  intro curves
  let p := anchorBox f
  let q := primaryBox
  have hf0 := P0_9_6_1_1.toGeneric_ne_zero input.small.1.ne_zero
  have hQ0 : toGeneric Q ≠ 0 := P0_9_6_1_1.toGeneric_ne_zero fun hz =>
    input.proper (hz.symm ▸ dvd_zero f)
  have hprop := proper_generic f Q input.small.1 input.proper
  have hp : FullChamber p := ⟨shape_chamber f, input.small.2.1⟩
  have hqBox : FullChamber q := ⟨⟨by decide, by decide⟩, by decide⟩
  let comps (P : Ideal GeoJets) := (divisorIdeal P R).minimalPrimesFinset
  let d := fun C => sectionDegree C (h.scale 6)
  have hv_ex (P : Ideal GeoJets) :
      ∃ v : ℕ, P ∈ surfaces →
        (∃ hs : (intersectionIdeal f Q).IsMinimalPrime P,
          cycleLength (intersectionIdeal f Q) P hs.isPrime = (v : ℕ∞)) ∧ l ≤ v := by
    by_cases hP : P ∈ surfaces
    · obtain ⟨hs, hl⟩ := origin P hP
      obtain ⟨v, _, _, hlen, _⟩ := Height2307CutEnvelope.lowHasse (l := l) hs input.small.1 input.proper input.box
      rw [hlen] at hl
      exact ⟨v, fun _ => ⟨⟨hs, hlen⟩, by exact_mod_cast hl⟩⟩
    · exact ⟨0, fun hn => (hP hn).elim⟩
  choose v hv using hv_ex
  have hsingle (P : Ideal GeoJets) (hP : P ∈ surfaces) :
      6 * l * (∑ C ∈ comps P, d C) ≤ v P * surfaceDegree P (q.scale 6) (h.scale 6) := by
    obtain ⟨⟨hs, _⟩, hlv⟩ := hv P hP
    have hdim := pair_dimension hf0 hprop hs
    have hpd := P0_9_6_1_1.proper_divisor P (toGeneric R) q h hs.isPrime hdim hqBox hh
      (hproper P hP) (toGeneric_fits hboxR)
    calc 6 * l * (∑ C ∈ comps P, d C)
        = l * (6 * ∑ C ∈ comps P, d C) := by ring
      _ ≤ l * surfaceDegree P (q.scale 6) (h.scale 6) := Nat.mul_le_mul_left l hpd
      _ ≤ v P * surfaceDegree P (q.scale 6) (h.scale 6) := Nat.mul_le_mul_right _ hlv
  have hsum : 6 * l * (∑ C ∈ curves, d C) ≤
      ∑ P ∈ surfaces, v P * surfaceDegree P (q.scale 6) (h.scale 6) := by
    calc 6 * l * (∑ C ∈ curves, d C)
        ≤ 6 * l * (∑ P ∈ surfaces, ∑ C ∈ comps P, d C) :=
          Nat.mul_le_mul_left _ (P0_9_6_1_1.sum_biUnion_bound surfaces comps d)
      _ = ∑ P ∈ surfaces, 6 * l * (∑ C ∈ comps P, d C) := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum hsingle
  have hwp := P0_9_6_1_1.weighted_pair _ _ p q q h hf0 hQ0 hprop hp hqBox hqBox hh
    (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩) (toGeneric_fits input.box)
    surfaces v (fun P hP => (hv P hP).1)
  have hmul := Nat.mul_le_mul_left 32 hsum
  have h6 : 6 * (32 * l * (∑ C ∈ curves, d C)) ≤ 6 * (6 * mixed32 p q q h) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h6 (by decide)

/-- Tight mixed-volume third-cut fee (`26.5x` smaller than `Low6969SharedThirdCut.preciseFee`). -/
def preciseFeeShave1C (x : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  ceilDiv (Low6969Prices.errors * mixed32 p q q h + 2 * Low6969Prices.incidenceGap * mixed32 p q q p)
    (32 * Low6969Prices.incidenceGap * l)

end
end Shave1C

end Koala6974
