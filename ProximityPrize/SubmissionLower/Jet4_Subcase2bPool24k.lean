import ProximityPrize.SubmissionLower.Jet4_Subcase2bRoute
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCertCover24k
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24B

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

/-!
# Global `U_24000` Pool Bound for Operation Mog-6976 (`h ≤ 2350`, `Jet4_Subcase2bPool24k`)

Combines:
- `Jet4_Subcase2bCertCover24k` (`W_KILL = 535`, `capW8000 553 ≤ 27344`, `subcase2b_kill_nonpers_24k_6976`),
- `Jet4_Subcase2bPers24` (Case A: `T1 = ∅`, `shift = 1`, `PERS_TARGET_24 = 27344`),
- `Jet4_Subcase2bPers24B` (Case B: `T1 ≠ []`, mixed shift `s_1 = 60, Δ = 59, s_2 = 1`, `PERS_TARGET_24_B = 27344`),
into the two final global pool bounds:
1. `subcase2b_global_pool_bound_24k_caseA` (`T1 = ∅`, `≤ 27344 * CAP_UNIT`),
2. `subcase2b_global_pool_bound_24k_caseB` (`T1 ≠ []`, ANY nonempty list `T1`, `≤ 27344 * CAP_UNIT`).
-/

namespace Koala6978.Jet4.Subcase2bPool24k

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open Polynomial
open K1_13 (Geom Row Shape shape InBox extend indexDegree)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant markIdeal)
open Koala6978.Jet4.Descent (Messages6977 noncyl_comap3_height_le_one)
open Koala6978.Jet4.Case2C (maxPersistentB totalPrice78)
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000 layerNeed24000 symCount24000 jetExponents24000)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq Box4Submodule mem_box4Submodule_iff
  grassmann_inf_finrank linWeight MemSymbolicPower r7_symbolic_power_weight_bound_K1p B_A)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT capW8000 capW8000_mono capW8000_superadd chShape
  WSubTable wSubGet)
open Koala6978.Jet4.Subcase2bCertBase24k (S4_24000 B_MAX24000 J_MAX24000 T_MAX24000 WSUB_STEP24000
  wCapCountN24k)
open Koala6978.Jet4.Subcase2bSound (Subcase2bCtx symPowSubmodule shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2bSound24k (jetSubmodule24000 jetSubmodule24000_finite
  jetSubmodule24000_finrank jetBoxSubmodule24k jetBoxSubmodule24k_le_jetSubmodule24000
  jetBoxSubmodule24k_le_box4 jetBoxSubmodule24k_finrank WSubValid24k)
open Koala6978.Jet4.Subcase2bSound24k_V2 (wCapCountN24kF checkBranch1Kill24kLoopF
  mkWSubTable_valid wCapCountN24kF_eq)
open Koala6978.Jet4.Subcase2bSound24k_V4 (NEED_SHIFT1_6976 NEED_EFF_SHIFT1 W_KILL_SHIFT1
  W_MAX_COVER_SHIFT1 CAP_W24K_MAX capW24k capW24k_mono capW24k_le_capW8000 capW24k_le_max capW24k_superadd checkBranch1Kill24kV4)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Subcase2bTables24k (wSubTree24k wSubTree24k_valid)
open Koala6978.Jet4.Subcase2bCertCover24k (branch1_kill_554 isPersPR714Shape
  subcase2b_kill_nonpers_24k_6976)
open Koala6978.Jet4.Subcase2bPers24 (PERS_TARGET_24 PERS_W_KILL_24 pers_bad_total_mass_le_24_shift1)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Subcase2bPers24B (PERS_TARGET_24_B PERS_W_KILL_24_B pers_bad_total_mass_le_24_mixed)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen GoodSurface2b orderAtPrimeGen orderAtPrimeGen0
  orderAtPrimeGen0_of_isPrime orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_pos_of_mem
  orderAtPrimeGen_mem_symPow orderAtPrimeGen_ge_of_mem_symPow orderAtPrimeGen_mul
  orderAtPrimeGen_row3_le_one orderAtPrimeGen_pderiv_ge height_comap_genToGeo_eq
  hnoncyl_of_invariant bent_mixed_weighted_77 clearDenom_irred_genToRow4 pers_pair_ba_le
  shape4_toGen support_genToGeo genToGeo_injective
  row3_g0_bound_560 row2_impossible_on_invariant isRelPrime_genToGeo partialFlow_mem_of_invariant genToGeo_comp_toGen
  isPersPR714Shape2b hlayers_mono_subset case2C_persistent_R_totalPrice78)
open Koala6978.Jet4.Subcase2bRoute (orderAtPrimeGen_mul_span_irred height_span_irred_le_one
  shape4_of_associated)
open scoped BigOperators

private instance instInfiniteGenericField24k : Infinite GenericField :=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

private theorem capW24k_553_le : capW24k 553 ≤ 27344 := capW24k_le_max 553
private theorem layerNeed24000_shift1_le_6976 :
    layerNeed24000_6976 - 1 * symCount24000 ≤ NEED_SHIFT1_6976 := by decide
private theorem capW8000_eq_capW24k_of_le_88 {w : ℕ} (hw : w ≤ 88) : capW8000 w = capW24k w := by
  unfold capW24k CAP_W24K_MAX
  rw [if_neg (by omega), if_neg (by omega)]
  exact (min_eq_left ((capW8000_mono hw).trans (by decide))).symm
private theorem pers_W_le_88 {b j t : ℕ} (ht3 : t ≤ 3) (hj10 : j ≤ 10) (hb : b ≤ maxPersistentB j) :
    b + 5 * j + 9 * t ≤ 88 := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [maxPersistentB] at hb; omega)

private def checkRow3Box24k (bLo bHi jLo jHi : ℕ) : Bool :=
  let g0 : Shape := ⟨max (bHi + 1) (max (jHi + 1) 6), max (jHi + 1) 6, 1⟩
  let p1 : Shape := ⟨max (bHi + 1) (jHi + 1), jHi + 1, 1⟩
  let p2 : Shape := ⟨max bHi jHi, jHi, 0⟩
  Koala6978.Jet4.Subcase2bCertBase.baFast g0 p1 p2 ≤ 1920 * capW24k (bLo + 5 * jLo) * CAP_UNIT

private def checkRow3Band24k (jStart jCount stepJ stepB : ℕ) : Bool :=
  (List.range jCount).all fun k =>
    let jLo := jStart + stepJ * k
    let jHi := min (jLo + stepJ - 1) 110
    if jLo ≤ 110 then
      let bMin := (jLo + 1) / 2
      let bMax := 553 - 5 * jLo
      let nSteps := (bMax - bMin) / stepB + 1
      (List.range nSteps).all fun s =>
        let bLo := bMin + stepB * s
        let bHi := min (bLo + stepB - 1) bMax
        if bLo ≤ bMax then checkRow3Box24k bLo bHi jLo jHi else true
    else true

private theorem row3_24k_b0 : checkRow3Band24k 2 10 1 8 = true := by decide +kernel
private theorem row3_24k_b1 : checkRow3Band24k 12 10 2 16 = true := by decide +kernel
private theorem row3_24k_b2 : checkRow3Band24k 32 10 4 24 = true := by decide +kernel
private theorem row3_24k_b3 : checkRow3Band24k 72 10 4 24 = true := by decide +kernel

private theorem checkRow3Band24k_sound {jStart jCount stepJ stepB b j : ℕ}
    (hchk : checkRow3Band24k jStart jCount stepJ stepB = true)
    (hjCount : 1 ≤ jCount) (hstepJ : 1 ≤ stepJ) (hstepB : 1 ≤ stepB)
    (hj_lo : jStart ≤ j) (hj_hi : j ≤ min (jStart + stepJ * jCount - 1) 110)
    (hb_lo : j ≤ 2 * b) (hw : b + 5 * j ≤ 553) :
    ∃ bHi jHi : ℕ, b ≤ bHi ∧ j ≤ jHi ∧
      B_A ⟨max (bHi + 1) (max (jHi + 1) 6), max (jHi + 1) 6, 1⟩
          ⟨max (bHi + 1) (jHi + 1), jHi + 1, 1⟩
          ⟨max bHi jHi, jHi, 0⟩ ≤
        1920 * capW24k (b + 5 * j) * CAP_UNIT := by
  let k := (j - jStart) / stepJ
  let jLo := jStart + stepJ * k
  let jHi := min (jLo + stepJ - 1) 110
  have hpos_jc : 1 ≤ stepJ * jCount := Nat.mul_pos hstepJ hjCount
  have hk_lt : k < jCount := by
    have h1 : j - jStart < stepJ * jCount := by omega
    exact Nat.div_lt_of_lt_mul h1
  have hjLo_le : jLo ≤ j := by
    have h1 : stepJ * k ≤ j - jStart := Nat.mul_div_le (j - jStart) stepJ
    dsimp only [jLo]; omega
  have hj_le_jHi : j ≤ jHi := by
    have hdiv : stepJ * k + (j - jStart) % stepJ = j - jStart := Nat.div_add_mod (j - jStart) stepJ
    have hmod : (j - jStart) % stepJ < stepJ := Nat.mod_lt _ (by omega)
    dsimp only [jHi, jLo]; omega
  have hjLo_110 : jLo ≤ 110 := hjLo_le.trans (hj_hi.trans (min_le_right _ _))
  let bMin := (jLo + 1) / 2
  let bMax := 553 - 5 * jLo
  have hb_ge_bMin : bMin ≤ b := by dsimp only [bMin]; omega
  have hb_le_bMax : b ≤ bMax := by dsimp only [bMax]; omega
  let s := (b - bMin) / stepB
  let bLo := bMin + stepB * s
  let bHi := min (bLo + stepB - 1) bMax
  have hs_lt : s < (bMax - bMin) / stepB + 1 := by
    have : (b - bMin) / stepB ≤ (bMax - bMin) / stepB := Nat.div_le_div_right (by omega)
    omega
  have hbLo_le : bLo ≤ b := by
    have h1 : stepB * s ≤ b - bMin := Nat.mul_div_le (b - bMin) stepB
    dsimp only [bLo]; omega
  have hb_le_bHi : b ≤ bHi := by
    have hdiv : stepB * s + (b - bMin) % stepB = b - bMin := Nat.div_add_mod (b - bMin) stepB
    have hmod : (b - bMin) % stepB < stepB := Nat.mod_lt _ (by omega)
    dsimp only [bHi, bLo]; omega
  have hbLo_bMax : bLo ≤ bMax := hbLo_le.trans hb_le_bMax
  unfold checkRow3Band24k at hchk
  have h1 := List.all_eq_true.mp hchk k (List.mem_range.mpr hk_lt)
  dsimp only at h1
  rw [if_pos hjLo_110] at h1
  have h2 := List.all_eq_true.mp h1 s (List.mem_range.mpr hs_lt)
  rw [if_pos hbLo_bMax] at h2
  have hba : B_A ⟨max (bHi + 1) (max (jHi + 1) 6), max (jHi + 1) 6, 1⟩
      ⟨max (bHi + 1) (jHi + 1), jHi + 1, 1⟩ ⟨max bHi jHi, jHi, 0⟩ ≤
      1920 * capW24k (bLo + 5 * jLo) * CAP_UNIT := by
    have hdec := of_decide_eq_true h2
    rwa [Koala6978.Jet4.Subcase2bCertBase.baFast_eq_B_A] at hdec
  have hcap_le : capW24k (bLo + 5 * jLo) ≤ capW24k (b + 5 * j) :=
    capW24k_mono (by omega)
  refine ⟨bHi, jHi, hb_le_bHi, hj_le_jHi, hba.trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcap_le)

/-- **0-Fail `Row 3` (`t = 0`) Minimizer Bound (`row3_g0_bound_560`):**
    If an irreducible `g0 : GenJets` with `(shape4 g0).t = 0` and `W(g0) = b + 5*j ≤ 553`
    vanishes on every surface `ZP ∈ T` (each `GoodSurface2b` with `w(ZP) ≥ 2`), then
    `∑ ZP ∈ T, (Γ_of ZP).card ≤ capW24k (b + 5 * j) * CAP_UNIT`! -/
private theorem row3_g0_bound_24k {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (T : Finset (Ideal GeoJets)) (Γ_of : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T, GoodSurface2b hm ZP (Γ_of ZP))
    (hcard2 : ∀ ZP ∈ T, 2 ≤ (Γ_of ZP).card)
    (g0 : GenJets) (hg0_irred : Irreducible g0) (hg0_t0 : (shape4 g0).t = 0)
    (hg0_mem : ∀ ZP ∈ T, g0 ∈ ZP.comap genToGeo)
    (hg0_W : linWeight 1 5 9 (shape4 g0) ≤ 553) :
    (∑ ZP ∈ T, (Γ_of ZP).card) ≤ capW24k (linWeight 1 5 9 (shape4 g0)) * CAP_UNIT := by
  classical
  by_cases hT : T = ∅
  · subst hT; simp
  obtain ⟨ZP0, hZP0⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  let gs0 := hgood ZP0 hZP0
  have hpair2 (ZP : Ideal GeoJets) (hZP : ZP ∈ T) :
      ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ ZP ≤ markIdeal (extend (s γ₁)) ∧ ZP ≤ markIdeal (extend (s γ₂)) := by
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := Finset.one_lt_card.mp (show 1 < (Γ_of ZP).card by have := hcard2 ZP hZP; omega)
    exact ⟨γ₁, (hgood ZP hZP).hΓ_sub hγ₁, γ₂, (hgood ZP hZP).hΓ_sub hγ₂, hne,
      (hgood ZP hZP).hΓ_on γ₁ hγ₁, (hgood ZP hZP).hΓ_on γ₂ hγ₂⟩
  -- Basic shape bounds: `2 ≤ j`, `j ≤ 2 * b`, `b + 5 * j ≤ 553`, `1 ≤ g0.degreeOf 2`!
  let _ : ZP0.IsPrime := gs0.hZ_prime
  have hnc0 := hnoncyl_of_invariant hm gs0.hZ_ht gs0.hF_mem gs0.hF_sep gs0.hF_inv (hpair2 ZP0 hZP0)
    g0 (hg0_mem ZP0 hZP0) hg0_irred.ne_zero
  set b := (shape4 g0).b
  set j := (shape4 g0).j
  have hj_ge2 : 2 ≤ j := hnc0.1
  have hj_le_2b : j ≤ 2 * b := by
    have := shape4_j_le_two_b_add_t g0; rw [hg0_t0] at this; omega
  have hw_eq : linWeight 1 5 9 (shape4 g0) = b + 5 * j := by
    simp [linWeight, b, j, hg0_t0]
  have hw_le : b + 5 * j ≤ 553 := hw_eq ▸ hg0_W
  have hj_le_110 : j ≤ 110 := by have : 5 * j ≤ b + 5 * j := Nat.le_add_left _ _; omega
  -- Lift `g0` to primitive irreducible `G0 : Row 4`!
  obtain ⟨G0, u0, hG0_irred, hu0, htoGen_G0, hsupp_G0, hsh_G0⟩ := clearDenom_irred_genToRow4 hg0_irred
  have hG0_3 : G0.degreeOf 3 = 0 := by change (shape G0).t = 0; rw [hsh_G0]; exact hg0_t0
  have hG0_2_pos : 1 ≤ G0.degreeOf 2 := by
    by_contra h0
    have hG0_2 : G0.degreeOf 2 = 0 := by omega
    have hg0_2 : g0.degreeOf 2 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, ← hsupp_G0, ← MvPolynomial.degreeOf_eq_sup]; exact hG0_2
    have hg0_3 : g0.degreeOf 3 = 0 := hg0_t0
    have hg0_1_lt : g0.degreeOf 1 < K1.p := by
      have h1 : g0.degreeOf 1 ≤ b := by
        rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
        have hle : m.sum (fun _ e => e) ≤ g0.totalDegree := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at hle
        have hbe : g0.totalDegree = b := rfl
        omega
      have hp : 560 < K1.p := by decide
      omega
    exact row2_impossible_on_invariant hm gs0.hZ_ht gs0.hF_mem gs0.hF_sep gs0.hF_inv (hpair2 ZP0 hZP0)
      hg0_irred.ne_zero (hg0_mem ZP0 hZP0) hg0_2 hg0_3 hg0_1_lt
  have hG0_2_lt_p : G0.degreeOf 2 < K1.p := by
    have h1 : G0.degreeOf 2 ≤ b := by
      rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
      have hle : m.sum (fun _ e => e) ≤ G0.totalDegree := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at hle
      have hbe : G0.totalDegree = b := by change (shape G0).b = b; rw [hsh_G0]
      omega
    have hp : 560 < K1.p := by decide
    omega
  -- `pderiv 2 g0 ≠ 0` and `IsRelPrime g0 (pderiv 2 g0)` (since `1 ≤ deg 2 g0 < K1.p` and `Irreducible g0`)!
  have hg0_2_eq : g0.degreeOf 2 = G0.degreeOf 2 := by
    rw [MvPolynomial.degreeOf_eq_sup, ← hsupp_G0, ← MvPolynomial.degreeOf_eq_sup]
  have hpd2_g0_ne : MvPolynomial.pderiv 2 g0 ≠ 0 := by
    have hne : g0.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0_irred.ne_zero
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image g0.support (fun u => u 2) hne
    have hm2 : m 2 = g0.degreeOf 2 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact le_antisymm (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 2) hm) (Finset.sup_le hmax)
    intro h0
    have hc := congrArg (fun U : GenJets => U.coeff (m - Finsupp.single (2 : Fin 4) 1)) h0
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hc
    have hadd : m - Finsupp.single (2 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 1 = m := by
      ext i; by_cases hi : i = 2
      · subst hi; simp; omega
      · simp [Finsupp.single_eq_of_ne hi]
    rw [hadd] at hc
    have hm2_ne : (((((m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2) + 1 : ℕ) : GenericField)) ≠ 0 := by
      have hval : ((m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2) + 1 = G0.degreeOf 2 := by
        simp; omega
      rw [hval]
      have h1 : algebraMap (Polynomial Geom) GenericField (Polynomial.C ((G0.degreeOf 2 : ℕ) : Geom)) =
          ((G0.degreeOf 2 : ℕ) : GenericField) := by simp
      rw [← h1]
      refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr ?_
      refine Polynomial.C_ne_zero.mpr fun hz => ?_
      have hdvd := (CharP.cast_eq_zero_iff Geom K1.p (G0.degreeOf 2)).mp hz
      have := Nat.le_of_dvd (by omega) hdvd; omega
    exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hm2_ne) hc
  have hrel_pd2 : IsRelPrime g0 (MvPolynomial.pderiv 2 g0) := by
    apply hg0_irred.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h => hpd2_g0_ne (by simp [hq, h])
    have hmul := Koala6978.Jet4.Subcase2bCore.weightedTotalDegree_mul_eq (Pi.single (2 : Fin 4) 1) hg0_irred.ne_zero hq0
    rw [← hq, MvPolynomial.weightedTotalDegree_piSingle, MvPolynomial.weightedTotalDegree_piSingle, MvPolynomial.weightedTotalDegree_piSingle] at hmul
    have hlt := MvPolynomial.degreeOf_pderiv_le_sub_one (2 : Fin 4) g0
    omega
  -- For EVERY `ZP ∈ T`, `genToGeo (pderiv 2 g0) ∉ ZP` (by `noncyl_comap3_height_le_one` + `isRelPrime_genToGeo`!)
  have hpd2_not_Z (ZP : Ideal GeoJets) (hZP : ZP ∈ T) : genToGeo (MvPolynomial.pderiv 2 g0) ∉ ZP := by
    intro hmem
    let gs := hgood ZP hZP
    let _ : ZP.IsPrime := gs.hZ_prime
    have hht3 := noncyl_comap3_height_le_one gs.hZ_prime gs.hZ_ht gs.hF_mem gs.hF_sep
    let incl3 : MvPolynomial (Fin 3) GeoField →+* GeoJets := (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom
    let Z3 := ZP.comap incl3
    have hZ3p : Z3.IsPrime := Ideal.comap_isPrime incl3 ZP
    let proj3 : GeoJets →+* MvPolynomial (Fin 3) GeoField :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 (fun i => MvPolynomial.X i))
    have hincl_proj (U : GeoJets) (hU3 : U.degreeOf 3 = 0) : incl3 (proj3 U) = U := by
      conv_rhs => rw [U.as_sum]
      conv_lhs => rw [U.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm3 : m 3 = 0 := by
        have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
      have hproj_m : proj3 (MvPolynomial.monomial m (U.coeff m)) =
          MvPolynomial.C (U.coeff m) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
        dsimp only [proj3]
        rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
        change MvPolynomial.C (U.coeff m) * (Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.castSucc 0) ^ m 0 *
          Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.castSucc 1) ^ m 1 *
          Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.castSucc 2) ^ m 2 *
          Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.last 3) ^ m 3) = _
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hm3, pow_zero, mul_one]
      rw [hproj_m, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      simp only [incl3, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.rename_X]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four, hm3, pow_zero, mul_one]
      rfl
    have hg0_geo3 : (genToGeo g0).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, support_genToGeo, ← MvPolynomial.degreeOf_eq_sup]; exact hg0_t0
    have hpd2_geo3 : (genToGeo (MvPolynomial.pderiv 2 g0)).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, support_genToGeo, ← MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hg0_t0.le)
    let a3 := proj3 (genToGeo g0)
    let b3 := proj3 (genToGeo (MvPolynomial.pderiv 2 g0))
    have ha3_Z3 : a3 ∈ Z3 := by change incl3 a3 ∈ ZP; rw [hincl_proj _ hg0_geo3]; exact hg0_mem ZP hZP
    have hb3_Z3 : b3 ∈ Z3 := by change incl3 b3 ∈ ZP; rw [hincl_proj _ hpd2_geo3]; exact hmem
    have ha3_ne : a3 ≠ 0 := fun h0 => hg0_irred.ne_zero (genToGeo_injective
      (by rw [← hincl_proj _ hg0_geo3]; change incl3 a3 = genToGeo 0; rw [h0, map_zero, map_zero]))
    have hex_p3 : ∃ p3 : MvPolynomial (Fin 3) GeoField, Prime p3 ∧ p3 ∣ a3 ∧ p3 ∈ Z3 := by
      have hgen : ∀ x : MvPolynomial (Fin 3) GeoField, x ≠ 0 → x ∈ Z3 → ∃ p3, Prime p3 ∧ p3 ∣ x ∧ p3 ∈ Z3 := by
        intro x hx0 hxZ
        induction x using UniqueFactorizationMonoid.induction_on_prime with
        | h₁ => exact (hx0 rfl).elim
        | h₂ u hu => exact (hZ3p.ne_top (Z3.eq_top_of_isUnit_mem hxZ hu)).elim
        | h₃ c p hc0 hp ih =>
          rcases hZ3p.mem_or_mem hxZ with hpZ | hcZ
          · exact ⟨p, hp, dvd_mul_right p c, hpZ⟩
          · obtain ⟨q, hq, hqc, hqZ⟩ := ih hc0 hcZ
            exact ⟨q, hq, hqc.trans (dvd_mul_left c p), hqZ⟩
      exact hgen a3 ha3_ne ha3_Z3
    obtain ⟨p3, hp3, hp3_a3, hp3_Z3⟩ := hex_p3
    have hp3_eq : Ideal.span {p3} = Z3 := by
      let _ := hZ3p
      have hp3_p : (Ideal.span {p3}).IsPrime := (Ideal.span_singleton_prime hp3.ne_zero).mpr hp3
      have hle : Ideal.span {p3} ≤ Z3 := (Ideal.span_singleton_le_iff_mem _).mpr hp3_Z3
      by_contra hne
      have hlt1 : (⊥ : Ideal (MvPolynomial (Fin 3) GeoField)) < Ideal.span {p3} :=
        lt_of_le_of_ne bot_le fun h0 => hp3.ne_zero (Ideal.mem_bot.mp (h0.symm ▸ Ideal.mem_span_singleton_self p3))
      have hlt2 : Ideal.span {p3} < Z3 := lt_of_le_of_ne hle hne
      have h1 := Ideal.height_strict_mono_of_isPrime hlt1
      have h2 := Ideal.height_strict_mono_of_isPrime hlt2
      have hbot0 : (⊥ : Ideal (MvPolynomial (Fin 3) GeoField)).height = 0 := by
        exact Ideal.height_bot
      rw [hbot0] at h1
      have hge2 : (2 : ℕ∞) ≤ Z3.height := by
        cases hq : (Ideal.span {p3}).height with
        | top => rw [hq] at h2; exact absurd h2 (not_lt.mpr le_top)
        | coe k =>
          cases hz : Z3.height with
          | top => exact le_top
          | coe m => rw [hq] at h1; rw [hq, hz] at h2; norm_cast at h1 h2 ⊢; omega
      exact absurd (hge2.trans hht3) (by decide)
    have hp3_b3 : p3 ∣ b3 := Ideal.mem_span_singleton.mp (hp3_eq ▸ hb3_Z3)
    have hincl_p3_nu : ¬ IsUnit (incl3 p3) := by
      intro hu
      have h1 := hu.map proj3
      have hpi : proj3 (incl3 p3) = p3 := by
        have hgen : ∀ u : MvPolynomial (Fin 3) GeoField, proj3 (incl3 u) = u := by
          intro u
          induction u using MvPolynomial.induction_on with
          | C c =>
            change proj3 (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) (MvPolynomial.C c)) = MvPolynomial.C c
            simp [proj3, MvPolynomial.rename_C]
          | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
          | mul_X x i ihx =>
            rw [map_mul, map_mul, ihx]
            congr 1
            change proj3 (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) (MvPolynomial.X i)) = MvPolynomial.X i
            simp [proj3, MvPolynomial.rename_X, Fin.lastCases_castSucc]
        exact hgen p3
      rw [hpi] at h1
      exact hp3.not_isUnit h1
    have hd1 : incl3 p3 ∣ genToGeo g0 := by rw [← hincl_proj _ hg0_geo3]; exact map_dvd incl3 hp3_a3
    have hd2 : incl3 p3 ∣ genToGeo (MvPolynomial.pderiv 2 g0) := by
      rw [← hincl_proj _ hpd2_geo3]; exact map_dvd incl3 hp3_b3
    exact hincl_p3_nu (isRelPrime_genToGeo hg0_irred.ne_zero hpd2_g0_ne hrel_pd2 hd1 hd2)
  -- Build `H := partialFlow G0`, `h_gen := toGen H`: linear in `X 3` with leading coeff `3 * C u0 * pderiv 2 g0`!
  let H : Row 4 := K1_13_6.partialFlow G0
  let h_gen : GenJets := toGen H
  -- Compute `H = R_H + C (C 3) * X 3 * pderiv 2 G0` where `R_H.degreeOf 3 = 0`!
  let R_H : Row 4 := K1_13_6.coefficientDerivative G0 +
    MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X 1 * MvPolynomial.pderiv 0 G0 +
    MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X 2 * MvPolynomial.pderiv 1 G0
  have hH_eq : H = R_H + MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.X 3 * MvPolynomial.pderiv 2 G0 := by
    dsimp only [H, R_H]
    unfold K1_13_6.partialFlow
    rw [Fin.sum_univ_three]
    have hcast2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
    have hsucc2 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
    simp only [hcast2, hsucc2, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Nat.zero_add, Nat.reduceAdd,
      Nat.cast_one, Nat.cast_ofNat]
    rw [← add_assoc, ← add_assoc]
  have hRH_deg3 : R_H.degreeOf 3 = 0 := by
    have hcd3 : (K1_13_6.coefficientDerivative G0).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
      unfold K1_13_6.coefficientDerivative at hm
      obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
      have hle := Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v 3) hu
      rw [← MvPolynomial.degreeOf_eq_sup, hG0_3] at hle; rw [h1]; omega
    dsimp only [R_H]
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le ?_ ?_))
    · refine (MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le hcd3.le ?_)
      refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
      have h1 : (MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X (1 : Fin 4) : Row 4).degreeOf 3 = 0 := by
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_)
        rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
      have h2' := (MvPolynomial.degreeOf_pderiv_le (0 : Fin 4) 3 G0).trans hG0_3.le
      omega
    · refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
      have h1 : (MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X (2 : Fin 4) : Row 4).degreeOf 3 = 0 := by
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_)
        rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
      have h2' := (MvPolynomial.degreeOf_pderiv_le (1 : Fin 4) 3 G0).trans hG0_3.le
      omega
  have hpd2_G0_deg3 : (MvPolynomial.pderiv (2 : Fin 4) G0).degreeOf 3 = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hG0_3.le)
  -- Shape bounds on `H` (`b ≤ b + 1`, `j ≤ j + 1`, `t = 1`)!
  have hH_shape : (shape4 h_gen).b ≤ b + 1 ∧ (shape4 h_gen).j ≤ j + 1 ∧ (shape4 h_gen).t = 1 := by
    have hsh_eq : shape4 h_gen = shape H := shape4_toGen H
    rw [hsh_eq]
    have hG0_b : G0.totalDegree = b := by change (shape G0).b = b; rw [hsh_G0]
    have hG0_j : indexDegree G0 = j := by change (shape G0).j = j; rw [hsh_G0]
    have hdeg_le_b : H.totalDegree ≤ b + 1 := by
      have hcd_b : (K1_13_6.coefficientDerivative G0).totalDegree ≤ b := by
        rw [← hG0_b]; unfold MvPolynomial.totalDegree
        refine Finset.sup_le fun m hm => ?_
        unfold K1_13_6.coefficientDerivative at hm
        obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
        exact h1 ▸ Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hu
      have hterm_b (c : Geom) (i k : Fin 4) :
          (MvPolynomial.C (Polynomial.C c) * MvPolynomial.X k * MvPolynomial.pderiv i G0 : Row 4).totalDegree ≤ b + 1 := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (MvPolynomial.C (Polynomial.C c) * MvPolynomial.X k : Row 4).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
        have h2 : (MvPolynomial.pderiv i G0).totalDegree ≤ b := by
          rw [← hG0_b]; unfold MvPolynomial.totalDegree
          refine Finset.sup_le fun m hm => ?_
          have hmem : m + Finsupp.single i 1 ∈ G0.support := by
            rw [MvPolynomial.mem_support_iff] at hm ⊢; rw [MvPolynomial.coeff_pderiv] at hm; exact left_ne_zero_of_mul hm
          have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hmem
          have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
            fin_cases i <;> simp [Fin.sum_univ_four] <;> omega
          omega
        omega
      rw [hH_eq]; dsimp only [R_H]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le (hcd_b.trans (Nat.le_succ b)) (hterm_b 1 0 1)))
          (hterm_b 2 1 2)))
        (hterm_b 3 2 3))
    have hdeg_le_j : indexDegree H ≤ j + 1 := by
      have hwt_add (U V : Row 4) : indexDegree (U + V) ≤ max (indexDegree U) (indexDegree V) := by
        unfold indexDegree; refine Finset.sup_le fun m hm => ?_
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact le_max_of_le_left (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) h1)
        · exact le_max_of_le_right (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) h2)
      have hcd_j : indexDegree (K1_13_6.coefficientDerivative G0) ≤ j := by
        rw [← hG0_j]; unfold indexDegree
        refine Finset.sup_le fun m hm => ?_
        unfold K1_13_6.coefficientDerivative at hm
        obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
        exact h1 ▸ Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) hu
      have hterm_j (c : Geom) (i : Fin 3) :
          indexDegree (MvPolynomial.C (Polynomial.C c) * MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc G0 : Row 4) ≤ j + 1 := by
        rw [← hG0_j]; unfold indexDegree
        refine Finset.sup_le fun m hm => ?_
        obtain ⟨a, ha, d, hd, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
        obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ ha)
        have ha1_0 : a1 = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset ha1)
        have ha2_x : a2 = Finsupp.single i.succ 1 := by rw [MvPolynomial.support_X] at ha2; exact Finset.mem_singleton.mp ha2
        subst ha1_0; subst ha2_x; simp only [zero_add]
        have hmem : d + Finsupp.single i.castSucc 1 ∈ G0.support := by
          rw [MvPolynomial.mem_support_iff] at hd ⊢; rw [MvPolynomial.coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
        have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) hmem
        have hs1 : (Finsupp.single i.succ 1 + d).sum (fun k a => k.val * a) =
            d.sum (fun k a => k.val * a) + i.succ.val := by
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
          fin_cases i <;> simp [Fin.sum_univ_four] <;> omega
        have hs2 : (d + Finsupp.single i.castSucc 1).sum (fun k a => k.val * a) =
            d.sum (fun k a => k.val * a) + i.castSucc.val := by
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
          fin_cases i <;> simp [Fin.sum_univ_four] <;> omega
        have hval : i.succ.val = i.castSucc.val + 1 := Fin.val_succ i
        rw [hs2] at hle; rw [hs1]; omega
      rw [hH_eq]; dsimp only [R_H]
      exact (hwt_add _ _).trans (max_le
        ((hwt_add _ _).trans (max_le
          ((hwt_add _ _).trans (max_le (hcd_j.trans (Nat.le_succ j)) (hterm_j 1 0)))
          (hterm_j 2 1)))
        (hterm_j 3 2))
    have hdeg_t1 : H.degreeOf 3 = 1 := by
      have hle1 : H.degreeOf 3 ≤ 1 := by
        rw [hH_eq]
        refine (MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le (by omega) ?_)
        refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
        have h1 : (MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.X (3 : Fin 4) : Row 4).degreeOf 3 ≤ 1 :=
          (MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; simp)
        omega
      have hge1 : 1 ≤ H.degreeOf 3 := by
        have hpd2_G0_ne : MvPolynomial.pderiv (2 : Fin 4) G0 ≠ 0 := by
          intro h0
          have h1 : toGen (MvPolynomial.pderiv (2 : Fin 4) G0) = 0 := by rw [h0, map_zero]
          have h2 : toGen (MvPolynomial.pderiv (2 : Fin 4) G0) = MvPolynomial.C u0 * MvPolynomial.pderiv (2 : Fin 4) g0 := by
            change MvPolynomial.map _ (MvPolynomial.pderiv 2 G0) = _
            rw [← MvPolynomial.pderiv_map]
            change MvPolynomial.pderiv 2 (toGen G0) = _
            rw [htoGen_G0, Derivation.leibniz, MvPolynomial.pderiv_C]; simp [smul_eq_mul, mul_comm]
          rw [h2] at h1
          exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hu0) hpd2_g0_ne h1
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hpd2_G0_ne
        have hm3 : m 3 = 0 := by
          have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
          rw [← MvPolynomial.degreeOf_eq_sup, hpd2_G0_deg3] at this; omega
        have hmem_H : m + Finsupp.single (3 : Fin 4) 1 ∈ H.support := by
          rw [MvPolynomial.mem_support_iff, hH_eq, MvPolynomial.coeff_add]
          have hR0 : R_H.coeff (m + Finsupp.single (3 : Fin 4) 1) = 0 := by
            apply MvPolynomial.notMem_support_iff.mp; intro hmr
            have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hmr
            rw [← MvPolynomial.degreeOf_eq_sup, hRH_deg3] at hle
            have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
            omega
          rw [hR0, zero_add, mul_assoc, MvPolynomial.coeff_C_mul]
          have hX3 : (MvPolynomial.X (3 : Fin 4) * MvPolynomial.pderiv (2 : Fin 4) G0).coeff (m + Finsupp.single 3 1) =
              (MvPolynomial.pderiv (2 : Fin 4) G0).coeff m := by
            rw [mul_comm, MvPolynomial.coeff_mul_X]
          rw [hX3]
          have h3_ne : (Polynomial.C (3 : Geom) : Polynomial Geom) ≠ 0 := by
            refine Polynomial.C_ne_zero.mpr fun hz => ?_
            have hdvd := (CharP.cast_eq_zero_iff Geom K1.p 3).mp hz
            have := Nat.le_of_dvd (by decide) hdvd; exact absurd this (by decide)
          exact mul_ne_zero h3_ne (MvPolynomial.mem_support_iff.mp hm)
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hmem_H
        rw [← MvPolynomial.degreeOf_eq_sup] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      exact le_antisymm hle1 hge1
    exact ⟨hdeg_le_b, hdeg_le_j, hdeg_t1⟩
  have hh_ne : h_gen ≠ 0 := fun h0 => by
    have := hH_shape.2.2; rw [h0, Koala6978.Jet4.Subcase2bSound.shape4_zero] at this; exact absurd this (by decide)
  -- Factor `h_gen` in the UFD `GenJets`: pick the UNIQUE irreducible `g1 ∣ h_gen` with `(shape4 g1).t = 1`!
  -- Every other factor `q` has `(shape4 q).t = 0` and divides `pderiv 2 g0`, so `genToGeo q ∉ ZP` for ALL `ZP ∈ T`!
  have hlead_eq : MvPolynomial.pderiv 3 h_gen = MvPolynomial.C (3 * u0) * MvPolynomial.pderiv 2 g0 := by
    have h1 : MvPolynomial.pderiv 3 h_gen = toGen (MvPolynomial.pderiv 3 H) := by
      change MvPolynomial.pderiv 3 (MvPolynomial.map _ H) = MvPolynomial.map _ (MvPolynomial.pderiv 3 H)
      exact MvPolynomial.pderiv_map
    have hpd3_RH : MvPolynomial.pderiv 3 R_H = 0 := by
      apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ); rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have h0 : R_H.coeff (m + Finsupp.single 3 1) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp; intro hm
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup, hRH_deg3] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      simp [h0]
    have hpd3_pd2 : MvPolynomial.pderiv 3 (MvPolynomial.pderiv 2 G0) = 0 := by
      apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ); rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have h0 : (MvPolynomial.pderiv 2 G0).coeff (m + Finsupp.single 3 1) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp; intro hm
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup, hpd2_G0_deg3] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      simp [h0]
    have hpd3_H : MvPolynomial.pderiv 3 H = MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.pderiv 2 G0 := by
      rw [hH_eq, map_add, hpd3_RH, zero_add, Derivation.leibniz, Derivation.leibniz,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self, hpd3_pd2]
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]; exact mul_comm _ _
    rw [h1, hpd3_H, map_mul]
    have h2 : toGen (MvPolynomial.pderiv 2 G0) = MvPolynomial.C u0 * MvPolynomial.pderiv 2 g0 := by
      change MvPolynomial.map _ (MvPolynomial.pderiv 2 G0) = _
      rw [← MvPolynomial.pderiv_map]; change MvPolynomial.pderiv 2 (toGen G0) = _
      rw [htoGen_G0, Derivation.leibniz, MvPolynomial.pderiv_C]
      simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
    have h3c : toGen (MvPolynomial.C (Polynomial.C (3 : Geom))) = MvPolynomial.C (3 : GenericField) := by
      simp [toGen, Polynomial.C_ofNat, map_ofNat]
    rw [h3c, h2, ← mul_assoc, ← MvPolynomial.C_mul]
  -- Extract irreducible `g1 ∣ h_gen` with `(shape4 g1).t = 1` and complementary `q_rem` (`h_gen = g1 * q_rem`, `(shape4 q_rem).t = 0`)!
  have hex_fac : ∀ f : GenJets, f ≠ 0 → (shape4 f).t = 1 →
      ∃ g1 q_rem : GenJets, Irreducible g1 ∧ (shape4 g1).t = 1 ∧ f = g1 * q_rem ∧ (shape4 q_rem).t = 0 := by
    intro f hf0
    induction f using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hf0 rfl).elim
    | h₂ u hu =>
      intro ht1
      rw [Koala6978.Jet4.Subcase2bSound.shape4_eq_zero_of_isUnit hu] at ht1
      exact absurd ht1 (by decide)
    | h₃ a p ha0 hp ih =>
      intro ht1
      have hmul := shape4_mul_eq hp.ne_zero ha0
      rw [ht1] at hmul
      by_cases hp1 : (shape4 p).t = 1
      · exact ⟨p, a, hp.irreducible, hp1, rfl, by omega⟩
      · have hp0 : (shape4 p).t = 0 := by omega
        have ha1 : (shape4 a).t = 1 := by omega
        obtain ⟨g1, q_rem, hg1, hg1t, rfl, hqt⟩ := ih ha0 ha1
        refine ⟨g1, p * q_rem, hg1, hg1t, by ring, ?_⟩
        have hq0 : q_rem ≠ 0 := fun h => ha0 (by simp [h])
        have hm := shape4_mul_eq hp.ne_zero hq0
        omega
  obtain ⟨g1, q_rem, hg1_irred, hg1_t1, hh_fac, hq_t0⟩ := hex_fac h_gen hh_ne hH_shape.2.2
  have hq_ne : q_rem ≠ 0 := fun h => hh_ne (by simp [hh_fac, h])
  have hg1_shape : (shape4 g1).b ≤ b + 1 ∧ (shape4 g1).j ≤ j + 1 ∧ (shape4 g1).t = 1 := by
    have hmul := shape4_mul_eq (k := GenericField) hg1_irred.ne_zero hq_ne
    rw [← hh_fac] at hmul
    exact ⟨by omega, by omega, hg1_t1⟩
  -- `q_rem ∣ MvPolynomial.pderiv 3 h_gen = C (3 * u0) * pderiv 2 g0`, so `genToGeo q_rem ∉ ZP` for ALL `ZP ∈ T`!
  have hq_dvd_pd3 : q_rem ∣ MvPolynomial.pderiv 3 h_gen := by
    have hpd3_q : MvPolynomial.pderiv 3 q_rem = 0 := by
      apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ); rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have h0 : q_rem.coeff (m + Finsupp.single 3 1) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp; intro hm
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup] at hle
        change _ ≤ (shape4 q_rem).t at hle; rw [hq_t0] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      simp [h0]
    rw [hh_fac, Derivation.leibniz, hpd3_q, smul_zero, zero_add, smul_eq_mul]
    exact dvd_mul_right q_rem _
  have hg1_mem : ∀ ZP ∈ T, g1 ∈ ZP.comap genToGeo := by
    intro ZP hZP
    let gs := hgood ZP hZP
    let _ : ZP.IsPrime := gs.hZ_prime
    have hG0_Z : toGeneric G0 ∈ ZP := by
      rw [← genToGeo_comp_toGen, htoGen_G0, map_mul]
      exact ZP.mul_mem_left _ (hg0_mem ZP hZP)
    have hH_Z : toGeneric H ∈ ZP := partialFlow_mem_of_invariant gs.hF_sep gs.hF_inv hG0_Z hG0_3
    have hh_Z : genToGeo h_gen ∈ ZP := by simpa only [h_gen, genToGeo_comp_toGen] using hH_Z
    rw [hh_fac, map_mul] at hh_Z
    have hq_not_Z : genToGeo q_rem ∉ ZP := by
      intro hqZ
      obtain ⟨w_q, hw_q⟩ := hq_dvd_pd3
      have hpd3_Z : genToGeo (MvPolynomial.pderiv 3 h_gen) ∈ ZP := by
        rw [hw_q, map_mul]; exact ZP.mul_mem_right _ hqZ
      rw [hlead_eq, map_mul] at hpd3_Z
      have h3u_ne : (3 : GenericField) * u0 ≠ 0 := by
        refine mul_ne_zero ?_ hu0
        have h1 : algebraMap (Polynomial Geom) GenericField (Polynomial.C ((3 : ℕ) : Geom)) = (3 : GenericField) := by simp [Polynomial.C_ofNat, map_ofNat]
        rw [← h1]
        refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr ?_
        refine Polynomial.C_ne_zero.mpr fun hz => ?_
        have hdvd := (CharP.cast_eq_zero_iff Geom K1.p 3).mp hz
        have := Nat.le_of_dvd (by decide) hdvd; exact absurd this (by decide)
      have hc_not_Z : genToGeo (MvPolynomial.C (3 * u0)) ∉ ZP := by
        simp only [genToGeo, MvPolynomial.map_C]
        intro hmem
        exact gs.hZ_prime.ne_top (ZP.eq_top_of_isUnit_mem hmem
          ((isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr h3u_ne)).map MvPolynomial.C))
      exact hpd2_not_Z ZP hZP ((gs.hZ_prime.mem_or_mem hpd3_Z).resolve_left hc_not_Z)
    exact (gs.hZ_prime.mem_or_mem hh_Z).resolve_right hq_not_Z
  -- `IsRelPrime g1 g0` (since `Irreducible g1`, `t(g1) = 1`, `t(g0) = 0`)!
  have hrel_10 : IsRelPrime g1 g0 := by
    apply hg1_irred.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h => hg0_irred.ne_zero (by rw [h, mul_zero] at hq; exact hq)
    have hmul := shape4_mul_eq (k := GenericField) hg1_irred.ne_zero hq0
    rw [← hq] at hmul; omega
  -- Look up `(bHi, jHi)` in our 4 verified bands!
  have hband : ∃ bHi jHi : ℕ, b ≤ bHi ∧ j ≤ jHi ∧
      B_A ⟨max (bHi + 1) (max (jHi + 1) 6), max (jHi + 1) 6, 1⟩
          ⟨max (bHi + 1) (jHi + 1), jHi + 1, 1⟩
          ⟨max bHi jHi, jHi, 0⟩ ≤
        1920 * capW24k (b + 5 * j) * CAP_UNIT := by
    by_cases hj1 : j ≤ 11
    · exact checkRow3Band24k_sound row3_24k_b0 (by omega) (by omega) (by omega) hj_ge2 (by omega) hj_le_2b hw_le
    · by_cases hj2 : j ≤ 31
      · exact checkRow3Band24k_sound row3_24k_b1 (by omega) (by omega) (by omega) (by omega) (by omega) hj_le_2b hw_le
      · by_cases hj3 : j ≤ 71
        · exact checkRow3Band24k_sound row3_24k_b2 (by omega) (by omega) (by omega) (by omega) (by omega) hj_le_2b hw_le
        · exact checkRow3Band24k_sound row3_24k_b3 (by omega) (by omega) (by omega) (by omega) (by omega) hj_le_2b hw_le
  obtain ⟨bHi, jHi, hb_le, hj_le, hba_le⟩ := hband
  let g0_box : Shape := ⟨max (bHi + 1) (max (jHi + 1) 6), max (jHi + 1) 6, 1⟩
  have hbent := bent_mixed_weighted_77 hm T Γ_of hgood g0_box g1 hg1_irred
    (by omega) (by rw [hg1_t1]; decide) hg1_mem
    ⟨by dsimp only [g0_box]; omega, by dsimp only [g0_box]; omega, by dsimp only [g0_box]; omega⟩
    (by dsimp only [g0_box]; omega) (by dsimp only [g0_box]; omega) (by dsimp only [g0_box]; omega)
    g1 g0 hg1_irred.ne_zero hg0_irred.ne_zero hrel_10
  -- Monotonicity of `B_A` from `(chShape (shape4 g1), chShape (shape4 g0))` to `(p1_hi, p2_hi)`!
  have hmono : B_A g0_box (chShape (shape4 g1)) (chShape (shape4 g0)) ≤
      B_A g0_box ⟨max (bHi + 1) (jHi + 1), jHi + 1, 1⟩ ⟨max bHi jHi, jHi, 0⟩ := by
    apply Koala6978.Jet4.Subcase2bCore.B_A_mono
    · dsimp only [g0_box]; omega
    · dsimp only [g0_box]; omega
    · dsimp only [g0_box]; omega
    · exact ⟨le_max_right _ _, shape4_three_t_le_j g0⟩
    · exact ⟨le_max_right _ _, by change 3 * 1 ≤ jHi + 1; omega⟩
    · exact ⟨by simp only [chShape]; omega, by simp only [chShape]; omega, by simp only [chShape]; omega⟩
    · exact ⟨by simp only [chShape]; omega, by simp only [chShape]; omega, by simp only [chShape]; omega⟩
  -- For every `ZP ∈ T`, `orderAtPrimeGen0 (ZP.comap genToGeo) g1 ≥ 1` and `orderAtPrimeGen0 ... g0 ≥ 1`!
  have hsum_le : (∑ ZP ∈ T, (Γ_of ZP).card) ≤
      ∑ ZP ∈ T, orderAtPrimeGen0 (ZP.comap genToGeo) g1 * orderAtPrimeGen0 (ZP.comap genToGeo) g0 * (Γ_of ZP).card := by
    refine Finset.sum_le_sum fun ZP hZP => ?_
    haveI : ZP.IsPrime := (hgood ZP hZP).hZ_prime
    haveI : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
    rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
    have h1 := orderAtPrimeGen_pos_of_mem (P := ZP.comap genToGeo) (hg1_mem ZP hZP) hg1_irred.ne_zero
    have h2 := orderAtPrimeGen_pos_of_mem (P := ZP.comap genToGeo) (hg0_mem ZP hZP) hg0_irred.ne_zero
    have hmul : 1 ≤ orderAtPrimeGen (ZP.comap genToGeo) g1 * orderAtPrimeGen (ZP.comap genToGeo) g0 :=
      Nat.mul_pos h1 h2
    calc (Γ_of ZP).card = 1 * (Γ_of ZP).card := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hmul
  have htot := ((Nat.mul_le_mul_left 1920 hsum_le).trans hbent).trans (hmono.trans hba_le)
  rw [hw_eq]
  exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using htot) (by decide : 0 < 1920)



private theorem isPers_eq_24k (b j t : ℕ) :
    isPersPR714Shape b j t = isPersPR714Shape2b b j t := by
  unfold isPersPR714Shape isPersPR714Shape2b maxPersistentB
  by_cases h1 : 1 ≤ t ∧ t ≤ 3 ∧ 3 * t ≤ j ∧ j ≤ 10
  · rcases h1 with ⟨ht1, ht3, h3t, hj10⟩
    have hj : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ht1, ht3, h3t]
  · have hf : (1 ≤ t && t ≤ 3 && 3 * t ≤ j && j ≤ 10) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [hf]

private theorem finset_sum_union_le_nat_24k {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

/-- General finrank cap for any submodule `V ≤ jetSubmodule24000 k` whose nonzero elements
    all have `L ≤ linWeight 1 5 9 (shape4 f)`. -/
private theorem finrank_sub_le_wCapCountN24k {k : Type*} [Field k]
    {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    (V : Submodule k (MvPolynomial (Fin 4) k))
    (hV_le : V ≤ jetSubmodule24000 k)
    {r W_lo : ℕ} (hr2 : 2 ≤ r)
    (hno_small : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → f ∈ V →
      (r * W_lo + 1) / 2 ≤ linWeight 1 5 9 (shape4 f)) :
    Module.finrank k ↥V ≤ wCapCountN24k wSub r W_lo := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  set L := (r * W_lo + 1) / 2
  have hL_eq : (if r == 1 then W_lo else (r * W_lo + 1) / 2) = L := by
    have : (r == 1) = false := beq_false_of_ne (by omega)
    rw [this]; rfl
  unfold wCapCountN24k; dsimp only; rw [hL_eq]
  by_cases hDw : B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < L
  · rw [ite_eq_left hDw]
    have hbot : V = ⊥ := by
      rw [eq_bot_iff]
      intro f hfV
      by_contra hf0
      have hLf := hno_small f hf0 hfV
      have hfj := hV_le hfV
      have hfb : (shape4 f).b ≤ B_MAX24000 := by
        simp only [shape4, MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).1
        have hg : (m.sum fun _ e => e) = m.weight gradeWeight := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four,
            Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
          simp [gradeWeight]
        rw [hg]; exact h1
      have hfj' : (shape4 f).j ≤ J_MAX24000 := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun m hm => ?_
        have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).2.1
        have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
          rw [Finsupp.weight_apply, Finsupp.weight_apply,
            Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp),
            Fin.sum_univ_four, Fin.sum_univ_four]
          simp only [oldWeight, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [ho]; exact h1
      have hft : (shape4 f).t ≤ T_MAX24000 := by
        simp only [shape4, MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfj hm).2.2.1
      unfold linWeight at hLf
      omega
    rw [hbot]; simp
  · rw [ite_eq_right hDw]
    set idx := min (L / WSUB_STEP24000) 11720
    set entry := wSubGet wSub idx
    by_cases hbox : entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L
    · rw [ite_eq_left hbox]
      have hdisj : V ⊓ jetBoxSubmodule24k k entry.1 entry.2.1 entry.2.2.1 = ⊥ := by
        rw [eq_bot_iff]
        intro f ⟨hfV, hfb⟩
        by_contra hf0
        have hLf := hno_small f hf0 hfV
        have hbox_f := mem_box4Submodule_iff.mp
          (jetBoxSubmodule24k_le_box4 entry.1 entry.2.1 entry.2.2.1 hfb)
        have hb_f := hbox_f.1; have hj_f := hbox_f.2.1; have ht_f := hbox_f.2.2
        unfold linWeight at hLf; omega
      have hgr := grassmann_inf_finrank
        (B₀ := jetSubmodule24000 k) (W := V)
        (B₂ := jetBoxSubmodule24k k entry.1 entry.2.1 entry.2.2.1)
        hV_le (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
      rw [hdisj, finrank_bot, add_zero, jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank] at hgr
      have hcard := hwSub idx (min_le_right _ _)
      have hS4 : S4_24000 = symCount24000 := by decide
      dsimp only [entry] at hgr hcard ⊢
      omega
    · rw [ite_eq_right hbox]
      exact (Submodule.finrank_mono hV_le).trans (le_of_eq jetSubmodule24000_finrank)

/-- Generic `checkBranch1Kill24kLoopF` accumulator soundness for any antitone family `f : ℕ → ℕ`. -/
private theorem checkBranch1Kill24kLoopF_antitone_le {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} {CW_kill : ℕ}
    (f : ℕ → ℕ) (hanti : ∀ a b, a ≤ b → f b ≤ f a)
    (hcap : ∀ r, 2 ≤ r → f r ≤ wCapCountN24kF wSubF r CW_kill) :
    ∀ fuel r0 acc, 2 ≤ r0 →
      (checkBranch1Kill24kLoopF wSubF CW_kill fuel r0 acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000, f r ≤
        (checkBranch1Kill24kLoopF wSubF CW_kill fuel r0 acc).1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkBranch1Kill24kLoopF] at h
  | succ m ih =>
    intro r0 acc hr0 hstop
    unfold checkBranch1Kill24kLoopF at hstop ⊢
    dsimp only at hstop ⊢
    have hwc := hcap r0 hr0
    split_ifs at hstop ⊢ with hwc0
    · have h0 : wCapCountN24kF wSubF r0 CW_kill = 0 := beq_iff_eq.mp hwc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000, f r = 0 :=
        Finset.sum_eq_zero fun r hr => by have := hanti r0 r (Finset.mem_Icc.mp hr).1; omega
      rw [hz, add_zero]
    · have hrec := ih (r0 + 1) (acc + wCapCountN24kF wSubF r0 CW_kill) (by omega) hstop
      by_cases hleM : r0 ≤ maxOrder24000
      · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        omega
      · have hemp : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        have hemp2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        rw [hemp2, Finset.sum_empty, add_zero] at hrec
        omega

/-- Branch 1 kill on `U_24000` (`shift = 1`, 69.76): if every nonzero `g ∈ ⋂_{i ∈ T} P i` has
    `554 ≤ linWeight 1 5 9 (shape4 g)`, then `∑_{r ∈ Icc 1 (M-1)} finrank < NEED_SHIFT1_6976`. -/
theorem branch1_kill_of_minW24k_shift1 {k ι : Type*} [Field k] [CharP k K1.p]
    (T : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k))
    (hP : ∀ i ∈ T, (P i).IsPrime) (hht : ∀ i ∈ T, (P i).height ≤ 2)
    (hmin : ∀ g : MvPolynomial (Fin 4) k, g ≠ 0 → (∀ i ∈ T, g ∈ P i) →
      554 ≤ linWeight 1 5 9 (shape4 g)) :
    ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r) <
      NEED_SHIFT1_6976 := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  let f : ℕ → ℕ := fun r => Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r)
  have hanti : ∀ a b, a ≤ b → f b ≤ f a := fun a b hab => by
    refine Submodule.finrank_mono (inf_le_inf_left _ fun q hq i hi => ?_)
    haveI := hP i hi
    exact Ideal.pow_le_pow_right hab (hq i hi)
  have hcap : ∀ r, 2 ≤ r → f r ≤ wCapCountN24kF wSubTree24k r 554 := fun r hr2 => by
    rw [wCapCountN24kF_eq]
    refine finrank_sub_le_wCapCountN24k (mkWSubTable_valid wSubTree24k_valid) _ inf_le_left hr2
      fun q hq0 hqmem => ?_
    have hr7 := r7_symbolic_power_weight_bound_K1p T P hP hht
      (W_b := 1) (W_j := 5) (W_t := 9) (C_W := 554) (r := r)
      (fun g hg hg0 => hmin g hg0 (fun i hi => Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg i) hi))
      hq0 hqmem.2
    omega
  have hchk := branch1_kill_554
  unfold checkBranch1Kill24kV4 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsum3 := checkBranch1Kill24kLoopF_antitone_le f hanti hcap 1500 3 0 (by omega) hchk.1
  rw [zero_add] at hsum3
  have hlt3 : ∑ r ∈ Finset.Icc 3 maxOrder24000, f r < NEED_EFF_SHIFT1 := hsum3.trans_lt hchk.2
  have h1 : f 1 ≤ S4_24000 := (Submodule.finrank_mono inf_le_left).trans (le_of_eq jetSubmodule24000_finrank)
  have h2 : f 2 ≤ S4_24000 := (Submodule.finrank_mono inf_le_left).trans (le_of_eq jetSubmodule24000_finrank)
  have hsp : Finset.Icc 1 maxOrder24000 = insert 1 (insert 2 (Finset.Icc 3 maxOrder24000)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp only [maxOrder24000]; omega
  have hlt1 : ∑ r ∈ Finset.Icc 1 maxOrder24000, f r < NEED_SHIFT1_6976 := by
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hneed : NEED_EFF_SHIFT1 + 2 * S4_24000 = NEED_SHIFT1_6976 := by decide
    omega
  exact (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))).trans_lt hlt1

/-- Monotonicity of `jetSubmodule24000 ⊓ symPowSubmodule` under subsetting `T' ⊆ T`. -/
private theorem hlayers24k_mono_subset {k ι : Type*} [Field k]
    {T' T : Finset ι} (hsub : T' ⊆ T)
    (P : ι → Ideal (MvPolynomial (Fin 4) k)) (hP : ∀ i ∈ T, (P i).IsPrime)
    {M N : ℕ}
    (hlayers : N ≤ ∑ r ∈ Finset.Icc 1 M,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r)) :
    N ≤ ∑ r ∈ Finset.Icc 1 M,
      Module.finrank k ↥(jetSubmodule24000 k ⊓
        symPowSubmodule T' P (fun i hi => hP i (hsub hi)) r) := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  refine hlayers.trans (Finset.sum_le_sum fun r _ => Submodule.finrank_mono ?_)
  exact inf_le_inf_left _ fun f hf i hi => hf i (hsub hi)

open scoped Classical in
/-- **Mixed Non-Persistent Induction on `U_24000` (`C_W ≤ 554`, `capW8000 554 = 27404`):**
    Works for ANY `T ⊆ T1.disjSum T2` as long as `T2` satisfies the `shift = 2` layer bound
    `hlayers_T2` (so it applies identically in BOTH Case A `T1 = ∅` AND Case B `T1 ≠ ∅`!). -/
theorem subcase2b_nonpers_cap_24k_mixed
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (T1 : Finset GenJets) (Γ₁ : GenJets → Finset K1.K)
    (hT1_irred : ∀ F ∈ T1, Irreducible F)
    (hT1_pers : ∀ F ∈ T1,
      let sh := shape4 F
      1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB sh.j)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    (hcard2 : ∀ ZP ∈ T2, 2 ≤ (Γ₂ ZP).card)
    (T : Finset (GenJets ⊕ Ideal GeoJets))
    (hT_sub : T ⊆ T1.disjSum T2)
    (hno_bad_pers : ∀ R : GenJets, Irreducible R →
      1 ≤ (shape4 R).t → (shape4 R).t ≤ 3 → 3 * (shape4 R).t ≤ (shape4 R).j →
      (shape4 R).j ≤ 10 → 1 ≤ (shape4 R).b → (shape4 R).b ≤ maxPersistentB (shape4 R).j →
      (∑ i ∈ T.filter (fun i => R ∈ Sum.elim (fun F => Ideal.span ({F} : Set GenJets))
          (fun ZP => ZP.comap genToGeo) i), (Sum.elim Γ₁ Γ₂ i).card) ≤
        capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT)
    (hlayers_T2 : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓
        symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
          (fun ZP hZP => by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r)) :
    ∀ C_W : ℕ, C_W ≤ 553 → ∀ T' : Finset (GenJets ⊕ Ideal GeoJets), T' ⊆ T →
      (∃ f : GenJets, f ≠ 0 ∧
        (∀ i ∈ T', f ∈ Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo) i) ∧
        linWeight 1 5 9 (shape4 f) ≤ C_W) →
      (∑ i ∈ T', (Sum.elim Γ₁ Γ₂ i).card) ≤ capW24k C_W * CAP_UNIT := by
  classical
  let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let Γ_of : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁ Γ₂
  have hP_all : ∀ i ∈ T, (P i).IsPrime := fun i hi => by
    rcases Finset.mem_disjSum.mp (hT_sub hi) with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
    · exact (Ideal.span_singleton_prime (hT1_irred F hF).ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hT1_irred F hF))
    · haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
  have hP2_full : ∀ ZP ∈ T2, (ZP.comap genToGeo).IsPrime := fun ZP hZP => by
    haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
  intro C_W
  induction C_W using Nat.strong_induction_on with
  | ind C_W ih =>
    intro hCW554 T' hT'sub hEx
    by_cases hT'emp : T' = ∅
    · subst hT'emp; simp
    have hT'ne : T'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT'emp
    let hasW (W : ℕ) : Prop :=
      ∃ f : GenJets, f ≠ 0 ∧ (∀ i ∈ T', f ∈ P i) ∧ linWeight 1 5 9 (shape4 f) = W
    have hexW : ∃ W, hasW W := by
      obtain ⟨f, hf0, hfmem, hfW⟩ := hEx; exact ⟨linWeight 1 5 9 (shape4 f), f, hf0, hfmem, rfl⟩
    set W_min := Nat.find hexW
    have hWmin_le : W_min ≤ C_W := by
      obtain ⟨f, hf0, hfmem, hfW⟩ := hEx
      exact (Nat.find_min' hexW ⟨f, hf0, hfmem, rfl⟩).trans hfW
    have hWmin_553 : W_min ≤ 553 := hWmin_le.trans hCW554
    obtain ⟨g0, hg0_ne, hg0_mem, hg0_W⟩ := Nat.find_spec hexW
    have hg0_W' : linWeight 1 5 9 (shape4 g0) = W_min := hg0_W
    have hg0_min : ∀ f : GenJets, f ≠ 0 → (∀ i ∈ T', f ∈ P i) →
        linWeight 1 5 9 (shape4 g0) ≤ linWeight 1 5 9 (shape4 f) := by
      intro f hf0 hfmem; rw [hg0_W']; exact Nat.find_min' hexW ⟨f, hf0, hfmem, rfl⟩
    have hg0_nu : ¬ IsUnit g0 := by
      intro hu
      obtain ⟨i₀, hi₀⟩ := hT'ne
      exact (hP_all i₀ (hT'sub hi₀)).ne_top ((P i₀).eq_top_of_isUnit_mem (hg0_mem i₀ hi₀) hu)
    by_cases hg0_irr : Irreducible g0
    · have hcap_mono : capW24k W_min * CAP_UNIT ≤ capW24k C_W * CAP_UNIT :=
        Nat.mul_le_mul_right _ (capW24k_mono hWmin_le)
      by_cases hhas1 : ∃ F : GenJets, Sum.inl F ∈ T'
      · obtain ⟨F, hFT'⟩ := hhas1
        have hFT1 : F ∈ T1 := by
          rcases Finset.mem_disjSum.mp (hT_sub (hT'sub hFT')) with ⟨F', hF', hEq⟩ | ⟨_, _, hEq⟩
          · cases hEq; exact hF'
          · cases hEq
        have hFdvd : F ∣ g0 := Ideal.mem_span_singleton.mp (hg0_mem (Sum.inl F) hFT')
        have hass : Associated F g0 := associated_of_dvd_dvd hFdvd ((hT1_irred F hFT1).dvd_symm hg0_irr hFdvd)
        have hsh : shape4 F = shape4 g0 := shape4_of_associated hass
        have hFp := hT1_pers F hFT1
        rw [hsh] at hFp
        have hnb := hno_bad_pers g0 hg0_irr hFp.1 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 hFp.2.2.2.2.1 hFp.2.2.2.2.2
        have hfilt_sub : T' ⊆ T.filter (fun i => g0 ∈ P i) := fun i hi =>
          Finset.mem_filter.mpr ⟨hT'sub hi, hg0_mem i hi⟩
        rw [hg0_W', capW8000_eq_capW24k_of_le_88 (by rw [← hg0_W']; unfold linWeight; simp only [one_mul]; exact pers_W_le_88 hFp.2.1 hFp.2.2.2.1 hFp.2.2.2.2.2)] at hnb
        exact ((Finset.sum_le_sum_of_subset hfilt_sub).trans hnb).trans hcap_mono
      · push_neg at hhas1
        let T'2 : Finset (Ideal GeoJets) := T2.filter fun ZP => Sum.inr ZP ∈ T'
        have hT'2_bij : (∑ i ∈ T', (Γ_of i).card) = ∑ ZP ∈ T'2, (Γ₂ ZP).card := by
          symm
          refine Finset.sum_nbij Sum.inr (fun ZP hZ => (Finset.mem_filter.mp hZ).2)
            (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
          intro i hi
          rcases Finset.mem_disjSum.mp (hT_sub (hT'sub hi)) with ⟨F, _, rfl⟩ | ⟨ZP, hZP, rfl⟩
          · exact absurd hi (hhas1 F)
          · exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP, hi⟩, rfl⟩
        have hmem2 : ∀ ZP ∈ T'2, g0 ∈ ZP.comap genToGeo := fun ZP hZ =>
          hg0_mem (Sum.inr ZP) (Finset.mem_filter.mp hZ).2
        have hT'2_sub : T'2 ⊆ T2 := Finset.filter_subset _ _
        by_cases ht0 : (shape4 g0).t = 0
        · have hr3 := row3_g0_bound_24k hm T'2 Γ₂ (fun ZP hZ => hgood ZP (hT'2_sub hZ))
            (fun ZP hZ => hcard2 ZP (hT'2_sub hZ)) g0 hg0_irr ht0 hmem2 (by omega)
          rw [hT'2_bij]
          rw [hg0_W'] at hr3
          exact hr3.trans hcap_mono
        · have ht1 : 1 ≤ (shape4 g0).t := Nat.pos_of_ne_zero ht0
          have ht_lt : (shape4 g0).t < K1.p := by
            have : 9 * (shape4 g0).t ≤ W_min := by have := hg0_W'; unfold linWeight at this; omega
            have : 560 < K1.p := by decide
            omega
          have hnoncyl_T' : ∀ i ∈ T', ∀ f ∈ P i, f ≠ 0 → 2 ≤ (shape4 f).j ∧ 1 ≤ (shape4 f).b := by
            intro i hi f hf hf0
            rcases Finset.mem_disjSum.mp (hT_sub (hT'sub hi)) with ⟨F, _, rfl⟩ | ⟨ZP, hZP, rfl⟩
            · exact absurd hi (hhas1 F)
            · have gs := hgood ZP hZP
              haveI := gs.hZ_prime
              obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := Finset.one_lt_card.mp
                (show 1 < (Γ₂ ZP).card by have := hcard2 ZP hZP; omega)
              exact hnoncyl_of_invariant hm gs.hZ_ht gs.hF_mem gs.hF_sep gs.hF_inv
                ⟨γ₁, gs.hΓ_sub hγ₁, γ₂, gs.hΓ_sub hγ₂, hne, gs.hΓ_on γ₁ hγ₁, gs.hΓ_on γ₂ hγ₂⟩ f hf hf0
          by_cases hpers_b : isPersPR714Shape2b (shape4 g0).b (shape4 g0).j (shape4 g0).t = true
          · have h3tj : 3 * (shape4 g0).t ≤ (shape4 g0).j := shape4_three_t_le_j g0
            have hb1 : 1 ≤ (shape4 g0).b := by
              obtain ⟨i₀, hi₀⟩ := hT'ne
              exact (hnoncyl_T' i₀ hi₀ g0 (hg0_mem i₀ hi₀) hg0_ne).2
            have hp_parts : (shape4 g0).t ≤ 3 ∧ (shape4 g0).j ≤ 10 ∧
                (shape4 g0).b ≤ maxPersistentB (shape4 g0).j := by
              unfold isPersPR714Shape2b at hpers_b
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpers_b
              exact ⟨hpers_b.1.1.1.2, hpers_b.1.2, hpers_b.2⟩
            have hnb := hno_bad_pers g0 hg0_irr ht1 hp_parts.1 h3tj hp_parts.2.1 hb1 hp_parts.2.2
            have hfilt_sub : T' ⊆ T.filter (fun i => g0 ∈ P i) := fun i hi =>
              Finset.mem_filter.mpr ⟨hT'sub hi, hg0_mem i hi⟩
            rw [hg0_W', capW8000_eq_capW24k_of_le_88 (by rw [← hg0_W']; unfold linWeight; simp only [one_mul]; exact pers_W_le_88 hp_parts.1 hp_parts.2.1 hp_parts.2.2)] at hnb
            exact ((Finset.sum_le_sum_of_subset hfilt_sub).trans hnb).trans hcap_mono
          · have hnotpers : isPersPR714Shape (shape4 g0).b (shape4 g0).j (shape4 g0).t = false := by
              rw [isPers_eq_24k]; exact Bool.eq_false_iff.mpr hpers_b
            by_contra hgt; push_neg at hgt
            have hM : capW24k (linWeight 1 5 9 (shape4 g0)) * CAP_UNIT ≤ ∑ ZP ∈ T'2, (Γ₂ ZP).card := by
              rw [← hT'2_bij, hg0_W]; exact hcap_mono.trans hgt.le
            have hP2_all : ∀ ZP ∈ T'2, (ZP.comap genToGeo).IsPrime := fun ZP hZ => hP2_full ZP (hT'2_sub hZ)
            have hht2_eq : ∀ ZP ∈ T'2, (ZP.comap genToGeo).height = 2 := fun ZP hZ =>
              (height_comap_genToGeo_eq (hgood ZP (hT'2_sub hZ)).hZ_prime).trans (hgood ZP (hT'2_sub hZ)).hZ_ht
            have hg0_min2 : ∀ f : GenJets, f ≠ 0 → (∀ ZP ∈ T'2, f ∈ ZP.comap genToGeo) →
                linWeight 1 5 9 (shape4 g0) ≤ linWeight 1 5 9 (shape4 f) := by
              intro f hf0 hfmem
              refine hg0_min f hf0 fun i hi => ?_
              rcases Finset.mem_disjSum.mp (hT_sub (hT'sub hi)) with ⟨F, _, rfl⟩ | ⟨ZP, hZP, rfl⟩
              · exact absurd hi (hhas1 F)
              · exact hfmem ZP (Finset.mem_filter.mpr ⟨hZP, hi⟩)
            let ctx : Subcase2bCtx GenericField (Ideal GeoJets) := {
              T := T'2
              P := fun ZP => ZP.comap genToGeo
              w := fun ZP => (Γ₂ ZP).card
              vP := fun ZP f => orderAtPrimeGen0 (ZP.comap genToGeo) f
              hP := hP2_all
              hht := fun ZP hZ => (hht2_eq ZP hZ).le
              hnoncyl := fun ZP hZ f hf hf0 =>
                hnoncyl_T' (Sum.inr ZP) (Finset.mem_filter.mp hZ).2 f hf hf0
              vP_zero_of_not_mem := fun ZP hZ f hf => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_zero_of_not_mem _ hf
              vP_pos_of_mem := fun ZP hZ f hf hf0 => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ hf hf0
              vP_mem_symPow := fun ZP hZ f => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_mem_symPow _ f
              vP_ge_of_mem_symPow := fun ZP hZ r f hf0 hsym => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_ge_of_mem_symPow _ r f hf0 hsym
              vP_mul := fun ZP hZ f₁ f₂ hf₁ hf₂ => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
                exact orderAtPrimeGen_mul _ (hht2_eq ZP hZ) hf₁ hf₂
              vP_row3_le_one := fun ZP hZ q hq hqt => by
                haveI := hP2_all ZP hZ
                have gs := hgood ZP (hT'2_sub hZ)
                rw [orderAtPrimeGen0_of_isPrime]
                have hFP : toGen gs.F ∈ ZP.comap genToGeo := by
                  change genToGeo (toGen gs.F) ∈ ZP
                  rw [show genToGeo (toGen gs.F) = toGeneric gs.F from MvPolynomial.map_map _ _ gs.F]
                  exact gs.hF_mem
                have hsepFP : toGen (separant gs.F) ∉ ZP.comap genToGeo := by
                  change genToGeo (toGen (separant gs.F)) ∉ ZP
                  rw [show genToGeo (toGen (separant gs.F)) = toGeneric (separant gs.F) from
                    MvPolynomial.map_map _ _ (separant gs.F)]
                  exact gs.hF_sep
                exact orderAtPrimeGen_row3_le_one (hht2_eq ZP hZ) hFP hsepFP hq hqt
              vP_deriv3 := fun ZP hZ f hf0 hpd => by
                haveI := hP2_all ZP hZ
                rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
                exact orderAtPrimeGen_pderiv_ge _ 3 hf0 hpd
              bent_bound := fun g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel =>
                bent_mixed_weighted_77 hm T'2 Γ₂ (fun ZP hZ => hgood ZP (hT'2_sub hZ))
                  g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
              g0 := g0
              hg0_irred := hg0_irr
              hg0_t_pos := ht1
              hg0_t_lt := ht_lt
              hg0_mem := hmem2
              hg0_min := hg0_min2
              ih_cap := fun T'' hT'' C_W' hlt hEx' => by
                have hlt' : C_W' < C_W := by omega
                let T''_sum : Finset (GenJets ⊕ Ideal GeoJets) := T''.image Sum.inr
                have hsub_sum : T''_sum ⊆ T := by
                  intro i hi
                  obtain ⟨ZP, hZP, rfl⟩ := Finset.mem_image.mp hi
                  exact hT'sub (Finset.mem_filter.mp (hT'' hZP)).2
                have hEx_sum : ∃ f : GenJets, f ≠ 0 ∧ (∀ i ∈ T''_sum, f ∈ P i) ∧
                    linWeight 1 5 9 (shape4 f) ≤ C_W' := by
                  obtain ⟨f, hf0, hfmem, hfW⟩ := hEx'
                  refine ⟨f, hf0, fun i hi => ?_, hfW⟩
                  obtain ⟨ZP, hZP, rfl⟩ := Finset.mem_image.mp hi
                  exact hfmem ZP hZP
                have hle := ih C_W' hlt' (hlt'.le.trans hCW554) T''_sum hsub_sum hEx_sum
                have hsum_eq : (∑ i ∈ T''_sum, (Γ_of i).card) = ∑ ZP ∈ T'', (Γ₂ ZP).card := by
                  rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]; rfl
                exact (hsum_eq ▸ hle).trans (Nat.mul_le_mul_right _ (capW24k_le_capW8000 C_W'))
            }
            have hbent_sub : ∀ (T'' : Finset (Ideal GeoJets)), T'' ⊆ ctx.T →
                ∀ (g0_box : Shape) (g : GenJets),
                Irreducible g → 1 ≤ (shape4 g).t → (shape4 g).t < K1.p →
                (∀ i ∈ T'', g ∈ ctx.P i) → InBox (shape4 g) g0_box →
                g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
                ∀ f₁ f₂ : GenJets, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
                  1920 * (∑ i ∈ T'', ctx.vP i f₁ * ctx.vP i f₂ * ctx.w i) ≤
                    B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)) :=
              fun T'' hT'' g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel =>
                bent_mixed_weighted_77 hm T'' Γ₂ (fun ZP hZ => hgood ZP (hT'2_sub (hT'' hZ)))
                  g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
            have hM24k : capW24k ctx.CW * CAP_UNIT ≤ ctx.M := hM
            have hlt_lay := subcase2b_kill_nonpers_24k_6976 ctx hbent_sub ht1 hnotpers hM24k
              (Nat.sub_le maxOrder24000 1)
            have hge_lay := hlayers24k_mono_subset hT'2_sub (fun ZP => ZP.comap genToGeo) hP2_full hlayers_T2
            exact absurd hlt_lay (not_lt.mpr hge_lay)
    · -- Reducible `g0 = a * b` → split `T' ⊆ Ta ∪ Tb` + `capW8000_superadd`!
      rw [irreducible_iff] at hg0_irr; push_neg at hg0_irr
      obtain ⟨a, b, hgab, ha_nu, hb_nu⟩ := hg0_irr hg0_nu
      have ha0 : a ≠ 0 := fun h => hg0_ne (by rw [hgab, h, zero_mul])
      have hb0 : b ≠ 0 := fun h => hg0_ne (by rw [hgab, h, mul_zero])
      have hba_pos : 1 ≤ (shape4 a).b := by
        by_contra h0; push_neg at h0
        have htd0 : a.totalDegree = 0 := by change (shape4 a).b = 0; omega
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at htd0
        apply ha_nu; rw [htd0]
        have hc0 : a.coeff 0 ≠ 0 := fun hc => ha0 (by rw [htd0, hc, map_zero])
        exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      have hbb_pos : 1 ≤ (shape4 b).b := by
        by_contra h0; push_neg at h0
        have htd0 : b.totalDegree = 0 := by change (shape4 b).b = 0; omega
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at htd0
        apply hb_nu; rw [htd0]
        have hc0 : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [htd0, hc, map_zero])
        exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      set Wa := linWeight 1 5 9 (shape4 a)
      set Wb := linWeight 1 5 9 (shape4 b)
      have hWa_pos : 1 ≤ Wa := by unfold Wa linWeight; omega
      have hWb_pos : 1 ≤ Wb := by unfold Wb linWeight; omega
      have hWsum : Wa + Wb = W_min := by
        have hmul := shape4_mul_eq (k := GenericField) ha0 hb0
        have hW0 : linWeight 1 5 9 (shape4 (a * b)) = W_min := hgab ▸ hg0_W'
        unfold Wa Wb linWeight; unfold linWeight at hW0; omega
      let Ta := T'.filter fun i => a ∈ P i
      let Tb := T'.filter fun i => b ∈ P i
      have hcov : T' ⊆ Ta ∪ Tb := by
        intro i hi
        have habi : a * b ∈ P i := hgab ▸ hg0_mem i hi
        rcases (hP_all i (hT'sub hi)).mem_or_mem habi with haP | hbP
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, haP⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hbP⟩)
      have hTa_le := ih Wa (by omega) (by omega) Ta ((Finset.filter_subset _ _).trans hT'sub)
        ⟨a, ha0, fun i hi => (Finset.mem_filter.mp hi).2, le_rfl⟩
      have hTb_le := ih Wb (by omega) (by omega) Tb ((Finset.filter_subset _ _).trans hT'sub)
        ⟨b, hb0, fun i hi => (Finset.mem_filter.mp hi).2, le_rfl⟩
      have hsum_le : (∑ i ∈ T', (Γ_of i).card) ≤ (∑ i ∈ Ta, (Γ_of i).card) + ∑ i ∈ Tb, (Γ_of i).card :=
        (Finset.sum_le_sum_of_subset hcov).trans (finset_sum_union_le_nat_24k Ta Tb _)
      by_cases hTa_e : Ta = ∅
      · rw [hTa_e, Finset.sum_empty, zero_add] at hsum_le
        exact (hsum_le.trans hTb_le).trans (Nat.mul_le_mul_right _ (capW24k_mono (by omega)))
      · by_cases hTb_e : Tb = ∅
        · rw [hTb_e, Finset.sum_empty, add_zero] at hsum_le
          exact (hsum_le.trans hTa_le).trans (Nat.mul_le_mul_right _ (capW24k_mono (by omega)))
        · have hW_ge11 : ∀ (q : GenJets) (hq0 : q ≠ 0) (i : GenJets ⊕ Ideal GeoJets), i ∈ T' → q ∈ P i →
              11 ≤ linWeight 1 5 9 (shape4 q) := by
            intro q hq0 i hi hqP
            rcases Finset.mem_disjSum.mp (hT_sub (hT'sub hi)) with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
            · have hFd : F ∣ q := Ideal.mem_span_singleton.mp hqP
              obtain ⟨u, hu⟩ := hFd
              have hu0 : u ≠ 0 := fun h => hq0 (by rw [hu, h, mul_zero])
              have hmul := shape4_mul_eq (k := GenericField) (hT1_irred F hF).ne_zero hu0
              rw [← hu] at hmul
              have hFp := hT1_pers F hF
              unfold linWeight; omega
            · have gs := hgood ZP hZP
              haveI := gs.hZ_prime
              obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := Finset.one_lt_card.mp
                (show 1 < (Γ₂ ZP).card by have := hcard2 ZP hZP; omega)
              have hnc := hnoncyl_of_invariant hm gs.hZ_ht gs.hF_mem gs.hF_sep gs.hF_inv
                ⟨γ₁, gs.hΓ_sub hγ₁, γ₂, gs.hΓ_sub hγ₂, hne, gs.hΓ_on γ₁ hγ₁, gs.hΓ_on γ₂ hγ₂⟩ q hqP hq0
              unfold linWeight; omega
          obtain ⟨ia, hia⟩ := Finset.nonempty_iff_ne_empty.mpr hTa_e
          obtain ⟨ib, hib⟩ := Finset.nonempty_iff_ne_empty.mpr hTb_e
          have hWa11 : 11 ≤ Wa := hW_ge11 a ha0 ia (Finset.mem_filter.mp hia).1 (Finset.mem_filter.mp hia).2
          have hWb11 : 11 ≤ Wb := hW_ge11 b hb0 ib (Finset.mem_filter.mp hib).1 (Finset.mem_filter.mp hib).2
          have hsup := capW24k_superadd Wa Wb hWa11 hWb11 (by omega)
          have hmono : capW24k (Wa + Wb) * CAP_UNIT ≤ capW24k C_W * CAP_UNIT :=
            Nat.mul_le_mul_right _ (capW24k_mono (by omega))
          calc (∑ i ∈ T', (Γ_of i).card)
              ≤ capW24k Wa * CAP_UNIT + capW24k Wb * CAP_UNIT := hsum_le.trans (Nat.add_le_add hTa_le hTb_le)
            _ = (capW24k Wa + capW24k Wb) * CAP_UNIT := (Nat.add_mul _ _ _).symm
            _ ≤ capW24k (Wa + Wb) * CAP_UNIT := Nat.mul_le_mul_right _ hsup
            _ ≤ capW24k C_W * CAP_UNIT := hmono

open scoped Classical in
/-- Shared `badR` construction and `pers_bad` infrastructure for `T = T1.disjSum T2`. -/
private theorem mixed_pool_24k_core
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, K1_13.atJet E.common (K1_13.extend (s γ)) = 0 ∨
      K1_13.OrderAt E.residual (K1_13.extend (s γ)) 18873)
    (T1 : Finset GenJets) (Γ₁ : GenJets → Finset K1.K)
    (hT1_irred : ∀ F ∈ T1, Irreducible F)
    (hT1_pers : ∀ F ∈ T1,
      let sh := shape4 F
      1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB sh.j)
    (hT1_sub : ∀ F ∈ T1, Γ₁ F ⊆ Γ)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    (hcard2 : ∀ ZP ∈ T2, 2 ≤ (Γ₂ ZP).card)
    (hdisj : ((T1.disjSum T2 : Finset (GenJets ⊕ Ideal GeoJets)) :
      Set (GenJets ⊕ Ideal GeoJets)).PairwiseDisjoint (Sum.elim Γ₁ Γ₂))
    (hbad_pers_on : ∀ R_row : Row 4, Irreducible R_row →
      isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true →
      capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
        ∑ i ∈ (T1.disjSum T2).filter (fun i => toGen R_row ∈ Sum.elim
          (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo) i),
          (Sum.elim Γ₁ Γ₂ i).card →
      (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
        ∀ i ∈ T1.disjSum T2,
          toGen R_row ∈ Sum.elim (fun F => Ideal.span ({F} : Set GenJets))
            (fun ZP => ZP.comap genToGeo) i →
          ∀ γ ∈ Sum.elim Γ₁ Γ₂ i, K1_13.OnFactor R_row (extend (s γ)))
    (hlayers_T2 : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓
        symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
          (fun ZP hZP => by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r)) :
    let T := T1.disjSum T2
    let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
      Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
    let Γ_of : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁ Γ₂
    (∀ R : GenJets, Irreducible R →
      1 ≤ (shape4 R).t → (shape4 R).t ≤ 3 → 3 * (shape4 R).t ≤ (shape4 R).j →
      (shape4 R).j ≤ 10 → 1 ≤ (shape4 R).b → (shape4 R).b ≤ maxPersistentB (shape4 R).j →
      (∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card) ≤
        capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT) ∨
    (∃ (badR : List GenJets),
      badR ≠ [] ∧
      (∀ R ∈ badR, Irreducible R) ∧
      badR.Pairwise (fun R₁ R₂ => ¬ Associated R₁ R₂) ∧
      (∀ R ∈ badR,
        let sh := shape4 R
        1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB sh.j) ∧
      (∀ R ∈ badR, capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT <
        ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card) ∧
      (∀ R ∈ badR, ∃ kf : Fin 4,
        ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card ≤
          totalPrice78 kf (shape4 R).b (shape4 R).j (shape4 R).t) ∧
      (∀ (W_cut : ℕ), 1 ≤ W_cut → W_cut ≤ 554 →
        capW8000 (W_cut - 1) * CAP_UNIT <
          ∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), (Γ_of i).card →
        ∀ g : GenJets, g ≠ 0 →
          (∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), g ∈ P i) →
          W_cut ≤ linWeight 1 5 9 (shape4 g)) ∧
      (∑ i ∈ T, (Γ_of i).card) ≤
        (∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), (Γ_of i).card) +
          (badR.map fun R => ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card).sum) := by
  classical
  dsimp only
  let T := T1.disjSum T2
  let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let Γ_of : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁ Γ₂
  have hP : ∀ i ∈ T, (P i).IsPrime := fun i hi => by
    rcases Finset.mem_disjSum.mp hi with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
    · exact (Ideal.span_singleton_prime (hT1_irred F hF).ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hT1_irred F hF))
    · haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
  have hbent_mixed : ∀ (T' : Finset (GenJets ⊕ Ideal GeoJets)), T' ⊆ T →
      ∀ (g0_box : Shape) (g : GenJets),
      Irreducible g → 1 ≤ (shape4 g).t → (shape4 g).t < K1.p →
      (∀ i ∈ T', g ∈ P i) → InBox (shape4 g) g0_box →
      g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
      ∀ f₁ f₂ : GenJets, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
        1920 * (∑ i ∈ T', orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card) ≤
          B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)) := by
    intro T' hT' g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
    let S2 : Finset (Ideal GeoJets) := T2.filter fun ZP => Sum.inr ZP ∈ T'
    have hsum_eq : (∑ i ∈ T', orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card) =
        ∑ ZP ∈ S2, orderAtPrimeGen0 (ZP.comap genToGeo) f₁ *
          orderAtPrimeGen0 (ZP.comap genToGeo) f₂ * (Γ₂ ZP).card := by
      have hfilt : (∑ i ∈ T', orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card) =
          ∑ i ∈ T'.filter (fun i => ∃ ZP, i = Sum.inr ZP),
            orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
        rcases Finset.mem_disjSum.mp (hT' hi) with ⟨F, hF, rfl⟩ | ⟨ZP, _, rfl⟩
        · haveI hPF : (Ideal.span ({F} : Set GenJets)).IsPrime := hP (Sum.inl F) (hT' hi)
          by_cases h1 : f₁ ∈ Ideal.span ({F} : Set GenJets)
          · have h2 : f₂ ∉ Ideal.span ({F} : Set GenJets) := fun h2 =>
              (hT1_irred F hF).not_isUnit (hrel (Ideal.mem_span_singleton.mp h1) (Ideal.mem_span_singleton.mp h2))
            change orderAtPrimeGen0 (Ideal.span ({F} : Set GenJets)) f₁ *
              orderAtPrimeGen0 (Ideal.span ({F} : Set GenJets)) f₂ * _ = 0
            rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime,
              orderAtPrimeGen_zero_of_not_mem _ h2, mul_zero, zero_mul]
          · change orderAtPrimeGen0 (Ideal.span ({F} : Set GenJets)) f₁ *
              orderAtPrimeGen0 (Ideal.span ({F} : Set GenJets)) f₂ * _ = 0
            rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime,
              orderAtPrimeGen_zero_of_not_mem _ h1, zero_mul, zero_mul]
        · exact absurd (Finset.mem_filter.mpr ⟨hi, ZP, rfl⟩) hnot
      rw [hfilt]; symm
      refine Finset.sum_nbij Sum.inr (fun ZP hZ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hZ).2, ZP, rfl⟩)
        (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
      intro i hi
      obtain ⟨hiT', ZP, rfl⟩ := Finset.mem_filter.mp hi
      have hZP2 : ZP ∈ T2 := by
        rcases Finset.mem_disjSum.mp (hT' hiT') with ⟨_, _, hEq⟩ | ⟨ZP', hZP', hEq⟩
        · cases hEq
        · cases hEq; exact hZP'
      exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP2, hiT'⟩, rfl⟩
    rw [hsum_eq]
    exact bent_mixed_weighted_77 hm S2 Γ₂ (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ hZ))
      g0_box g hg_irr hg_t1 hg_tlt (fun ZP hZ => hg_mem (Sum.inr ZP) (Finset.mem_filter.mp hZ).2)
      hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
  let IsBadPers (R : GenJets) : Prop :=
    Irreducible R ∧
    (let sh := shape4 R;
      1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB sh.j) ∧
    capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT <
      ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card
  have huniq : ∀ R₁ R₂ : GenJets, IsBadPers R₁ → IsBadPers R₂ →
      T.filter (fun i => R₁ ∈ P i) = T.filter (fun i => R₂ ∈ P i) → Associated R₁ R₂ := by
    intro R₁ R₂ ⟨hI1, hS1, hM1⟩ ⟨hI2, hS2, hM2⟩ hEq
    by_contra hna
    have hrel : IsRelPrime R₁ R₂ := hI1.isRelPrime_iff_not_dvd.mpr fun hdvd =>
      hna (associated_of_dvd_dvd hdvd (hI1.dvd_symm hI2 hdvd))
    set S := T.filter fun i => R₁ ∈ P i
    have hR1_S : ∀ i ∈ S, R₁ ∈ P i := fun i hi => (Finset.mem_filter.mp hi).2
    have hR2_S : ∀ i ∈ S, R₂ ∈ P i := fun i hi =>
      (Finset.mem_filter.mp (show i ∈ T.filter (fun i => R₂ ∈ P i) from hEq ▸ hi)).2
    have hge_of : ∀ (A B : GenJets) (hIA : Irreducible A) (hIB : Irreducible B)
        (hSA : 1 ≤ (shape4 A).t ∧ (shape4 A).t ≤ 3 ∧ 3 * (shape4 A).t ≤ (shape4 A).j ∧
          (shape4 A).j ≤ 10 ∧ 1 ≤ (shape4 A).b ∧ (shape4 A).b ≤ maxPersistentB (shape4 A).j)
        (hSB : 1 ≤ (shape4 B).t ∧ (shape4 B).t ≤ 3 ∧ 3 * (shape4 B).t ≤ (shape4 B).j ∧
          (shape4 B).j ≤ 10 ∧ 1 ≤ (shape4 B).b ∧ (shape4 B).b ≤ maxPersistentB (shape4 B).j)
        (hA_S : ∀ i ∈ S, A ∈ P i) (hB_S : ∀ i ∈ S, B ∈ P i) (hrelAB : IsRelPrime A B)
        (hMB : capW8000 (linWeight 1 5 9 (shape4 B)) * CAP_UNIT < ∑ i ∈ S, (Γ_of i).card)
        (hle : linWeight 1 5 9 (shape4 A) ≤ linWeight 1 5 9 (shape4 B)), False := by
      intro A B hIA hIB hSA hSB hA_S hB_S hrelAB hMB hle
      have hba := pers_pair_ba_le hSA hSB hle
      have hsum_le (f₁ f₂ : GenJets) (hf₁0 : f₁ ≠ 0) (hf₂0 : f₂ ≠ 0)
          (hf₁ : ∀ i ∈ S, f₁ ∈ P i) (hf₂ : ∀ i ∈ S, f₂ ∈ P i) :
          (∑ i ∈ S, (Γ_of i).card) ≤
            ∑ i ∈ S, orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card := by
        refine Finset.sum_le_sum fun i hi => ?_
        haveI := hP i (Finset.filter_subset _ _ hi)
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        have hm1 : 1 ≤ orderAtPrimeGen (P i) f₁ * orderAtPrimeGen (P i) f₂ :=
          Nat.mul_pos (orderAtPrimeGen_pos_of_mem (P i) (hf₁ i hi) hf₁0)
            (orderAtPrimeGen_pos_of_mem (P i) (hf₂ i hi) hf₂0)
        calc (Γ_of i).card = 1 * (Γ_of i).card := (one_mul _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ hm1
      rcases hba with ⟨gB, hbox, hjb, ht1, h3t, hle_ba⟩ | ⟨gB, hbox, hjb, ht1, h3t, hle_ba⟩
      · have hbent := hbent_mixed S (Finset.filter_subset _ _) gB A hIA hSA.1
          (hSA.2.1.trans_lt (by decide)) hA_S hbox hjb ht1 h3t A B hIA.ne_zero hIB.ne_zero hrelAB
        have htot := ((Nat.mul_le_mul_left 1920 (hsum_le A B hIA.ne_zero hIB.ne_zero hA_S hB_S)).trans hbent).trans hle_ba
        have hfin : (∑ i ∈ S, (Γ_of i).card) ≤ capW8000 (linWeight 1 5 9 (shape4 B)) * CAP_UNIT :=
          Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using htot) (by decide : 0 < 1920)
        omega
      · have hbent := hbent_mixed S (Finset.filter_subset _ _) gB B hIB hSB.1
          (hSB.2.1.trans_lt (by decide)) hB_S hbox hjb ht1 h3t B A hIB.ne_zero hIA.ne_zero hrelAB.symm
        have htot := ((Nat.mul_le_mul_left 1920 (hsum_le B A hIB.ne_zero hIA.ne_zero hB_S hA_S)).trans hbent).trans hle_ba
        have hfin : (∑ i ∈ S, (Γ_of i).card) ≤ capW8000 (linWeight 1 5 9 (shape4 B)) * CAP_UNIT :=
          Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using htot) (by decide : 0 < 1920)
        omega
    by_cases hle : linWeight 1 5 9 (shape4 R₁) ≤ linWeight 1 5 9 (shape4 R₂)
    · exact hge_of R₁ R₂ hI1 hI2 hS1 hS2 hR1_S hR2_S hrel (hEq ▸ hM2) hle
    · exact hge_of R₂ R₁ hI2 hI1 hS2 hS1 hR2_S hR1_S hrel.symm hM1 (by omega)
  let activeSets : Finset (Finset (GenJets ⊕ Ideal GeoJets)) :=
    T.powerset.filter fun S => ∃ R : GenJets, IsBadPers R ∧ T.filter (fun i => R ∈ P i) = S
  let pickR (S : Finset (GenJets ⊕ Ideal GeoJets)) : GenJets :=
    if h : ∃ R : GenJets, IsBadPers R ∧ T.filter (fun i => R ∈ P i) = S then Classical.choose h else 0
  let badR : List GenJets := activeSets.toList.map pickR
  have hbad_mem_spec : ∀ R ∈ badR, IsBadPers R := by
    intro R hR
    obtain ⟨S, hS_mem, rfl⟩ := List.mem_map.mp hR
    have hex := (Finset.mem_filter.mp (Finset.mem_toList.mp hS_mem)).2
    simp only [pickR, dif_pos hex]; exact (Classical.choose_spec hex).1
  have hbad_cover : ∀ R : GenJets, IsBadPers R → ∃ R' ∈ badR, Associated R R' := by
    intro R hR
    let S := T.filter fun i => R ∈ P i
    have hS_act : S ∈ activeSets := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), R, hR, rfl⟩
    have hex : ∃ R' : GenJets, IsBadPers R' ∧ T.filter (fun i => R' ∈ P i) = S := ⟨R, hR, rfl⟩
    refine ⟨pickR S, List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS_act, rfl⟩, ?_⟩
    have hspec := Classical.choose_spec hex
    simp only [pickR, dif_pos hex]
    exact huniq R (Classical.choose hex) hR hspec.1 hspec.2.symm
  have hbad_pw : badR.Pairwise (fun R₁ R₂ => ¬ Associated R₁ R₂) := by
    rw [List.pairwise_map]
    refine (activeSets.nodup_toList).imp_of_mem fun {S₁ S₂} hS₁ hS₂ hne hass => ?_
    have hex₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hS₁)).2
    have hex₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hS₂)).2
    simp only [pickR, dif_pos hex₁, dif_pos hex₂] at hass
    have hS_eq : T.filter (fun i => Classical.choose hex₁ ∈ P i) =
        T.filter (fun i => Classical.choose hex₂ ∈ P i) := by
      ext i; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
      obtain ⟨u, hu⟩ := hass
      constructor
      · intro h1; rw [← hu]; exact (P i).mul_mem_right _ h1
      · intro h2
        have h3 : Classical.choose hex₁ = Classical.choose hex₂ * (u⁻¹ : GenJetsˣ) := by
          rw [← hu, mul_assoc, Units.mul_inv, mul_one]
        rw [h3]; exact (P i).mul_mem_right _ h2
    rw [(Classical.choose_spec hex₁).2, (Classical.choose_spec hex₂).2] at hS_eq
    exact hne hS_eq
  by_cases hbad_empty : badR = []
  · left
    intro R hI ht1 ht3 h3t hj10 hb1 hbm
    by_contra hgt; push_neg at hgt
    obtain ⟨R', hR', _⟩ := hbad_cover R ⟨hI, ⟨ht1, ht3, h3t, hj10, hb1, hbm⟩, hgt⟩
    rw [hbad_empty] at hR'; simp at hR'
  · right
    let T_good := T.filter fun i => ∀ R ∈ badR, R ∉ P i
    have hno_bad_good : ∀ R : GenJets, Irreducible R →
        1 ≤ (shape4 R).t → (shape4 R).t ≤ 3 → 3 * (shape4 R).t ≤ (shape4 R).j →
        (shape4 R).j ≤ 10 → 1 ≤ (shape4 R).b → (shape4 R).b ≤ maxPersistentB (shape4 R).j →
        (∑ i ∈ T_good.filter (fun i => R ∈ P i), (Γ_of i).card) ≤
          capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT := by
      intro R hI ht1 ht3 h3t hj10 hb1 hbm
      by_contra hgt; push_neg at hgt
      have hsub_f : T_good.filter (fun i => R ∈ P i) ⊆ T.filter (fun i => R ∈ P i) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have hgt_T : capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT <
          ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card :=
        lt_of_lt_of_le hgt (Finset.sum_le_sum_of_subset hsub_f)
      obtain ⟨R', hR'_mem, ⟨u, hu⟩⟩ := hbad_cover R ⟨hI, ⟨ht1, ht3, h3t, hj10, hb1, hbm⟩, hgt_T⟩
      have hemp : T_good.filter (fun i => R ∈ P i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have h1 := Finset.mem_filter.mp hi
        have h2 := Finset.mem_filter.mp h1.1
        exact h2.2 R' hR'_mem (by rw [← hu]; exact (P i).mul_mem_right _ h1.2)
      rw [hemp, Finset.sum_empty] at hgt; omega
    have hgood_cap : ∀ (W_cut : ℕ), 1 ≤ W_cut → W_cut ≤ 554 →
        capW8000 (W_cut - 1) * CAP_UNIT < ∑ i ∈ T_good, (Γ_of i).card →
        ∀ g : GenJets, g ≠ 0 → (∀ i ∈ T_good, g ∈ P i) → W_cut ≤ linWeight 1 5 9 (shape4 g) := by
      intro W_cut hW1 hW554 hgt g hg0 hgmem
      by_contra hlt; push_neg at hlt
      have hle := (subcase2b_nonpers_cap_24k_mixed hm T1 Γ₁ hT1_irred hT1_pers T2 Γ₂ hgood hcard2
        T_good (Finset.filter_subset _ _) hno_bad_good hlayers_T2
        (W_cut - 1) (by omega) T_good Subset.rfl ⟨g, hg0, hgmem, by omega⟩).trans
        (Nat.mul_le_mul_right _ (capW24k_le_capW8000 (W_cut - 1)))
      exact absurd hle (not_le.mpr hgt)
    have hbad_tp : ∀ R ∈ badR, ∃ kf : Fin 4,
        ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card ≤
          totalPrice78 kf (shape4 R).b (shape4 R).j (shape4 R).t := by
      intro R hR
      obtain ⟨hI, hS, hM_gt⟩ := hbad_mem_spec R hR
      obtain ⟨R_row, c, hR_irr, hc0, hR_map, _, hsh_eq⟩ := clearDenom_irred_genToRow4 hI
      let T_R := T.filter fun i => R ∈ P i
      let Γ_R := T_R.biUnion Γ_of
      have hΓR_sub : Γ_R ⊆ Γ := by
        intro γ hγ
        obtain ⟨i, hi, hγi⟩ := Finset.mem_biUnion.mp hγ
        rcases Finset.mem_disjSum.mp (Finset.filter_subset _ _ hi) with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
        · exact hT1_sub F hF hγi
        · exact (hgood ZP hZP).hΓ_sub hγi
      have hΓR_card : Γ_R.card = ∑ i ∈ T_R, (Γ_of i).card :=
        Finset.card_biUnion (fun i₁ h₁ i₂ h₂ hne =>
          hdisj (Finset.filter_subset _ _ h₁) (Finset.filter_subset _ _ h₂) hne)
      have hTR_eq : T.filter (fun i => toGen R_row ∈ P i) = T_R := by
        ext i; simp only [T_R, Finset.mem_filter, and_congr_right_iff]; intro hi
        haveI := hP i hi; rw [hR_map]
        constructor
        · intro hmem
          rcases (hP i hi).mem_or_mem hmem with hc | hRmem
          · exfalso
            have h1 : (1 : GenJets) ∈ P i := by
              rw [show (1 : GenJets) = MvPolynomial.C c⁻¹ * MvPolynomial.C c by
                rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hc0, map_one]]
              exact (P i).mul_mem_left _ hc
            exact (hP i hi).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
          · exact hRmem
        · intro hRmem; exact (P i).mul_mem_left _ hRmem
      have hpers_b : isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true := by
        rw [hsh_eq]; unfold isPersPR714Shape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hS.1, hS.2.1⟩, hS.2.2.1⟩, hS.2.2.2.1⟩, hS.2.2.2.2.2⟩
      have hM_gt' : capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
          ∑ i ∈ T.filter (fun i => toGen R_row ∈ P i), (Γ_of i).card := by
        rw [hsh_eq]; simpa only [P, hTR_eq] using hM_gt
      obtain ⟨hdeg_le, hon_R⟩ := hbad_pers_on R_row hR_irr hpers_b hM_gt'
      have hΓR_on : ∀ γ ∈ Γ_R, K1_13.OnFactor R_row (extend (s γ)) := by
        intro γ hγ
        obtain ⟨i, hi, hγi⟩ := Finset.mem_biUnion.mp hγ
        have hRrowP : toGen R_row ∈ P i := by
          rw [hR_map]; exact (P i).mul_mem_left _ (Finset.mem_filter.mp hi).2
        exact hon_R i (Finset.filter_subset _ _ hi) hRrowP γ hγi
      have hpers_row : Koala6978.Jet4.Case2C.IsPersistentPR714 R_row := by
        unfold Koala6978.Jet4.Case2C.IsPersistentPR714
        refine ⟨by rw [hsh_eq]; exact hS.1, by rw [hsh_eq]; exact hS.2.1,
          by rw [hsh_eq]; exact hS.2.2.1, by rw [hsh_eq]; exact hS.2.2.2.1,
          by rw [hsh_eq]; exact hS.2.2.2.2.2, hdeg_le⟩
      obtain ⟨kf, hkf⟩ := case2C_persistent_R_totalPrice78 (hm.mono hΓR_sub).to6978 R_row hR_irr
        (by rw [hsh_eq]; exact hS.1) hpers_row hΓR_on E (fun γ hγ => hE γ (hΓR_sub hγ))
      rw [hΓR_card, hsh_eq] at hkf
      exact ⟨kf, hkf⟩
    have hcov_sum : (∑ i ∈ T, (Γ_of i).card) ≤
        (∑ i ∈ T_good, (Γ_of i).card) +
          (badR.map fun R => ∑ i ∈ T.filter (fun i => R ∈ P i), (Γ_of i).card).sum := by
      have hlist_sum : ∀ (L : List GenJets) (A : Finset (GenJets ⊕ Ideal GeoJets)),
          (∑ i ∈ A.filter (fun i => ∃ R ∈ L, R ∈ P i), (Γ_of i).card) ≤
            (L.map fun R => ∑ i ∈ A.filter (fun i => R ∈ P i), (Γ_of i).card).sum := by
        intro L; induction L with
        | nil => intro A; simp
        | cons R rest ih =>
          intro A; simp only [List.map_cons, List.sum_cons]
          have hsub : A.filter (fun i => ∃ R' ∈ R :: rest, R' ∈ P i) ⊆
              A.filter (fun i => R ∈ P i) ∪ A.filter (fun i => ∃ R' ∈ rest, R' ∈ P i) := by
            intro i hi
            obtain ⟨hA, R', hmem, hR'P⟩ := Finset.mem_filter.mp hi
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hR'P⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, R', hrest, hR'P⟩)
          calc _ ≤ ∑ i ∈ A.filter (fun i => R ∈ P i) ∪ A.filter (fun i => ∃ R' ∈ rest, R' ∈ P i), (Γ_of i).card :=
                Finset.sum_le_sum_of_subset hsub
            _ ≤ (∑ i ∈ A.filter (fun i => R ∈ P i), (Γ_of i).card) +
                (∑ i ∈ A.filter (fun i => ∃ R' ∈ rest, R' ∈ P i), (Γ_of i).card) :=
                finset_sum_union_le_nat_24k _ _ _
            _ ≤ _ := Nat.add_le_add_left (ih A) _
      have hT_split : T ⊆ T_good ∪ T.filter (fun i => ∃ R ∈ badR, R ∈ P i) := by
        intro i hi
        by_cases h : ∀ R ∈ badR, R ∉ P i
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
        · push_neg at h; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
      exact ((Finset.sum_le_sum_of_subset hT_split).trans (finset_sum_union_le_nat_24k _ _ _)).trans
        (Nat.add_le_add_left (hlist_sum badR T) _)
    exact ⟨badR, hbad_empty, fun R hR => (hbad_mem_spec R hR).1, hbad_pw,
      fun R hR => (hbad_mem_spec R hR).2.1, fun R hR => (hbad_mem_spec R hR).2.2,
      hbad_tp, hgood_cap, hcov_sum⟩

/-- Shared `vP` axioms and `hgood_r7` helper for `T = T1.disjSum T2`. -/
private theorem mixed_r7_helper
    {T1 : Finset GenJets} (hT1_irred : ∀ F ∈ T1, Irreducible F)
    {T2 : Finset (Ideal GeoJets)}
    {hZ_prime : ∀ ZP ∈ T2, ZP.IsPrime} {hZ_ht : ∀ ZP ∈ T2, ZP.height = 2}
    (T_good : Finset (GenJets ⊕ Ideal GeoJets)) (hTg_sub : T_good ⊆ T1.disjSum T2) :
    let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
      Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
    have hP : ∀ i ∈ T_good, (P i).IsPrime := fun i hi => by
      rcases Finset.mem_disjSum.mp (hTg_sub hi) with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
      · exact (Ideal.span_singleton_prime (hT1_irred F hF).ne_zero).mpr
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hT1_irred F hF))
      · haveI := hZ_prime ZP hZP; exact Ideal.comap_isPrime genToGeo ZP
    ∀ (r W_cut : ℕ), 1 ≤ r → 1 ≤ W_cut →
      (∀ g : GenJets, g ≠ 0 → (∀ i ∈ T_good, g ∈ P i) → W_cut ≤ linWeight 1 5 9 (shape4 g)) →
      ∀ q : GenJets, q ≠ 0 → q ∈ symPowSubmodule T_good P hP r →
        (if r = 1 then W_cut else (r * W_cut + 1) / 2) ≤ linWeight 1 5 9 (shape4 q) := by
  intro P hP r W_cut hr1 _ hmin q hq0 hqmem
  have hht : ∀ i ∈ T_good, (P i).height ≤ 2 := fun i hi => by
    rcases Finset.mem_disjSum.mp (hTg_sub hi) with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
    · exact (height_span_irred_le_one (hT1_irred F hF)).trans (by decide : (1 : ℕ∞) ≤ 2)
    · exact ((height_comap_genToGeo_eq (hZ_prime ZP hZP)).trans (hZ_ht ZP hZP)).le
  by_cases hr_eq : r = 1
  · subst hr_eq; rw [if_pos rfl]
    refine hmin q hq0 fun i hi => ?_
    haveI := hP i hi
    have h0 := hqmem i hi
    unfold MemSymbolicPower at h0; rw [pow_one] at h0
    have hnu : ¬ IsUnit (algebraMap GenJets (Localization.AtPrime (P i)) q) :=
      (IsLocalRing.mem_maximalIdeal _).mp h0
    by_contra hq_not
    exact hnu (IsLocalization.map_units (Localization.AtPrime (P i)) (⟨q, hq_not⟩ : (P i).primeCompl))
  · rw [if_neg hr_eq]
    have hr7 := r7_symbolic_power_weight_bound_K1p T_good P hP hht
      (W_b := 1) (W_j := 5) (W_t := 9) (C_W := W_cut) (r := r)
      (fun g hg hg0 => hmin g hg0 (fun i hi => Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg i) hi))
      hq0 hqmem
    omega

open scoped Classical in
/-- **Case A (`T1 = ∅`, `shift = 1`) Global Pool Bound on `U_24000` (`≤ 27344 * CAP_UNIT`):**
    Combines `subcase2b_nonpers_cap_24k_mixed` (`badR = [] → ≤ 27344 * CAP_UNIT`) and
    `Jet4_Subcase2bPers24.pers_bad_total_mass_le_24_shift1` (`badR ≠ [] → ≤ 27344 * CAP_UNIT`). -/
theorem subcase2b_global_pool_bound_24k_caseA
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, K1_13.atJet E.common (K1_13.extend (s γ)) = 0 ∨
      K1_13.OrderAt E.residual (K1_13.extend (s γ)) 18873)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    (hcard2 : ∀ ZP ∈ T2, 2 ≤ (Γ₂ ZP).card)
    (hdisj : (T2 : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂)
    (hbad_pers_on : ∀ R_row : Row 4, Irreducible R_row →
      isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true →
      capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
        ∑ ZP ∈ T2.filter (fun ZP => toGen R_row ∈ ZP.comap genToGeo), (Γ₂ ZP).card →
      (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
        ∀ ZP ∈ T2, toGen R_row ∈ ZP.comap genToGeo →
          ∀ γ ∈ Γ₂ ZP, K1_13.OnFactor R_row (extend (s γ)))
    (hlayers_T2 : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓
        symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
          (fun ZP hZP => by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r)) :
    (∑ ZP ∈ T2, (Γ₂ ZP).card) ≤ 27344 * CAP_UNIT := by
  classical
  let T1 : Finset GenJets := ∅
  let Γ₁ : GenJets → Finset K1.K := fun _ => ∅
  let T := T1.disjSum T2
  let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let Γ_of : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁ Γ₂
  have hsum_eq : (∑ ZP ∈ T2, (Γ₂ ZP).card) = ∑ i ∈ T, (Γ_of i).card := by
    rw [Finset.sum_disjSum]; simp [T1, Γ_of]
  have hdisj_mix : (T : Set (GenJets ⊕ Ideal GeoJets)).PairwiseDisjoint Γ_of := by
    intro a ha b hb hne
    rcases Finset.mem_disjSum.mp ha with ⟨_, h0, _⟩ | ⟨Za, hZa, rfl⟩
    · simp [T1] at h0
    · rcases Finset.mem_disjSum.mp hb with ⟨_, h0, _⟩ | ⟨Zb, hZb, rfl⟩
      · simp [T1] at h0
      · exact hdisj hZa hZb (fun h => hne (congrArg Sum.inr h))
  have hbad_mix : ∀ R_row : Row 4, Irreducible R_row →
      isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true →
      capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
        ∑ i ∈ T.filter (fun i => toGen R_row ∈ P i), (Γ_of i).card →
      (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
        ∀ i ∈ T, toGen R_row ∈ P i → ∀ γ ∈ Γ_of i, K1_13.OnFactor R_row (extend (s γ)) := by
    intro R_row hR hp hgt
    have hfilt_eq : (∑ i ∈ T.filter (fun i => toGen R_row ∈ P i), (Γ_of i).card) =
        ∑ ZP ∈ T2.filter (fun ZP => toGen R_row ∈ ZP.comap genToGeo), (Γ₂ ZP).card := by
      symm
      refine Finset.sum_nbij Sum.inr (fun ZP hZ => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hZ
        exact Finset.mem_filter.mpr ⟨Finset.mem_disjSum.mpr (Or.inr ⟨ZP, h1, rfl⟩), h2⟩)
        (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
      intro i hi
      obtain ⟨hiT, hR_i⟩ := Finset.mem_filter.mp hi
      rcases Finset.mem_disjSum.mp hiT with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
      · simp [T1] at h0
      · exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP, hR_i⟩, rfl⟩
    rw [hfilt_eq] at hgt
    obtain ⟨hdeg, hon⟩ := hbad_pers_on R_row hR hp hgt
    refine ⟨hdeg, fun i hi hRi γ hγ => ?_⟩
    rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
    · simp [T1] at h0
    · exact hon ZP hZP hRi γ hγ
  have hP2 : ∀ ZP ∈ T2, (ZP.comap genToGeo).IsPrime := fun ZP hZP => by
    haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
  have hht2 : ∀ ZP ∈ T2, (ZP.comap genToGeo).height = 2 := fun ZP hZP =>
    (height_comap_genToGeo_eq (hgood ZP hZP).hZ_prime).trans (hgood ZP hZP).hZ_ht
  have hP : ∀ i ∈ T, (P i).IsPrime := fun i hi => by
    rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
    · simp [T1] at h0
    · exact hP2 ZP hZP
  rcases mixed_pool_24k_core hm E hE T1 Γ₁ (by simp [T1]) (by simp [T1]) (by simp [T1])
      T2 Γ₂ hgood hcard2 hdisj_mix hbad_mix hlayers_T2 with hno_bad |
      ⟨badR, hbad_ne, hbad_irr, hbad_pw, hbad_pers, hbad_gt, hbad_tp, hgood_cap, hcov_sum⟩
  · -- `badR = []`: existence of `f` of weight `≤ 553` via `branch1_kill_of_minW24k_shift1`!
    have hex553 : ∃ f : GenJets, f ≠ 0 ∧ (∀ i ∈ T, f ∈ P i) ∧ linWeight 1 5 9 (shape4 f) ≤ 553 := by
      by_contra hno; push_neg at hno
      have hmin : ∀ g : GenJets, g ≠ 0 → (∀ ZP ∈ T2, g ∈ ZP.comap genToGeo) →
          554 ≤ linWeight 1 5 9 (shape4 g) := by
        intro g hg0 hgmem
        have hmemT : ∀ i ∈ T, g ∈ P i := fun i hi => by
          rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
          · simp [T1] at h0
          · exact hgmem ZP hZP
        have := hno g hg0 hmemT; omega
      have hlt := branch1_kill_of_minW24k_shift1 T2 (fun ZP => ZP.comap genToGeo) hP2
        (fun ZP hZ => (hht2 ZP hZ).le) hmin
      omega
    rw [hsum_eq]
    have hcap := subcase2b_nonpers_cap_24k_mixed hm T1 Γ₁ (by simp [T1]) (by simp [T1])
      T2 Γ₂ hgood hcard2 T Subset.rfl hno_bad hlayers_T2 553 le_rfl T Subset.rfl hex553
    exact hcap.trans (Nat.mul_le_mul_right _ capW24k_553_le)
  · -- `badR ≠ []`: call `Pers24.pers_bad_total_mass_le_24_shift1` directly on `T`!
    have hlayers_T : layerNeed24000_6976 - 1 * symCount24000 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
        Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓ symPowSubmodule T P hP r) := by
      refine (layerNeed24000_shift1_le_6976.trans hlayers_T2).trans (Finset.sum_le_sum fun r _ => ?_)
      have hsub_eq : symPowSubmodule T2 (fun ZP => ZP.comap genToGeo) hP2 r =
          symPowSubmodule T P hP r := by
        ext q; constructor
        · intro hq i hi
          rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
          · simp [T1] at h0
          · exact hq ZP hZP
        · intro hq ZP hZP
          exact hq (Sum.inr ZP) (Finset.mem_disjSum.mpr (Or.inr ⟨ZP, hZP, rfl⟩))
      rw [hsub_eq]
    have hgood_cap_ext : ∀ (W_cut : ℕ), 1 ≤ W_cut → W_cut ≤ PERS_W_KILL_24 →
        capW8000 (W_cut - 1) * CAP_UNIT <
          ∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), (Γ_of i).card →
        ∀ g : GenJets, g ≠ 0 →
          (∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), g ∈ P i) →
          W_cut ≤ linWeight 1 5 9 (shape4 g) := by
      intro W_cut hW1 _ hgt g hg0 hgmem
      by_cases h554 : W_cut ≤ 554
      · exact hgood_cap W_cut hW1 h554 hgt g hg0 hgmem
      · exfalso
        have h553_lt : capW8000 553 * CAP_UNIT <
            ∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), (Γ_of i).card :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (capW8000_mono (by omega))) hgt
        have hmin554 : ∀ q : GenJets, q ≠ 0 →
            (∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), q ∈ P i) →
            554 ≤ linWeight 1 5 9 (shape4 q) :=
          hgood_cap 554 (by decide) le_rfl h553_lt
        have hht_good : ∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), (P i).height ≤ 2 := fun i hi => by
          rcases Finset.mem_disjSum.mp (Finset.filter_subset _ _ hi) with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
          · simp [T1] at h0
          · exact (hht2 ZP hZP).le
        have hlt := branch1_kill_of_minW24k_shift1 (T.filter fun i => ∀ R ∈ badR, R ∉ P i) P
          (fun i hi => hP i (Finset.filter_subset _ _ hi)) hht_good hmin554
        have hge : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
            Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓
              symPowSubmodule (T.filter fun i => ∀ R ∈ badR, R ∉ P i) P
                (fun i hi => hP i (Finset.filter_subset _ _ hi)) r) := by
          refine hlayers_T2.trans (Finset.sum_le_sum fun r _ => ?_)
          have : Module.Finite GenericField (jetSubmodule24000 GenericField) := jetSubmodule24000_finite
          refine Submodule.finrank_mono (inf_le_inf_left _ fun q hq i hi => ?_)
          rcases Finset.mem_disjSum.mp (Finset.filter_subset _ _ hi) with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
          · simp [T1] at h0
          · exact hq ZP hZP
        omega
    have hbent_T : ∀ (T' : Finset (GenJets ⊕ Ideal GeoJets)), T' ⊆ T →
        ∀ (g0_box : Shape) (g : GenJets),
        Irreducible g → 1 ≤ (shape4 g).t → (shape4 g).t < K1.p →
        (∀ i ∈ T', g ∈ P i) → InBox (shape4 g) g0_box →
        g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
        ∀ f₁ f₂ : GenJets, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
          1920 * (∑ i ∈ T', orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card) ≤
            B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)) := by
      intro T' hT' g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
      let S2 : Finset (Ideal GeoJets) := T2.filter fun ZP => Sum.inr ZP ∈ T'
      have hseq : (∑ i ∈ T', orderAtPrimeGen0 (P i) f₁ * orderAtPrimeGen0 (P i) f₂ * (Γ_of i).card) =
          ∑ ZP ∈ S2, orderAtPrimeGen0 (ZP.comap genToGeo) f₁ *
            orderAtPrimeGen0 (ZP.comap genToGeo) f₂ * (Γ₂ ZP).card := by
        symm
        refine Finset.sum_nbij Sum.inr (fun ZP hZ => (Finset.mem_filter.mp hZ).2)
          (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
        intro i hi
        rcases Finset.mem_disjSum.mp (hT' hi) with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
        · simp [T1] at h0
        · exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP, hi⟩, rfl⟩
      rw [hseq]
      exact bent_mixed_weighted_77 hm S2 Γ₂ (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ hZ))
        g0_box g hg_irr hg_t1 hg_tlt (fun ZP hZ => hg_mem (Sum.inr ZP) (Finset.mem_filter.mp hZ).2)
        hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel
    have hpers := pers_bad_total_mass_le_24_shift1 T P hP (fun i => (Γ_of i).card)
      (fun i f => orderAtPrimeGen0 (P i) f)
      (fun i hi f hf => by haveI := hP i hi; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_zero_of_not_mem _ hf)
      (fun i hi f hf hf0 => by haveI := hP i hi; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ hf hf0)
      (fun i hi f₁ f₂ hf₁ hf₂ => by
        haveI := hP i hi
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
        · simp [T1] at h0
        · haveI : (ZP.comap genToGeo).IsPrime := hP2 ZP hZP
          exact orderAtPrimeGen_mul (ZP.comap genToGeo) (hht2 ZP hZP) hf₁ hf₂)
      (fun i hi f hf0 hpd => by
        haveI := hP i hi
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        exact orderAtPrimeGen_pderiv_ge _ 3 hf0 hpd)
      (fun i hi r f hf0 hsym => by
        haveI := hP i hi; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_ge_of_mem_symPow _ r f hf0 hsym)
      hbent_T badR hbad_ne hbad_irr hbad_pw hbad_pers hbad_gt hbad_tp hgood_cap_ext
      (mixed_r7_helper (by simp [T1]) (hZ_prime := fun ZP hZ => (hgood ZP hZ).hZ_prime)
        (hZ_ht := fun ZP hZ => (hgood ZP hZ).hZ_ht) _ (Finset.filter_subset _ _))
      hlayers_T
    rw [hsum_eq]
    exact (hcov_sum.trans hpers).trans (Nat.mul_le_mul_right _ (by decide : PERS_TARGET_24 ≤ 27344))

open scoped Classical in
/-- **Case B (`T1 ≠ []`, mixed shift `s_1 = 60, Δ = 59, s_2 = 1`) Global Pool Bound on `U_24000` (`≤ 27344 * CAP_UNIT`):**
    Works for ANY nonempty pairwise non-associated persistent list `T1 : List GenJets`, calling
    `Jet4_Subcase2bPers24B.pers_bad_total_mass_le_24_mixed` directly for both `badR2 = []` and `badR2 ≠ []`! -/
theorem subcase2b_global_pool_bound_24k_caseB
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, K1_13.atJet E.common (K1_13.extend (s γ)) = 0 ∨
      K1_13.OrderAt E.residual (K1_13.extend (s γ)) 18873)
    (T1 : List GenJets) (Γ₁ : GenJets → Finset K1.K)
    (hT1_ne : T1 ≠ [])
    (hT1_irred : ∀ F ∈ T1, Irreducible F)
    (hT1_pw : T1.Pairwise (fun F₁ F₂ => ¬ Associated F₁ F₂))
    (hT1_pers : ∀ F ∈ T1, let sh := shape4 F;
      1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB24B sh.j)
    (hT1_ub : ∀ F ∈ T1,
      (Γ₁ F).card ≤ capW8000 (linWeight 1 5 9 (shape4 F)) * CAP_UNIT ∨
        ∃ kf : Fin 4, (Γ₁ F).card ≤ totalPrice78 kf (shape4 F).b (shape4 F).j (shape4 F).t)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    (hcard2 : ∀ ZP ∈ T2, 2 ≤ (Γ₂ ZP).card)
    (hT1_not_T2 : ∀ F ∈ T1, ∀ ZP ∈ T2, F ∉ ZP.comap genToGeo)
    (hdisj2 : (T2 : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂)
    (hbad2_pers_on : ∀ R_row : Row 4, Irreducible R_row →
      isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true →
      capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
        ∑ ZP ∈ T2.filter (fun ZP => toGen R_row ∈ ZP.comap genToGeo), (Γ₂ ZP).card →
      (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
        ∀ ZP ∈ T2, toGen R_row ∈ ZP.comap genToGeo →
          ∀ γ ∈ Γ₂ ZP, K1_13.OnFactor R_row (extend (s γ)))
    (V : ℕ → Submodule GenericField GenJets)
    (hV_jet : ∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), V r ≤ jetSubmodule24000 GenericField)
    (hV_T1 : ∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), ∀ F ∈ T1, ∀ f ∈ V r, F ^ (r - 59) ∣ f)
    (hV_T2 : ∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), V r ≤ symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
      (fun ZP hZP => by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r)
    (hlayers_mixed : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank GenericField ↥(V r)) :
    (T1.map fun F => (Γ₁ F).card).sum + (∑ ZP ∈ T2, (Γ₂ ZP).card) ≤ 27344 * CAP_UNIT := by
  classical
  have hP2 : ∀ ZP ∈ T2, (ZP.comap genToGeo).IsPrime := fun ZP hZP => by
    haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
  have hht2 : ∀ ZP ∈ T2, (ZP.comap genToGeo).height = 2 := fun ZP hZP =>
    (height_comap_genToGeo_eq (hgood ZP hZP).hZ_prime).trans (hgood ZP hZP).hZ_ht
  have hlayers_T2 : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank GenericField ↥(jetSubmodule24000 GenericField ⊓
        symPowSubmodule T2 (fun ZP => ZP.comap genToGeo) hP2 r) := by
    refine hlayers_mixed.trans (Finset.sum_le_sum fun r hr => ?_)
    have : Module.Finite GenericField (jetSubmodule24000 GenericField) := jetSubmodule24000_finite
    exact Submodule.finrank_mono (le_inf (hV_jet r hr) (hV_T2 r hr))
  let T1e : Finset GenJets := ∅
  let Γ₁e : GenJets → Finset K1.K := fun _ => ∅
  let Te := T1e.disjSum T2
  let Pe : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let Γe : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁e Γ₂
  have hsum_filt (pred : Ideal GenJets → Prop) [DecidablePred pred] :
      (∑ i ∈ Te.filter (fun i => pred (Pe i)), (Γe i).card) =
        ∑ ZP ∈ T2.filter (fun ZP => pred (ZP.comap genToGeo)), (Γ₂ ZP).card := by
    symm
    refine Finset.sum_nbij Sum.inr
      (fun ZP hZ => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hZ
        exact Finset.mem_filter.mpr ⟨Finset.mem_disjSum.mpr (Or.inr ⟨ZP, h1, rfl⟩), h2⟩)
      (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
    intro i hi
    obtain ⟨hiT, hp⟩ := Finset.mem_filter.mp hi
    rcases Finset.mem_disjSum.mp hiT with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
    · simp [T1e] at h0
    · exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP, hp⟩, rfl⟩
  have hdisj_mix : (Te : Set (GenJets ⊕ Ideal GeoJets)).PairwiseDisjoint Γe := by
    intro a ha b hb hne
    rcases Finset.mem_disjSum.mp ha with ⟨_, h0, _⟩ | ⟨Za, hZa, rfl⟩
    · simp [T1e] at h0
    · rcases Finset.mem_disjSum.mp hb with ⟨_, h0, _⟩ | ⟨Zb, hZb, rfl⟩
      · simp [T1e] at h0
      · exact hdisj2 hZa hZb (fun h => hne (congrArg Sum.inr h))
  have hbad_mix : ∀ R_row : Row 4, Irreducible R_row →
      isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true →
      capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
        ∑ i ∈ Te.filter (fun i => toGen R_row ∈ Pe i), (Γe i).card →
      (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
        ∀ i ∈ Te, toGen R_row ∈ Pe i → ∀ γ ∈ Γe i, K1_13.OnFactor R_row (extend (s γ)) := by
    intro R_row hR hp hgt
    rw [hsum_filt (fun I => toGen R_row ∈ I)] at hgt
    obtain ⟨hdeg, hon⟩ := hbad2_pers_on R_row hR hp hgt
    refine ⟨hdeg, fun i hi hRi γ hγ => ?_⟩
    rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
    · simp [T1e] at h0
    · exact hon ZP hZP hRi γ hγ
  have hr7_of (badR2 : List GenJets) :
      ∀ (r W_cut : ℕ), 1 ≤ r → 1 ≤ W_cut →
        (∀ g : GenJets, g ≠ 0 →
          (∀ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), g ∈ ZP.comap genToGeo) →
          W_cut ≤ linWeight 1 5 9 (shape4 g)) →
        ∀ q : GenJets, q ≠ 0 →
          q ∈ symPowSubmodule (T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo))
            (fun ZP => ZP.comap genToGeo) (fun ZP hZ => hP2 ZP (Finset.filter_subset _ _ hZ)) r →
          (if r = 1 then W_cut else (r * W_cut + 1) / 2) ≤ linWeight 1 5 9 (shape4 q) := by
    intro r W_cut hr1 hW1 hmin q hq0 hqmem
    split_ifs with hr_eq
    · subst hr_eq
      exact hmin q hq0 fun ZP hZP => by
        haveI := hP2 ZP (Finset.filter_subset _ _ hZP)
        have h0 := hqmem ZP hZP
        unfold MemSymbolicPower at h0; rw [pow_one] at h0
        have hnu : ¬ IsUnit (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) q) :=
          (IsLocalRing.mem_maximalIdeal _).mp h0
        by_contra hq_not
        exact hnu (IsLocalization.map_units (Localization.AtPrime (ZP.comap genToGeo))
          (⟨q, hq_not⟩ : (ZP.comap genToGeo).primeCompl))
    · have := r7_symbolic_power_weight_bound_K1p
        (T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo))
        (fun ZP => ZP.comap genToGeo) (fun ZP hZ => hP2 ZP (Finset.filter_subset _ _ hZ))
        (fun ZP hZ => (hht2 ZP (Finset.filter_subset _ _ hZ)).le)
        (W_b := 1) (W_j := 5) (W_t := 9) (C_W := W_cut) (r := r)
        (fun g hg hg0 => hmin g hg0 (fun ZP hZP => Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg ZP) hZP))
        hq0 (fun ZP hZP => hqmem ZP hZP)
      omega
  have hrun (badR2 : List GenJets)
      (hbad2_irred : ∀ R ∈ badR2, Irreducible R)
      (hbad2_pw : badR2.Pairwise (fun R₁ R₂ => ¬ Associated R₁ R₂))
      (hbad2_pers : ∀ R ∈ badR2, let sh := shape4 R;
        1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB sh.j)
      (hbad2_gt : ∀ R ∈ badR2,
        capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT <
          ∑ ZP ∈ T2.filter (fun ZP => R ∈ ZP.comap genToGeo), (Γ₂ ZP).card)
      (hbad2_tp : ∀ R ∈ badR2, ∃ kf : Fin 4,
        ∑ ZP ∈ T2.filter (fun ZP => R ∈ ZP.comap genToGeo), (Γ₂ ZP).card ≤
          totalPrice78 kf (shape4 R).b (shape4 R).j (shape4 R).t)
      (hgood2_cap : ∀ (W_cut : ℕ), 1 ≤ W_cut → W_cut ≤ PERS_W_KILL_24_B →
        capW8000 (W_cut - 1) * CAP_UNIT <
          ∑ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), (Γ₂ ZP).card →
        ∀ g : GenJets, g ≠ 0 →
          (∀ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), g ∈ ZP.comap genToGeo) →
          W_cut ≤ linWeight 1 5 9 (shape4 g)) :
      (T1.map fun F => (Γ₁ F).card).sum +
        (∑ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), (Γ₂ ZP).card) +
        (badR2.map fun R => ∑ ZP ∈ T2.filter (fun ZP => R ∈ ZP.comap genToGeo), (Γ₂ ZP).card).sum ≤
          27344 * CAP_UNIT := by
    have hpers := pers_bad_total_mass_le_24_mixed T1 hT1_ne hT1_irred hT1_pw hT1_pers
      (fun F => (Γ₁ F).card) hT1_ub T2 (fun ZP => ZP.comap genToGeo) hP2 (fun ZP => (Γ₂ ZP).card)
      (fun ZP f => orderAtPrimeGen0 (ZP.comap genToGeo) f)
      (fun ZP hZ f hf => by haveI := hP2 ZP hZ; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_zero_of_not_mem _ hf)
      (fun ZP hZ f hf hf0 => by haveI := hP2 ZP hZ; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ hf hf0)
      (fun ZP hZ f₁ f₂ hf₁ hf₂ => by
        haveI := hP2 ZP hZ
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        exact orderAtPrimeGen_mul _ (hht2 ZP hZ) hf₁ hf₂)
      (fun ZP hZ f hf0 hpd => by
        haveI := hP2 ZP hZ
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        exact orderAtPrimeGen_pderiv_ge _ 3 hf0 hpd)
      (fun ZP hZ r f hf0 hsym => by
        haveI := hP2 ZP hZ; rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_ge_of_mem_symPow _ r f hf0 hsym)
      (fun T' hT' g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel =>
        bent_mixed_weighted_77 hm T' Γ₂ (fun ZP hZ => hgood ZP (hT' hZ))
          g0_box g hg_irr hg_t1 hg_tlt hg_mem hbox hjb ht1' h3t f₁ f₂ hf₁ hf₂ hrel)
      hT1_not_T2 badR2 hbad2_irred hbad2_pw hbad2_pers hbad2_gt hbad2_tp hgood2_cap
      (hr7_of badR2) V hV_jet hV_T1 hV_T2 (layerNeed24000_shift1_le_6976.trans hlayers_mixed)
    exact hpers.trans (Nat.mul_le_mul_right _ (by decide : PERS_TARGET_24_B ≤ 27344))
  rcases mixed_pool_24k_core hm E hE T1e Γ₁e (by simp [T1e]) (by simp [T1e]) (by simp [T1e])
      T2 Γ₂ hgood hcard2 hdisj_mix hbad_mix hlayers_T2 with hno_bad |
      ⟨badR2, _, hbad_irr, hbad_pw, hbad_pers, hbad_gt, hbad_tp, hgood_cap, hcov_sum⟩
  · -- `badR2 = []`!
    have h0 := hrun [] (by simp) (by simp) (by simp) (by simp) (by simp) (fun W_cut hW1 _ hgt g hg0 hgmem => by
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, Finset.filter_true] at hgt hgmem
      by_cases h554 : W_cut ≤ 554
      · by_contra hlt; push_neg at hlt
        have hcap := subcase2b_nonpers_cap_24k_mixed hm T1e Γ₁e (by simp [T1e]) (by simp [T1e])
          T2 Γ₂ hgood hcard2 Te Subset.rfl hno_bad hlayers_T2 (W_cut - 1) (by omega) Te Subset.rfl
          ⟨g, hg0, fun i hi => by
            rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
            · simp [T1e] at h0
            · exact hgmem ZP hZP, by omega⟩
        have heq : (∑ i ∈ Te, (Γe i).card) = ∑ ZP ∈ T2, (Γ₂ ZP).card := by
          rw [Finset.sum_disjSum]; simp [T1e, Γe]
        have hcap' := hcap.trans (Nat.mul_le_mul_right _ (capW24k_le_capW8000 (W_cut - 1)))
        rw [heq] at hcap'; omega
      · exfalso
        have h553_lt : capW8000 553 * CAP_UNIT < ∑ ZP ∈ T2, (Γ₂ ZP).card :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (capW8000_mono (by omega))) hgt
        have hmin554 : ∀ q : GenJets, q ≠ 0 → (∀ ZP ∈ T2, q ∈ ZP.comap genToGeo) →
            554 ≤ linWeight 1 5 9 (shape4 q) := by
          intro q hq0 hqmem; by_contra hlt; push_neg at hlt
          have hcap := subcase2b_nonpers_cap_24k_mixed hm T1e Γ₁e (by simp [T1e]) (by simp [T1e])
            T2 Γ₂ hgood hcard2 Te Subset.rfl hno_bad hlayers_T2 553 le_rfl Te Subset.rfl
            ⟨q, hq0, fun i hi => by
              rcases Finset.mem_disjSum.mp hi with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
              · simp [T1e] at h0
              · exact hqmem ZP hZP, by omega⟩
          have heq : (∑ i ∈ Te, (Γe i).card) = ∑ ZP ∈ T2, (Γ₂ ZP).card := by
            rw [Finset.sum_disjSum]; simp [T1e, Γe]
          have hcap' := hcap.trans (Nat.mul_le_mul_right _ (capW24k_le_capW8000 553))
          rw [heq] at hcap'; omega
        have hlt := branch1_kill_of_minW24k_shift1 T2 (fun ZP => ZP.comap genToGeo) hP2
          (fun ZP hZ => (hht2 ZP hZ).le) hmin554
        omega)
    simpa only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      List.map_nil, List.sum_nil, add_zero] using h0
  · -- `badR2 ≠ []`!
    have h1 := hrun badR2 hbad_irr hbad_pw hbad_pers
      (fun R hR => by have h := hbad_gt R hR; rwa [hsum_filt (fun I => R ∈ I)] at h)
      (fun R hR => by have h := hbad_tp R hR; rwa [hsum_filt (fun I => R ∈ I)] at h)
      (fun W_cut hW1 _ hgt g hg0 hgmem => by
        have hgt' : capW8000 (W_cut - 1) * CAP_UNIT <
            ∑ i ∈ Te.filter (fun i => ∀ R ∈ badR2, R ∉ Pe i), (Γe i).card := by
          rwa [hsum_filt (fun I => ∀ R ∈ badR2, R ∉ I)]
        by_cases h554 : W_cut ≤ 554
        · exact hgood_cap W_cut hW1 h554 hgt' g hg0 fun i hi => by
            obtain ⟨hiT, hnot⟩ := Finset.mem_filter.mp hi
            rcases Finset.mem_disjSum.mp hiT with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
            · simp [T1e] at h0
            · exact hgmem ZP (Finset.mem_filter.mpr ⟨hZP, hnot⟩)
        · exfalso
          have h553_lt : capW8000 553 * CAP_UNIT <
              ∑ i ∈ Te.filter (fun i => ∀ R ∈ badR2, R ∉ Pe i), (Γe i).card :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ (capW8000_mono (by omega))) hgt'
          have hmin554 : ∀ q : GenJets, q ≠ 0 →
              (∀ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), q ∈ ZP.comap genToGeo) →
              554 ≤ linWeight 1 5 9 (shape4 q) := by
            intro q hq0 hqmem
            exact hgood_cap 554 (by decide) le_rfl h553_lt q hq0 fun i hi => by
              obtain ⟨hiT, hnot⟩ := Finset.mem_filter.mp hi
              rcases Finset.mem_disjSum.mp hiT with ⟨_, h0, _⟩ | ⟨ZP, hZP, rfl⟩
              · simp [T1e] at h0
              · exact hqmem ZP (Finset.mem_filter.mpr ⟨hZP, hnot⟩)
          have hlt := branch1_kill_of_minW24k_shift1
            (T2.filter fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo) (fun ZP => ZP.comap genToGeo)
            (fun ZP hZ => hP2 ZP (Finset.filter_subset _ _ hZ))
            (fun ZP hZ => (hht2 ZP (Finset.filter_subset _ _ hZ)).le) hmin554
          have hge := hlayers24k_mono_subset
            (Finset.filter_subset (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo) T2)
            (fun ZP => ZP.comap genToGeo) hP2 hlayers_T2
          omega)
    have hcov2 : (∑ ZP ∈ T2, (Γ₂ ZP).card) ≤
        (∑ ZP ∈ T2.filter (fun ZP => ∀ R ∈ badR2, R ∉ ZP.comap genToGeo), (Γ₂ ZP).card) +
          (badR2.map fun R => ∑ ZP ∈ T2.filter (fun ZP => R ∈ ZP.comap genToGeo), (Γ₂ ZP).card).sum := by
      have heq_all : (∑ i ∈ Te, (Γe i).card) = ∑ ZP ∈ T2, (Γ₂ ZP).card := by
        rw [Finset.sum_disjSum]; simp [T1e, Γe]
      have heq_good := hsum_filt (fun I => ∀ R ∈ badR2, R ∉ I)
      have heq_map : (badR2.map fun R => ∑ i ∈ Te.filter (fun i => R ∈ Pe i), (Γe i).card) =
          (badR2.map fun R => ∑ ZP ∈ T2.filter (fun ZP => R ∈ ZP.comap genToGeo), (Γ₂ ZP).card) :=
        List.map_congr_left fun R _ => hsum_filt (fun I => R ∈ I)
      rw [heq_all, heq_good, heq_map] at hcov_sum
      exact hcov_sum
    omega

end
end Koala6978.Jet4.Subcase2bPool24k
